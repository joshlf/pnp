/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.GlenH10AbelianPowerCore

/-!
# Glen, Halldorsson, & Kitaev (DMTCS 2010) Module 3: General Construction `D_{n,k}` & Witnesses

This module constructs and verifies the general crucial abelian `k`-power-free words `D_{n,k}`
(`n >= 4`, `k >= 2`) and auxiliary witnesses from Amy Glen, Bjarni V. Halldorsson, and Sergey Kitaev,
*"Crucial abelian k-power-free words"*, *Discrete Mathematics and Theoretical Computer Science (DMTCS)*,
Vol. 12:5, pp. 83-96 (2010), `doi:10.46298/dmtcs.513`, strictly in standalone `Init` (zero-Mathlib,
zero-black-box).

## Contents

1. **Building Blocks and Occurrence Enclosure (`downPairs`, `upReps`, `between_all_occ`):**
   - Descending paired factors `downPairs hi lo r`, ascending repetition blocks `upReps lo hi r`,
     exact Parikh counts, lengths, and split identities.
   - Enclosure lemma `between_all_occ` and separator-splitting lemmas `factor_append_sep` and
     `factor_of_sep_chunks`.
2. **Closed-Form `D_{n,k}`, Remarks 2 & 3, and Repaired Step-2 Recursion:**
   - Closed-form blocks `omegaBlock n k j` (`1 <= j <= k - 1`) and `omegaLastPrime n k`, full word
     `Dword n k`, exact Parikh counts `count_Dword`, alphabet membership `Dword_wordOver`, and exact
     length `k * k * (n - 1) - k - 1`.
   - Exact coincidence with the abelian square construction `Dsquare n` (`Remark 2`, length `4 * n - 7`)
     and the abelian cube construction `Ecube n` (`Remark 3`, length `9 * n - 13`).
   - Repaired recursive block construction `DwordRecBlocks n k` proved equal to the closed-form blocks
     for all `n >= 4, k >= 2`, verified on all seven printed examples, paired with the negative control
     `literalStep2_D44_fails` showing why duplicating `n` before inserting `n` in the last block breaks
     length and `4`-power extension on `D_{4,4}`.
3. **Uniform Abelian `k`-Power-Freeness of `D_{n,k}` (`Dword_abelianKPowerFree`):**
   - Decomposition `Dword_eq_joinWithTwo` separating `Dword n k` at every occurrence of `2` into
     `seg0 n k`, `segMid n k j` (`1 <= j <= k - 1`), and `segLast n k`.
   - Uniform proof `no_two_in_abelianKPower_Dword` for all `n >= 4, k >= 2` (avoiding the printed
     `|W|_n = k` slip and `k = 2` gap), plus direct freeness proofs for `seg0`, `segMid`, and `segLast`.
4. **Complete Cruciality of `D_{n,k}` (Theorems 11 & 2):**
   - Right-extension abelian `k`-powers for `x = 1`, explicit `k`-block witness for `x = 2`
     (`blockX2`, `blockX2Last`), and unified `k`-block witness for all `3 <= x <= n`
     (`blockXGe3`, `blockXGe3Last`), yielding `Dword_crucial`, `theorem11_general_upper_bound`,
     `theorem2_cube_upper_bound`, and `Dsquare_crucial`.
5. **Sound Decidable Cruciality Checker, Remark 1 Optimal Witnesses, `W_n`, and Greedy `T_n`:**
   - Sound checker `checkCrucialBool_sound` certifying `optCube1..4` (lengths `2, 5, 11, 20`) and
     `Wword 4` (length `26`, with restored `1` in the second block, plus negative control
     `Wword4_printed_omission_fails`).
   - Exact greedy length sequence `greedyBlockLen` / `greedyTotalLen` (`2, 5, 11, 20, 38, 65`) with
     repaired `|T_{2i+2}| = 3 ^ (i + 1)` and negative control against the printed `3 ^ i` typo.
-/

namespace GlenH10

/-! ### Section 1: Building Blocks, Occurrence Enclosure, and Separator Splitting -/

private theorem if_t {P : Prop} [Decidable P] {a b : Nat} (h : P) :
    (if P then a else b) = a := by
  split
  . rfl
  . contradiction

private theorem if_f {P : Prop} [Decidable P] {a b : Nat} (h : Not P) :
    (if P then a else b) = b := by
  split
  . contradiction
  . rfl

/-- Descending paired product `hi (hi+1)^r (hi-1) hi^r ... lo (lo+1)^r` (empty when `hi < lo` or `hi = 0`). -/
def downPairs (hi lo r : Nat) : List Nat :=
  if hi < lo then []
  else match hi with
    | 0 => []
    | m + 1 => (m + 1) :: List.replicate r (m + 2) ++ downPairs m lo r

/-- Ascending repetition product `lo^r (lo+1)^r ... hi^r` (empty when `hi < lo` or `hi = 0`). -/
def upReps (lo hi r : Nat) : List Nat :=
  if hi < lo then []
  else match hi with
    | 0 => []
    | m + 1 => upReps lo m r ++ List.replicate r (m + 1)

/-- Descending repetition product `hi^r (hi-1)^r ... lo^r` (empty when `hi < lo` or `hi = 0`). -/
def downReps (hi lo r : Nat) : List Nat :=
  if hi < lo then []
  else match hi with
    | 0 => []
    | m + 1 => List.replicate r (m + 1) ++ downReps m lo r

/-- `downPairs` is empty when `hi < lo`. -/
theorem downPairs_of_lt {hi lo r : Nat} (h : hi < lo) : downPairs hi lo r = [] := by
  unfold downPairs; simp [h]

/-- Unfolding `downPairs` at a successor upper bound `hi + 1 >= lo`. -/
theorem downPairs_succ {hi lo r : Nat} (h : lo <= hi + 1) :
    downPairs (hi + 1) lo r = (hi + 1) :: List.replicate r (hi + 2) ++ downPairs hi lo r := by
  conv => lhs; unfold downPairs
  have hnl : Not (hi + 1 < lo) := by omega
  simp [hnl]

/-- Single-step `downPairs lo lo r` for `1 <= lo`. -/
theorem downPairs_self {lo r : Nat} (hlo : 1 <= lo) :
    downPairs lo lo r = lo :: List.replicate r (lo + 1) := by
  cases lo with
  | zero => omega
  | succ m =>
    rw [downPairs_succ (Nat.le_refl (m + 1)), downPairs_of_lt (by omega : m < m + 1)]
    simp

/-- Splitting `downPairs hi lo r` at an intermediate index `mid` (`1 <= lo <= mid <= hi + 1`). -/
theorem downPairs_split {hi lo mid r : Nat} (hlo : 1 <= lo) (h1 : lo <= mid) (h2 : mid <= hi + 1) :
    downPairs hi lo r = downPairs hi mid r ++ downPairs (mid - 1) lo r := by
  induction hi with
  | zero =>
    rw [downPairs_of_lt (by omega), downPairs_of_lt (by omega), downPairs_of_lt (by omega)]
    rfl
  | succ m ih =>
    by_cases hlt : m + 1 < mid
    . have hmeq : mid = m + 2 := by omega
      subst hmeq
      rw [downPairs_of_lt (by omega : m + 1 < m + 2)]
      simp
    . have hle_mid : mid <= m + 1 := by omega
      rw [downPairs_succ (by omega : lo <= m + 1), downPairs_succ hle_mid, ih hle_mid]
      simp [List.append_assoc]

/-- Peeling the lowest factor `lo (lo + 1)^r` off the right end of `downPairs hi lo r`. -/
theorem downPairs_peel_lo {hi lo r : Nat} (hlo : 1 <= lo) (hle : lo <= hi) :
    downPairs hi lo r = downPairs hi (lo + 1) r ++ (lo :: List.replicate r (lo + 1)) := by
  have hs := downPairs_split (hi := hi) (lo := lo) (mid := lo + 1) (r := r) hlo (by omega) (by omega)
  simp only [Nat.add_sub_cancel] at hs
  rw [hs, downPairs_self hlo]

/-- Exact Parikh count of letter `x` inside `downPairs hi lo r` (`1 <= lo`). -/
theorem count_downPairs {hi lo r x : Nat} (hlo : 1 <= lo) :
    count x (downPairs hi lo r) =
      (if lo <= x /\ x <= hi then 1 else 0) + (if lo + 1 <= x /\ x <= hi + 1 then r else 0) := by
  induction hi with
  | zero =>
    rw [downPairs_of_lt (by omega), count_nil,
      if_f (by omega : Not (lo <= x /\ x <= 0)),
      if_f (by omega : Not (lo + 1 <= x /\ x <= 1))]
  | succ m ih =>
    by_cases hlt : m + 1 < lo
    . rw [downPairs_of_lt hlt, count_nil,
        if_f (by omega : Not (lo <= x /\ x <= m + 1)),
        if_f (by omega : Not (lo + 1 <= x /\ x <= m + 1 + 1))]
    . have hle : lo <= m + 1 := by omega
      rw [downPairs_succ hle]
      simp only [List.cons_append, count_cons, count_append, count_replicate, ih]
      have ha : (if m + 1 = x then 1 else 0) + (if lo <= x /\ x <= m then 1 else 0) =
          if lo <= x /\ x <= m + 1 then 1 else 0 := by
        by_cases h1 : m + 1 = x
        . rw [if_t h1, if_f (by omega : Not (lo <= x /\ x <= m)),
            if_t (by omega : lo <= x /\ x <= m + 1)]
        . by_cases h2 : lo <= x /\ x <= m
          . rw [if_f h1, if_t h2, if_t (by omega : lo <= x /\ x <= m + 1)]
          . rw [if_f h1, if_f h2, if_f (by omega : Not (lo <= x /\ x <= m + 1))]
      have hb : (if m + 2 = x then r else 0) + (if lo + 1 <= x /\ x <= m + 1 then r else 0) =
          if lo + 1 <= x /\ x <= m + 1 + 1 then r else 0 := by
        by_cases h1 : m + 2 = x
        . rw [if_t h1, if_f (by omega : Not (lo + 1 <= x /\ x <= m + 1)),
            if_t (by omega : lo + 1 <= x /\ x <= m + 1 + 1)]
          omega
        . by_cases h2 : lo + 1 <= x /\ x <= m + 1
          . rw [if_f h1, if_t h2, if_t (by omega : lo + 1 <= x /\ x <= m + 1 + 1)]
            omega
          . rw [if_f h1, if_f h2, if_f (by omega : Not (lo + 1 <= x /\ x <= m + 1 + 1))]
      omega

/-- Exact length of `downPairs hi lo r` when `1 <= lo <= hi + 1`. -/
theorem length_downPairs {hi lo r : Nat} (hlo : 1 <= lo) (hle : lo <= hi + 1) :
    (downPairs hi lo r).length = (hi + 1 - lo) * (r + 1) := by
  induction hi with
  | zero =>
    rw [downPairs_of_lt (by omega)]
    have h0 : 1 - lo = 0 := by omega
    simp [h0]
  | succ m ih =>
    by_cases hlt : m + 1 < lo
    . rw [downPairs_of_lt hlt]
      have h0 : m + 2 - lo = 0 := by omega
      simp [h0]
    . have hle1 : lo <= m + 1 := by omega
      rw [downPairs_succ hle1]
      simp only [List.cons_append, List.length_cons, List.length_append, List.length_replicate, ih hle1]
      have hsub : m + 2 - lo = (m + 1 - lo) + 1 := by omega
      rw [hsub, Nat.add_one_mul]
      omega

/-- `upReps` is empty when `hi < lo`. -/
theorem upReps_of_lt {lo hi r : Nat} (h : hi < lo) : upReps lo hi r = [] := by
  unfold upReps; simp [h]

/-- Unfolding `upReps` at a successor upper bound `hi + 1 >= lo`. -/
theorem upReps_succ {lo hi r : Nat} (h : lo <= hi + 1) :
    upReps lo (hi + 1) r = upReps lo hi r ++ List.replicate r (hi + 1) := by
  conv => lhs; unfold upReps
  have hnl : Not (hi + 1 < lo) := by omega
  simp [hnl]

/-- `upReps` with zero multiplicity is empty. -/
theorem upReps_zero_r (lo hi : Nat) : upReps lo hi 0 = [] := by
  induction hi with
  | zero => unfold upReps; split <;> rfl
  | succ m ih =>
    by_cases hlt : m + 1 < lo
    . exact upReps_of_lt hlt
    . rw [upReps_succ (by omega), ih]; rfl

/-- Exact Parikh count of letter `x` inside `upReps lo hi r` (`1 <= lo`). -/
theorem count_upReps {lo hi r x : Nat} (hlo : 1 <= lo) :
    count x (upReps lo hi r) = if lo <= x /\ x <= hi then r else 0 := by
  induction hi with
  | zero =>
    rw [upReps_of_lt (by omega), count_nil, if_f (by omega : Not (lo <= x /\ x <= 0))]
  | succ m ih =>
    by_cases hlt : m + 1 < lo
    . rw [upReps_of_lt hlt, count_nil, if_f (by omega : Not (lo <= x /\ x <= m + 1))]
    . rw [upReps_succ (by omega), count_append, count_replicate, ih]
      by_cases h1 : m + 1 = x
      . rw [if_t h1, if_f (by omega : Not (lo <= x /\ x <= m)),
          if_t (by omega : lo <= x /\ x <= m + 1)]
        omega
      . by_cases h2 : lo <= x /\ x <= m
        . rw [if_f h1, if_t h2, if_t (by omega : lo <= x /\ x <= m + 1)]
          omega
        . rw [if_f h1, if_f h2, if_f (by omega : Not (lo <= x /\ x <= m + 1))]

/-- Exact length of `upReps lo hi r` when `1 <= lo <= hi + 1`. -/
theorem length_upReps {lo hi r : Nat} (hlo : 1 <= lo) (hle : lo <= hi + 1) :
    (upReps lo hi r).length = (hi + 1 - lo) * r := by
  induction hi with
  | zero =>
    rw [upReps_of_lt (by omega)]
    have h0 : 1 - lo = 0 := by omega
    simp [h0]
  | succ m ih =>
    by_cases hlt : m + 1 < lo
    . rw [upReps_of_lt hlt]
      have h0 : m + 2 - lo = 0 := by omega
      simp [h0]
    . have hle1 : lo <= m + 1 := by omega
      rw [upReps_succ hle1, List.length_append, List.length_replicate, ih hle1]
      have hsub : m + 2 - lo = (m + 1 - lo) + 1 := by omega
      rw [hsub, Nat.add_one_mul]

/-- Exact length of `downReps hi lo r` when `1 <= lo <= hi + 1`. -/
theorem length_downReps {hi lo r : Nat} (hlo : 1 <= lo) (hle : lo <= hi + 1) :
    (downReps hi lo r).length = (hi + 1 - lo) * r := by
  induction hi with
  | zero =>
    unfold downReps
    have hlt : 0 < lo := by omega
    have h0 : 1 - lo = 0 := by omega
    simp [hlt, h0]
  | succ m ih =>
    by_cases hlt : m + 1 < lo
    . unfold downReps
      have h0 : m + 2 - lo = 0 := by omega
      simp [hlt, h0]
    . have hle1 : lo <= m + 1 := by omega
      have hstep : downReps (m + 1) lo r = List.replicate r (m + 1) ++ downReps m lo r := by
        conv => lhs; unfold downReps
        simp [hlt]
      rw [hstep, List.length_append, List.length_replicate, ih hle1]
      have hsub : m + 2 - lo = (m + 1 - lo) + 1 := by omega
      rw [hsub, Nat.add_one_mul]
      omega

/-- Occurrence Enclosure Lemma: if a factor `P` of `u ++ mid ++ v` contains all occurrences of `x`
    and `x` appears in both `u` and `v`, then `mid` is a factor of `P`. -/
theorem between_all_occ {P u mid v : List Nat} {x : Nat}
    (hf : IsFactor P (u ++ mid ++ v))
    (hu : 0 < count x u) (hv : 0 < count x v)
    (hcnt : count x P = count x (u ++ mid ++ v)) :
    IsFactor mid P := by
  cases hf with
  | intro pre h =>
    cases h with
    | intro suf heq =>
      have hcnt_all := congrArg (count x) heq
      simp only [count_append] at hcnt_all hcnt
      have hpre0 : count x pre = 0 := by omega
      have hsuf0 : count x suf = 0 := by omega
      have hpre_pref : IsPrefix pre (u ++ mid ++ v) :=
        Exists.intro (P ++ suf) (by simpa [List.append_assoc] using heq)
      have hu_pref : IsPrefix u (u ++ mid ++ v) :=
        Exists.intro (mid ++ v) (by simp [List.append_assoc])
      cases prefix_le_of_count_lt hpre_pref hu_pref (by omega : count x pre < count x u) with
      | intro u' hu' =>
        have hdrop : P ++ suf = u' ++ mid ++ v := by
          have h1 : pre ++ (P ++ suf) = pre ++ (u' ++ mid ++ v) := by
            simpa [List.append_assoc, <- hu'] using heq
          have h2 := congrArg (List.drop pre.length) h1
          simpa using h2
        have hsuf_s : IsSuffix suf (u' ++ mid ++ v) := Exists.intro P hdrop
        have hv_s : IsSuffix v (u' ++ mid ++ v) := Exists.intro (u' ++ mid) rfl
        cases suffix_le_of_count_lt hsuf_s hv_s (by omega : count x suf < count x v) with
        | intro v' hv' =>
          have hP_eq : P = u' ++ mid ++ v' := by
            have h1 : P ++ suf = (u' ++ mid ++ v') ++ suf := by
              simpa [List.append_assoc, <- hv'] using hdrop
            have hr := congrArg List.reverse h1
            simp only [List.reverse_append] at hr
            have hd := congrArg (List.drop suf.reverse.length) hr
            simp only [List.drop_left] at hd
            have hrev := congrArg List.reverse hd
            simpa using hrev
          exact Exists.intro u' (Exists.intro v' hP_eq.symm)

/-- A factor avoiding separator `a` inside `u ++ [a] ++ v` lies entirely in `u` or entirely in `v`. -/
theorem factor_append_sep {P u v : List Nat} {a : Nat}
    (hf : IsFactor P (u ++ [a] ++ v)) (hno : count a P = 0) :
    IsFactor P u \/ IsFactor P v := by
  cases hf with
  | intro pre h =>
    cases h with
    | intro suf heq =>
      have hsplit : pre ++ P ++ suf = u ++ (a :: v) := by simpa [List.append_assoc] using heq
      by_cases hle : pre.length + P.length <= u.length
      . left
        have htake := congrArg (List.take u.length) hsplit
        rw [List.take_left, List.take_append, List.take_of_length_le (by simp; omega),
          List.length_append] at htake
        exact Exists.intro pre (Exists.intro (suf.take (u.length - (pre.length + P.length))) htake)
      . by_cases hge : u.length + 1 <= pre.length
        . right
          have hdrop := congrArg (List.drop (u.length + 1)) hsplit
          have hrhs : (u ++ a :: v).drop (u.length + 1) = v := by
            rw [List.drop_append, List.drop_of_length_le (by omega)]
            have h1 : u.length + 1 - u.length = 1 := by omega
            rw [h1, List.nil_append]; rfl
          have hlhs : (pre ++ P ++ suf).drop (u.length + 1) = pre.drop (u.length + 1) ++ P ++ suf := by
            rw [List.append_assoc, List.drop_append]
            have h0 : u.length + 1 - pre.length = 0 := by omega
            rw [h0, List.drop_zero, List.append_assoc]
          rw [hlhs, hrhs] at hdrop
          exact Exists.intro (pre.drop (u.length + 1)) (Exists.intro suf hdrop)
        . exfalso
          have hidx_tot : u.length < (pre ++ P ++ suf).length := by rw [hsplit]; simp
          have hidx_mid : u.length < (pre ++ P).length := by simp; omega
          have hget_rhs : (pre ++ P ++ suf)[u.length]'hidx_tot = a := by
            have hq := congrArg (fun l => l[u.length]?) hsplit
            have hl : (pre ++ P ++ suf)[u.length]? = some ((pre ++ P ++ suf)[u.length]'hidx_tot) :=
              List.getElem?_eq_getElem hidx_tot
            have hr : (u ++ a :: v)[u.length]? = some a := by
              rw [List.getElem?_append_right (Nat.le_refl u.length)]; simp
            rw [hl, hr] at hq
            exact Option.some.inj hq
          have hget_lhs : (pre ++ P ++ suf)[u.length]'hidx_tot =
              P[u.length - pre.length]'(by simp at hidx_mid; omega) := by
            rw [List.getElem_append_left hidx_mid, List.getElem_append_right (by omega)]
          rw [hget_lhs] at hget_rhs
          have hmem : List.Mem a P := by rw [<- hget_rhs]; exact List.getElem_mem _
          have hpos := (count_pos_iff_mem a P).mpr hmem
          omega

/-- A factor avoiding separator `a` inside a sequence of `a`-separated chunks followed by `tail`
    lies inside one of the chunks or inside `tail`. -/
theorem factor_of_sep_chunks {a : Nat} {P tail : List Nat} {chunks : List (List Nat)}
    (hf : IsFactor P ((chunks.map (fun s => s ++ [a])).flatten ++ tail))
    (hno : count a P = 0) :
    (exists s, List.Mem s chunks /\ IsFactor P s) \/ IsFactor P tail := by
  induction chunks with
  | nil => exact Or.inr (by simpa using hf)
  | cons s rest ih =>
    have hf' : IsFactor P (s ++ [a] ++ ((rest.map (fun t => t ++ [a])).flatten ++ tail)) := by
      simpa [List.append_assoc] using hf
    cases factor_append_sep hf' hno with
    | inl hfs => exact Or.inl (Exists.intro s (And.intro (List.Mem.head rest) hfs))
    | inr hfr =>
      cases ih hfr with
      | inl h =>
        cases h with
        | intro s' hs' => exact Or.inl (Exists.intro s' (And.intro (List.Mem.tail s hs'.1) hs'.2))
      | inr hft => exact Or.inr hft

/-- If a prefix `pre` of `u ++ a :: v` contains no occurrence of `a`, then `pre` is a prefix of `u`. -/
private theorem isPrefix_of_prefix_append_cons_zero {pre u v : List Nat} {a : Nat}
    (hp : IsPrefix pre (u ++ a :: v)) (hno : count a pre = 0) :
    IsPrefix pre u := by
  by_cases hlen : pre.length <= u.length
  . exact isPrefix_of_length_le hp (Exists.intro (a :: v) rfl) hlen
  . exfalso
    cases hp with
    | intro suf hsuf =>
      have hidx : u.length < (pre ++ suf).length := by rw [hsuf]; simp
      have hget_rhs : (pre ++ suf)[u.length]'hidx = a := by
        have hq := congrArg (fun l => l[u.length]?) hsuf
        have hl : (pre ++ suf)[u.length]? = some ((pre ++ suf)[u.length]'hidx) :=
          List.getElem?_eq_getElem hidx
        have hr : (u ++ a :: v)[u.length]? = some a := by
          rw [List.getElem?_append_right (Nat.le_refl u.length)]; simp
        rw [hl, hr] at hq
        exact Option.some.inj hq
      have hget_lhs : (pre ++ suf)[u.length]'hidx = pre[u.length]'(by omega) :=
        List.getElem_append_left (by omega)
      rw [hget_lhs] at hget_rhs
      have hmem : List.Mem a pre := by rw [<- hget_rhs]; exact List.getElem_mem _
      have hpos := (count_pos_iff_mem a pre).mpr hmem
      omega

/-- Every nonempty list contains its maximum element `maxElem w`. -/
private theorem maxElem_mem_of_pos {w : List Nat} (hpos : 0 < w.length) :
    List.Mem (maxElem w) w := by
  induction w with
  | nil => simp at hpos
  | cons a rest ih =>
    cases rest with
    | nil =>
      have h : Nat.max a 0 = a := by simp only [Nat.max_def]; split <;> omega
      rw [maxElem, maxElem, h]
      exact List.Mem.head []
    | cons b rest' =>
      have hih := ih (by simp)
      rw [maxElem]
      simp only [Nat.max_def]
      split
      . exact List.Mem.tail a hih
      . exact List.Mem.head (b :: rest')

/-! ### Section 2: Closed-Form `D_{n,k}`, Remarks 2 & 3, and Repaired Step-2 Recursion -/

/-- Closed-form block `Omega_{n,j}` (`1 <= j <= k - 1`) of `D_{n,k}` (Section 3.1, p. 92-94). -/
def omegaBlock (n k j : Nat) : List Nat :=
  downPairs (n - 1) 2 (k - j) ++ List.replicate (k - 1) 1 ++ upReps 3 n (j - 1)

/-- Closed-form final truncated block `Omega'_{n,k}` of `D_{n,k}` (Section 3.1, p. 92-94). -/
def omegaLastPrime (n k : Nat) : List Nat :=
  downPairs (n - 1) 2 0 ++ upReps 3 (n - 1) (k - 1) ++ List.replicate (k - 2) n ++ List.replicate (k - 1) 1

/-- Full closed-form general construction `D_{n,k}` (`n >= 4`, `k >= 2`, Theorem 11, p. 92-93). -/
def Dword (n k : Nat) : List Nat :=
  ((List.range (k - 1)).map (fun t => omegaBlock n k (t + 1))).flatten ++ omegaLastPrime n k

/-- Exact Parikh count of `x` in `omegaBlock n k j` (`4 <= n`, `2 <= k`, `1 <= j <= k - 1`). -/
theorem count_omegaBlock {n k j x : Nat}
    (hn : 4 <= n) (hk : 2 <= k) (hj1 : 1 <= j) (hjk : j <= k - 1) :
    count x (omegaBlock n k j) =
      if x = 1 then k - 1
      else if x = 2 then 1
      else if 3 <= x /\ x <= n - 1 then k
      else if x = n then k - 1
      else 0 := by
  simp only [omegaBlock, count_append, count_replicate]
  rw [count_downPairs (by omega : 1 <= 2), count_upReps (by omega : 1 <= 3)]
  have hn1 : n - 1 + 1 = n := by omega
  rw [hn1]
  by_cases h1 : x = 1
  . rw [if_f (by omega : Not (2 <= x /\ x <= n - 1)),
      if_f (by omega : Not (3 <= x /\ x <= n)),
      if_f (by omega : Not (3 <= x /\ x <= n)),
      if_t (by omega : 1 = x), if_t h1]
    omega
  . by_cases h2 : x = 2
    . rw [if_t (by omega : 2 <= x /\ x <= n - 1),
        if_f (by omega : Not (3 <= x /\ x <= n)),
        if_f (by omega : Not (3 <= x /\ x <= n)),
        if_f (by omega : Not (1 = x)), if_f h1, if_t h2]
    . by_cases hmid : 3 <= x /\ x <= n - 1
      . rw [if_t (by omega : 2 <= x /\ x <= n - 1),
          if_t (by omega : 3 <= x /\ x <= n),
          if_t (by omega : 3 <= x /\ x <= n),
          if_f (by omega : Not (1 = x)), if_f h1, if_f h2, if_t hmid]
        omega
      . by_cases hxn : x = n
        . rw [if_f (by omega : Not (2 <= x /\ x <= n - 1)),
            if_t (by omega : 3 <= x /\ x <= n),
            if_t (by omega : 3 <= x /\ x <= n),
            if_f (by omega : Not (1 = x)), if_f h1, if_f h2, if_f hmid, if_t hxn]
          omega
        . rw [if_f (by omega : Not (2 <= x /\ x <= n - 1)),
            if_f (by omega : Not (3 <= x /\ x <= n)),
            if_f (by omega : Not (3 <= x /\ x <= n)),
            if_f (by omega : Not (1 = x)), if_f h1, if_f h2, if_f hmid, if_f hxn]

/-- Exact Parikh count of `x` in `omegaLastPrime n k` (`4 <= n`, `2 <= k`). -/
theorem count_omegaLastPrime {n k x : Nat} (hn : 4 <= n) (hk : 2 <= k) :
    count x (omegaLastPrime n k) =
      if x = 1 then k - 1
      else if x = 2 then 1
      else if 3 <= x /\ x <= n - 1 then k
      else if x = n then k - 2
      else 0 := by
  simp only [omegaLastPrime, count_append, count_replicate]
  rw [count_downPairs (by omega : 1 <= 2), count_upReps (by omega : 1 <= 3)]
  by_cases h1 : x = 1
  . rw [if_f (by omega : Not (2 <= x /\ x <= n - 1)),
      if_f (by omega : Not (3 <= x /\ x <= n - 1 + 1)),
      if_f (by omega : Not (3 <= x /\ x <= n - 1)),
      if_f (by omega : Not (n = x)), if_t (by omega : 1 = x), if_t h1]
    omega
  . by_cases h2 : x = 2
    . rw [if_t (by omega : 2 <= x /\ x <= n - 1),
        if_f (by omega : Not (3 <= x /\ x <= n - 1 + 1)),
        if_f (by omega : Not (3 <= x /\ x <= n - 1)),
        if_f (by omega : Not (n = x)), if_f (by omega : Not (1 = x)), if_f h1, if_t h2]
    . by_cases hmid : 3 <= x /\ x <= n - 1
      . rw [if_t (by omega : 2 <= x /\ x <= n - 1),
          if_t (by omega : 3 <= x /\ x <= n - 1 + 1),
          if_t hmid,
          if_f (by omega : Not (n = x)), if_f (by omega : Not (1 = x)), if_f h1, if_f h2, if_t hmid]
        omega
      . by_cases hxn : x = n
        . rw [if_f (by omega : Not (2 <= x /\ x <= n - 1)),
            if_t (by omega : 3 <= x /\ x <= n - 1 + 1),
            if_f hmid,
            if_t (by omega : n = x), if_f (by omega : Not (1 = x)), if_f h1, if_f h2, if_f hmid, if_t hxn]
          omega
        . rw [if_f (by omega : Not (2 <= x /\ x <= n - 1)),
            if_f (by omega : Not (3 <= x /\ x <= n - 1 + 1)),
            if_f hmid,
            if_f (by omega : Not (n = x)), if_f (by omega : Not (1 = x)),
            if_f h1, if_f h2, if_f hmid, if_f hxn]

/-- Exact Parikh count of `x` in `Dword n k` (`4 <= n`, `2 <= k`, Eq. (1) p. 93). -/
theorem count_Dword {n k x : Nat} (hn : 4 <= n) (hk : 2 <= k) :
    count x (Dword n k) =
      if x = 1 then k * (k - 1)
      else if x = 2 then k
      else if 3 <= x /\ x <= n - 1 then k * k
      else if x = n then k * (k - 1) - 1
      else 0 := by
  let c0 :=
    if x = 1 then k - 1
    else if x = 2 then 1
    else if 3 <= x /\ x <= n - 1 then k
    else if x = n then k - 1
    else 0
  have hflat : count x ((List.range (k - 1)).map (fun t => omegaBlock n k (t + 1))).flatten =
      (k - 1) * c0 := by
    rw [count_flatten_const x c0 _ (fun b hb => by
      cases List.mem_map.mp hb with
      | intro t ht =>
        have ht_lt : t < k - 1 := List.mem_range.mp ht.1
        rw [<- ht.2]
        exact count_omegaBlock hn hk (by omega) (by omega))]
    simp
  simp only [Dword, count_append, hflat, count_omegaLastPrime hn hk, c0]
  by_cases h1 : x = 1
  . simp only [if_t h1]
    have hmul : (k - 1) * (k - 1) + (k - 1) = k * (k - 1) := by
      rw [<- Nat.add_one_mul, Nat.sub_add_cancel (by omega)]
    exact hmul
  . by_cases h2 : x = 2
    . simp only [if_f h1, if_t h2]; omega
    . by_cases hmid : 3 <= x /\ x <= n - 1
      . simp only [if_f h1, if_f h2, if_t hmid]
        have hmul : (k - 1) * k + k = k * k := by
          rw [<- Nat.add_one_mul, Nat.sub_add_cancel (by omega)]
        exact hmul
      . by_cases hxn : x = n
        . simp only [if_f h1, if_f h2, if_f hmid, if_t hxn]
          have hmul : (k - 1) * (k - 1) + (k - 1) = k * (k - 1) := by
            rw [<- Nat.add_one_mul, Nat.sub_add_cancel (by omega)]
          omega
        . simp only [if_f h1, if_f h2, if_f hmid, if_f hxn]; simp

/-- `Dword n k` lies over the `n`-letter alphabet `{1, ..., n}` (`4 <= n`, `2 <= k`). -/
theorem Dword_wordOver {n k : Nat} (hn : 4 <= n) (hk : 2 <= k) : WordOver n (Dword n k) := by
  intro a hm
  have hpos := (count_pos_iff_mem a (Dword n k)).mpr hm
  rw [count_Dword hn hk] at hpos
  by_cases h1 : a = 1
  . omega
  . by_cases h2 : a = 2
    . omega
    . by_cases hmid : 3 <= a /\ a <= n - 1
      . omega
      . by_cases han : a = n
        . omega
        . rw [if_f h1, if_f h2, if_f hmid, if_f han] at hpos; omega

/-- Exact length of `omegaBlock n k j`: `k * (n - 1) - 1`. -/
theorem length_omegaBlock {n k j : Nat}
    (hn : 4 <= n) (hk : 2 <= k) (hj1 : 1 <= j) (hjk : j <= k - 1) :
    (omegaBlock n k j).length = k * (n - 1) - 1 := by
  simp only [omegaBlock, List.length_append, List.length_replicate]
  rw [length_downPairs (by omega : 1 <= 2) (by omega), length_upReps (by omega : 1 <= 3) (by omega)]
  have h1 : n - 1 + 1 - 2 = n - 2 := by omega
  have h2 : n + 1 - 3 = n - 2 := by omega
  rw [h1, h2, Nat.add_right_comm, <- Nat.mul_add]
  have h3 : (k - j + 1) + (j - 1) = k := by omega
  rw [h3, Nat.mul_comm]
  have h4 : k * (n - 2) + k = k * (n - 1) := by
    have : n - 2 + 1 = n - 1 := by omega
    rw [<- Nat.mul_add_one, this]
  omega

/-- Exact length of `omegaLastPrime n k`: `k * (n - 1) - 2`. -/
theorem length_omegaLastPrime {n k : Nat} (hn : 4 <= n) (hk : 2 <= k) :
    (omegaLastPrime n k).length = k * (n - 1) - 2 := by
  simp only [omegaLastPrime, List.length_append, List.length_replicate]
  rw [length_downPairs (by omega : 1 <= 2) (by omega), length_upReps (by omega : 1 <= 3) (by omega)]
  have h1 : n - 1 + 1 - 2 = n - 2 := by omega
  have h2 : n - 1 + 1 - 3 = n - 3 := by omega
  rw [h1, h2]
  have h3 : (n - 3) * (k - 1) + (k - 1) = (n - 2) * (k - 1) := by
    rw [<- Nat.add_one_mul]; congr 1; omega
  have h4 : (n - 2) * (k - 1) + (n - 2) = (n - 2) * k := by
    rw [<- Nat.mul_add_one, Nat.sub_add_cancel (by omega)]
  have h5 : (n - 2) * k + k = (n - 1) * k := by
    rw [<- Nat.add_one_mul]; congr 1; omega
  have h6 : (n - 1) * k = k * (n - 1) := Nat.mul_comm _ _
  omega

/-- Exact length of `Dword n k`: `k * k * (n - 1) - k - 1` (`4 <= n`, `2 <= k`, Theorem 11 p. 93). -/
theorem Dword_length {n k : Nat} (hn : 4 <= n) (hk : 2 <= k) :
    (Dword n k).length = k * k * (n - 1) - k - 1 := by
  simp only [Dword, List.length_append]
  rw [length_flatten_const (k * (n - 1) - 1) _ (fun b hb => by
    cases List.mem_map.mp hb with
    | intro t ht =>
      have ht_lt : t < k - 1 := List.mem_range.mp ht.1
      rw [<- ht.2]
      exact length_omegaBlock hn hk (by omega) (by omega))]
  rw [List.length_map, List.length_range, length_omegaLastPrime hn hk]
  have hkn_ge : 6 <= k * (n - 1) := by
    have := Nat.mul_le_mul hk (by omega : 3 <= n - 1)
    omega
  have hmul : (k - 1) * (k * (n - 1) - 1) + (k * (n - 1) - 1) = k * (k * (n - 1) - 1) := by
    rw [<- Nat.add_one_mul, Nat.sub_add_cancel (by omega)]
  have hsub : k * (k * (n - 1) - 1) = k * (k * (n - 1)) - k := by
    rw [Nat.mul_sub_left_distrib, Nat.mul_one]
  have hassoc : k * (k * (n - 1)) = k * k * (n - 1) := (Nat.mul_assoc k k (n - 1)).symm
  have hge_k : k + 1 <= k * k * (n - 1) := by
    have h1 : k * 1 <= k * (k * (n - 1)) := Nat.mul_le_mul_left k (by omega)
    omega
  omega

/-- Direct abelian square-free construction `D_n` (Section 3.1, p. 91, Remark 2). -/
def Dsquare (n : Nat) : List Nat :=
  (downPairs (n - 1) 2 1 ++ [1]) ++ (downPairs (n - 1) 2 0 ++ upReps 3 (n - 1) 1 ++ [1])

/-- Direct abelian cube-free construction `E_n` (Section 2.1, p. 87, Remark 3). -/
def Ecube (n : Nat) : List Nat :=
  (downPairs (n - 1) 2 2 ++ [1, 1]) ++
  (downPairs (n - 1) 2 1 ++ [1, 1] ++ upReps 3 n 1) ++
  (downPairs (n - 1) 2 0 ++ upReps 3 (n - 1) 2 ++ [n, 1, 1])

/-- Remark 2 (p. 92): `D_{n,2}` coincides verbatim with `D_n` and has length `4 * n - 7` (`n >= 4`). -/
theorem remark2_Dword_eq_Dsquare {n : Nat} (hn : 4 <= n) :
    Dword n 2 = Dsquare n /\ (Dsquare n).length = 4 * n - 7 := by
  have heq : Dword n 2 = Dsquare n := by
    simp [Dword, Dsquare, omegaBlock, omegaLastPrime, upReps_zero_r, List.range_succ, List.append_assoc]
  refine And.intro heq ?_
  rw [<- heq, Dword_length hn (Nat.le_refl 2)]
  omega

/-- Remark 3 (p. 92): `D_{n,3}` coincides verbatim with `E_n` and has length `9 * n - 13` (`n >= 4`). -/
theorem remark3_Dword_eq_Ecube {n : Nat} (hn : 4 <= n) :
    Dword n 3 = Ecube n /\ (Ecube n).length = 9 * n - 13 := by
  have heq : Dword n 3 = Ecube n := by
    simp [Dword, Ecube, omegaBlock, omegaLastPrime, upReps_zero_r, List.range_succ, List.append_assoc]
  refine And.intro heq ?_
  rw [<- heq, Dword_length hn (by omega)]
  omega

/-- Helper duplicating the rightmost occurrence of letter `x` in `w`, tracking whether `x` was found. -/
def dupRightmostAux (x : Nat) : List Nat -> Prod (List Nat) Bool
  | [] => ([], false)
  | a :: rest =>
    let res := dupRightmostAux x rest
    if res.2 then (a :: res.1, true)
    else if a = x then (a :: a :: rest, true)
    else (a :: rest, false)

/-- Duplicate the rightmost occurrence of letter `x` in `w` (identity if `x` does not occur). -/
def dupRightmost (x : Nat) (w : List Nat) : List Nat :=
  (dupRightmostAux x w).1

/-- Duplicate the rightmost occurrence of each letter in `letters`, sequentially from left to right. -/
def dupLetters (letters : List Nat) (w : List Nat) : List Nat :=
  letters.foldl (fun acc x => dupRightmost x acc) w

/-- Insert letter `ins` immediately before the leftmost occurrence of `target` in `w`. -/
def insertBeforeFirst (target ins : Nat) : List Nat -> List Nat
  | [] => [ins]
  | a :: rest => if a = target then ins :: a :: rest else a :: insertBeforeFirst target ins rest

/-- Ascending range `[lo, lo + 1, ..., hi]` (`1 <= lo`). -/
def upRange (lo hi : Nat) : List Nat := upReps lo hi 1

/-- Repaired Step-2 recursive block list for `D_{n,k}` (`k >= 2`): in the last block, duplicate the
    rightmost occurrence of `x in {1, 3, ..., n - 1}` (excluding `n`) before inserting `n` ahead of `1`. -/
def DwordRecBlocks (n : Nat) : Nat -> List (List Nat)
  | 0 => []
  | 1 => []
  | 2 => [omegaBlock n 2 1, omegaLastPrime n 2]
  | k + 1 =>
    match DwordRecBlocks n k with
    | [] => []
    | b1 :: rest =>
      let b1' := dupLetters (1 :: upRange 3 n) b1
      let b2' := b1 ++ (1 :: upRange 3 n)
      let rec stepTail : List (List Nat) -> List (List Nat)
        | [] => []
        | [bLast] => [insertBeforeFirst 1 n (dupLetters (1 :: upRange 3 (n - 1)) bLast)]
        | b :: bs => dupLetters (1 :: upRange 3 n) b :: stepTail bs
      b1' :: b2' :: stepTail rest

/-- Literal printed Step-2 recursive block step on `D_{4,3}` (duplicating `{1, 3, 4}` AND inserting `4`). -/
def literalStep2D44 : List Nat :=
  let b1 := omegaBlock 4 3 1
  let b2 := omegaBlock 4 3 2
  let b3 := omegaLastPrime 4 3
  let new1 := dupLetters [1, 3, 4] b1
  let new2 := b1 ++ [1, 3, 4]
  let new3 := dupLetters [1, 3, 4] b2
  let new4 := insertBeforeFirst 1 4 (dupLetters [1, 3, 4] b3)
  new1 ++ new2 ++ new3 ++ new4

private theorem dupRightmostAux_snd (x : Nat) (w : List Nat) :
    (dupRightmostAux x w).2 = true <-> List.Mem x w := by
  induction w with
  | nil => exact Iff.intro (fun h => by simp [dupRightmostAux] at h) (fun h => by cases h)
  | cons a rest ih =>
    simp only [dupRightmostAux]
    cases hr : (dupRightmostAux x rest).2 with
    | true =>
      simp only [ite_true]
      exact Iff.intro (fun _ => List.Mem.tail a (ih.mp hr)) (fun _ => True.intro)
    | false =>
      simp only [Bool.false_eq_true, ite_false]
      by_cases hax : a = x
      . subst hax
        simp only [ite_true]
        exact Iff.intro (fun _ => List.Mem.head rest) (fun _ => True.intro)
      . simp only [hax, ite_false]
        refine Iff.intro (fun h => by cases h) (fun hm => ?_)
        cases hm with
        | head => exact absurd rfl hax
        | tail _ hmr => have := ih.mpr hmr; rw [hr] at this; cases this

private theorem dupRightmostAux_not_mem {x : Nat} {w : List Nat} (hnm : Not (List.Mem x w)) :
    dupRightmostAux x w = (w, false) := by
  induction w with
  | nil => rfl
  | cons a rest ih =>
    have hrest : Not (List.Mem x rest) := fun hm => hnm (List.Mem.tail a hm)
    have hax : Not (a = x) := fun h => hnm (by subst h; exact List.Mem.head rest)
    simp [dupRightmostAux, ih hrest, hax]

private theorem dupRightmostAux_append_of_mem {x : Nat} (u : List Nat) {v : List Nat}
    (hm : List.Mem x v) :
    dupRightmostAux x (u ++ v) = (u ++ (dupRightmostAux x v).1, true) := by
  induction u with
  | nil =>
    have hs : (dupRightmostAux x v).2 = true := (dupRightmostAux_snd x v).mpr hm
    cases h : dupRightmostAux x v with
    | mk fst snd => simp [h] at hs; subst hs; simp [h]
  | cons a rest ih =>
    simp [dupRightmostAux, ih]

private theorem dupRightmostAux_append_of_not_mem {x : Nat} (u : List Nat) {v : List Nat}
    (hnm : Not (List.Mem x v)) :
    dupRightmostAux x (u ++ v) = ((dupRightmostAux x u).1 ++ v, (dupRightmostAux x u).2) := by
  induction u with
  | nil => simp [dupRightmostAux, dupRightmostAux_not_mem hnm]
  | cons a rest ih =>
    simp only [List.cons_append, dupRightmostAux, ih]
    cases (dupRightmostAux x rest).2 with
    | true => simp
    | false =>
      by_cases hax : a = x <;> simp [hax]

private theorem dupRightmost_append_of_mem {x : Nat} (u : List Nat) {v : List Nat}
    (hm : List.Mem x v) :
    dupRightmost x (u ++ v) = u ++ dupRightmost x v := by
  simp [dupRightmost, dupRightmostAux_append_of_mem u hm]

private theorem dupRightmost_append_of_not_mem {x : Nat} (u : List Nat) {v : List Nat}
    (hnm : Not (List.Mem x v)) :
    dupRightmost x (u ++ v) = dupRightmost x u ++ v := by
  simp [dupRightmost, dupRightmostAux_append_of_not_mem u hnm]

private theorem dupRightmost_replicate_self {c x : Nat} (hc : 1 <= c) :
    dupRightmost x (List.replicate c x) = List.replicate (c + 1) x := by
  cases c with
  | zero => omega
  | succ m =>
    have h1 : List.replicate (m + 1) x = List.replicate m x ++ [x] := List.replicate_succ'
    rw [h1, dupRightmost_append_of_mem _ (List.Mem.head [])]
    have h2 : dupRightmost x [x] = [x, x] := by simp [dupRightmost, dupRightmostAux]
    rw [h2, List.replicate_succ', List.replicate_succ', List.append_assoc]
    rfl

private theorem dupRightmost_not_mem {x : Nat} {w : List Nat} (hnm : Not (List.Mem x w)) :
    dupRightmost x w = w := by
  simp [dupRightmost, dupRightmostAux_not_mem hnm]

private theorem dupLetters_append (xs ys w : List Nat) :
    dupLetters (xs ++ ys) w = dupLetters ys (dupLetters xs w) := by
  simp [dupLetters, List.foldl_append]

private theorem dupLetters_cons (x : Nat) (xs w : List Nat) :
    dupLetters (x :: xs) w = dupLetters xs (dupRightmost x w) := rfl

private theorem dupLetters_upRange_on_upReps {lo hi m r : Nat}
    (hlo : 1 <= lo) (hle : lo <= m + 1) (hm : m <= hi) (hr : 1 <= r) :
    dupLetters (upRange lo m) (upReps lo hi r) =
      upReps lo m (r + 1) ++ upReps (m + 1) hi r := by
  have hsplit : forall a b c : Nat, 1 <= a -> a <= b -> b <= c + 1 ->
      upReps a c r = upReps a (b - 1) r ++ upReps b c r := by
    intro a b c ha hab hbc
    induction c with
    | zero =>
      rw [upReps_of_lt (by omega), upReps_of_lt (by omega), upReps_of_lt (by omega)]; rfl
    | succ d ih =>
      by_cases hlt : d + 1 < b
      . have hbe : b = d + 2 := by omega
        subst hbe
        rw [upReps_of_lt (by omega : d + 1 < d + 2)]
        simp
      . rw [upReps_succ (by omega : a <= d + 1), upReps_succ (by omega : b <= d + 1),
          ih (by omega), List.append_assoc]
  induction m with
  | zero =>
    have hlt : 0 < lo := by omega
    simp only [upRange, upReps_of_lt hlt, dupLetters, List.foldl_nil, List.nil_append]
    have hlo1 : lo = 1 := by omega
    subst hlo1
    rfl
  | succ m' ih =>
    by_cases hlt : m' + 1 < lo
    . have hlo_eq : m' + 2 = lo := by omega
      simp only [upRange, upReps_of_lt hlt, dupLetters, List.foldl_nil, List.nil_append, hlo_eq]
    . have hle1 : lo <= m' + 1 := by omega
      have hup : upRange lo (m' + 1) = upRange lo m' ++ [m' + 1] := by
        simpa [upRange] using upReps_succ (lo := lo) (hi := m') (r := 1) hle1
      rw [hup, dupLetters_append, ih (by omega) (by omega)]
      simp only [dupLetters, List.foldl_cons, List.foldl_nil]
      have hs : upReps (m' + 1) hi r = List.replicate r (m' + 1) ++ upReps (m' + 2) hi r := by
        have h := hsplit (m' + 1) (m' + 2) hi (by omega) (by omega) (by omega)
        have hsub : m' + 2 - 1 = m' + 1 := by omega
        rw [hsub] at h
        rw [h, upReps_succ (Nat.le_refl (m' + 1)), upReps_of_lt (by omega : m' < m' + 1), List.nil_append]
      rw [hs, <- List.append_assoc]
      have hno_right : Not (List.Mem (m' + 1) (upReps (m' + 2) hi r)) := by
        intro hmem
        have hpos := (count_pos_iff_mem (m' + 1) _).mpr hmem
        rw [count_upReps (by omega)] at hpos
        rw [if_f (by omega : Not (m' + 2 <= m' + 1 /\ m' + 1 <= hi))] at hpos
        omega
      have hmem_rep : List.Mem (m' + 1) (List.replicate r (m' + 1)) := by
        have hpos : 0 < count (m' + 1) (List.replicate r (m' + 1)) := by simp; omega
        exact (count_pos_iff_mem _ _).mp hpos
      rw [dupRightmost_append_of_not_mem _ hno_right, dupRightmost_append_of_mem _ hmem_rep,
        dupRightmost_replicate_self hr, upReps_succ hle1]

private theorem dupLetters_upRange_downPairs {hi lo m r : Nat}
    (hlo : 1 <= lo) (_hle : lo <= hi) (hm1 : lo <= m) (hm2 : m <= hi + 1) (hr : 1 <= r) :
    dupLetters (upRange (lo + 1) m) (downPairs hi lo r) =
      downPairs hi m r ++ downPairs (m - 1) lo (r + 1) := by
  induction m with
  | zero => omega
  | succ m' ih =>
    by_cases hlt : m' + 1 < lo + 1
    . have hm_eq : m' + 1 = lo := by omega
      rw [hm_eq]
      simp only [upRange, upReps_of_lt (by omega : lo < lo + 1), dupLetters, List.foldl_nil]
      rw [downPairs_of_lt (by omega : lo - 1 < lo), List.append_nil]
    . have hle1 : lo + 1 <= m' + 1 := by omega
      have hup : upRange (lo + 1) (m' + 1) = upRange (lo + 1) m' ++ [m' + 1] := by
        simpa [upRange] using upReps_succ (lo := lo + 1) (hi := m') (r := 1) hle1
      rw [hup, dupLetters_append, ih (by omega) (by omega)]
      simp only [dupLetters, List.foldl_cons, List.foldl_nil]
      have hpeel : downPairs hi m' r =
          downPairs hi (m' + 1) r ++ (m' :: List.replicate r (m' + 1)) :=
        downPairs_peel_lo (by omega) (by omega)
      rw [hpeel, List.append_assoc]
      have hno_right : Not (List.Mem (m' + 1) (downPairs (m' - 1) lo (r + 1))) := by
        intro hmem
        have hpos := (count_pos_iff_mem (m' + 1) _).mpr hmem
        rw [count_downPairs hlo] at hpos
        rw [if_f (by omega : Not (lo <= m' + 1 /\ m' + 1 <= m' - 1)),
          if_f (by omega : Not (lo + 1 <= m' + 1 /\ m' + 1 <= m' - 1 + 1))] at hpos
        omega
      have hmem_rep : List.Mem (m' + 1) (List.replicate r (m' + 1)) := by
        have hpos : 0 < count (m' + 1) (List.replicate r (m' + 1)) := by simp; omega
        exact (count_pos_iff_mem _ _).mp hpos
      have hstep : downPairs hi (m' + 1) r ++ (m' :: List.replicate r (m' + 1)) =
          (downPairs hi (m' + 1) r ++ [m']) ++ List.replicate r (m' + 1) := by
        simp [List.append_assoc]
      rw [<- List.append_assoc, dupRightmost_append_of_not_mem _ hno_right, hstep,
        dupRightmost_append_of_mem _ hmem_rep, dupRightmost_replicate_self hr]
      have hd_next : downPairs m' lo (r + 1) =
          (m' :: List.replicate (r + 1) (m' + 1)) ++ downPairs (m' - 1) lo (r + 1) := by
        cases m' with
        | zero => omega
        | succ d => simpa [Nat.add_sub_cancel] using downPairs_succ (hi := d) (lo := lo) (r := r + 1) (by omega)
      simp [hd_next, List.append_assoc]

private theorem dupLetters_append_disjoint_right {xs u v : List Nat}
    (hdisj : forall x, List.Mem x xs -> Not (List.Mem x v)) :
    dupLetters xs (u ++ v) = dupLetters xs u ++ v := by
  induction xs generalizing u with
  | nil => rfl
  | cons x rest ih =>
    rw [dupLetters_cons, dupRightmost_append_of_not_mem u (hdisj x (List.Mem.head rest))]
    exact ih (fun y hy => hdisj y (List.Mem.tail x hy))

private theorem dupLetters_append_all_mem_right {xs u v : List Nat}
    (hall : forall x, List.Mem x xs -> List.Mem x v) :
    dupLetters xs (u ++ v) = u ++ dupLetters xs v := by
  induction xs generalizing v with
  | nil => rfl
  | cons x rest ih =>
    have hmx : List.Mem x v := hall x (List.Mem.head rest)
    rw [dupLetters_cons, dupRightmost_append_of_mem u hmx, dupLetters_cons]
    refine ih (fun y hy => ?_)
    have hmy : List.Mem y v := hall y (List.Mem.tail x hy)
    have hpos : 0 < count y v := (count_pos_iff_mem y v).mpr hmy
    have hge : count y v <= count y (dupRightmost x v) := by
      have haux : forall w : List Nat, count y w <= count y (dupRightmostAux x w).1 := by
        intro w
        induction w with
        | nil => exact Nat.le_refl 0
        | cons a ws ihw =>
          simp only [dupRightmostAux]
          cases (dupRightmostAux x ws).2 with
          | true => simp only [ite_true, count_cons]; omega
          | false =>
            simp only [Bool.false_eq_true, ite_false]
            by_cases hax : a = x
            . simp only [hax, ite_true, count_cons]; omega
            . simp only [hax, ite_false]; exact Nat.le_refl _
      exact haux v
    exact (count_pos_iff_mem y _).mp (by omega)

private theorem insertBeforeFirst_append_no_target {target ins : Nat} {u v : List Nat}
    (hno : Not (List.Mem target u)) :
    insertBeforeFirst target ins (u ++ v) = u ++ insertBeforeFirst target ins v := by
  induction u with
  | nil => rfl
  | cons a rest ih =>
    have hat : Not (a = target) := fun h => hno (by subst h; exact List.Mem.head rest)
    have hrest : Not (List.Mem target rest) := fun hm => hno (List.Mem.tail a hm)
    simp [insertBeforeFirst, hat, ih hrest]

private theorem mem_upRange_iff {lo hi x : Nat} (hlo : 1 <= lo) :
    List.Mem x (upRange lo hi) <-> lo <= x /\ x <= hi := by
  rw [<- count_pos_iff_mem, upRange, count_upReps hlo]
  split
  . rename_i h; exact Iff.intro (fun _ => h) (fun _ => by omega)
  . rename_i h; exact Iff.intro (fun hp => by omega) (fun hx => absurd hx h)

/-- Closed-form block list `[omegaBlock n k 1, ..., omegaBlock n k (k-1), omegaLastPrime n k]`. -/
def DwordClosedBlocks (n k : Nat) : List (List Nat) :=
  (List.range (k - 1)).map (fun t => omegaBlock n k (t + 1)) ++ [omegaLastPrime n k]

/-- Repaired Step-2 equivalence: for ALL `n >= 4` and `k >= 2`, `DwordRecBlocks n k` equals
    `DwordClosedBlocks n k`, and its flatten equals `Dword n k`. -/
theorem DwordRecBlocks_eq_closedForm {n k : Nat} (hn : 4 <= n) (hk : 2 <= k) :
    DwordRecBlocks n k = DwordClosedBlocks n k /\ (DwordRecBlocks n k).flatten = Dword n k := by
  have hblocks : DwordRecBlocks n k = DwordClosedBlocks n k := by
    induction k with
    | zero => omega
    | succ m ih =>
      cases m with
      | zero => omega
      | succ r =>
        cases r with
        | zero =>
          simp [DwordRecBlocks, DwordClosedBlocks, List.range_succ]
        | succ q =>
          have hprev : DwordRecBlocks n (q + 2) = DwordClosedBlocks n (q + 2) := ih (by omega)
          have hq1 : q + 2 - 1 = q + 1 := by omega
          have hq2 : q + 2 - 2 = q := by omega
          have hq3 : q + 3 - 1 = q + 2 := by omega
          have hq4 : q + 3 - 2 = q + 1 := by omega
          have hcons : DwordClosedBlocks n (q + 2) =
              omegaBlock n (q + 2) 1 ::
              ((List.range q).map (fun t => omegaBlock n (q + 2) (t + 2)) ++
                [omegaLastPrime n (q + 2)]) := by
            simp only [DwordClosedBlocks, hq1]
            have hr : List.range (q + 1) = 0 :: (List.range q).map (fun t => t + 1) :=
              List.range_succ_eq_map
            rw [hr, List.map_cons, List.map_map, List.cons_append]
            rfl
          have hrec_step : DwordRecBlocks n (q + 3) =
              dupLetters (1 :: upRange 3 n) (omegaBlock n (q + 2) 1) ::
              (omegaBlock n (q + 2) 1 ++ (1 :: upRange 3 n)) ::
              ((List.range q).map (fun t => dupLetters (1 :: upRange 3 n) (omegaBlock n (q + 2) (t + 2))) ++
                [insertBeforeFirst 1 n (dupLetters (1 :: upRange 3 (n - 1)) (omegaLastPrime n (q + 2)))]) := by
            have hstep0 : DwordRecBlocks n (q + 3) =
                match DwordRecBlocks n (q + 2) with
                | [] => []
                | b1 :: rest =>
                  dupLetters (1 :: upRange 3 n) b1 ::
                  (b1 ++ (1 :: upRange 3 n)) ::
                  DwordRecBlocks.stepTail n rest := rfl
            rw [hstep0, hprev, hcons]
            dsimp only
            congr 1; congr 1
            have hstep_tail : forall ms bLast,
                DwordRecBlocks.stepTail n (ms ++ [bLast]) =
                  ms.map (dupLetters (1 :: upRange 3 n)) ++
                    [insertBeforeFirst 1 n (dupLetters (1 :: upRange 3 (n - 1)) bLast)] := by
              intro ms bLast
              induction ms with
              | nil => rfl
              | cons b bs ihb =>
                cases bs with
                | nil => rfl
                | cons b' bs' =>
                  show dupLetters (1 :: upRange 3 n) b ::
                    DwordRecBlocks.stepTail n ((b' :: bs') ++ [bLast]) = _
                  rw [ihb]; rfl
            rw [hstep_tail, List.map_map]
            rfl
          have h1_eq : dupLetters (1 :: upRange 3 n) (omegaBlock n (q + 2) 1) =
              omegaBlock n (q + 3) 1 := by
            simp only [omegaBlock, hq1, hq3, Nat.sub_self, upReps_zero_r, List.append_nil]
            rw [dupLetters_cons, dupRightmost_append_of_mem _ (by
              have : 0 < count 1 (List.replicate (q + 1) 1) := by simp
              exact (count_pos_iff_mem _ _).mp this),
              dupRightmost_replicate_self (by omega)]
            rw [dupLetters_append_disjoint_right (fun x hx hm => by
              have hx3 := (mem_upRange_iff (by omega : 1 <= 3)).mp hx
              have h1 := List.eq_of_mem_replicate hm
              omega)]
            rw [dupLetters_upRange_downPairs (hi := n - 1) (lo := 2) (m := n) (r := q + 1)
              (by omega) (by omega) (by omega) (by omega) (by omega),
              downPairs_of_lt (by omega : n - 1 < n), List.nil_append]
          have h2_eq : omegaBlock n (q + 2) 1 ++ (1 :: upRange 3 n) =
              omegaBlock n (q + 3) 2 := by
            simp only [omegaBlock, hq1, hq3, hq4, Nat.sub_self, upReps_zero_r, List.append_nil, upRange]
            have hrep : List.replicate (q + 1) 1 ++ [1] = List.replicate (q + 2) 1 :=
              List.replicate_succ'.symm
            have hcons1 : (1 :: upReps 3 n 1) = [1] ++ upReps 3 n 1 := rfl
            have hsub2 : (2 : Nat) - 1 = 1 := rfl
            rw [hcons1, <- List.append_assoc, List.append_assoc (downPairs (n - 1) 2 (q + 1)), hrep, hsub2]
          have hmid_eq : (List.range q).map (fun t =>
                dupLetters (1 :: upRange 3 n) (omegaBlock n (q + 2) (t + 2))) =
              (List.range q).map (fun t => omegaBlock n (q + 3) (t + 3)) := by
            apply List.map_congr_left
            intro t ht
            have ht_lt : t < q := List.mem_range.mp ht
            have ht1 : t + 2 - 1 = t + 1 := by omega
            have ht2 : t + 3 - 1 = t + 2 := by omega
            simp only [omegaBlock, hq1, hq3, ht1, ht2]
            have hno1_up : Not (List.Mem 1 (upReps 3 n (t + 1))) := by
              intro hm
              have hpos := (count_pos_iff_mem 1 _).mpr hm
              rw [count_upReps (by omega)] at hpos
              rw [if_f (by omega : Not (3 <= 1 /\ 1 <= n))] at hpos
              omega
            have hmem1_rep : List.Mem 1 (List.replicate (q + 1) 1) := by
              have : 0 < count 1 (List.replicate (q + 1) 1) := by simp
              exact (count_pos_iff_mem _ _).mp this
            rw [dupLetters_cons, dupRightmost_append_of_not_mem _ hno1_up,
              dupRightmost_append_of_mem _ hmem1_rep, dupRightmost_replicate_self (by omega)]
            rw [dupLetters_append_all_mem_right (fun x hx => by
              have hx3 := (mem_upRange_iff (by omega : 1 <= 3)).mp hx
              have hpos : 0 < count x (upReps 3 n (t + 1)) := by
                rw [count_upReps (by omega), if_t hx3]; omega
              exact (count_pos_iff_mem _ _).mp hpos)]
            rw [dupLetters_upRange_on_upReps (lo := 3) (hi := n) (m := n) (r := t + 1)
              (by omega) (by omega) (Nat.le_refl n) (by omega),
              upReps_of_lt (by omega : n < n + 1), List.append_nil]
            have hsub : q + 2 - (t + 2) = q + 3 - (t + 3) := by omega
            rw [hsub]
          have hlast_eq : insertBeforeFirst 1 n
                (dupLetters (1 :: upRange 3 (n - 1)) (omegaLastPrime n (q + 2))) =
              omegaLastPrime n (q + 3) := by
            simp only [omegaLastPrime, hq1, hq2, hq3, hq4]
            have hmem1 : List.Mem 1 (List.replicate (q + 1) 1) := by
              have : 0 < count 1 (List.replicate (q + 1) 1) := by simp
              exact (count_pos_iff_mem _ _).mp this
            rw [dupLetters_cons, dupRightmost_append_of_mem _ hmem1,
              dupRightmost_replicate_self (by omega)]
            rw [dupLetters_append_disjoint_right (fun x hx hm => by
              have hx3 := (mem_upRange_iff (by omega : 1 <= 3)).mp hx
              have h1 := List.eq_of_mem_replicate hm
              omega)]
            rw [dupLetters_append_disjoint_right (fun x hx hm => by
              have hx3 := (mem_upRange_iff (by omega : 1 <= 3)).mp hx
              have h1 := List.eq_of_mem_replicate hm
              omega)]
            rw [dupLetters_append_all_mem_right (fun x hx => by
              have hx3 := (mem_upRange_iff (by omega : 1 <= 3)).mp hx
              have hpos : 0 < count x (upReps 3 (n - 1) (q + 1)) := by
                rw [count_upReps (by omega), if_t hx3]; omega
              exact (count_pos_iff_mem _ _).mp hpos)]
            rw [dupLetters_upRange_on_upReps (lo := 3) (hi := n - 1) (m := n - 1) (r := q + 1)
              (by omega) (by omega) (Nat.le_refl (n - 1)) (by omega),
              upReps_of_lt (by omega : n - 1 < n - 1 + 1), List.append_nil]
            have hno1_pre : Not (List.Mem 1
                (downPairs (n - 1) 2 0 ++ upReps 3 (n - 1) (q + 2) ++ List.replicate q n)) := by
              intro hm
              have hpos := (count_pos_iff_mem 1 _).mpr hm
              simp only [count_append, count_replicate] at hpos
              rw [count_downPairs (by omega : 1 <= 2), count_upReps (by omega : 1 <= 3)] at hpos
              rw [if_f (by omega : Not (2 <= 1 /\ 1 <= n - 1)),
                if_f (by omega : Not (3 <= 1 /\ 1 <= n - 1 + 1)),
                if_f (by omega : Not (3 <= 1 /\ 1 <= n - 1)),
                if_f (by omega : Not (n = 1))] at hpos
              omega
            rw [insertBeforeFirst_append_no_target hno1_pre]
            have hins : insertBeforeFirst 1 n (List.replicate (q + 2) 1) =
                [n] ++ List.replicate (q + 2) 1 := by
              rw [List.replicate_succ]; simp [insertBeforeFirst]
            rw [hins, <- List.append_assoc, List.append_assoc _ (List.replicate q n) [n]]
            have hrep_n : List.replicate q n ++ [n] = List.replicate (q + 1) n :=
              List.replicate_succ'.symm
            rw [hrep_n]
          show DwordRecBlocks n (q + 3) = DwordClosedBlocks n (q + 3)
          rw [hrec_step, h1_eq, h2_eq, hmid_eq, hlast_eq]
          simp only [DwordClosedBlocks, hq3]
          have hr1 : List.range (q + 2) = 0 :: (List.range (q + 1)).map (fun t => t + 1) :=
            List.range_succ_eq_map
          have hr2 : List.range (q + 1) = 0 :: (List.range q).map (fun t => t + 1) :=
            List.range_succ_eq_map
          rw [hr1, hr2, List.map_cons, List.map_cons, List.map_map, List.map_cons, List.map_map]
          rfl
  refine And.intro hblocks ?_
  rw [hblocks]
  simp [DwordClosedBlocks, Dword]

/-- Verification of all seven printed examples on p. 92 (`D_{4,2}`, `D_{4,3}`, `D_{5,3}`,
    `D_{5,4}`, `D_{4,4}`, `D_{4,5}`, `D_{6,4}`). -/
theorem Dword_printed_examples :
    Dword 4 2 = [3, 4, 2, 3, 1, 3, 2, 3, 1] /\
    Dword 4 3 = [3, 4, 4, 2, 3, 3, 1, 1, 3, 4, 2, 3, 1, 1, 3, 4, 3, 2, 3, 3, 4, 1, 1] /\
    Dword 5 3 = [4, 5, 5, 3, 4, 4, 2, 3, 3, 1, 1, 4, 5, 3, 4, 2, 3, 1, 1, 3, 4, 5,
                 4, 3, 2, 3, 3, 4, 4, 5, 1, 1] /\
    Dword 5 4 = [4, 5, 5, 5, 3, 4, 4, 4, 2, 3, 3, 3, 1, 1, 1,
                 4, 5, 5, 3, 4, 4, 2, 3, 3, 1, 1, 1, 3, 4, 5,
                 4, 5, 3, 4, 2, 3, 1, 1, 1, 3, 3, 4, 4, 5, 5,
                 4, 3, 2, 3, 3, 3, 4, 4, 4, 5, 5, 1, 1, 1] /\
    Dword 4 4 = [3, 4, 4, 4, 2, 3, 3, 3, 1, 1, 1,
                 3, 4, 4, 2, 3, 3, 1, 1, 1, 3, 4,
                 3, 4, 2, 3, 1, 1, 1, 3, 3, 4, 4,
                 3, 2, 3, 3, 3, 4, 4, 1, 1, 1] /\
    Dword 4 5 = [3, 4, 4, 4, 4, 2, 3, 3, 3, 3, 1, 1, 1, 1,
                 3, 4, 4, 4, 2, 3, 3, 3, 1, 1, 1, 1, 3, 4,
                 3, 4, 4, 2, 3, 3, 1, 1, 1, 1, 3, 3, 4, 4,
                 3, 4, 2, 3, 1, 1, 1, 1, 3, 3, 3, 4, 4, 4,
                 3, 2, 3, 3, 3, 3, 4, 4, 4, 1, 1, 1, 1] /\
    Dword 6 4 = [5, 6, 6, 6, 4, 5, 5, 5, 3, 4, 4, 4, 2, 3, 3, 3, 1, 1, 1,
                 5, 6, 6, 4, 5, 5, 3, 4, 4, 2, 3, 3, 1, 1, 1, 3, 4, 5, 6,
                 5, 6, 4, 5, 3, 4, 2, 3, 1, 1, 1, 3, 3, 4, 4, 5, 5, 6, 6,
                 5, 4, 3, 2, 3, 3, 3, 4, 4, 4, 5, 5, 5, 6, 6, 1, 1, 1] :=
  And.intro rfl (And.intro rfl (And.intro rfl (And.intro rfl (And.intro rfl (And.intro rfl rfl)))))

/-- Negative control for literal Step 2 (p. 92): duplicating `4` in `Omega'_{4,3}` AND inserting `4`
    before `1` yields length `44 != 43` and `count 4 (literalStep2D44 ++ [4]) = 13`, which is not
    an abelian `4`-power. -/
theorem literalStep2_D44_fails :
    literalStep2D44.length = 44 /\
    (Dword 4 4).length = 43 /\
    count 4 (literalStep2D44 ++ [4]) = 13 /\
    Not (IsAbelianKPower 4 (literalStep2D44 ++ [4])) := by
  refine And.intro rfl (And.intro rfl (And.intro rfl ?_))
  intro hpow
  have hmod := isAbelianKPower_count_mod hpow 4
  have hc : count 4 (literalStep2D44 ++ [4]) = 13 := rfl
  rw [hc] at hmod
  omega

/-! ### Section 3: Uniform Abelian `k`-Power-Freeness of `D_{n,k}` (Theorem 11) -/

/-- Segment of `D_{n,k}` preceding the first occurrence of `2`. -/
def seg0 (n k : Nat) : List Nat :=
  downPairs (n - 1) 3 (k - 1)

/-- Segment of `D_{n,k}` between the `j`-th and `(j+1)`-st occurrences of `2` (`1 <= j <= k - 1`). -/
def segMid (n k j : Nat) : List Nat :=
  List.replicate (k - j) 3 ++ List.replicate (k - 1) 1 ++ upReps 3 n (j - 1) ++
    downPairs (n - 1) 3 (k - j - 1)

/-- Segment of `D_{n,k}` following the last (`k`-th) occurrence of `2`. -/
def segLast (n k : Nat) : List Nat :=
  upReps 3 (n - 1) (k - 1) ++ List.replicate (k - 2) n ++ List.replicate (k - 1) 1

/-- Prefix decomposition splitting the first `m` blocks `omegaBlock n k 1 .. m` at every `2`. -/
private theorem prefix_omegaBlocks_split_two {n k m : Nat}
    (hn : 4 <= n) (hm1 : 1 <= m) (hmk : m <= k - 1) :
    ((List.range m).map (fun t => omegaBlock n k (t + 1))).flatten =
      seg0 n k ++ [2] ++
      ((List.range (m - 1)).map (fun t => segMid n k (t + 1) ++ [2])).flatten ++
      (List.replicate (k - m) 3 ++ List.replicate (k - 1) 1 ++ upReps 3 n (m - 1)) := by
  induction m with
  | zero => omega
  | succ r ih =>
    cases r with
    | zero =>
      simp only [List.range_succ, List.range_zero, List.nil_append, List.map_singleton,
        List.flatten_singleton, Nat.zero_add, Nat.sub_self, List.map_nil, List.flatten_nil,
        List.append_nil, omegaBlock, seg0, upReps_zero_r]
      rw [downPairs_peel_lo (by omega : 1 <= 2) (by omega : 2 <= n - 1)]
      simp [List.append_assoc]
    | succ q =>
      have hih := ih (by omega) (by omega)
      rw [List.range_succ, List.map_append, List.map_singleton, List.flatten_append,
        List.flatten_singleton, hih]
      have hpeel : omegaBlock n k (q + 2) =
          downPairs (n - 1) 3 (k - (q + 2)) ++ [2] ++
            (List.replicate (k - (q + 2)) 3 ++ List.replicate (k - 1) 1 ++ upReps 3 n (q + 1)) := by
        simp only [omegaBlock]
        rw [downPairs_peel_lo (by omega : 1 <= 2) (by omega : 2 <= n - 1)]
        simp [List.append_assoc]
      rw [hpeel]
      have hr : List.range (q + 1) = List.range q ++ [q] := List.range_succ
      simp only [Nat.add_sub_cancel]
      rw [hr, List.map_append, List.map_singleton, List.flatten_append, List.flatten_singleton]
      have hsub : k - (q + 1) - 1 = k - (q + 2) := by omega
      simp only [segMid, Nat.add_sub_cancel, hsub, List.append_assoc]

/-- Exact decomposition of `Dword n k` separated at every occurrence of `2` (`4 <= n`, `2 <= k`). -/
theorem Dword_eq_joinWithTwo {n k : Nat} (hn : 4 <= n) (hk : 2 <= k) :
    Dword n k =
      seg0 n k ++ [2] ++
      ((List.range (k - 1)).map (fun t => segMid n k (t + 1) ++ [2])).flatten ++
      segLast n k := by
  have hpre := prefix_omegaBlocks_split_two (n := n) (k := k) (m := k - 1) hn (by omega) (Nat.le_refl _)
  have hlast : omegaLastPrime n k = downPairs (n - 1) 3 0 ++ [2] ++ segLast n k := by
    simp only [omegaLastPrime, segLast]
    rw [downPairs_peel_lo (by omega : 1 <= 2) (by omega : 2 <= n - 1)]
    simp [List.append_assoc]
  simp only [Dword, hpre, hlast]
  have hr : List.range (k - 1) = List.range (k - 2) ++ [k - 2] := by
    have heq : k - 1 = (k - 2) + 1 := by omega
    rw [heq, List.range_succ]
  have h1 : k - 1 - 1 = k - 2 := by omega
  have h2 : k - 2 + 1 = k - 1 := by omega
  have h3 : k - (k - 1) - 1 = 0 := by omega
  rw [hr, List.map_append, List.map_singleton, List.flatten_append, List.flatten_singleton]
  simp only [segMid, h1, h2, h3, List.append_assoc]

/-- Step A of Theorem 11 freeness: uniformly for all `n >= 4` and `k >= 2`, no abelian `k`-power
    factor `P` of `Dword n k` can contain the letter `2`. -/
theorem no_two_in_abelianKPower_Dword {n k : Nat} {P : List Nat}
    (hn : 4 <= n) (hk : 2 <= k)
    (hf : IsFactor P (Dword n k)) (hpow : IsAbelianKPower k P) :
    count 2 P = 0 := by
  by_cases h2 : count 2 P = 0
  . exact h2
  . exfalso
    have hcnt2_tot : count 2 (Dword n k) = k := by rw [count_Dword hn hk]; simp
    have hle2 : count 2 P <= k := by rw [<- hcnt2_tot]; exact count_le_of_isFactor hf 2
    have hmod2 : count 2 P % k = 0 := isAbelianKPower_count_mod hpow 2
    have hcnt2 : count 2 P = k := by
      cases isAbelianKPower_counts hpow with
      | intro b0 hb =>
        have hc := hb.2.2 2
        cases hc0 : count 2 b0 with
        | zero => rw [hc0, Nat.mul_zero] at hc; omega
        | succ r =>
          cases r with
          | zero => rw [hc0, Nat.mul_one] at hc; exact hc
          | succ r' =>
            rw [hc0] at hc
            have hge2 : k * 2 <= k * (r' + 1 + 1) := Nat.mul_le_mul_left k (by omega)
            omega
    let midTwos :=
      ((List.range (k - 2)).map (fun t => segMid n k (t + 1) ++ [2])).flatten ++
        segMid n k (k - 1)
    have hsplit : Dword n k = (seg0 n k ++ [2]) ++ midTwos ++ ([2] ++ segLast n k) := by
      rw [Dword_eq_joinWithTwo hn hk]
      have hr : List.range (k - 1) = List.range (k - 2) ++ [k - 2] := by
        have heq : k - 1 = (k - 2) + 1 := by omega
        rw [heq, List.range_succ]
      have h2eq : k - 2 + 1 = k - 1 := by omega
      rw [hr, List.map_append, List.map_singleton, List.flatten_append, List.flatten_singleton]
      simp only [midTwos, h2eq, List.append_assoc]
    have hf_mid : IsFactor midTwos P := by
      apply between_all_occ (x := 2) (u := seg0 n k ++ [2]) (v := [2] ++ segLast n k)
      . rw [<- hsplit]; exact hf
      . simp
      . simp; omega
      . rw [<- hsplit, hcnt2_tot]; exact hcnt2
    have hcnt1_seg : forall j, 1 <= j -> j <= k - 1 -> count 1 (segMid n k j) = k - 1 := by
      intro j _ _
      simp only [segMid, count_append, count_replicate]
      rw [count_upReps (by omega : 1 <= 3), count_downPairs (by omega : 1 <= 3)]
      rw [if_f (by omega : Not (3 = 1)), if_t True.intro,
        if_f (by omega : Not (3 <= 1 /\ 1 <= n)),
        if_f (by omega : Not (3 <= 1 /\ 1 <= n - 1)),
        if_f (by omega : Not (4 <= 1 /\ 1 <= n - 1 + 1))]
      omega
    have hcnt1_mid : count 1 midTwos = (k - 1) * (k - 1) := by
      simp only [midTwos, count_append]
      rw [count_flatten_const 1 (k - 1) _ (fun b hb => by
        cases List.mem_map.mp hb with
        | intro t ht =>
          have ht_lt : t < k - 2 := List.mem_range.mp ht.1
          rw [<- ht.2, count_append, count_singleton]
          simp [hcnt1_seg (t + 1) (by omega) (by omega)])]
      rw [List.length_map, List.length_range, hcnt1_seg (k - 1) (by omega) (Nat.le_refl _)]
      have hmul : (k - 2) * (k - 1) + (k - 1) = (k - 1) * (k - 1) := by
        rw [<- Nat.add_one_mul]; congr 1; omega
      exact hmul
    have hcnt1_tot : count 1 (Dword n k) = k * (k - 1) := by rw [count_Dword hn hk]; simp
    have hcnt1_ge : (k - 1) * (k - 1) <= count 1 P := by
      rw [<- hcnt1_mid]; exact count_le_of_isFactor hf_mid 1
    have hcnt1_le : count 1 P <= k * (k - 1) := by
      rw [<- hcnt1_tot]; exact count_le_of_isFactor hf 1
    have hcnt1 : count 1 P = k * (k - 1) := by
      cases isAbelianKPower_counts hpow with
      | intro b0 hb =>
        have hc1 := hb.2.2 1
        have hlt_mul : k * (k - 2) < (k - 1) * (k - 1) := by
          cases k with
          | zero => omega
          | succ k' =>
            cases k' with
            | zero => omega
            | succ r =>
              have h1 : (r + 2) * r = r * r + 2 * r := by
                rw [Nat.add_mul, Nat.mul_comm 2 r]
              have h2 : (r + 1) * (r + 1) = r * r + 2 * r + 1 := by
                rw [Nat.add_mul, Nat.mul_add, Nat.mul_one, Nat.one_mul]; omega
              have hs1 : r + 2 - 1 = r + 1 := by omega
              have hs2 : r + 2 - 2 = r := by omega
              show (r + 2) * (r + 2 - 2) < (r + 2 - 1) * (r + 2 - 1)
              rw [hs1, hs2]
              omega
        have hc_ge : k - 1 <= count 1 b0 := by
          by_cases hle : count 1 b0 <= k - 2
          . have hmul := Nat.mul_le_mul_left k hle; omega
          . omega
        have hc_le : count 1 b0 <= k - 1 := by
          by_cases hge : k <= count 1 b0
          . have hmul := Nat.mul_le_mul_left k hge
            have hlt : k * (k - 1) < k * k := by
              have : k * (k - 1) + k = k * k := by
                rw [<- Nat.mul_add_one, Nat.sub_add_cancel (by omega)]
              omega
            omega
          . omega
        have heq : count 1 b0 = k - 1 := by omega
        rw [hc1, heq]
    cases hf with
    | intro pre hpre =>
      cases hpre with
      | intro suf heq =>
        have hsuf0 : count 1 suf = 0 := by
          have h := congrArg (count 1) heq
          simp only [count_append, hcnt1_tot, hcnt1] at h
          omega
        have hpre2_0 : count 2 pre = 0 := by
          have h := congrArg (count 2) heq
          simp only [count_append, hcnt2_tot, hcnt2] at h
          omega
        have hsuf_nil : suf = [] := by
          cases suf with
          | nil => rfl
          | cons s0 srest =>
            exfalso
            have hlast_one : exists initD, Dword n k = initD ++ [1] := by
              refine Exists.intro (((List.range (k - 1)).map (fun t => omegaBlock n k (t + 1))).flatten ++
                (downPairs (n - 1) 2 0 ++ upReps 3 (n - 1) (k - 1) ++
                  List.replicate (k - 2) n ++ List.replicate (k - 2) 1)) ?_
              simp only [Dword, omegaLastPrime, List.append_assoc]
              have hrep : List.replicate (k - 1) 1 = List.replicate (k - 2) 1 ++ [1] := by
                have hk1 : k - 1 = (k - 2) + 1 := by omega
                rw [hk1, List.replicate_succ']
              rw [hrep]
            cases hlast_one with
            | intro initD hinitD =>
              have hsf : IsSuffix (s0 :: srest) (initD ++ [1]) :=
                Exists.intro (pre ++ P) (by rw [<- hinitD]; exact heq)
              cases suffix_append_singleton_of_pos hsf (by simp) with
              | intro s' hs' =>
                have hpos : 0 < count 1 (s0 :: srest) := by rw [hs'.2]; simp
                omega
        subst hsuf_nil
        simp only [List.append_nil] at heq
        have hpre_seg0 : IsPrefix pre (downPairs (n - 1) 3 (k - 1)) := by
          have hp_full : IsPrefix pre (seg0 n k ++ 2 ::
              (((List.range (k - 1)).map (fun t => segMid n k (t + 1) ++ [2])).flatten ++ segLast n k)) :=
            Exists.intro P (by rw [heq, Dword_eq_joinWithTwo hn hk]; simp [List.append_assoc])
          exact isPrefix_of_prefix_append_cons_zero hp_full hpre2_0
        have hind : forall d, d <= n - 3 -> IsPrefix pre (downPairs (n - 1) (d + 3) (k - 1)) := by
          intro d hd
          induction d with
          | zero => simpa using hpre_seg0
          | succ r ihr =>
            have hp_prev := ihr (by omega)
            let m := r + 3
            have hm3 : 3 <= m := by omega
            have hmn1 : m <= n - 1 := by omega
            have hcnt_m_dp : count m (downPairs (n - 1) m (k - 1)) = 1 := by
              rw [count_downPairs (by omega)]
              have ha : m <= m /\ m <= n - 1 := by omega
              have hb : Not (m + 1 <= m /\ m <= n - 1 + 1) := by omega
              simp [ha, hb]
            have hcnt_m_pre_le : count m pre <= 1 := by
              rw [<- hcnt_m_dp]; exact count_le_of_isPrefix hp_prev m
            have hcnt_m_tot : count m (Dword n k) = k * k := by
              rw [count_Dword hn hk]
              have h1 : Not (m = 1) := by omega
              have h2 : Not (m = 2) := by omega
              have hmid : 3 <= m /\ m <= n - 1 := by omega
              simp [h1, h2, hmid]
            have hcnt_m_pre0 : count m pre = 0 := by
              have hsum := congrArg (count m) heq
              rw [count_append, hcnt_m_tot] at hsum
              have hmodm := isAbelianKPower_count_mod hpow m
              cases isAbelianKPower_counts hpow with
              | intro b0 hb =>
                have hbm := hb.2.2 m
                rw [hbm] at hsum
                have hlt : count m pre < k := by omega
                have hrem : count m pre % k = 0 := by
                  have : (count m pre + k * count m b0) % k = (k * k) % k := congrArg (fun z => z % k) hsum
                  rw [Nat.add_mul_mod_self_left, Nat.mul_mod_right] at this
                  exact this
                rw [Nat.mod_eq_of_lt hlt] at hrem
                exact hrem
            have hpeel : downPairs (n - 1) m (k - 1) =
                downPairs (n - 1) (m + 1) (k - 1) ++ (m :: List.replicate (k - 1) (m + 1)) :=
              downPairs_peel_lo (by omega) hmn1
            rw [hpeel] at hp_prev
            exact isPrefix_of_prefix_append_cons_zero hp_prev hcnt_m_pre0
        have hpre_nil_pref := hind (n - 3) (Nat.le_refl _)
        have hge_n : n - 1 < n - 3 + 3 := by omega
        rw [downPairs_of_lt hge_n] at hpre_nil_pref
        cases hpre_nil_pref with
        | intro w hw =>
          have hpre_nil : pre = [] := by
            cases pre with | nil => rfl | cons _ _ => cases hw
          subst hpre_nil
          simp only [List.nil_append] at heq
          subst heq
          have hcnt_n : count n (Dword n k) = k * (k - 1) - 1 := by
            rw [count_Dword hn hk]
            have h1 : Not (n = 1) := by omega
            have h2 : Not (n = 2) := by omega
            have hmid : Not (3 <= n /\ n <= n - 1) := by omega
            simp [h1, h2, hmid]
          have hmod_n := isAbelianKPower_count_mod hpow n
          rw [hcnt_n] at hmod_n
          cases isAbelianKPower_counts hpow with
          | intro b0 hb =>
            have hbn := hb.2.2 n
            rw [hcnt_n] at hbn
            have hk_eq : k * (k - 1) - 1 = k * (k - 2) + (k - 1) := by
              have : k * (k - 2) + k = k * (k - 1) := by
                rw [<- Nat.mul_add_one]; congr 1; omega
              omega
            rw [hk_eq, Nat.mul_add_mod] at hmod_n
            rw [Nat.mod_eq_of_lt (by omega : k - 1 < k)] at hmod_n
            omega

/-- Step B1: `seg0 n k = downPairs (n - 1) 3 (k - 1)` is abelian `k`-power-free (`4 <= n, 2 <= k`). -/
theorem seg0_abelianKPowerFree {n k : Nat} (hn : 4 <= n) (hk : 2 <= k) :
    AbelianKPowerFree k (seg0 n k) := by
  intro P hf hpow
  have hP_pos : 0 < P.length := by have := isAbelianKPower_length_ge hpow; omega
  let x := maxElem P
  have hx_mem : List.Mem x P := maxElem_mem_of_pos hP_pos
  have hx_pos : 0 < count x P := (count_pos_iff_mem x P).mpr hx_mem
  have hx_ge_k : k <= count x P := by
    cases isAbelianKPower_counts hpow with
    | intro b0 hb =>
      have hx := hb.2.2 x
      have hpos_b0 : 1 <= count x b0 := by
        cases h0 : count x b0 with | zero => rw [h0] at hx; simp at hx; omega | succ _ => omega
      rw [hx]; exact Nat.le_mul_of_pos_right k hpos_b0
  have hx_le_seg : count x P <= count x (seg0 n k) := count_le_of_isFactor hf x
  have hcnt_seg : count x (seg0 n k) =
      (if 3 <= x /\ x <= n - 1 then 1 else 0) + (if 4 <= x /\ x <= n then k - 1 else 0) := by
    simpa [seg0, Nat.sub_add_cancel (by omega : 1 <= n)] using
      count_downPairs (hi := n - 1) (lo := 3) (r := k - 1) (x := x) (by omega)
  have hx_bounds : 4 <= x /\ x <= n - 1 := by
    by_cases h1 : 3 <= x /\ x <= n - 1
    . by_cases h2 : 4 <= x /\ x <= n
      . omega
      . rw [if_t h1, if_f h2] at hcnt_seg; omega
    . by_cases h2 : 4 <= x /\ x <= n
      . rw [if_f h1, if_t h2] at hcnt_seg; omega
      . rw [if_f h1, if_f h2] at hcnt_seg; omega
  have hcnt_x_seg : count x (seg0 n k) = k := by
    rw [if_t (by omega : 3 <= x /\ x <= n - 1), if_t (by omega : 4 <= x /\ x <= n)] at hcnt_seg
    omega
  have hcnt_x_P : count x P = k := by omega
  have hsplit : seg0 n k =
      (downPairs (n - 1) (x + 1) (k - 1) ++ [x]) ++
      List.replicate (k - 1) (x + 1) ++
      downPairs (x - 1) 3 (k - 1) := by
    simp only [seg0]
    rw [downPairs_split (hi := n - 1) (lo := 3) (mid := x) (r := k - 1) (by omega) (by omega) (by omega),
      downPairs_peel_lo (hi := n - 1) (lo := x) (r := k - 1) (by omega) (by omega)]
    simp [List.append_assoc]
  have hf_rep : IsFactor (List.replicate (k - 1) (x + 1)) P := by
    apply between_all_occ (x := x)
      (u := downPairs (n - 1) (x + 1) (k - 1) ++ [x])
      (v := downPairs (x - 1) 3 (k - 1))
    . rw [<- hsplit]; exact hf
    . simp
    . rw [count_downPairs (by omega : 1 <= 3), if_t (by omega : 4 <= x /\ x <= x - 1 + 1)]
      omega
    . rw [<- hsplit, hcnt_x_seg]; exact hcnt_x_P
  have hpos_x1 : 0 < count (x + 1) P := by
    have hle := count_le_of_isFactor hf_rep (x + 1)
    simp only [count_replicate, ite_true] at hle
    omega
  have hle_max : x + 1 <= maxElem P := le_maxElem ((count_pos_iff_mem (x + 1) P).mp hpos_x1)
  omega

/-- Step B2: every interior segment `segMid n k j` (`1 <= j <= k - 1`) is abelian `k`-power-free. -/
theorem segMid_abelianKPowerFree {n k j : Nat}
    (hn : 4 <= n) (hk : 2 <= k) (hj1 : 1 <= j) (hjk : j <= k - 1) :
    AbelianKPowerFree k (segMid n k j) := by
  have hcnt_ne3 : forall a, Not (a = 3) -> count a (segMid n k j) < k := by
    intro a ha3
    simp only [segMid, count_append, count_replicate]
    rw [count_upReps (by omega : 1 <= 3), count_downPairs (by omega : 1 <= 3)]
    have hn1 : n - 1 + 1 = n := by omega
    rw [hn1]
    have h3a : Not (3 = a) := fun h => ha3 h.symm
    by_cases h1 : a = 1
    . rw [if_f h3a, if_t (by omega : 1 = a),
        if_f (by omega : Not (3 <= a /\ a <= n)),
        if_f (by omega : Not (3 <= a /\ a <= n - 1)),
        if_f (by omega : Not (4 <= a /\ a <= n))]
      omega
    . by_cases hmid : 4 <= a /\ a <= n - 1
      . rw [if_f h3a, if_f (by omega : Not (1 = a)),
          if_t (by omega : 3 <= a /\ a <= n),
          if_t (by omega : 3 <= a /\ a <= n - 1),
          if_t (by omega : 4 <= a /\ a <= n)]
        omega
      . by_cases han : a = n
        . rw [if_f h3a, if_f (by omega : Not (1 = a)),
            if_t (by omega : 3 <= a /\ a <= n),
            if_f (by omega : Not (3 <= a /\ a <= n - 1)),
            if_t (by omega : 4 <= a /\ a <= n)]
          omega
        . rw [if_f h3a, if_f (by omega : Not (1 = a)),
            if_f (by omega : Not (3 <= a /\ a <= n)),
            if_f (by omega : Not (3 <= a /\ a <= n - 1)),
            if_f (by omega : Not (4 <= a /\ a <= n))]
          omega
  intro P hf hpow
  have hcntP_ne3 : forall a, Not (a = 3) -> count a P = 0 := by
    intro a ha3
    have hlt : count a P < k := Nat.lt_of_le_of_lt (count_le_of_isFactor hf a) (hcnt_ne3 a ha3)
    have hmod := isAbelianKPower_count_mod hpow a
    rw [Nat.mod_eq_of_lt hlt] at hmod
    exact hmod
  have hcnt3_seg : count 3 (segMid n k j) = k := by
    simp only [segMid, count_append, count_replicate]
    rw [count_upReps (by omega : 1 <= 3), count_downPairs (by omega : 1 <= 3)]
    rw [if_t True.intro, if_f (by omega : Not (1 = 3)),
      if_t (by omega : 3 <= 3 /\ 3 <= n),
      if_t (by omega : 3 <= 3 /\ 3 <= n - 1),
      if_f (by omega : Not (4 <= 3 /\ 3 <= n - 1 + 1))]
    omega
  have hcnt3_P : count 3 P = k := by
    have hP_pos : 0 < P.length := by have := isAbelianKPower_length_ge hpow; omega
    cases P with
    | nil => simp at hP_pos
    | cons a rest =>
      have ha3 : a = 3 := by
        by_cases h : a = 3
        . exact h
        . exfalso
          have h0 := hcntP_ne3 a h
          have hpos : 0 < count a (a :: rest) := by simp only [count_cons, ite_true]; omega
          omega
      subst ha3
      have hpos3 : 0 < count 3 (3 :: rest) := by simp only [count_cons, ite_true]; omega
      have hle3 : count 3 (3 :: rest) <= k := by rw [<- hcnt3_seg]; exact count_le_of_isFactor hf 3
      cases isAbelianKPower_counts hpow with
      | intro b0 hb =>
        have hc := hb.2.2 3
        cases hc0 : count 3 b0 with
        | zero => rw [hc0, Nat.mul_zero] at hc; omega
        | succ r =>
          cases r with
          | zero => rw [hc0, Nat.mul_one] at hc; exact hc
          | succ r' =>
            rw [hc0] at hc
            have hge2 : k * 2 <= k * (r' + 1 + 1) := Nat.mul_le_mul_left k (by omega)
            omega
  have hsplit : segMid n k j =
      List.replicate (k - j) 3 ++ List.replicate (k - 1) 1 ++
      (upReps 3 n (j - 1) ++ downPairs (n - 1) 3 (k - j - 1)) := by
    simp [segMid, List.append_assoc]
  have hf_ones : IsFactor (List.replicate (k - 1) 1) P := by
    apply between_all_occ (x := 3)
      (u := List.replicate (k - j) 3)
      (v := upReps 3 n (j - 1) ++ downPairs (n - 1) 3 (k - j - 1))
    . rw [<- hsplit]; exact hf
    . simp; omega
    . rw [count_append, count_upReps (by omega : 1 <= 3), count_downPairs (by omega : 1 <= 3)]
      rw [if_t (by omega : 3 <= 3 /\ 3 <= n), if_t (by omega : 3 <= 3 /\ 3 <= n - 1)]
      omega
    . rw [<- hsplit, hcnt3_seg]; exact hcnt3_P
  have hcnt1_ge : k - 1 <= count 1 P := by
    have h := count_le_of_isFactor hf_ones 1
    simpa using h
  have hcnt1_0 : count 1 P = 0 := hcntP_ne3 1 (by omega)
  omega

/-- Step B3: the trailing segment `segLast n k` is abelian `k`-power-free (`4 <= n, 2 <= k`). -/
theorem segLast_abelianKPowerFree {n k : Nat} (hn : 4 <= n) (hk : 2 <= k) :
    AbelianKPowerFree k (segLast n k) := by
  have hcnt_lt : forall a, count a (segLast n k) < k := by
    intro a
    simp only [segLast, count_append, count_replicate]
    rw [count_upReps (by omega : 1 <= 3)]
    by_cases h1 : a = 1
    . rw [if_f (by omega : Not (3 <= a /\ a <= n - 1)),
        if_f (by omega : Not (n = a)), if_t (by omega : 1 = a)]
      omega
    . by_cases hmid : 3 <= a /\ a <= n - 1
      . rw [if_t hmid, if_f (by omega : Not (n = a)), if_f (by omega : Not (1 = a))]
        omega
      . by_cases han : a = n
        . rw [if_f hmid, if_t (by omega : n = a), if_f (by omega : Not (1 = a))]
          omega
        . rw [if_f hmid, if_f (by omega : Not (n = a)), if_f (by omega : Not (1 = a))]
          omega
  intro P hf hpow
  have hP_pos : 0 < P.length := by have := isAbelianKPower_length_ge hpow; omega
  cases P with
  | nil => simp at hP_pos
  | cons a rest =>
    have hlt : count a (a :: rest) < k := Nat.lt_of_le_of_lt (count_le_of_isFactor hf a) (hcnt_lt a)
    have hmod := isAbelianKPower_count_mod hpow a
    rw [Nat.mod_eq_of_lt hlt] at hmod
    have hpos : 0 < count a (a :: rest) := by simp only [count_cons, ite_true]; omega
    omega

/-- Theorem 11 Freeness: for all `n >= 4` and `k >= 2`, `Dword n k` is abelian `k`-power-free. -/
theorem Dword_abelianKPowerFree {n k : Nat} (hn : 4 <= n) (hk : 2 <= k) :
    AbelianKPowerFree k (Dword n k) := by
  intro P hf hpow
  have hno2 : count 2 P = 0 := no_two_in_abelianKPower_Dword hn hk hf hpow
  rw [Dword_eq_joinWithTwo hn hk] at hf
  have hf' : IsFactor P
      (seg0 n k ++ [2] ++
        (((List.range (k - 1)).map (fun t => segMid n k (t + 1))).map (fun s => s ++ [2])).flatten ++
        segLast n k) := by
    simpa [List.map_map, Function.comp_def] using hf
  have hf'' : IsFactor P
      (seg0 n k ++ [2] ++
        ((((List.range (k - 1)).map (fun t => segMid n k (t + 1))).map (fun s => s ++ [2])).flatten ++
          segLast n k)) := by
    simpa [List.append_assoc] using hf'
  cases factor_append_sep hf'' hno2 with
  | inl hf0 => exact seg0_abelianKPowerFree hn hk P hf0 hpow
  | inr hfrest =>
    cases factor_of_sep_chunks hfrest hno2 with
    | inl hmid =>
      cases hmid with
      | intro s hs =>
        cases List.mem_map.mp hs.1 with
        | intro t ht =>
          have ht_lt : t < k - 1 := List.mem_range.mp ht.1
          rw [<- ht.2] at hs
          exact segMid_abelianKPowerFree hn hk (by omega) (by omega) P hs.2 hpow
    | inr hflast => exact segLast_abelianKPowerFree hn hk P hflast hpow

/-! ### Section 4: Complete Cruciality of `D_{n,k}` (Theorems 11 & 2) -/

/-- Block `B_j` (`1 <= j <= k - 1`) in the explicit abelian `k`-power suffix of `D_{n,k} ++ [2]`. -/
def blockX2 (n k j : Nat) : List Nat :=
  List.replicate (k - 1) 1 ++ upReps 3 n (j - 1) ++ downPairs (n - 1) 2 (k - 1 - j)

/-- Final block `B_k` in the explicit abelian `k`-power suffix of `D_{n,k} ++ [2]`. -/
def blockX2Last (n k : Nat) : List Nat :=
  upReps 3 (n - 1) (k - 1) ++ List.replicate (k - 2) n ++ List.replicate (k - 1) 1 ++ [2]

/-- Block `B_j` (`1 <= j <= k - 1`) in the unified abelian `k`-power suffix of `D_{n,k} ++ [x]`
    for every `3 <= x <= n`. -/
def blockXGe3 (n k x j : Nat) : List Nat :=
  downPairs (x - 1) 2 (k - j) ++ List.replicate (k - 1) 1 ++ upReps 3 n (j - 1) ++
    downPairs (n - 1) x (k - j - 1)

/-- Final block `B_k` in the unified abelian `k`-power suffix of `D_{n,k} ++ [x]` (`3 <= x <= n`). -/
def blockXGe3Last (n k x : Nat) : List Nat :=
  downPairs (x - 1) 2 0 ++ upReps 3 (n - 1) (k - 1) ++ List.replicate (k - 2) n ++
    List.replicate (k - 1) 1 ++ [x]

private theorem count_blockX2 {n k j a : Nat}
    (hn : 4 <= n) (hk : 2 <= k) (hj1 : 1 <= j) (hjk : j <= k - 1) :
    count a (blockX2 n k j) =
      if a = 1 then k - 1
      else if a = 2 then 1
      else if 3 <= a /\ a <= n - 1 then k - 1
      else if a = n then k - 2
      else 0 := by
  simp only [blockX2, count_append, count_replicate]
  rw [count_upReps (by omega : 1 <= 3), count_downPairs (by omega : 1 <= 2)]
  have hn1 : n - 1 + 1 = n := by omega
  rw [hn1]
  by_cases h1 : a = 1
  . rw [if_t (by omega : 1 = a),
      if_f (by omega : Not (3 <= a /\ a <= n)),
      if_f (by omega : Not (2 <= a /\ a <= n - 1)),
      if_f (by omega : Not (2 + 1 <= a /\ a <= n)), if_t h1]
    omega
  . by_cases h2 : a = 2
    . rw [if_f (by omega : Not (1 = a)),
        if_f (by omega : Not (3 <= a /\ a <= n)),
        if_t (by omega : 2 <= a /\ a <= n - 1),
        if_f (by omega : Not (2 + 1 <= a /\ a <= n)), if_f h1, if_t h2]
    . by_cases hmid : 3 <= a /\ a <= n - 1
      . rw [if_f (by omega : Not (1 = a)),
          if_t (by omega : 3 <= a /\ a <= n),
          if_t (by omega : 2 <= a /\ a <= n - 1),
          if_t (by omega : 2 + 1 <= a /\ a <= n), if_f h1, if_f h2, if_t hmid]
        omega
      . by_cases han : a = n
        . rw [if_f (by omega : Not (1 = a)),
            if_t (by omega : 3 <= a /\ a <= n),
            if_f (by omega : Not (2 <= a /\ a <= n - 1)),
            if_t (by omega : 2 + 1 <= a /\ a <= n),
            if_f h1, if_f h2, if_f hmid, if_t han]
          omega
        . rw [if_f (by omega : Not (1 = a)),
            if_f (by omega : Not (3 <= a /\ a <= n)),
            if_f (by omega : Not (2 <= a /\ a <= n - 1)),
            if_f (by omega : Not (2 + 1 <= a /\ a <= n)),
            if_f h1, if_f h2, if_f hmid, if_f han]

private theorem count_blockX2Last {n k a : Nat} (hn : 4 <= n) (_hk : 2 <= k) :
    count a (blockX2Last n k) =
      if a = 1 then k - 1
      else if a = 2 then 1
      else if 3 <= a /\ a <= n - 1 then k - 1
      else if a = n then k - 2
      else 0 := by
  simp only [blockX2Last, count_append, count_replicate, count_singleton]
  rw [count_upReps (by omega : 1 <= 3)]
  by_cases h1 : a = 1
  . rw [if_f (by omega : Not (3 <= a /\ a <= n - 1)),
      if_f (by omega : Not (n = a)), if_t (by omega : 1 = a),
      if_f (by omega : Not (2 = a)), if_t h1]
    omega
  . by_cases h2 : a = 2
    . rw [if_f (by omega : Not (3 <= a /\ a <= n - 1)),
        if_f (by omega : Not (n = a)), if_f (by omega : Not (1 = a)),
        if_t (by omega : 2 = a), if_f h1, if_t h2]
    . by_cases hmid : 3 <= a /\ a <= n - 1
      . rw [if_t hmid, if_f (by omega : Not (n = a)),
          if_f (by omega : Not (1 = a)), if_f (by omega : Not (2 = a)),
          if_f h1, if_f h2, if_t hmid]
        omega
      . by_cases han : a = n
        . rw [if_f hmid, if_t (by omega : n = a),
            if_f (by omega : Not (1 = a)), if_f (by omega : Not (2 = a)),
            if_f h1, if_f h2, if_f hmid, if_t han]
          omega
        . rw [if_f hmid, if_f (by omega : Not (n = a)),
            if_f (by omega : Not (1 = a)), if_f (by omega : Not (2 = a)),
            if_f h1, if_f h2, if_f hmid, if_f han]

private theorem prefix_omegaBlocks_split_x2 {n k m : Nat} (hm1 : 1 <= m) (hmk : m <= k - 1) :
    ((List.range m).map (fun t => omegaBlock n k (t + 1))).flatten =
      downPairs (n - 1) 2 (k - 1) ++
      ((List.range (m - 1)).map (fun t => blockX2 n k (t + 1))).flatten ++
      (List.replicate (k - 1) 1 ++ upReps 3 n (m - 1)) := by
  induction m with
  | zero => omega
  | succ r ih =>
    cases r with
    | zero =>
      simp [List.range_succ, omegaBlock, upReps_zero_r]
    | succ q =>
      have hih := ih (by omega) (by omega)
      rw [List.range_succ, List.map_append, List.map_singleton, List.flatten_append,
        List.flatten_singleton, hih]
      have hr : List.range (q + 1) = List.range q ++ [q] := List.range_succ
      simp only [Nat.add_sub_cancel]
      rw [hr, List.map_append, List.map_singleton, List.flatten_append, List.flatten_singleton]
      have hsub : k - 1 - (q + 1) = k - (q + 2) := by omega
      simp only [omegaBlock, blockX2, Nat.add_sub_cancel, hsub, List.append_assoc]

/-- Cruciality of `Dword n k` at `x = 2`: `Dword n k ++ [2]` ends with an explicit `k`-block
    abelian `k`-power (`blockX2 n k 1 .. blockX2 n k (k-1)` followed by `blockX2Last n k`). -/
theorem Dword_endsWith_x2 {n k : Nat} (hn : 4 <= n) (hk : 2 <= k) :
    EndsWithAbelianKPower k (Dword n k ++ [2]) := by
  let blocks := (List.range (k - 1)).map (fun t => blockX2 n k (t + 1)) ++ [blockX2Last n k]
  refine Exists.intro blocks.flatten (And.intro ?_ ?_)
  . refine Exists.intro (downPairs (n - 1) 2 (k - 1)) ?_
    have hpre := prefix_omegaBlocks_split_x2 (n := n) (k := k) (m := k - 1) (by omega) (Nat.le_refl _)
    have hr : List.range (k - 1) = List.range (k - 2) ++ [k - 2] := by
      have heq : k - 1 = (k - 2) + 1 := by omega
      rw [heq, List.range_succ]
    have h1 : k - 1 - 1 = k - 2 := by omega
    have h2 : k - 2 + 1 = k - 1 := by omega
    have h3 : k - 1 - (k - 1) = 0 := by omega
    simp only [blocks, List.flatten_append, List.flatten_singleton, Dword, hpre, omegaLastPrime,
      blockX2Last, List.append_assoc]
    rw [hr, List.map_append, List.map_singleton, List.flatten_append, List.flatten_singleton]
    simp only [blockX2, h1, h2, h3, List.append_assoc]
  . refine Exists.intro blocks (Exists.intro (blockX2Last n k)
      (And.intro ?_ (And.intro (by simp [blockX2Last]; omega) (And.intro ?_ rfl))))
    . simp only [blocks, List.length_append, List.length_map, List.length_range, List.length_singleton]
      omega
    . intro b hb a
      cases List.mem_append.mp hb with
      | inl hm =>
        cases List.mem_map.mp hm with
        | intro t ht =>
          have ht_lt : t < k - 1 := List.mem_range.mp ht.1
          rw [<- ht.2, count_blockX2 hn hk (by omega) (by omega), count_blockX2Last hn hk]
      | inr hm =>
        cases hm with
        | head => rfl
        | tail _ h => cases h

private theorem count_blockXGe3 {n k x j a : Nat}
    (hn : 4 <= n) (hk : 2 <= k) (hx3 : 3 <= x) (hxn : x <= n) (hj1 : 1 <= j) (hjk : j <= k - 1) :
    count a (blockXGe3 n k x j) =
      if a = 1 then k - 1
      else if a = 2 then 1
      else if 3 <= a /\ a <= x /\ a <= n - 1 then k
      else if x < a /\ a <= n - 1 then k - 1
      else if a = n then (if x = n then k - 1 else k - 2)
      else 0 := by
  simp only [blockXGe3, count_append, count_replicate]
  rw [count_downPairs (by omega : 1 <= 2), count_upReps (by omega : 1 <= 3),
    count_downPairs (by omega : 1 <= x)]
  have hx1 : x - 1 + 1 = x := by omega
  have hn1 : n - 1 + 1 = n := by omega
  rw [hx1, hn1]
  by_cases h1 : a = 1
  . rw [if_f (by omega : Not (2 <= a /\ a <= x - 1)),
      if_f (by omega : Not (3 <= a /\ a <= x)),
      if_t (by omega : 1 = a),
      if_f (by omega : Not (3 <= a /\ a <= n)),
      if_f (by omega : Not (x <= a /\ a <= n - 1)),
      if_f (by omega : Not (x + 1 <= a /\ a <= n)), if_t h1]
    omega
  . by_cases h2 : a = 2
    . rw [if_t (by omega : 2 <= a /\ a <= x - 1),
        if_f (by omega : Not (3 <= a /\ a <= x)),
        if_f (by omega : Not (1 = a)),
        if_f (by omega : Not (3 <= a /\ a <= n)),
        if_f (by omega : Not (x <= a /\ a <= n - 1)),
        if_f (by omega : Not (x + 1 <= a /\ a <= n)), if_f h1, if_t h2]
    . by_cases hlo : 3 <= a /\ a <= x /\ a <= n - 1
      . rw [if_t (by omega : 3 <= a /\ a <= x),
          if_f (by omega : Not (1 = a)),
          if_t (by omega : 3 <= a /\ a <= n),
          if_f (by omega : Not (x + 1 <= a /\ a <= n)),
          if_f h1, if_f h2, if_t hlo]
        by_cases hax : a = x
        . rw [if_f (by omega : Not (2 <= a /\ a <= x - 1)),
            if_t (by omega : x <= a /\ a <= n - 1)]
          omega
        . rw [if_t (by omega : 2 <= a /\ a <= x - 1),
            if_f (by omega : Not (x <= a /\ a <= n - 1))]
          omega
      . by_cases hhi : x < a /\ a <= n - 1
        . rw [if_f (by omega : Not (2 <= a /\ a <= x - 1)),
            if_f (by omega : Not (3 <= a /\ a <= x)),
            if_f (by omega : Not (1 = a)),
            if_t (by omega : 3 <= a /\ a <= n),
            if_t (by omega : x <= a /\ a <= n - 1),
            if_t (by omega : x + 1 <= a /\ a <= n),
            if_f h1, if_f h2, if_f hlo, if_t hhi]
          omega
        . by_cases han : a = n
          . rw [if_f (by omega : Not (2 <= a /\ a <= x - 1)),
              if_f (by omega : Not (1 = a)),
              if_t (by omega : 3 <= a /\ a <= n),
              if_f (by omega : Not (x <= a /\ a <= n - 1)),
              if_f h1, if_f h2, if_f hlo, if_f hhi, if_t han]
            by_cases hxn_eq : x = n
            . rw [if_t (by omega : 3 <= a /\ a <= x),
                if_f (by omega : Not (x + 1 <= a /\ a <= n)), if_t hxn_eq]
              omega
            . rw [if_f (by omega : Not (3 <= a /\ a <= x)),
                if_t (by omega : x + 1 <= a /\ a <= n), if_f hxn_eq]
              omega
          . rw [if_f (by omega : Not (2 <= a /\ a <= x - 1)),
              if_f (by omega : Not (3 <= a /\ a <= x)),
              if_f (by omega : Not (1 = a)),
              if_f (by omega : Not (3 <= a /\ a <= n)),
              if_f (by omega : Not (x <= a /\ a <= n - 1)),
              if_f (by omega : Not (x + 1 <= a /\ a <= n)),
              if_f h1, if_f h2, if_f hlo, if_f hhi, if_f han]

private theorem count_blockXGe3Last {n k x a : Nat}
    (hn : 4 <= n) (hk : 2 <= k) (hx3 : 3 <= x) (hxn : x <= n) :
    count a (blockXGe3Last n k x) =
      if a = 1 then k - 1
      else if a = 2 then 1
      else if 3 <= a /\ a <= x /\ a <= n - 1 then k
      else if x < a /\ a <= n - 1 then k - 1
      else if a = n then (if x = n then k - 1 else k - 2)
      else 0 := by
  simp only [blockXGe3Last, count_append, count_replicate, count_singleton]
  rw [count_downPairs (by omega : 1 <= 2), count_upReps (by omega : 1 <= 3)]
  by_cases h1 : a = 1
  . rw [if_f (by omega : Not (2 <= a /\ a <= x - 1)),
      if_f (by omega : Not (3 <= a /\ a <= x - 1 + 1)),
      if_f (by omega : Not (3 <= a /\ a <= n - 1)),
      if_f (by omega : Not (n = a)), if_t (by omega : 1 = a),
      if_f (by omega : Not (x = a)), if_t h1]
    omega
  . by_cases h2 : a = 2
    . rw [if_t (by omega : 2 <= a /\ a <= x - 1),
        if_f (by omega : Not (3 <= a /\ a <= x - 1 + 1)),
        if_f (by omega : Not (3 <= a /\ a <= n - 1)),
        if_f (by omega : Not (n = a)), if_f (by omega : Not (1 = a)),
        if_f (by omega : Not (x = a)), if_f h1, if_t h2]
    . by_cases hlo : 3 <= a /\ a <= x /\ a <= n - 1
      . rw [if_t (by omega : 3 <= a /\ a <= x - 1 + 1),
          if_t (by omega : 3 <= a /\ a <= n - 1),
          if_f (by omega : Not (n = a)), if_f (by omega : Not (1 = a)),
          if_f h1, if_f h2, if_t hlo]
        by_cases hxa : x = a
        . rw [if_f (by omega : Not (2 <= a /\ a <= x - 1)), if_t hxa]; omega
        . rw [if_t (by omega : 2 <= a /\ a <= x - 1), if_f hxa]; omega
      . by_cases hhi : x < a /\ a <= n - 1
        . rw [if_f (by omega : Not (2 <= a /\ a <= x - 1)),
            if_f (by omega : Not (3 <= a /\ a <= x - 1 + 1)),
            if_t (by omega : 3 <= a /\ a <= n - 1),
            if_f (by omega : Not (n = a)), if_f (by omega : Not (1 = a)),
            if_f (by omega : Not (x = a)), if_f h1, if_f h2, if_f hlo, if_t hhi]
          omega
        . by_cases han : a = n
          . rw [if_f (by omega : Not (2 <= a /\ a <= x - 1)),
              if_f (by omega : Not (3 <= a /\ a <= n - 1)),
              if_t (by omega : n = a), if_f (by omega : Not (1 = a)),
              if_f h1, if_f h2, if_f hlo, if_f hhi, if_t han]
            by_cases hxn_eq : x = n
            . rw [if_t (by omega : 3 <= a /\ a <= x - 1 + 1),
                if_t (by omega : x = a), if_t hxn_eq]
              omega
            . rw [if_f (by omega : Not (3 <= a /\ a <= x - 1 + 1)),
                if_f (by omega : Not (x = a)), if_f hxn_eq]
              omega
          . rw [if_f (by omega : Not (2 <= a /\ a <= x - 1)),
              if_f (by omega : Not (3 <= a /\ a <= x - 1 + 1)),
              if_f (by omega : Not (3 <= a /\ a <= n - 1)),
              if_f (by omega : Not (n = a)), if_f (by omega : Not (1 = a)),
              if_f (by omega : Not (x = a)),
              if_f h1, if_f h2, if_f hlo, if_f hhi, if_f han]

private theorem prefix_omegaBlocks_split_xGe3 {n k x m : Nat}
    (hx3 : 3 <= x) (hxn : x <= n) (hm1 : 1 <= m) (hmk : m <= k - 1) :
    ((List.range m).map (fun t => omegaBlock n k (t + 1))).flatten =
      downPairs (n - 1) x (k - 1) ++
      ((List.range (m - 1)).map (fun t => blockXGe3 n k x (t + 1))).flatten ++
      (downPairs (x - 1) 2 (k - m) ++ List.replicate (k - 1) 1 ++ upReps 3 n (m - 1)) := by
  induction m with
  | zero => omega
  | succ r ih =>
    cases r with
    | zero =>
      simp only [List.range_succ, List.range_zero, List.nil_append, List.map_singleton,
        List.flatten_singleton, Nat.zero_add, Nat.sub_self, List.map_nil, List.flatten_nil,
        List.append_nil, omegaBlock, upReps_zero_r]
      rw [downPairs_split (hi := n - 1) (lo := 2) (mid := x) (r := k - 1) (by omega) (by omega) (by omega)]
      simp [List.append_assoc]
    | succ q =>
      have hih := ih (by omega) (by omega)
      rw [List.range_succ, List.map_append, List.map_singleton, List.flatten_append,
        List.flatten_singleton, hih]
      have hblk : omegaBlock n k (q + 2) =
          downPairs (n - 1) x (k - (q + 2)) ++
            (downPairs (x - 1) 2 (k - (q + 2)) ++ List.replicate (k - 1) 1 ++ upReps 3 n (q + 1)) := by
        simp only [omegaBlock]
        rw [downPairs_split (hi := n - 1) (lo := 2) (mid := x) (r := k - (q + 2))
          (by omega) (by omega) (by omega)]
        simp [List.append_assoc]
      rw [hblk]
      have hr : List.range (q + 1) = List.range q ++ [q] := List.range_succ
      simp only [Nat.add_sub_cancel]
      rw [hr, List.map_append, List.map_singleton, List.flatten_append, List.flatten_singleton]
      have hsub : k - (q + 1) - 1 = k - (q + 2) := by omega
      simp only [blockXGe3, Nat.add_sub_cancel, hsub, List.append_assoc]

/-- Unified cruciality of `Dword n k` for all `3 <= x <= n` (covering both `x = 3 .. n - 1` and `x = n`). -/
theorem Dword_endsWith_xGe3 {n k x : Nat} (hn : 4 <= n) (hk : 2 <= k) (hx3 : 3 <= x) (hxn : x <= n) :
    EndsWithAbelianKPower k (Dword n k ++ [x]) := by
  let blocks := (List.range (k - 1)).map (fun t => blockXGe3 n k x (t + 1)) ++ [blockXGe3Last n k x]
  refine Exists.intro blocks.flatten (And.intro ?_ ?_)
  . refine Exists.intro (downPairs (n - 1) x (k - 1)) ?_
    have hpre := prefix_omegaBlocks_split_xGe3 (n := n) (k := k) (x := x) (m := k - 1)
      hx3 hxn (by omega) (Nat.le_refl _)
    have hlast : omegaLastPrime n k ++ [x] = downPairs (n - 1) x 0 ++ blockXGe3Last n k x := by
      simp only [omegaLastPrime, blockXGe3Last]
      rw [downPairs_split (hi := n - 1) (lo := 2) (mid := x) (r := 0) (by omega) (by omega) (by omega)]
      simp [List.append_assoc]
    have hr : List.range (k - 1) = List.range (k - 2) ++ [k - 2] := by
      have heq : k - 1 = (k - 2) + 1 := by omega
      rw [heq, List.range_succ]
    have h1 : k - 1 - 1 = k - 2 := by omega
    have h2 : k - 2 + 1 = k - 1 := by omega
    have h3 : k - (k - 1) - 1 = 0 := by omega
    simp only [blocks, List.flatten_append, List.flatten_singleton, Dword, List.append_assoc]
    rw [hpre, hlast, hr, List.map_append, List.map_singleton, List.flatten_append, List.flatten_singleton]
    simp only [blockXGe3, h1, h2, h3, List.append_assoc]
  . refine Exists.intro blocks (Exists.intro (blockXGe3Last n k x)
      (And.intro ?_ (And.intro (by simp [blockXGe3Last]; omega) (And.intro ?_ rfl))))
    . simp only [blocks, List.length_append, List.length_map, List.length_range, List.length_singleton]
      omega
    . intro b hb a
      cases List.mem_append.mp hb with
      | inl hm =>
        cases List.mem_map.mp hm with
        | intro t ht =>
          have ht_lt : t < k - 1 := List.mem_range.mp ht.1
          rw [<- ht.2, count_blockXGe3 hn hk hx3 hxn (by omega) (by omega),
            count_blockXGe3Last hn hk hx3 hxn]
      | inr hm =>
        cases hm with
        | head => rfl
        | tail _ h => cases h

/-- Theorem 11 Cruciality: for all `n >= 4` and `k >= 2`, `Dword n k` is crucial for abelian `k`-powers. -/
theorem Dword_crucial {n k : Nat} (hn : 4 <= n) (hk : 2 <= k) : IsCrucial n k (Dword n k) := by
  refine And.intro (Dword_wordOver hn hk) (And.intro (Dword_abelianKPowerFree hn hk) ?_)
  intro x hx1 hxn
  by_cases h1 : x = 1
  . subst h1
    refine Exists.intro (List.replicate k 1) (And.intro ?_ (isAbelianKPower_replicate k 1))
    refine Exists.intro (((List.range (k - 1)).map (fun t => omegaBlock n k (t + 1))).flatten ++
      (downPairs (n - 1) 2 0 ++ upReps 3 (n - 1) (k - 1) ++ List.replicate (k - 2) n)) ?_
    simp only [Dword, omegaLastPrime, List.append_assoc]
    have hrep : List.replicate k 1 = List.replicate (k - 1) 1 ++ [1] := by
      have hk1 : k = (k - 1) + 1 := by omega
      conv => lhs; rw [hk1, List.replicate_succ']
    rw [hrep]
  . by_cases h2 : x = 2
    . subst h2; exact Dword_endsWith_x2 hn hk
    . exact Dword_endsWith_xGe3 hn hk (by omega) hxn

/-- Theorem 11 (Section 3.1, p. 92): for all `n >= 4` and `k >= 2`, there exists a crucial abelian
    `k`-power-free word over `{1, ..., n}` of length `k * k * (n - 1) - k - 1`. -/
theorem theorem11_general_upper_bound {n k : Nat} (hn : 4 <= n) (hk : 2 <= k) :
    exists w, IsCrucial n k w /\ w.length = k * k * (n - 1) - k - 1 :=
  Exists.intro (Dword n k) (And.intro (Dword_crucial hn hk) (Dword_length hn hk))

/-- Theorem 2 (Section 2.1, p. 88): for all `n >= 4`, there exists a crucial abelian cube-free word
    over `{1, ..., n}` of length `9 * n - 13` (witnessed by `Ecube n = Dword n 3`). -/
theorem theorem2_cube_upper_bound {n : Nat} (hn : 4 <= n) :
    exists w, IsCrucial n 3 w /\ w.length = 9 * n - 13 := by
  have hrm := remark3_Dword_eq_Ecube hn
  refine Exists.intro (Ecube n) (And.intro ?_ hrm.2)
  rw [<- hrm.1]
  exact Dword_crucial hn (by omega)

/-- Remark 2 cruciality: for all `n >= 4`, `Dsquare n` is a crucial abelian square-free word of
    length `4 * n - 7`. -/
theorem Dsquare_crucial {n : Nat} (hn : 4 <= n) :
    IsCrucial n 2 (Dsquare n) /\ (Dsquare n).length = 4 * n - 7 := by
  have hrm := remark2_Dword_eq_Dsquare hn
  refine And.intro ?_ hrm.2
  rw [<- hrm.1]
  exact Dword_crucial hn (Nat.le_refl 2)

/-! ### Section 5: Sound Decidable Checker, Remark 1 Witnesses, `W_n`, and Greedy `T_n` -/

/-- Decidable check that all entries of `w` lie in `{1, ..., n}`. -/
def checkWordOverBool (n : Nat) : List Nat -> Bool
  | [] => true
  | a :: rest => decide (1 <= a) && decide (a <= n) && checkWordOverBool n rest

/-- Decidable Parikh equality check on letters `1 .. m`. -/
def sameParikhUpTo : Nat -> List Nat -> List Nat -> Bool
  | 0, _, _ => true
  | m + 1, u, v => (count (m + 1) u == count (m + 1) v) && sameParikhUpTo m u v

/-- Split word `w` into `k` consecutive slices of length `bLen`. -/
def splitBlocks (bLen : Nat) : Nat -> List Nat -> List (List Nat)
  | 0, _ => []
  | m + 1, w => w.take bLen :: splitBlocks bLen m (w.drop bLen)

/-- Check that every block in `blocks` matches `b0` on Parikh counts `1 .. n`. -/
def allSameParikhUpTo (n : Nat) (b0 : List Nat) : List (List Nat) -> Bool
  | [] => true
  | b :: rest => sameParikhUpTo n b b0 && allSameParikhUpTo n b0 rest

/-- Decidable check that `w` is an abelian `k`-power of block length `bLen` over `{1, ..., n}`. -/
def isKPowerOfBlockLen (n k bLen : Nat) (w : List Nat) : Bool :=
  decide (1 <= bLen) && (w.length == k * bLen) &&
  match splitBlocks bLen k w with
  | [] => false
  | b0 :: rest => allSameParikhUpTo n b0 rest

/-- Check that no prefix of `w` of length `k * b` (`1 <= b <= maxB`) is an abelian `k`-power. -/
def checkAllBlockLensFrom (n k : Nat) : Nat -> List Nat -> Bool
  | 0, _ => true
  | bLen + 1, w =>
    !(isKPowerOfBlockLen n k (bLen + 1) (w.take (k * (bLen + 1)))) &&
    checkAllBlockLensFrom n k bLen w

/-- Decidable check that `w` is abelian `k`-power-free over `{1, ..., n}`. -/
def checkFreeBool (n k : Nat) : List Nat -> Bool
  | [] => true
  | a :: rest =>
    checkAllBlockLensFrom n k ((a :: rest).length / k) (a :: rest) &&
    checkFreeBool n k rest

/-- Check whether some suffix of `w` of length `k * b` (`1 <= b <= maxB`) is an abelian `k`-power. -/
def checkEndsWithBlockLen (n k : Nat) : Nat -> List Nat -> Bool
  | 0, _ => false
  | bLen + 1, w =>
    isKPowerOfBlockLen n k (bLen + 1) (w.drop (w.length - k * (bLen + 1))) ||
    checkEndsWithBlockLen n k bLen w

/-- Decidable check that `w` ends with an abelian `k`-power over `{1, ..., n}`. -/
def checkEndsWithBool (n k : Nat) (w : List Nat) : Bool :=
  checkEndsWithBlockLen n k (w.length / k) w

/-- Check that every right extension `w ++ [x]` (`1 <= x <= m`) ends with an abelian `k`-power. -/
def checkAllExtBool (n k : Nat) : Nat -> List Nat -> Bool
  | 0, _ => true
  | m + 1, w => checkEndsWithBool n k (w ++ [m + 1]) && checkAllExtBool n k m w

/-- Decidable check that `w` is crucial for abelian `k`-powers over `{1, ..., n}`. -/
def checkCrucialBool (n k : Nat) (w : List Nat) : Bool :=
  checkWordOverBool n w && checkFreeBool n k w && checkAllExtBool n k n w

private theorem checkWordOverBool_sound {n : Nat} {w : List Nat}
    (h : checkWordOverBool n w = true) : WordOver n w := by
  induction w with
  | nil => intro a hm; cases hm
  | cons a rest ih =>
    simp only [checkWordOverBool, Bool.and_eq_true, decide_eq_true_eq] at h
    intro x hm
    cases hm with
    | head => exact h.1
    | tail _ hmr => exact ih h.2 x hmr

private theorem sameParikhUpTo_sound {n : Nat} {u v : List Nat}
    (hu : WordOver n u) (hv : WordOver n v) (h : sameParikhUpTo n u v = true) :
    SameParikh u v := by
  have hle : forall m, sameParikhUpTo m u v = true ->
      forall x, 1 <= x -> x <= m -> count x u = count x v := by
    intro m hsp
    induction m with
    | zero => intro x hx1 hx0; omega
    | succ r ih =>
      simp only [sameParikhUpTo, Bool.and_eq_true, beq_iff_eq] at hsp
      intro x hx1 hxr
      by_cases hxe : x = r + 1
      . subst hxe; exact hsp.1
      . exact ih hsp.2 x hx1 (by omega)
  intro x
  by_cases h1 : 1 <= x /\ x <= n
  . exact hle n h x h1.1 h1.2
  . have hcu : count x u = 0 :=
      (count_eq_zero_iff_not_mem x u).mpr (fun hm => h1 (hu x hm))
    have hcv : count x v = 0 :=
      (count_eq_zero_iff_not_mem x v).mpr (fun hm => h1 (hv x hm))
    rw [hcu, hcv]

private theorem sameParikhUpTo_complete (m : Nat) {u v : List Nat} (h : SameParikh u v) :
    sameParikhUpTo m u v = true := by
  induction m with
  | zero => rfl
  | succ r ih => simp [sameParikhUpTo, h (r + 1), ih]

private theorem splitBlocks_length (bLen k : Nat) (w : List Nat) :
    (splitBlocks bLen k w).length = k := by
  induction k generalizing w with
  | zero => rfl
  | succ m ih => simp [splitBlocks, ih]

private theorem splitBlocks_flatten {bLen k : Nat} {w : List Nat} (hlen : w.length = k * bLen) :
    (splitBlocks bLen k w).flatten = w := by
  induction k generalizing w with
  | zero =>
    simp only [Nat.zero_mul] at hlen
    exact (List.eq_nil_of_length_eq_zero hlen).symm
  | succ m ih =>
    simp only [splitBlocks, List.flatten_cons]
    have hdrop_len : (w.drop bLen).length = m * bLen := by
      rw [List.length_drop, hlen, Nat.succ_mul]; omega
    rw [ih hdrop_len, List.take_append_drop]

private theorem splitBlocks_mem_len {bLen k : Nat} {w : List Nat} (hlen : w.length = k * bLen) :
    forall b, List.Mem b (splitBlocks bLen k w) -> b.length = bLen := by
  induction k generalizing w with
  | zero => intro b hb; cases hb
  | succ m ih =>
    intro b hb
    simp only [splitBlocks] at hb
    cases hb with
    | head =>
      rw [List.length_take, hlen, Nat.succ_mul]
      omega
    | tail _ hmr =>
      have hdrop_len : (w.drop bLen).length = m * bLen := by
        rw [List.length_drop, hlen, Nat.succ_mul]; omega
      exact ih hdrop_len b hmr

private theorem splitBlocks_flatten_const {bLen : Nat} {blocks : List (List Nat)}
    (hlen : forall b, List.Mem b blocks -> b.length = bLen) :
    splitBlocks bLen blocks.length blocks.flatten = blocks := by
  induction blocks with
  | nil => rfl
  | cons b rest ih =>
    have hb_len : b.length = bLen := hlen b (List.Mem.head rest)
    simp only [List.length_cons, List.flatten_cons, splitBlocks]
    have htake : (b ++ rest.flatten).take bLen = b := by
      rw [<- hb_len, List.take_left]
    have hdrop : (b ++ rest.flatten).drop bLen = rest.flatten := by
      rw [<- hb_len, List.drop_left]
    rw [htake, hdrop, ih (fun b' hb' => hlen b' (List.Mem.tail b hb'))]

private theorem allSameParikhUpTo_sound {n : Nat} {b0 : List Nat} {blocks : List (List Nat)}
    (h0 : WordOver n b0) (hbl : forall b, List.Mem b blocks -> WordOver n b)
    (h : allSameParikhUpTo n b0 blocks = true) :
    forall b, List.Mem b blocks -> SameParikh b b0 := by
  induction blocks with
  | nil => intro b hb; cases hb
  | cons b rest ih =>
    simp only [allSameParikhUpTo, Bool.and_eq_true] at h
    intro u hu
    cases hu with
    | head => exact sameParikhUpTo_sound (hbl b (List.Mem.head rest)) h0 h.1
    | tail _ hmr => exact ih (fun b' hb' => hbl b' (List.Mem.tail b hb')) h.2 u hmr

private theorem allSameParikhUpTo_complete {n : Nat} {b0 : List Nat} {blocks : List (List Nat)}
    (h : forall b, List.Mem b blocks -> SameParikh b b0) :
    allSameParikhUpTo n b0 blocks = true := by
  induction blocks with
  | nil => rfl
  | cons b rest ih =>
    simp only [allSameParikhUpTo, Bool.and_eq_true]
    exact And.intro (sameParikhUpTo_complete n (h b (List.Mem.head rest)))
      (ih (fun b' hb' => h b' (List.Mem.tail b hb')))

/-- Soundness of `isKPowerOfBlockLen` (`1 <= k`, `WordOver n w`). -/
theorem isKPowerOfBlockLen_sound {n k bLen : Nat} {w : List Nat}
    (hk : 1 <= k) (hw : WordOver n w) (h : isKPowerOfBlockLen n k bLen w = true) :
    IsAbelianKPower k w := by
  simp only [isKPowerOfBlockLen, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
  cases hsb : splitBlocks bLen k w with
  | nil =>
    have hl := splitBlocks_length bLen k w
    rw [hsb] at hl; simp at hl; omega
  | cons b0 rest =>
    rw [hsb] at h
    have hflat : (b0 :: rest).flatten = w := by rw [<- hsb]; exact splitBlocks_flatten h.1.2
    have hbl_len : (b0 :: rest).length = k := by rw [<- hsb]; exact splitBlocks_length bLen k w
    have hb0_len : b0.length = bLen :=
      splitBlocks_mem_len h.1.2 b0 (by rw [hsb]; exact List.Mem.head rest)
    have hwo_all : forall b, List.Mem b (b0 :: rest) -> WordOver n b := fun b hb a ha => by
      have hm : List.Mem a w := by
        rw [<- hflat]; exact List.mem_flatten.mpr (Exists.intro b (And.intro hb ha))
      exact hw a hm
    refine Exists.intro (b0 :: rest) (Exists.intro b0
      (And.intro hbl_len (And.intro (by omega) (And.intro ?_ hflat))))
    intro b hb
    cases hb with
    | head => exact SameParikh.refl b0
    | tail _ hmr =>
      exact allSameParikhUpTo_sound (hwo_all b0 (List.Mem.head rest))
        (fun b' hb' => hwo_all b' (List.Mem.tail b0 hb')) h.2 b hmr

private theorem isKPowerOfBlockLen_complete {n k : Nat} {w : List Nat}
    (hk : 1 <= k) (hpow : IsAbelianKPower k w) :
    exists bLen, 1 <= bLen /\ w.length = k * bLen /\ isKPowerOfBlockLen n k bLen w = true := by
  cases hpow with
  | intro blocks h =>
    cases h with
    | intro b0 h =>
      let .intro hlen (.intro hpos (.intro hsp hflat)) := h
      refine Exists.intro b0.length (And.intro hpos (And.intro ?_ ?_))
      . rw [<- hflat, length_flatten_const b0.length blocks (fun b hb => (hsp b hb).length_eq), hlen]
      . have hsb : splitBlocks b0.length k w = blocks := by
          rw [<- hlen, <- hflat]
          exact splitBlocks_flatten_const (fun b hb => (hsp b hb).length_eq)
        have hlen_w : w.length = k * b0.length := by
          rw [<- hflat, length_flatten_const b0.length blocks (fun b hb => (hsp b hb).length_eq), hlen]
        have hdec : decide (1 <= b0.length) = true := decide_eq_true hpos
        simp only [isKPowerOfBlockLen, hsb, hdec, hlen_w, beq_self_eq_true, Bool.true_and]
        cases blocks with
        | nil => simp at hlen; omega
        | cons b1 rest =>
          have hsp1 : SameParikh b1 b0 := hsp b1 (List.Mem.head rest)
          exact allSameParikhUpTo_complete (fun b hb =>
            (hsp b (List.Mem.tail b1 hb)).trans hsp1.symm)

private theorem checkAllBlockLensFrom_sound {n k maxB bLen : Nat} {w : List Nat}
    (h : checkAllBlockLensFrom n k maxB w = true) (hb1 : 1 <= bLen) (hble : bLen <= maxB) :
    isKPowerOfBlockLen n k bLen (w.take (k * bLen)) = false := by
  induction maxB with
  | zero => omega
  | succ m ih =>
    simp only [checkAllBlockLensFrom, Bool.and_eq_true, Bool.not_eq_true'] at h
    by_cases heq : bLen = m + 1
    . subst heq; exact h.1
    . exact ih h.2 (by omega)

/-- Soundness of `checkFreeBool` (`1 <= k`). -/
theorem checkFreeBool_sound {n k : Nat} {w : List Nat}
    (hk : 1 <= k) (h : checkFreeBool n k w = true) :
    AbelianKPowerFree k w := by
  have htail : forall pre rest : List Nat, checkFreeBool n k (pre ++ rest) = true ->
      checkFreeBool n k rest = true := by
    intro pre rest
    induction pre with
    | nil => intro hf; exact hf
    | cons a ps ih =>
      intro hf
      simp only [List.cons_append, checkFreeBool, Bool.and_eq_true] at hf
      exact ih hf.2
  intro p hf hpow
  cases hf with
  | intro pre hpre =>
    cases hpre with
    | intro suf heq =>
      subst heq
      have hfree_ps : checkFreeBool n k (p ++ suf) = true := htail pre (p ++ suf) (by
        simpa [List.append_assoc] using h)
      cases isKPowerOfBlockLen_complete (n := n) hk hpow with
      | intro bLen hb =>
        let .intro hb1 (.intro hplen hispow) := hb
        have hp_pos : 0 < p.length := by
          rw [hplen]; exact Nat.mul_pos (by omega) (by omega)
        cases hps : p ++ suf with
        | nil =>
          have hlen0 := congrArg List.length hps
          simp only [List.length_append, List.length_nil] at hlen0
          omega
        | cons a rest =>
          rw [hps] at hfree_ps
          simp only [checkFreeBool, Bool.and_eq_true] at hfree_ps
          have hble : bLen <= (a :: rest).length / k := by
            have hle_len : k * bLen <= (a :: rest).length := by
              rw [<- hps, List.length_append, <- hplen]; omega
            exact (Nat.le_div_iff_mul_le (by omega : 0 < k)).mpr (by rw [Nat.mul_comm]; exact hle_len)
          have hfalse := checkAllBlockLensFrom_sound hfree_ps.1 hb1 hble
          rw [<- hps, <- hplen, List.take_left] at hfalse
          rw [hispow] at hfalse
          cases hfalse

/-- Soundness of `checkEndsWithBool` (`1 <= k`, `WordOver n w`). -/
theorem checkEndsWithBool_sound {n k : Nat} {w : List Nat}
    (hk : 1 <= k) (hw : WordOver n w) (h : checkEndsWithBool n k w = true) :
    EndsWithAbelianKPower k w := by
  have haux : forall maxB, checkEndsWithBlockLen n k maxB w = true -> EndsWithAbelianKPower k w := by
    intro maxB
    induction maxB with
    | zero => intro hf; cases hf
    | succ m ih =>
      intro hf
      simp only [checkEndsWithBlockLen, Bool.or_eq_true] at hf
      cases hf with
      | inl his =>
        let s := w.drop (w.length - k * (m + 1))
        have hsuf : IsSuffix s w := Exists.intro (w.take (w.length - k * (m + 1))) (List.take_append_drop _ _)
        exact Exists.intro s (And.intro hsuf (isKPowerOfBlockLen_sound hk (wordOver_of_isSuffix hw hsuf) his))
      | inr hrest => exact ih hrest
  exact haux (w.length / k) h

/-- Soundness of `checkCrucialBool` (`1 <= k`). -/
theorem checkCrucialBool_sound {n k : Nat} {w : List Nat}
    (hk : 1 <= k) (h : checkCrucialBool n k w = true) :
    IsCrucial n k w := by
  simp only [checkCrucialBool, Bool.and_eq_true] at h
  have hwo : WordOver n w := checkWordOverBool_sound h.1.1
  have hfree : AbelianKPowerFree k w := checkFreeBool_sound hk h.1.2
  have hext : forall m, m <= n -> checkAllExtBool n k m w = true ->
      forall x, 1 <= x -> x <= m -> EndsWithAbelianKPower k (w ++ [x]) := by
    intro m _
    induction m with
    | zero => intro _ x hx1 hx0; omega
    | succ r ih =>
      intro hall x hx1 hxr
      simp only [checkAllExtBool, Bool.and_eq_true] at hall
      by_cases hxe : x = r + 1
      . subst hxe
        have hwo_ext : WordOver n (w ++ [r + 1]) := fun a hm => by
          cases List.mem_append.mp hm with
          | inl hw' => exact hwo a hw'
          | inr hs => cases hs with | head => omega | tail _ h0 => cases h0
        exact checkEndsWithBool_sound hk hwo_ext hall.1
      . exact ih (by omega) hall.2 x hx1 (by omega)
  exact And.intro hwo (And.intro hfree (hext n (Nat.le_refl n) h.2))

/-- Optimal crucial abelian cube-free word over `{1}` of length `2` (Section 2.1, p. 86, Remark 1). -/
def optCube1 : List Nat := [1, 1]

/-- Optimal crucial abelian cube-free word over `{1, 2}` of length `5` (Section 2.1, p. 86, Remark 1). -/
def optCube2 : List Nat := [2, 1, 2, 1, 1]

/-- Optimal crucial abelian cube-free word over `{1..3}` of length `11` (Section 2.1, p. 86, Remark 1). -/
def optCube3 : List Nat := [1, 1, 2, 3, 1, 3, 2, 1, 2, 1, 1]

/-- Optimal crucial abelian cube-free word over `{1..4}` of length `20` (Section 2.1, p. 86, Remark 1). -/
def optCube4 : List Nat := [4, 2, 1, 3, 1, 2, 1, 4, 2, 3, 1, 2, 1, 1, 3, 2, 1, 2, 1, 1]

/-- Certified Remark 1 upper-bound witnesses for `n = 1, 2, 3, 4` (`lengths 2, 5, 11, 20`). -/
theorem remark1_witnesses_crucial :
    (IsCrucial 1 3 optCube1 /\ optCube1.length = 2) /\
    (IsCrucial 2 3 optCube2 /\ optCube2.length = 5) /\
    (IsCrucial 3 3 optCube3 /\ optCube3.length = 11) /\
    (IsCrucial 4 3 optCube4 /\ optCube4.length = 20) :=
  And.intro (And.intro (checkCrucialBool_sound (by omega) rfl) rfl)
    (And.intro (And.intro (checkCrucialBool_sound (by omega) rfl) rfl)
      (And.intro (And.intro (checkCrucialBool_sound (by omega) rfl) rfl)
        (And.intro (checkCrucialBool_sound (by omega) rfl) rfl)))

/-- Almost-optimal crucial abelian cube-free word `W_n` (`n >= 4`, Section 2.1, p. 87), restoring
    the `'1'` between `downReps (n - 1) 2 2` and `downPairs n 2 0` in the second block `Omega_{n,2}`. -/
def Wword (n : Nat) : List Nat :=
  downPairs (n - 1) 1 2 ++
  ([n] ++ downReps (n - 1) 2 2 ++ [1] ++ downPairs n 2 0) ++
  (downPairs (n - 1) 1 0 ++ upReps 2 (n - 1) 2 ++ [n])

/-- Exact length of `Wword n`: `9 * n - 10` for all `n >= 4` (Section 2.1, p. 87). -/
theorem Wword_length {n : Nat} (hn : 4 <= n) : (Wword n).length = 9 * n - 10 := by
  simp only [Wword, List.length_append, List.length_singleton]
  rw [length_downPairs (by omega : 1 <= 1) (by omega),
    length_downReps (by omega : 1 <= 2) (by omega),
    length_downPairs (by omega : 1 <= 2) (by omega),
    length_downPairs (by omega : 1 <= 1) (by omega),
    length_upReps (by omega : 1 <= 2) (by omega)]
  omega

/-- `Wword 4` matches the printed `W_4` on p. 87 (`344233122 433221432 32122334`) and is crucial. -/
theorem Wword_4_crucial :
    Wword 4 = [3, 4, 4, 2, 3, 3, 1, 2, 2, 4, 3, 3, 2, 2, 1, 4, 3, 2, 3, 2, 1, 2, 2, 3, 3, 4] /\
    IsCrucial 4 3 (Wword 4) :=
  And.intro rfl (checkCrucialBool_sound (by omega) rfl)

/-- Negative control for the printed omission in `W_n` prose (p. 87): omitting `'1'` in `Omega_{4,2}`
    gives length `25 != 26`, breaks `SameParikh` between `Omega_{4,1}` and `Omega_{4,2}`, and makes
    `W4_omitted ++ [4]` fail to be an abelian cube. -/
theorem Wword4_printed_omission_fails :
    let b1 := downPairs 3 1 2
    let b2Omitted := [4] ++ downReps 3 2 2 ++ downPairs 4 2 0
    let b3 := downPairs 3 1 0 ++ upReps 2 3 2 ++ [4]
    let wOmitted := b1 ++ b2Omitted ++ b3
    wOmitted.length = 25 /\
    count 1 b1 = 1 /\
    count 1 b2Omitted = 0 /\
    Not (SameParikh b1 b2Omitted) /\
    Not (IsAbelianKPower 3 (wOmitted ++ [4])) := by
  refine And.intro rfl (And.intro rfl (And.intro rfl (And.intro ?_ ?_)))
  . intro hsp
    have h1 := hsp 1
    have c1 : count 1 (downPairs 3 1 2) = 1 := rfl
    have c2 : count 1 ([4] ++ downReps 3 2 2 ++ downPairs 4 2 0) = 0 := rfl
    omega
  . intro hpow
    have hmod := isAbelianKPower_count_mod hpow 1
    have c1 : count 1 ((downPairs 3 1 2 ++ ([4] ++ downReps 3 2 2 ++ downPairs 4 2 0) ++
        (downPairs 3 1 0 ++ upReps 2 3 2 ++ [4])) ++ [4]) = 2 := rfl
    rw [c1] at hmod
    omega

/-- Repaired greedy increment length `|T_n|` (Section 2.1, p. 86): `|T_{2i+1}| = 2 * 3 ^ i` and
    `|T_{2i+2}| = 3 ^ (i + 1)` (repairing the printed `3 ^ i` typo in the even branch). -/
def greedyBlockLen (n : Nat) : Nat :=
  if n = 0 then 0
  else if n % 2 = 1 then 2 * 3 ^ (n / 2)
  else 3 ^ (n / 2)

/-- Cumulative greedy word length `|T_1| + ... + |T_n|` (Section 2.1, p. 86). -/
def greedyTotalLen (n : Nat) : Nat :=
  sum1To n greedyBlockLen

/-- Exact equivalence between `greedyTotalLen n` and the closed sum formula on p. 86 (`n >= 1`). -/
theorem greedyTotalLen_eq_split_sum {n : Nat} (hn : 1 <= n) :
    greedyTotalLen n =
      sum0To ((n - 1) / 2) (fun j => 2 * 3 ^ j) + sum1To (n / 2) (fun j => 3 ^ j) := by
  induction n with
  | zero => omega
  | succ m ih =>
    cases m with
    | zero => rfl
    | succ r =>
      have hih := ih (by omega)
      simp only [greedyTotalLen, sum1To] at hih |-
      rw [hih]
      by_cases hodd : (r + 2) % 2 = 1
      . have h1 : (r + 2 - 1) / 2 = (r + 1 - 1) / 2 + 1 := by omega
        have h2 : (r + 2) / 2 = (r + 1) / 2 := by omega
        have h3 : (r + 2) / 2 = (r + 1 - 1) / 2 + 1 := by omega
        have hblk : greedyBlockLen (r + 2) = 2 * 3 ^ ((r + 1 - 1) / 2 + 1) := by
          unfold greedyBlockLen; simp [hodd, h3]
        rw [h1, h2, hblk, sum0To]
        omega
      . have h1 : (r + 2 - 1) / 2 = (r + 1 - 1) / 2 := by omega
        have h2 : (r + 2) / 2 = (r + 1) / 2 + 1 := by omega
        have hblk : greedyBlockLen (r + 2) = 3 ^ ((r + 1) / 2 + 1) := by
          unfold greedyBlockLen
          rw [if_f (by omega : Not (r + 2 = 0)), if_f hodd, h2]
        rw [h1, h2, hblk, sum1To]
        omega

/-- Verification of initial greedy block lengths (`2, 3, 6, 9, 18, 27`), cumulative lengths
    (`2, 5, 11, 20, 38, 65`), and negative control for the printed `|T_{2i+2}| = 3 ^ i` typo at `i = 0`. -/
theorem greedy_lengths_and_typo_control :
    (greedyBlockLen 1 = 2 /\ greedyBlockLen 2 = 3 /\ greedyBlockLen 3 = 6 /\
     greedyBlockLen 4 = 9 /\ greedyBlockLen 5 = 18 /\ greedyBlockLen 6 = 27) /\
    (greedyTotalLen 1 = 2 /\ greedyTotalLen 2 = 5 /\ greedyTotalLen 3 = 11 /\
     greedyTotalLen 4 = 20 /\ greedyTotalLen 5 = 38 /\ greedyTotalLen 6 = 65) /\
    Not (3 ^ 0 = greedyBlockLen 2) /\
    Not (2 * 3 ^ 0 + 3 ^ 0 = greedyTotalLen 2) :=
  And.intro (And.intro rfl (And.intro rfl (And.intro rfl (And.intro rfl (And.intro rfl rfl)))))
    (And.intro (And.intro rfl (And.intro rfl (And.intro rfl (And.intro rfl (And.intro rfl rfl)))))
      (And.intro (by decide) (by decide)))

end GlenH10
