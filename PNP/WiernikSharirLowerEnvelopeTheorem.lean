/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Algebra.Order.Field.Rat
import Mathlib.Algebra.Order.Monoid.WithTop
import Mathlib.Basic.Real.Basic
import Mathlib.Data.Nat.Log
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import PNP.DavenportSchinzelOrder3HartSharirCore
/-!
# Wiernik–Sharir (1988) `Θ(n α(n))` Lower Envelope & Hershberger (1989) `O(n log n)` Algorithm
Tight `Θ(n α(n))` lower-envelope complexity for `n` segments in `ℚ²`/`ℝ²` and Hershberger's `O(n log n)` algorithm:
1. **Lines, Rays, Segments Upper Bounds (`Section 1`, `Hart–Sharir 1986`, `doi:10.1007/BF02579170`):** Non-vertical
   `LineSeg K`, strict witnesses `IsStrictLowerEnvWitness`, `liftReal`, `linear_two_crossings_impossible`,
   `lower_envelope_lines_upper` (`≤ n`), `lower_envelope_rays_upper` (`≤ 2n - 1`), and `lower_envelope_segments_upper`
   (`≤ dsLambda 3 n ≤ 22 * n * invAck (2 * n)`).
2. **Concrete `decide` Witnesses (`Section 2`):** Sound Boolean checker `isStrictLowerEnvWitnessIntB` certifying
   `2`-segment `4`-piece and `3`-segment `7`-piece lower envelopes (`lower_envelope_decide_witnesses`).
3. **Wiernik–Sharir (1988) `Ω(n α(n))` Lower Bound (`Section 3`, `doi:10.1007/BF02187894`):** Recursive zero-floor
   segment family achieving `n * invAck n ≤ 16 * seq.length` for all `n : Nat` in `ℚ²` and `ℝ²`
   (`wiernik_sharir88_lower_envelope_omega_n_alpha`, `lower_envelope_segments_theta`).
4. **Hershberger (1989) `O(n log n)` Algorithm (`Section 4`, `doi:10.1016/0020-0190(89)90136-1`):** Endpoint-slab
   decomposition into `O(log n)` ray-envelope levels and balanced binary merge tree of depth `O(log log n)`, proving
   exact pointwise correctness and `O(n log n)` work (`hershberger89_envelope_correct_and_nlogn`).
-/
set_option autoImplicit false

namespace PNP.WiernikSharirLowerEnvelopeTheorem
open PNP.DavenportSchinzelOrder3HartSharirCore
/-! ## Section 1: Line Segments, Strict Lower Envelopes, and `O(n α(n))` Upper Bound -/
/-- A non-vertical closed line segment over a linearly ordered field `K`, given by `x`-interval `[xL, xR]` (`xL < xR`)
and affine height `x ↦ slope * x + intercept`. -/
structure LineSeg (K : Type*) [LinearOrder K] where
  xL : K
  xR : K
  hx : xL < xR
  slope : K
  intercept : K
/-- Membership predicate `s.active x`: segment `s` is defined at abscissa `x ∈ [s.xL, s.xR]`. -/
def LineSeg.active {K : Type*} [LinearOrder K] (s : LineSeg K) (x : K) : Prop := s.xL ≤ x ∧ x ≤ s.xR
/-- Decidable Boolean check for `LineSeg.active`. -/
instance {K : Type*} [LinearOrder K] (s : LineSeg K) (x : K) : Decidable (s.active x) :=
  inferInstanceAs (Decidable (s.xL ≤ x ∧ x ≤ s.xR))
/-- Height of segment `s` evaluated at abscissa `x`: `s.slope * x + s.intercept`. -/
def LineSeg.eval {K : Type*} [LinearOrder K] [Add K] [Mul K] (s : LineSeg K) (x : K) : K := s.slope * x + s.intercept
/-- Embed a rational line segment `LineSeg ℚ` canonically into `LineSeg ℝ`. -/
noncomputable def LineSeg.liftReal (s : LineSeg ℚ) : LineSeg ℝ :=
  ⟨s.xL, s.xR, Rat.cast_lt.mpr s.hx, s.slope, s.intercept⟩
/-- Rational-to-real lifting preserves segment activity. -/
theorem LineSeg.active_liftReal (s : LineSeg ℚ) (x : ℚ) : s.liftReal.active (x : ℝ) ↔ s.active x := by
  simp [LineSeg.active, LineSeg.liftReal, Rat.cast_le]
/-- Rational-to-real lifting commutes with affine evaluation. -/
theorem LineSeg.eval_liftReal (s : LineSeg ℚ) (x : ℚ) : s.liftReal.eval (x : ℝ) = ((s.eval x : ℚ) : ℝ) := by
  simp [LineSeg.eval, LineSeg.liftReal, Rat.cast_add, Rat.cast_mul]
/-- A strict lower-envelope witness `(pts, seq)` for a list of segments `segs` over `K`: `pts` is a strictly increasing
list of sample abscissae, `seq` is a `2`-sparse (`IsAdjFree`) list of segment indices of the same length, and at each
`pts[t]` segment `segs[seq[t]]` is active and strictly lower than every other active segment. -/
structure IsStrictLowerEnvWitness {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (segs : List (LineSeg K)) (pts : List K) (seq : List (Fin segs.length)) : Prop where
  hlen : pts.length = seq.length
  hinc : pts.IsChain (· < ·)
  hadj : IsAdjFree seq
  hact : ∀ (t : Nat) (ht : t < pts.length), (segs[(seq[t]'(hlen ▸ ht)).val]).active pts[t]
  hmin : ∀ (t : Nat) (ht : t < pts.length) (j : Fin segs.length), j ≠ seq[t]'(hlen ▸ ht) → (segs[j.val]).active pts[t] →
    (segs[(seq[t]'(hlen ▸ ht)).val]).eval pts[t] < (segs[j.val]).eval pts[t]
private theorem chainMap {α β : Type*} {R : α → α → Prop} {S : β → β → Prop} {f : α → β} (hf : ∀ x y, R x y → S (f x) (f
  y)) {l : List α} (h : l.IsChain R) : (l.map f).IsChain S := by
  induction l with
  | nil => simp
  | cons x xs ih => cases xs with
      | nil => simp
      | cons y ys =>
          rcases List.isChain_cons_cons.mp h with ⟨hxy, hr⟩; exact List.IsChain.cons_cons (hf x y hxy) (ih hr)
private theorem chainLtGet {K : Type*} [LinearOrder K] : ∀ (l : List K) (_ : l.IsChain (· < ·)) (i j : Nat) (_ : i < j)
  (hj : j < l.length), l[i]'(Nat.lt_trans ‹i < j› hj) < l[j]'hj
  | [], _, _, _, _, hj => by simp at hj
  | [_], _, _, _, hij, hj => by simp at hj; omega
  | _ :: y :: xs, hch, 0, 0, hij, _ => by omega
  | _ :: y :: xs, hch, 0, 1, _, _ => (List.isChain_cons_cons.mp hch).1
  | _ :: y :: xs, hch, 0, j'' + 2, _, hj =>
      let ⟨hxy, hr⟩ := List.isChain_cons_cons.mp hch
      lt_trans hxy (chainLtGet (y :: xs) hr 0 (j'' + 1) (by omega) (by simpa using hj))
  | _ :: y :: xs, hch, i' + 1, 0, hij, _ => by omega
  | _ :: y :: xs, hch, i' + 1, j' + 1, hij, hj =>
      chainLtGet (y :: xs) (List.isChain_cons_cons.mp hch).2 i' j' (by omega) (by simpa using hj)
/-- Two affine functions over a linearly ordered field `K` cannot alternate signs strictly three times (`f x₁ > g x₁`,
`f x₂ < g x₂`, `f x₃ > g x₃` at `x₁ < x₂ < x₃`). -/
theorem linear_two_crossings_impossible {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K] (s₁ s₂ : LineSeg
  K) {x₁ x₂ x₃ : K} (h12 : x₁ < x₂) (h23 : x₂ < x₃) (h1 : s₂.eval x₁ < s₁.eval x₁) (h2 : s₁.eval x₂ < s₂.eval x₂) (h3 :
  s₂.eval x₃ < s₁.eval x₃) : False := by
  have hid : (x₃ - x₂) * (s₁.eval x₁ - s₂.eval x₁) + (x₂ - x₁) * (s₁.eval x₃ - s₂.eval x₃) =
      (x₃ - x₁) * (s₁.eval x₂ - s₂.eval x₂) := by simp only [LineSeg.eval]; ring
  have hpos : (0 : K) < (x₃ - x₂) * (s₁.eval x₁ - s₂.eval x₁) + (x₂ - x₁) * (s₁.eval x₃ - s₂.eval x₃) :=
    add_pos (mul_pos (sub_pos.mpr h23) (sub_pos.mpr h1)) (mul_pos (sub_pos.mpr h12) (sub_pos.mpr h3))
  rw [hid] at hpos; exact lt_asymm hpos (mul_neg_of_pos_of_neg (sub_pos.mpr (lt_trans h12 h23)) (sub_neg.mpr h2))
private theorem sublistStrictIdx {α : Type*} : ∀ {u l : List α}, u.Sublist l → ∃ idx : Fin u.length → Fin l.length, (∀ i
  j : Fin u.length, i.val < j.val → (idx i).val < (idx j).val) ∧ (∀ i : Fin u.length, l[(idx i).val] = u[i.val])
  | [], _, _ => ⟨fun i => Fin.elim0 i, fun i => Fin.elim0 i, fun i => Fin.elim0 i⟩
  | _ :: _, [], hsub => by simp at hsub
  | u, _ :: xs, hsub => by
      cases hsub with
      | cons _ hs =>
          obtain ⟨idx, hinc, hget⟩ := sublistStrictIdx hs; exact ⟨fun i => ⟨(idx i).val + 1, Nat.succ_lt_succ (idx
            i).isLt⟩, fun i j hij => Nat.succ_lt_succ (hinc i j hij), hget⟩
      | cons_cons _ hs =>
          obtain ⟨idx, hinc, hget⟩ := sublistStrictIdx hs
          refine ⟨fun i => match i with
            | ⟨0, _⟩ => ⟨0, Nat.zero_lt_succ _⟩
            | ⟨k + 1, hk⟩ => ⟨(idx ⟨k, Nat.lt_of_succ_lt_succ hk⟩).val + 1,
                Nat.succ_lt_succ (idx ⟨k, Nat.lt_of_succ_lt_succ hk⟩).isLt⟩, ?_, ?_⟩
          · intro ⟨i, hi⟩ ⟨j, hj⟩ hij; cases i with
            | zero => cases j with | zero => exact absurd hij (Nat.lt_irrefl _) | succ _ => exact Nat.zero_lt_succ _
            | succ i' => cases j with
                | zero => exact absurd hij (Nat.not_lt_zero _)
                | succ j' => exact Nat.succ_lt_succ (hinc ⟨i', _⟩ ⟨j', _⟩ (by simpa using hij))
          · intro ⟨i, hi⟩; cases i with | zero => rfl | succ i' => exact hget ⟨i', Nat.lt_of_succ_lt_succ hi⟩
private theorem witness_altWord_indices {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K] {segs : List
  (LineSeg K)} {pts : List K} {seq : List (Fin segs.length)} (hw : IsStrictLowerEnvWitness segs pts seq) {a b : Fin
  segs.length} {k : Nat} (hsub : (altWord a b k).Sublist seq) : ∃ idx : Fin k → Fin pts.length, (∀ i j : Fin k, i.val <
  j.val → pts[(idx i).val] < pts[(idx j).val]) ∧ (∀ i : Fin k, seq[(idx i).val]'(hw.hlen ▸ (idx i).isLt) = if i.val % 2
  = 0 then a else b) := by
  obtain ⟨idx0, hinc0, hget0⟩ := sublistStrictIdx hsub
  have haw : ∀ (r : Nat) (x y : Fin segs.length) (i : Nat) (hi : i < r),
      (altWord x y r)[i]'(by simp [hi]) = if i % 2 = 0 then x else y := by
    intro r; induction r with
    | zero => intro _ _ _ hi; omega
    | succ r ih =>
        intro x y i hi; cases i with
        | zero => simp [altWord]
        | succ i' =>
            simp only [altWord, List.getElem_cons_succ, ih y x i' (Nat.lt_of_succ_lt_succ hi)]
            by_cases h : i' % 2 = 0 <;> simp [h, show ((i' + 1) % 2 = 0) ↔ ¬ (i' % 2 = 0) by omega]
  refine ⟨fun i => ⟨(idx0 ⟨i.val, by simp [i.isLt]⟩).val,
      by rw [hw.hlen]; exact (idx0 ⟨i.val, by simp [i.isLt]⟩).isLt⟩,
    fun i j hij => chainLtGet pts hw.hinc _ _ (hinc0 _ _ hij) _, fun i => by
      simpa [haw k a b i.val i.isLt] using hget0 ⟨i.val, by simp [i.isLt]⟩⟩
private theorem witness_not_alt3 {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K] {segs : List (LineSeg K)}
  {pts : List K} {seq : List (Fin segs.length)} (hw : IsStrictLowerEnvWitness segs pts seq) {a b : Fin segs.length}
  (hab : a ≠ b) {t₁ t₂ t₃ : Fin pts.length} (h12 : pts[t₁.val] < pts[t₂.val]) (h23 : pts[t₂.val] < pts[t₃.val]) (hs1 :
  seq[t₁.val]'(hw.hlen ▸ t₁.isLt) = b) (hs2 : seq[t₂.val]'(hw.hlen ▸ t₂.isLt) = a) (hs3 : seq[t₃.val]'(hw.hlen ▸
  t₃.isLt) = b) (ha1 : (segs[a.val]).active pts[t₁.val]) (hb2 : (segs[b.val]).active pts[t₂.val]) (ha3 :
  (segs[a.val]).active pts[t₃.val]) : False :=
  linear_two_crossings_impossible segs[a.val] segs[b.val] h12 h23
    (by have := hw.hmin t₁.val t₁.isLt a (hs1 ▸ hab) ha1; simpa [hs1] using this)
    (by have := hw.hmin t₂.val t₂.isLt b (hs2 ▸ hab.symm) hb2; simpa [hs2] using this)
    (by have := hw.hmin t₃.val t₃.isLt a (hs3 ▸ hab) ha3; simpa [hs3] using this)
/-- **Order-3 Lower-Envelope Structural Lemma:** Every strict lower-envelope witness sequence `seq` of `n` line segments
over any linearly ordered field `K` is an order-3 Davenport–Schinzel sequence (`IsDSSeq 3 seq`). -/
theorem lower_envelope_segments_isDSSeq3 {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K] {segs : List
  (LineSeg K)} {pts : List K} {seq : List (Fin segs.length)} (hw : IsStrictLowerEnvWitness segs pts seq) : IsDSSeq 3
  seq := by
  refine ⟨hw.hadj, fun a b hab hsub => ?_⟩; obtain ⟨idx, hinc, hget⟩ := witness_altWord_indices hw hsub
  let t0 := idx ⟨0, by decide⟩; let t1 := idx ⟨1, by decide⟩; let t2 := idx ⟨2, by decide⟩; let t3 := idx ⟨3, by decide⟩
  let t4 := idx ⟨4, by decide⟩; have hx01 := hinc ⟨0, by decide⟩ ⟨1, by decide⟩ (by decide)
  have hx12 := hinc ⟨1, by decide⟩ ⟨2, by decide⟩ (by decide); have hx23 := hinc ⟨2, by decide⟩ ⟨3, by decide⟩
    (by decide); have hx34 := hinc ⟨3, by decide⟩ ⟨4, by decide⟩ (by decide); have hs0 : seq[t0.val]'(hw.hlen ▸ t0.isLt)
    = a := (by simpa [t0] using hget ⟨0, by decide⟩); have hs1 : seq[t1.val]'(hw.hlen ▸ t1.isLt) = b :=
    (by simpa [t1] using hget ⟨1, by decide⟩); have hs2 : seq[t2.val]'(hw.hlen ▸ t2.isLt) = a :=
    (by simpa [t2] using hget ⟨2, by decide⟩); have hs3 : seq[t3.val]'(hw.hlen ▸ t3.isLt) = b :=
    (by simpa [t3] using hget ⟨3, by decide⟩); have hs4 : seq[t4.val]'(hw.hlen ▸ t4.isLt) = a :=
    (by simpa [t4] using hget ⟨4, by decide⟩); have ha0 : (segs[a.val]).active pts[t0.val] :=
    (by simpa [hs0] using hw.hact t0.val t0.isLt); have hb1 : (segs[b.val]).active pts[t1.val] :=
    (by simpa [hs1] using hw.hact t1.val t1.isLt); have hb3 : (segs[b.val]).active pts[t3.val] :=
    (by simpa [hs3] using hw.hact t3.val t3.isLt); have ha4 : (segs[a.val]).active pts[t4.val] :=
    (by simpa [hs4] using hw.hact t4.val t4.isLt); exact witness_not_alt3 hw hab hx12 hx23 hs1 hs2 hs3 ⟨le_trans ha0.1
    hx01.le, le_trans (lt_trans hx12 (lt_trans hx23 hx34)).le ha4.2⟩ ⟨le_trans hb1.1 hx12.le, le_trans hx23.le hb3.2⟩
    ⟨le_trans ha0.1 (lt_trans hx01 (lt_trans hx12 hx23)).le, le_trans hx34.le ha4.2⟩
/-- **Upper Bound for Arbitrary Line Segments (`Hart–Sharir 1986`, `doi:10.1007/BF02579170`):** Every strict
lower-envelope witness of `n` line segments over `K` has length `≤ dsLambda 3 n ≤ 22 * n * invAck (2 * n)`. -/
theorem lower_envelope_segments_upper {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K] {segs : List
  (LineSeg K)} {pts : List K} {seq : List (Fin segs.length)} (hw : IsStrictLowerEnvWitness segs pts seq) : seq.length ≤
  dsLambda 3 segs.length ∧ seq.length ≤ 22 * segs.length * invAck (2 * segs.length) :=
  let hds := lower_envelope_segments_isDSSeq3 hw
  ⟨le_dsLambda_of_isDSSeq 3 segs.length seq hds, (hart_sharir_lambda3_upper segs.length).1 seq hds⟩
/-- **Upper Bound for Full Lines (Common Domain `[L, R]`):** If all segments share a common interval `[L, R]`, then
every strict lower-envelope witness is `IsDSSeq 1 seq` and has length `≤ segs.length`. -/
theorem lower_envelope_lines_upper {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K] {segs : List (LineSeg
  K)} {pts : List K} {seq : List (Fin segs.length)} (hw : IsStrictLowerEnvWitness segs pts seq) (hdom : ∃ L R : K, ∀ s ∈
  segs, s.xL = L ∧ s.xR = R) : IsDSSeq 1 seq ∧ seq.length ≤ segs.length := by
  rcases hdom with ⟨L, R, hLR⟩; have hds1 : IsDSSeq 1 seq := by
    refine ⟨hw.hadj, fun a b hab hsub => ?_⟩; obtain ⟨idx, hinc, hget⟩ := witness_altWord_indices hw hsub
    let t0 := idx ⟨0, by decide⟩; let t1 := idx ⟨1, by decide⟩; let t2 := idx ⟨2, by decide⟩
    have hs0 : seq[t0.val]'(hw.hlen ▸ t0.isLt) = a := (by simpa [t0] using hget ⟨0, by decide⟩)
    have hs1 : seq[t1.val]'(hw.hlen ▸ t1.isLt) = b := (by simpa [t1] using hget ⟨1, by decide⟩)
    have hs2 : seq[t2.val]'(hw.hlen ▸ t2.isLt) = a := (by simpa [t2] using hget ⟨2, by decide⟩)
    have ha0 : (segs[a.val]).active pts[t0.val] := (by simpa [hs0] using hw.hact t0.val t0.isLt); have hb1 :
      (segs[b.val]).active pts[t1.val] := (by simpa [hs1] using hw.hact t1.val t1.isLt); have ha2 : (segs[a.val]).active
      pts[t2.val] := (by simpa [hs2] using hw.hact t2.val t2.isLt); obtain ⟨haL, haR⟩ := hLR segs[a.val]
      (List.getElem_mem a.isLt); obtain ⟨hbL, hbR⟩ := hLR segs[b.val] (List.getElem_mem b.isLt); exact witness_not_alt3
      hw hab.symm (hinc ⟨0, by decide⟩ ⟨1, by decide⟩ (by decide)) (hinc ⟨1, by decide⟩ ⟨2, by decide⟩ (by decide)) hs0
      hs1 hs2 ⟨hbL.symm ▸ haL ▸ ha0.1, hbR.symm ▸ haR ▸ ha0.2⟩ ⟨haL.symm ▸ hbL ▸ hb1.1, haR.symm ▸ hbR ▸ hb1.2⟩
      ⟨hbL.symm ▸ haL ▸ ha2.1, hbR.symm ▸ haR ▸ ha2.2⟩
  exact ⟨hds1, by simpa [dsLambda_one_eq] using le_dsLambda_of_isDSSeq 1 segs.length seq hds1⟩
/-- **Upper Bound for Half-Lines / Rays (Shared Left or Right Endpoint):** If all segments share a common left endpoint
`xL = L` or a common right endpoint `xR = R`, then every strict lower-envelope witness is `IsDSSeq 2 seq` and has length
`≤ if segs.length = 0 then 0 else 2 * segs.length - 1`. -/
theorem lower_envelope_rays_upper {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K] {segs : List (LineSeg
  K)} {pts : List K} {seq : List (Fin segs.length)} (hw : IsStrictLowerEnvWitness segs pts seq) (hray : (∃ L : K, ∀ s ∈
  segs, s.xL = L) ∨ (∃ R : K, ∀ s ∈ segs, s.xR = R)) : IsDSSeq 2 seq ∧ seq.length ≤ if segs.length = 0 then 0 else 2 *
  segs.length - 1 := by
  have hds2 : IsDSSeq 2 seq := by
    refine ⟨hw.hadj, fun a b hab hsub => ?_⟩; obtain ⟨idx, hinc, hget⟩ := witness_altWord_indices hw hsub
    let t0 := idx ⟨0, by decide⟩; let t1 := idx ⟨1, by decide⟩; let t2 := idx ⟨2, by decide⟩
    let t3 := idx ⟨3, by decide⟩; have hx01 := hinc ⟨0, by decide⟩ ⟨1, by decide⟩ (by decide)
    have hx12 := hinc ⟨1, by decide⟩ ⟨2, by decide⟩ (by decide); have hx23 := hinc ⟨2, by decide⟩ ⟨3, by decide⟩
      (by decide); have hs0 : seq[t0.val]'(hw.hlen ▸ t0.isLt) = a := (by simpa [t0] using hget ⟨0, by decide⟩)
    have hs1 : seq[t1.val]'(hw.hlen ▸ t1.isLt) = b := (by simpa [t1] using hget ⟨1, by decide⟩); have hs2 :
      seq[t2.val]'(hw.hlen ▸ t2.isLt) = a := (by simpa [t2] using hget ⟨2, by decide⟩); have hs3 : seq[t3.val]'(hw.hlen
      ▸ t3.isLt) = b := (by simpa [t3] using hget ⟨3, by decide⟩); have ha0 : (segs[a.val]).active pts[t0.val] :=
      (by simpa [hs0] using hw.hact t0.val t0.isLt); have hb1 : (segs[b.val]).active pts[t1.val] :=
      (by simpa [hs1] using hw.hact t1.val t1.isLt); have ha2 : (segs[a.val]).active pts[t2.val] :=
      (by simpa [hs2] using hw.hact t2.val t2.isLt); have hb3 : (segs[b.val]).active pts[t3.val] :=
      (by simpa [hs3] using hw.hact t3.val t3.isLt); have ha1 : (segs[a.val]).active pts[t1.val] := ⟨le_trans ha0.1
      hx01.le, le_trans hx12.le ha2.2⟩; have hb2 : (segs[b.val]).active pts[t2.val] := ⟨le_trans hb1.1 hx12.le, le_trans
      hx23.le hb3.2⟩; rcases hray with ⟨L, hL⟩ | ⟨R, hR⟩
    · exact witness_not_alt3 hw hab.symm hx01 hx12 hs0 hs1 hs2 ⟨(hL _ (List.getElem_mem b.isLt)).symm ▸ hL _
        (List.getElem_mem a.isLt) ▸ ha0.1, le_trans (lt_trans hx01 (lt_trans hx12 hx23)).le hb3.2⟩ ha1 hb2
    · exact witness_not_alt3 hw hab hx12 hx23 hs1 hs2 hs3 ha1 hb2 ⟨le_trans ha0.1 (lt_trans hx01 (lt_trans hx12
        hx23)).le, (hR _ (List.getElem_mem a.isLt)).symm ▸ hR _ (List.getElem_mem b.isLt) ▸ hb3.2⟩
  exact ⟨hds2, by simpa [dsLambda_two_eq] using le_dsLambda_of_isDSSeq 2 segs.length seq hds2⟩
/-- Lifting any rational strict lower-envelope witness `(segs, pts, seq)` in `ℚ²` to `ℝ²` preserves
`IsStrictLowerEnvWitness` and exact piece count `seq.length`. -/
theorem liftReal_witness {segs : List (LineSeg ℚ)} {pts : List ℚ} {seq : List (Fin segs.length)} (hw :
  IsStrictLowerEnvWitness segs pts seq) : IsStrictLowerEnvWitness (segs.map LineSeg.liftReal) (pts.map (fun q : ℚ =>
  (q : ℝ))) (seq.map (Fin.cast (List.length_map _).symm)) where
  hlen := by simp [hw.hlen]
  hinc := chainMap (fun _ _ h => Rat.cast_lt.mpr h) hw.hinc
  hadj := chainMap (fun _ _ h e => h (Fin.ext (by simpa using congrArg Fin.val e))) hw.hadj
  hact := fun t ht => by
    simp only [List.getElem_map, Fin.val_cast]; exact (LineSeg.active_liftReal _ _).mpr (hw.hact t (by simpa using ht))
  hmin := fun t ht j hj hact_j => by
    have ht' : t < pts.length := (by simpa using ht); let j0 : Fin segs.length := ⟨j.val, by simpa using j.isLt⟩
    have hj0 : j0 ≠ seq[t]'(hw.hlen ▸ ht') := fun h => hj (Fin.ext (by simpa [j0] using congrArg Fin.val h)); simp
      only [List.getElem_map, Fin.val_cast] at hact_j ⊢; rw [LineSeg.eval_liftReal, LineSeg.eval_liftReal, Rat.cast_lt]
    exact hw.hmin t ht' j0 hj0 ((LineSeg.active_liftReal _ _).mp hact_j)
/-! ## Section 2: Concrete Geometric `decide` Witnesses in `ℤ² ↪ ℚ² ↪ ℝ²` -/
/-- An integer-coordinate line segment `(xL, xR, slope, intercept)` for kernel-decidable `decide` geometric envelope
witnesses, embedding canonically into `LineSeg ℚ` and `LineSeg ℝ`. -/
structure IntLineSeg where
  xL : Int
  xR : Int
  hx : xL < xR
  slope : Int
  intercept : Int
/-- Embed an integer-coordinate segment `IntLineSeg` into `LineSeg ℚ`. -/
def IntLineSeg.toRat (s : IntLineSeg) : LineSeg ℚ := ⟨s.xL, s.xR, Int.cast_lt.mpr s.hx, s.slope, s.intercept⟩
/-- Executable strict-increasing checker on integer lists. -/
def isStrictIncIntB : List Int → Bool
  | [] => true | [_] => true | x :: y :: xs => decide (x < y) && isStrictIncIntB (y :: xs)
/-- Soundness of `isStrictIncIntB` lifted to `ℚ`. -/
theorem isStrictIncIntB_sound : ∀ l : List Int, isStrictIncIntB l = true → (l.map (fun z : Int => (z : ℚ))).IsChain (· <
  ·)
  | [], _ => by simp
  | [_], _ => by simp
  | x :: y :: xs, h => by
      simp only [isStrictIncIntB, Bool.and_eq_true, decide_eq_true_eq] at h
      exact List.IsChain.cons_cons (Int.cast_lt.mpr h.1) (isStrictIncIntB_sound (y :: xs) h.2)
/-- Executable Boolean verifier for `IsStrictLowerEnvWitness` on integer-coordinate segments. -/
def isStrictLowerEnvWitnessIntB (segs : List IntLineSeg) (pts : List Int) (seq : List (Fin segs.length)) : Bool :=
  decide (pts.length = seq.length) && isStrictIncIntB pts && isAdjFreeB seq &&
  (List.finRange pts.length).all fun t => match seq[t.val]? with
    | none => false
    | some idx =>
        let s := segs[idx.val]; let x := pts[t.val]; decide (s.xL ≤ x) && decide (x ≤ s.xR) &&
        (List.finRange segs.length).all fun j => if j = idx then true else if decide ((segs[j.val]).xL ≤ x) && decide (x
          ≤ (segs[j.val]).xR) then decide (s.slope * x + s.intercept < (segs[j.val]).slope * x +
          (segs[j.val]).intercept) else true
/-- Soundness of `isStrictLowerEnvWitnessIntB` against `IsStrictLowerEnvWitness` over `ℚ`. -/
theorem isStrictLowerEnvWitnessIntB_sound (segs : List IntLineSeg) (pts : List Int) (seq : List (Fin segs.length)) (h :
  isStrictLowerEnvWitnessIntB segs pts seq = true) : IsStrictLowerEnvWitness (segs.map IntLineSeg.toRat) (pts.map (fun
  z : Int => (z : ℚ))) (seq.map (Fin.cast (List.length_map IntLineSeg.toRat).symm)) := by
  unfold isStrictLowerEnvWitnessIntB at h
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_finRange, true_implies] at h
  rcases h with ⟨⟨⟨hlen, hinc⟩, hadj⟩, hall⟩
  refine ⟨by simp [hlen], isStrictIncIntB_sound pts hinc, chainMap (fun _ _ h e =>
               h (Fin.ext (by simpa using congrArg Fin.val e))) ((isAdjFreeB_eq_true_iff seq).mp hadj), ?_, ?_⟩
  · intro t ht; have ht' : t < pts.length := (by simpa using ht); have h1 := hall ⟨t, ht'⟩
    rw [List.getElem?_eq_getElem (hlen ▸ ht')] at h1; simp only [Bool.and_eq_true, decide_eq_true_eq] at h1
    simp only [List.getElem_map, Fin.val_cast, LineSeg.active, IntLineSeg.toRat]
    exact ⟨Int.cast_le.mpr h1.1.1, Int.cast_le.mpr h1.1.2⟩
  · intro t ht j hj hact_j; have ht' : t < pts.length := (by simpa using ht)
    let j0 : Fin segs.length := ⟨j.val, by simpa using j.isLt⟩
    have hj0 : j0 ≠ seq[t]'(hlen ▸ ht') := fun he => hj (Fin.ext (by simpa [j0] using congrArg Fin.val he))
    have h1 := hall ⟨t, ht'⟩; rw [List.getElem?_eq_getElem (hlen ▸ ht')] at h1
    simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_finRange, true_implies] at h1; have h2 :=
      h1.2 j0; simp only [List.getElem_map, LineSeg.active, IntLineSeg.toRat] at hact_j; have hL : (segs[j0.val]).xL ≤
      pts[t] := Int.cast_le.mp hact_j.1; have hR : pts[t] ≤ (segs[j0.val]).xR := Int.cast_le.mp hact_j.2; simp
      only [hj0, ↓reduceIte, hL, hR, and_self, decide_eq_true_eq] at h2; simp only [List.getElem_map, Fin.val_cast,
      LineSeg.eval, IntLineSeg.toRat]; simpa [Int.cast_add, Int.cast_mul] using (Int.cast_lt (R := ℚ)).mpr h2
/-- Kernel-checked `decide` geometric witnesses in `ℤ² ↪ ℚ²`: 1. `2` line segments realizing `4 > 2 * 2 - 1 = 3`
lower-envelope pieces (`[0, 1, 0, 1]`). 2. `3` line segments realizing `7 > 2 * 3 - 1 = 5` lower-envelope pieces (`[0,
1, 2, 1, 0, 1, 2]`). -/
theorem lower_envelope_decide_witnesses :
    (let segs2 : List IntLineSeg := [⟨0, 6, by decide, 0, 0⟩, ⟨2, 10, by decide, 1, -4⟩]
     let pts2 : List Int := [1, 3, 5, 8]
     let seq2 : List (Fin segs2.length) := [⟨0, by decide⟩, ⟨1, by decide⟩, ⟨0, by decide⟩, ⟨1, by decide⟩]
     isStrictLowerEnvWitnessIntB segs2 pts2 seq2 = true ∧ seq2.length = 4) ∧
    (let segs3 : List IntLineSeg := [⟨0, 12, by decide, 0, 0⟩, ⟨2, 16, by decide, 1, -10⟩, ⟨4, 20, by decide, 3, -20⟩]
     let pts3 : List Int := [1, 3, 4, 8, 11, 14, 18]; let seq3 : List (Fin segs3.length) :=
       [⟨0, by decide⟩, ⟨1, by decide⟩, ⟨2, by decide⟩, ⟨1, by decide⟩, ⟨0, by decide⟩, ⟨1, by decide⟩, ⟨2, by decide⟩]
     isStrictLowerEnvWitnessIntB segs3 pts3 seq3 = true ∧ seq3.length = 7) := by decide
/-- Real `ℝ²` corollary of `lower_envelope_decide_witnesses`: `3` line segments in `ℝ²` realize a strict lower envelope
of `7 > 2 * 3 - 1` pieces (strictly separating segments from rays). -/
theorem lower_envelope_3seg_7piece_real : ∃ (segs : List (LineSeg ℝ)) (pts : List ℝ) (seq : List (Fin segs.length)),
  segs.length = 3 ∧ IsStrictLowerEnvWitness segs pts seq ∧ seq.length = 7 := by
  let segs3 : List IntLineSeg := [⟨0, 12, by decide, 0, 0⟩, ⟨2, 16, by decide, 1, -10⟩, ⟨4, 20, by decide, 3, -20⟩]
  let pts3 : List Int := [1, 3, 4, 8, 11, 14, 18]; let seq3 : List (Fin segs3.length) :=
    [⟨0, by decide⟩, ⟨1, by decide⟩, ⟨2, by decide⟩, ⟨1, by decide⟩, ⟨0, by decide⟩, ⟨1, by decide⟩, ⟨2, by decide⟩]
  exact ⟨(segs3.map IntLineSeg.toRat).map LineSeg.liftReal,
    (pts3.map (fun z : Int => (z : ℚ))).map (fun q : ℚ => (q : ℝ)),
    (seq3.map (Fin.cast (List.length_map IntLineSeg.toRat).symm)).map
      (Fin.cast (List.length_map LineSeg.liftReal).symm),
    rfl, liftReal_witness (isStrictLowerEnvWitnessIntB_sound segs3 pts3 seq3 lower_envelope_decide_witnesses.2.1), rfl⟩
/-! ## Section 3: Wiernik–Sharir (1988) `Ω(n α(n))` Lower Bound in `ℚ²` and `ℝ²` -/
noncomputable section Sec3Internal
open List
private abbrev mlL := @mul_lt_mul_of_pos_left
private abbrev mlR := @mul_lt_mul_of_pos_right
private abbrev mleL := @mul_le_mul_of_nonneg_left
private abbrev mleR := @mul_le_mul_of_nonneg_right
private abbrev cfv {n : Nat} {a b : Fin n} (h : a = b) := congrArg Fin.val h
private abbrev vne {n : Nat} {a b : Fin n} (h : a ≠ b) := Fin.val_ne_of_ne h
private abbrev lss := @Nat.lt_succ_self
private abbrev ltri := @Nat.lt_trichotomy
private abbrev lgt := @Nat.lt_or_gt_of_ne
private def mZ (xL xR : ℚ) (hx : xL < xR) (m : ℚ) : LineSeg ℚ := ⟨xL, xR, hx, m, -m * xL⟩
private theorem mkZeroSeg_eval (xL xR : ℚ) (hx : xL < xR) (m x : ℚ) : (mZ xL xR hx m).eval x = m * (x - xL) := by
  simp only [mZ, LineSeg.eval]; ring
private theorem LineSeg.eval_eq_of_zero {K : Type*} [Field K] [LinearOrder K] (s : LineSeg K) (hz : s.eval s.xL = 0)
  (x : K) : s.eval x = s.slope * (x - s.xL) := by
  simp only [LineSeg.eval] at hz ⊢; rw [eq_neg_of_add_eq_zero_right hz]; ring
private def ax (a b x : ℚ) : ℚ := a + (b - a) * x
private def subI (F J : ℚ × ℚ) : ℚ × ℚ := (ax F.1 F.2 J.1, ax F.1 F.2 J.2)
private theorem axLt {a b x y : ℚ} (hab : a < b) : ax a b x < ax a b y ↔ x < y := by
  simp only [ax, add_lt_add_iff_left, mul_lt_mul_iff_right₀ (sub_pos.mpr hab)]
private theorem axLe {a b x y : ℚ} (hab : a < b) : ax a b x ≤ ax a b y ↔ x ≤ y := by
  simp only [ax, add_le_add_iff_left, mul_le_mul_iff_right₀ (sub_pos.mpr hab)]
private theorem axOpen {a b x : ℚ} (hab : a < b) (hx0 : 0 < x) (hx1 : x < 1) : a < ax a b x ∧ ax a b x < b := by
  simp only [ax]; constructor <;> nlinarith
private theorem axSub (a b x y : ℚ) : ax a b x - ax a b y = (b - a) * (x - y) := by simp only [ax]; ring
private theorem axComp (a b u v z : ℚ) : ax a b (ax u v z) = ax (ax a b u) (ax a b v) z := by simp only [ax]; ring
private def LineSeg.mapX (s : LineSeg ℚ) (a b : ℚ) (hab : a < b) : LineSeg ℚ :=
  ⟨ax a b s.xL, ax a b s.xR, (axLt hab).mpr s.hx, s.slope, -s.slope * ax a b s.xL⟩
private theorem LineSeg.mapX_xL (s : LineSeg ℚ) (a b : ℚ) (hab : a < b) : (s.mapX a b hab).xL = ax a b s.xL := rfl
private theorem LineSeg.mapX_xR (s : LineSeg ℚ) (a b : ℚ) (hab : a < b) : (s.mapX a b hab).xR = ax a b s.xR := rfl
private theorem LineSeg.mapX_slope (s : LineSeg ℚ) (a b : ℚ) (hab : a < b) : (s.mapX a b hab).slope = s.slope := rfl
private theorem LineSeg.mapX_zero (s : LineSeg ℚ) (a b : ℚ) (hab : a < b) :
    (s.mapX a b hab).eval (s.mapX a b hab).xL = 0 := by simp only [LineSeg.eval, LineSeg.mapX]; ring
private theorem LineSeg.mapX_active_iff (s : LineSeg ℚ) {a b : ℚ} (hab : a < b) (x : ℚ) : (s.mapX a b hab).active (ax a
  b x) ↔ s.active x := by simp only [LineSeg.active, LineSeg.mapX, axLe hab]
private theorem LineSeg.mapX_eval (s : LineSeg ℚ) {a b : ℚ} (hab : a < b) (hz : s.eval s.xL = 0) (x : ℚ) : (s.mapX a b
  hab).eval (ax a b x) = (b - a) * s.eval x := by
  rw [LineSeg.eval_eq_of_zero s hz x]; simp only [LineSeg.eval, LineSeg.mapX, ax]; ring
private def LineSeg.scaleY (s : LineSeg ℚ) (c : ℚ) : LineSeg ℚ := ⟨s.xL, s.xR, s.hx, c * s.slope, c * s.intercept⟩
private theorem LineSeg.scaleY_xL (s : LineSeg ℚ) (c : ℚ) : (s.scaleY c).xL = s.xL := rfl
private theorem LineSeg.scaleY_xR (s : LineSeg ℚ) (c : ℚ) : (s.scaleY c).xR = s.xR := rfl
private theorem LineSeg.scaleY_slope (s : LineSeg ℚ) (c : ℚ) : (s.scaleY c).slope = c * s.slope := rfl
attribute [local simp] mkZeroSeg_eval LineSeg.mapX_xL LineSeg.mapX_xR LineSeg.mapX_slope
  LineSeg.scaleY_xL LineSeg.scaleY_xR LineSeg.scaleY_slope
private theorem LineSeg.scaleY_eval (s : LineSeg ℚ) (c x : ℚ) : (s.scaleY c).eval x = c * s.eval x := by
  simp only [LineSeg.eval, LineSeg.scaleY]; ring
private theorem LineSeg.scaleY_active_iff (s : LineSeg ℚ) (c x : ℚ) : (s.scaleY c).active x ↔ s.active x := Iff.rfl
private theorem LineSeg.scaleY_zero (s : LineSeg ℚ) (c : ℚ) (hz : s.eval s.xL = 0) : (s.scaleY c).eval s.xL = 0 := by
  rw [LineSeg.scaleY_eval, hz, mul_zero]
private structure VT (m : Nat) (I : Fin m → ℚ × ℚ) : Prop where
  hord : ∀ d : Fin m, (I d).1 < (I d).2
  hbnd : ∀ d : Fin m, 0 < (I d).1 ∧ (I d).2 < 1
  hsep : ∀ d₁ d₂ : Fin m, d₁.val < d₂.val → (I d₁).2 < (I d₂).1
private def vtGap : ∀ (m : Nat), (Fin m → ℚ × ℚ) → ℚ
  | 0, _ => 1 | 1, I => min (I ⟨0, by decide⟩).1 (1 - (I ⟨0, by decide⟩).2)
  | m + 2, I => min (vtGap (m + 1) (fun d => I ⟨d.val, by omega⟩))
      ((I ⟨m + 1, by omega⟩).1 - (I ⟨m, by omega⟩).2)
private theorem vtGapPos : ∀ (m : Nat) (I : Fin m → ℚ × ℚ), VT m I → 0 < vtGap m I
  | 0, _, _ => by simp [vtGap]
  | 1, I, hI => by simp only [vtGap, lt_min_iff, sub_pos]; exact hI.hbnd ⟨0, by decide⟩
  | m + 2, I, hI => by
      simp only [vtGap, lt_min_iff, sub_pos]; exact ⟨vtGapPos (m + 1) _ ⟨fun d => hI.hord _, fun d => hI.hbnd _, fun _ _
        h => hI.hsep _ _ h⟩, hI.hsep ⟨m, by omega⟩ ⟨m + 1, by omega⟩ (lss m)⟩
private theorem vtGapSep : ∀ (m : Nat) (I : Fin m → ℚ × ℚ), VT m I → ∀ d₁ d₂ : Fin m, d₁.val < d₂.val → vtGap m I ≤ (I
  d₂).1 - (I d₁).2
  | 0, _, _, d₁, _, _ => Fin.elim0 d₁
  | 1, _, _, _, _, h => by omega
  | m + 2, I, hI, d₁, d₂, h12 => by
      simp only [vtGap]; by_cases hd2 : d₂.val = m + 1
      · have hle_m : (I d₁).2 ≤ (I ⟨m, by omega⟩).2 := by
          by_cases hd1 : d₁.val = m; · rw [show d₁ = ⟨m, by omega⟩ from Fin.ext hd1]
          · exact (lt_trans (hI.hsep d₁ ⟨m, by omega⟩ (by dsimp; omega)) (hI.hord ⟨m, by omega⟩)).le
        rw [show d₂ = ⟨m + 1, by omega⟩ from Fin.ext hd2]; exact le_trans (min_le_right _ _) (by linarith)
      · exact le_trans (min_le_left _ _) (vtGapSep (m + 1) _
          ⟨fun d => hI.hord _, fun d => hI.hbnd _, fun _ _ h => hI.hsep _ _ h⟩ ⟨d₁.val, by omega⟩ ⟨d₂.val,
            by omega⟩ h12)
private def wsTpl2 : Fin 2 → ℚ × ℚ
  | ⟨0, _⟩ => (1 / 8, 3 / 8) | ⟨1, _⟩ => (5 / 8, 7 / 8)
private theorem wsTpl2Ok : VT 2 wsTpl2 :=
  ⟨fun ⟨d, hd⟩ => by match d, hd with | 0, _ | 1, _ => simp only [wsTpl2]; linarith,
   fun ⟨d, hd⟩ => by match d, hd with | 0, _ | 1, _ => simp only [wsTpl2]; constructor <;> linarith,
   fun ⟨d₁, h1⟩ ⟨d₂, h2⟩ h => by
     dsimp only at h; match d₁, h1, d₂, h2 with
     | 0, _, 1, _ => simp only [wsTpl2]; linarith
     | 0, _, 0, _ | 1, _, 0, _ | 1, _, 1, _ => omega⟩
private def wF : Nat → Nat → Nat
  | 0, _ | 1, _ => 1 | 2, _ => 2 | _ + 3, 0 => 1 | k + 3, 1 => 2 * wF (k + 2) 2
  | k + 3, m + 2 => let α := wF (k + 3) (m + 1); α * wF (k + 2) α
private def wE : Nat → Nat → Nat
  | 0, _ | 1, _ => 0 | 2, m => 2 * (m - 1) | _ + 3, 0 => 0 | k + 3, 1 => wE (k + 2) 2
  | k + 3, m + 2 =>
      let α := wF (k + 3) (m + 1); let β := wF (k + 2) α
      wE (k + 2) α + β * wE (k + 3) (m + 1) + α * β
private theorem wF_ge : ∀ (k : Nat), 2 ≤ k → ∀ (m : Nat), 1 ≤ m → 1 ≤ wF k m ∧ (3 ≤ k → 2 * (k - 1) ≤ wF k m) := by
  intro k; induction k using Nat.strongRecOn with
  | ind k ihk =>
      intro hk m; induction m using Nat.strongRecOn with
      | ind m ihm =>
          intro hm; match k, hk, m, hm with
          | 2, _, _, _ => exact ⟨by simp [wF], fun h3 => by omega⟩
          | k' + 3, _, 1, _ =>
              rcases k' with _ | k''; · simp [wF]
              · have h2 := (ihk (k'' + 3) (by omega) (by omega) 2 (by decide)).2 (by omega); have hdef : wF (k'' + 1 +
                  3) 1 = 2 * wF (k'' + 3) 2 := (by simp only [wF]); rw [hdef]; exact ⟨by omega, fun _ => by omega⟩
          | k' + 3, _, m' + 2, _ =>
              simp only [wF]; have ih1 := ihm (m' + 1) (by omega) (by omega); have ih2 := ihk (k' + 2) (by omega)
                (by omega) (wF (k' + 3) (m' + 1)) ih1.1; have hp := Nat.le_mul_of_pos_right (wF (k' + 3) (m' + 1))
                ih2.1; refine ⟨Nat.le_trans ih1.1 hp, fun _ => ?_⟩; rcases k' with _ | k''
              · have hb : 4 ≤ wF 3 (m' + 1) := by
                  cases m' with
                  | zero => simp [wF] | succ m'' => exact (ihm (m'' + 2) (by omega) (by omega)).2 (by decide)
                have h2 : wF 2 (wF 3 (m' + 1)) = 2 := (by simp [wF]); nlinarith
              · exact Nat.le_trans (ih1.2 (by omega)) hp
private structure WSC (k m : Nat) (I : Fin m → ℚ × ℚ) (ρ K : ℚ) where
  segs : List (LineSeg ℚ)
  pts : List ℚ
  seq : List (Fin segs.length)
  fans : Fin (wF k m) → ℚ × ℚ
  fanSeg : Fin (wF k m) → Fin m → Fin segs.length
  margins : Fin (wF k m) → ℚ
  hseg_len : segs.length = m * wF k m
  hpts_len : pts.length = m * wF k m + wE k m
  hw : IsStrictLowerEnvWitness segs pts seq
  hseg_prop : ∀ s ∈ segs, 0 < s.xL ∧ s.xR < 1 ∧ 1 ≤ s.slope ∧ s.slope ≤ 1 + ρ ∧ s.eval s.xL = 0
  hxL_inj : ∀ i j : Fin segs.length, segs[i.val].xL = segs[j.val].xL → i = j
  hfans_valid : VT (wF k m) fans
  hfanSeg_inj : ∀ l₁ l₂ d₁ d₂, fanSeg l₁ d₁ = fanSeg l₂ d₂ → l₁ = l₂ ∧ d₁ = d₂
  hfanSeg_surj : ∀ j : Fin segs.length, ∃ l d, fanSeg l d = j
  hfanSeg_loc : ∀ l d, let s := segs[(fanSeg l d).val]; let sub := subI (fans l) (I d)
    sub.1 < s.xL ∧ s.xL < sub.2 ∧ (fans l).2 < s.xR
  hwit_fans : (∀ l d, ∃ (t : Nat) (ht : t < pts.length), pts[t] = segs[(fanSeg l d).val].xL ∧ seq[t]'(hw.hlen ▸ ht) =
    fanSeg l d) ∧ (∀ (t : Nat) (ht : t < pts.length) (l : Fin (wF k m)), (fans l).1 ≤ pts[t] → pts[t] ≤ (fans l).2 →
    ∃ d : Fin m, pts[t] = segs[(fanSeg l d).val].xL)
  hmargins : ∀ l : Fin (wF k m), ∀ hm1 : 0 < m, let a_l := (fans l).1
    let b_l := (fans l).2; let c_l := margins l
    let s_last := segs[(fanSeg l ⟨m - 1, Nat.sub_lt hm1 Nat.zero_lt_one⟩).val]
    b_l < c_l ∧ c_l < 1 ∧ (∀ l' : Fin (wF k m), l.val < l'.val → c_l < (fans l').1) ∧
    (∀ d : Fin m, c_l < segs[(fanSeg l d).val].xR) ∧ K * (b_l - a_l) < c_l - b_l ∧ (∀ x ∈ pts, b_l < x → c_l < x) ∧
    (∀ x : ℚ, s_last.xL ≤ x → x ≤ c_l → ∀ j : Fin segs.length,
      j ≠ fanSeg l ⟨m - 1, Nat.sub_lt hm1 Nat.zero_lt_one⟩ → segs[j.val].active x → s_last.eval x < segs[j.val].eval x)
  hspan : ∀ (t : Nat) (ht : t < pts.length), (∀ l : Fin (wF k m), ¬ ((fans l).1 ≤ pts[t] ∧ pts[t] ≤ (fans l).2)) →
    ∀ l : Fin (wF k m), (fans l).2 < pts[t] →
    let s_win := segs[(seq[t]'(hw.hlen ▸ ht)).val]
    K * ((fans l).2 - s_win.xL) < pts[t] - s_win.xL
  fanW : ℚ
  hfanW_pos : 0 < fanW
  hfanW : ∀ l : Fin (wF k m), (fans l).2 - (fans l).1 = fanW
private structure WSF (m : Nat) (I : Fin m → ℚ × ℚ) (ρ K : ℚ) where
  segs : List (LineSeg ℚ)
  pts : List ℚ
  seq : List (Fin segs.length)
  fan : ℚ × ℚ
  hseg_len : segs.length = m
  hpts_len : pts.length = m + (m - 1)
  hw : IsStrictLowerEnvWitness segs pts seq
  hseg_prop : ∀ s ∈ segs, 0 < s.xL ∧ s.xR < 1 ∧ 1 ≤ s.slope ∧ s.slope ≤ 1 + ρ ∧ s.eval s.xL = 0
  hxL_inj : ∀ i j : Fin segs.length, segs[i.val].xL = segs[j.val].xL → i = j
  hfan_sub : 0 < fan.1 ∧ fan.1 < fan.2 ∧ fan.2 < 1
  hfan_loc : ∀ d : Fin m, let s := segs[d.val]'(hseg_len.symm ▸ d.isLt); let sub := subI fan (I d)
    sub.1 < s.xL ∧ s.xL < sub.2 ∧ fan.2 < s.xR
  hwit_fans : (∀ d : Fin m, ∃ (t : Nat) (ht : t < pts.length), pts[t] = (segs[d.val]'(hseg_len.symm ▸ d.isLt)).xL ∧
    (seq[t]'(hw.hlen ▸ ht)).val = d.val) ∧ (∀ (t : Nat) (ht : t < pts.length), fan.1 ≤ pts[t] → pts[t] ≤ fan.2 → ∃ d :
    Fin m, pts[t] = (segs[d.val]'(hseg_len.symm ▸ d.isLt)).xL)
  hmargins : ∀ hm1 : 0 < m, let s_last := segs[m - 1]'(hseg_len.symm ▸ Nat.sub_lt hm1 Nat.zero_lt_one)
    fan.2 < 1 / 2 ∧ (∀ d : Fin m, 1 / 2 < (segs[d.val]'(hseg_len.symm ▸ d.isLt)).xR) ∧
    K * (fan.2 - fan.1) < 1 / 2 - fan.2 ∧ (∀ x ∈ pts, fan.2 < x → 1 / 2 < x) ∧
    (∀ x : ℚ, s_last.xL ≤ x → x ≤ 1 / 2 → ∀ j : Fin segs.length, j.val ≠ m - 1 →
      segs[j.val].active x → s_last.eval x < segs[j.val].eval x)
  hspan : ∀ (t : Nat) (ht : t < pts.length), ¬ (fan.1 ≤ pts[t] ∧ pts[t] ≤ fan.2) → fan.2 < pts[t] →
    let s_win := segs[(seq[t]'(hw.hlen ▸ ht)).val]
    K * (fan.2 - s_win.xL) < pts[t] - s_win.xL
private theorem chainLtFin {K : Type*} [LinearOrder K] (n : Nat) (f : Fin n → K) (hf : ∀ (i : Nat) (hi : i + 1 < n), f
  ⟨i, Nat.lt_of_succ_lt hi⟩ < f ⟨i + 1, hi⟩) : ((finRange n).map f).IsChain (· < ·) := by
  rw [isChain_iff_getElem]; intro i hi; simp only [length_map, length_finRange] at hi; simpa using hf i hi
private theorem map_finRange_head? {α : Type*} (n : Nat) (hn : 0 < n) (f : Fin n → α) : ((finRange n).map f).head? =
  some (f ⟨0, hn⟩) := by rw [List.head?_eq_some_head (by simp; omega), List.head_eq_getElem]; simp
private theorem map_finRange_getLast? {α : Type*} (n : Nat) (hn : 0 < n) (f : Fin n → α) : ((finRange n).map f).getLast?
  = some (f ⟨n - 1, Nat.sub_lt hn Nat.zero_lt_one⟩) := by
  rw [List.getLast?_eq_some_getLast (by simp; omega), List.getLast_eq_getElem]; simp
open LineSeg
section WSSF
private def sfDel (m : Nat) (ρ K : ℚ) : ℚ := min (1 / (16 * K)) (ρ / (16 * ((m : ℚ) + 1)))
private theorem sfDelProps (m : Nat) {ρ K : ℚ} (hρ : 0 < ρ) (hK : 1 ≤ K) :
    let δ := sfDel m ρ K
    0 < δ ∧ δ ≤ 1 / 16 ∧ 16 * K * δ ≤ 1 ∧ 16 * ((m : ℚ) + 1) * δ ≤ ρ := by
  dsimp only [sfDel]; have hm1 : (0 : ℚ) < (m : ℚ) + 1 := (by exact_mod_cast Nat.succ_pos m)
  have hKp : (0 : ℚ) < K := (by linarith)
  refine ⟨lt_min (by positivity) (by positivity),
    le_trans (min_le_left _ _) (div_le_div_of_nonneg_left (by linarith) (by linarith) (by nlinarith)),
    by have h1 : min (1 / (16 * K)) (ρ / (16 * ((m : ℚ) + 1))) ≤ 1 / (16 * K) := min_le_left _ _
       have h2 := mleL h1 (by positivity : 0 ≤ 16 * K); rwa [mul_div_cancel₀ _ (by positivity)] at h2,
    by have h1 : min (1 / (16 * K)) (ρ / (16 * ((m : ℚ) + 1))) ≤ ρ / (16 * ((m : ℚ) + 1)) := min_le_right _ _
       have h2 := mleL h1 (by positivity : 0 ≤ 16 * ((m : ℚ) + 1))
       rwa [mul_div_cancel₀ _ (by positivity)] at h2⟩
private def sfX {m : Nat} (I : Fin m → ℚ × ℚ) (δ : ℚ) (d : Fin m) : ℚ :=
  ax (1 / 4) (1 / 4 + δ) (((I d).1 + (I d).2) / 2)
private def sfCr (m d : Nat) : ℚ := 1 / 2 + ((m : ℚ) - (d : ℚ)) / (4 * ((m : ℚ) + 1))
private def sfSl {m : Nat} (I : Fin m → ℚ × ℚ) (δ : ℚ) : Nat → ℚ :=
  Nat.rec 1 fun d prev => let x0 := if h : d < m then sfX I δ ⟨d, h⟩ else 1 / 4 + δ
    let x1 := if h : d + 1 < m then sfX I δ ⟨d + 1, h⟩ else 1 / 4 + δ
    prev * ((sfCr m (d + 1) - x0) / (sfCr m (d + 1) - x1))
private theorem sfXProps {m : Nat} {I : Fin m → ℚ × ℚ} (hI : VT m I) {δ : ℚ} (hδ : 0 < δ) (h16 : δ ≤ 1 / 16) : (∀ d :
  Fin m, (subI (1 / 4, 1 / 4 + δ) (I d)).1 < sfX I δ d ∧ sfX I δ d < (subI (1 / 4, 1 / 4 + δ) (I d)).2) ∧ (∀ d : Fin m,
  1 / 4 < sfX I δ d ∧ sfX I δ d < 1 / 4 + δ ∧ 1 / 4 + δ ≤ 5 / 16) ∧ (∀ d₁ d₂ : Fin m, d₁.val < d₂.val → sfX I δ d₁ < sfX
  I δ d₂) := by
  have hab : (1 / 4 : ℚ) < 1 / 4 + δ := (by linarith)
  refine ⟨fun d => by have := hI.hord d; simp only [subI, sfX, axLt hab]; constructor <;> linarith,
    fun d => by
      obtain ⟨h1, h2⟩ := hI.hbnd d; have := hI.hord d
      have hm := axOpen hab (by linarith : (0 : ℚ) < ((I d).1 + (I d).2) / 2) (by linarith)
      exact ⟨hm.1, hm.2, by linarith⟩,
    fun d₁ d₂ h12 => (axLt hab).mpr (by linarith [hI.hsep d₁ d₂ h12, hI.hord d₁, hI.hord d₂])⟩
private theorem sfCrProps (m : Nat) : (∀ d : Nat, 1 ≤ d → d < m → 1 / 2 < sfCr m d ∧ sfCr m d < 3 / 4) ∧ (∀ d₁ d₂ : Nat,
  d₁ < d₂ → sfCr m d₂ < sfCr m d₁) := by
  refine ⟨fun d _ hdm => ?_, fun d₁ d₂ h12 => ?_⟩
  · have hdq : (d : ℚ) < (m : ℚ) := (by exact_mod_cast hdm)
    have hdiv : ((m : ℚ) - d) / (4 * ((m : ℚ) + 1)) < 1 / 4 :=
      (by rw [div_lt_div_iff₀ (by positivity) (by linarith)]; linarith)
    exact ⟨by simp only [sfCr]; linarith [show (0 : ℚ) < ((m : ℚ) - d) / (4 * ((m : ℚ) + 1)) by positivity],
      by simp only [sfCr]; linarith⟩
  · have h12q : (d₁ : ℚ) < (d₂ : ℚ) := (by exact_mod_cast h12); simp only [sfCr, add_lt_add_iff_left]
    exact div_lt_div_of_pos_right (by linarith) (by positivity)
private theorem sfSlStep {m : Nat} (I : Fin m → ℚ × ℚ) (δ : ℚ) {d : Nat} (hd : d + 1 < m) : sfSl I δ (d + 1) = sfSl I δ
  d * ((sfCr m (d + 1) - sfX I δ ⟨d, Nat.lt_of_succ_lt hd⟩) / (sfCr m (d + 1) - sfX I δ ⟨d + 1, hd⟩)) := by
  change sfSl I δ d * _ = _; simp only [show d < m by omega, hd, ↓reduceDIte]
private theorem sfSlopeBnd {m : Nat} {I : Fin m → ℚ × ℚ} (hI : VT m I)
    {ρ K : ℚ} (hρ : 0 < ρ) (hρ1 : ρ ≤ 1) (hK : 1 ≤ K) :
    let δ := sfDel m ρ K
    ∀ d : Nat, d < m → 1 ≤ sfSl I δ d ∧ sfSl I δ d ≤ 1 + (d : ℚ) * (ρ / ((m : ℚ) + 1)) ∧
      (∀ _ : d + 1 < m, sfSl I δ d < sfSl I δ (d + 1)) := by
  intro δ d; obtain ⟨hδ, h16, _, h16mδ⟩ := sfDelProps m hρ hK; obtain ⟨_, hab, hmono⟩ := sfXProps hI hδ h16
  have hcb := (sfCrProps m).1; have hm1 : (0 : ℚ) < (m : ℚ) + 1 := (by exact_mod_cast Nat.succ_pos m)
  have hstep_gt : ∀ {k : Nat} (hk : k + 1 < m), 1 ≤ sfSl I δ k → sfSl I δ k < sfSl I δ (k + 1) := by
    intro k hk h1k; rw [sfSlStep I δ hk]; have hlt : 1 < (sfCr m (k + 1) - sfX I δ ⟨k, by omega⟩) / (sfCr m (k + 1) -
      sfX I δ ⟨k + 1, hk⟩) := (one_lt_div
      (by linarith [(hab ⟨k + 1, hk⟩).2.1, (hab ⟨k + 1, hk⟩).2.2, (hcb (k + 1) (by omega) hk).1])).mpr
      (by linarith [hmono ⟨k, by omega⟩ ⟨k + 1, hk⟩ (lss k)]); nlinarith
  induction d with
  | zero => intro _; exact ⟨le_refl 1, by simp [sfSl], fun hd1 => hstep_gt hd1 (le_refl 1)⟩
  | succ d ih =>
      intro hdm; obtain ⟨h1p, hupp, _⟩ := ih (by omega); have h1c : 1 ≤ sfSl I δ (d + 1) := le_trans h1p (hstep_gt hdm
        h1p).le; have hden : 0 < sfCr m (d + 1) - sfX I δ ⟨d + 1, hdm⟩ :=
        (by linarith [(hab ⟨d + 1, hdm⟩).2.1, (hab ⟨d + 1, hdm⟩).2.2, (hcb (d + 1) (by omega) hdm).1])
      have hrat : (sfCr m (d + 1) - sfX I δ ⟨d, by omega⟩) /
          (sfCr m (d + 1) - sfX I δ ⟨d + 1, hdm⟩) ≤ 1 + ρ / (2 * ((m : ℚ) + 1)) := by
        have hsub : (sfCr m (d + 1) - sfX I δ ⟨d, by omega⟩) / (sfCr m (d + 1) - sfX I δ ⟨d + 1, hdm⟩) = 1 + (sfX I δ ⟨d
          + 1, hdm⟩ - sfX I δ ⟨d, by omega⟩) / (sfCr m (d + 1) - sfX I δ ⟨d + 1, hdm⟩) :=
          (by symm; rw [eq_div_iff hden.ne', one_add_mul, div_mul_cancel₀ _ hden.ne']; ring)
        rw [hsub]; have hf : (sfX I δ ⟨d + 1, hdm⟩ - sfX I δ ⟨d, by omega⟩) /
            (sfCr m (d + 1) - sfX I δ ⟨d + 1, hdm⟩) ≤ 8 * δ := by
          rw [div_le_iff₀ hden]; nlinarith [(hab ⟨d, by omega⟩).1, (hab ⟨d + 1, hdm⟩).2.1, (hab ⟨d + 1, hdm⟩).2.2,
            (hcb (d + 1) (by omega) hdm).1]
        have h8 : 8 * δ ≤ ρ / (2 * ((m : ℚ) + 1)) := (by rw [le_div_iff₀ (by positivity)]; linarith); linarith
      have hle2 : sfSl I δ d ≤ 2 := by
        have hdiv : (d : ℚ) / ((m : ℚ) + 1) ≤ 1 := (div_le_one hm1).mpr (by exact_mod_cast (by omega : d ≤ m + 1))
        have hmul : (d : ℚ) * (ρ / ((m : ℚ) + 1)) ≤ 1 := by
          rw [show (d : ℚ) * (ρ / ((m : ℚ) + 1)) = (d : ℚ) / ((m : ℚ) + 1) * ρ by ring]
          exact le_trans (mul_le_mul hdiv hρ1 hρ.le (by linarith)) (by ring_nf; rfl)
        linarith
      have hupc : sfSl I δ (d + 1) ≤ 1 + ((d + 1 : Nat) : ℚ) * (ρ / ((m : ℚ) + 1)) := by
        rw [sfSlStep I δ hdm]; have h1 := mleL hrat (by linarith : 0 ≤ sfSl I δ d)
        have h2 := mleR hle2 (by positivity : 0 ≤ ρ / (2 * ((m : ℚ) + 1)))
        have h3 : 2 * (ρ / (2 * ((m : ℚ) + 1))) = ρ / ((m : ℚ) + 1) := by
          rw [eq_div_iff (by linarith : (m : ℚ) + 1 ≠ 0),
            show 2 * (ρ / (2 * ((m : ℚ) + 1))) * ((m : ℚ) + 1) = (ρ / (2 * ((m : ℚ) + 1))) * (2 * ((m : ℚ) + 1)) by
              ring,
            div_mul_cancel₀ _ (by linarith)]
        push_cast; linarith
      exact ⟨h1c, hupc, fun hd2 => hstep_gt hd2 h1c⟩
private def sfSegs {m : Nat} (I : Fin m → ℚ × ℚ) (hI : VT m I) {ρ K : ℚ} (hρ : 0 < ρ) (hK : 1 ≤ K) : List (LineSeg ℚ) :=
  let δ := sfDel m ρ K; have hδ := sfDelProps m hρ hK
  (finRange m).map fun d => mZ (sfX I δ d) (7 / 8) (by linarith [(sfXProps hI hδ.1 hδ.2.1).2.1 d]) (sfSl I δ d.val)
private theorem sfSegLen {m : Nat} (I : Fin m → ℚ × ℚ) (hI : VT m I)
    {ρ K : ℚ} (hρ : 0 < ρ) (hK : 1 ≤ K) : (sfSegs I hI hρ hK).length = m := by simp [sfSegs]
private theorem sfSegGet {m : Nat} (I : Fin m → ℚ × ℚ) (hI : VT m I) {ρ K : ℚ} (hρ : 0 < ρ) (hK : 1 ≤ K) (d : Fin m)
  (hd : d.val < (sfSegs I hI hρ hK).length) : (sfSegs I hI hρ hK)[d.val]'hd = mZ (sfX I (sfDel m ρ K) d) (7 / 8)
  (by have hδ := sfDelProps m hρ hK; linarith [(sfXProps hI hδ.1 hδ.2.1).2.1 d])
      (sfSl I (sfDel m ρ K) d.val) := by simp [sfSegs]
private theorem sfEvalCmp {m : Nat} {I : Fin m → ℚ × ℚ} (hI : VT m I)
    {ρ K : ℚ} (hρ : 0 < ρ) (hρ1 : ρ ≤ 1) (hK : 1 ≤ K) :
    let segs := sfSegs I hI hρ hK
    (∀ (d₁ d₂ : Nat) (_ : d₁ < d₂) (h2m : d₂ < m) (x : ℚ), x < sfCr m d₂ →
      (segs[d₂]'(by rw [sfSegLen]; exact h2m)).eval x < (segs[d₁]'(by rw [sfSegLen]; omega)).eval x) ∧
    (∀ (d₁ d₂ : Nat) (_ : d₁ < d₂) (h2m : d₂ < m) (x : ℚ), sfCr m (d₁ + 1) < x →
      (segs[d₁]'(by rw [sfSegLen]; omega)).eval x < (segs[d₂]'(by rw [sfSegLen]; exact h2m)).eval x) := by
  intro segs; have hlen : segs.length = m := sfSegLen I hI hρ hK; obtain ⟨hδ, h16, _, _⟩ := sfDelProps m hρ hK
  obtain ⟨_, hab, _⟩ := sfXProps hI hδ h16; obtain ⟨hcb, hcd⟩ := sfCrProps m; have hsl := sfSlopeBnd hI hρ hρ1 hK
  have hadj : ∀ (d : Nat) (hd : d + 1 < m) (x : ℚ),
      (segs[d + 1]'(hlen.symm ▸ hd)).eval x - (segs[d]'(hlen.symm ▸ Nat.lt_of_succ_lt hd)).eval x =
      (sfSl I (sfDel m ρ K) (d + 1) - sfSl I (sfDel m ρ K) d) * (x - sfCr m (d + 1)) := by
    intro d hd x; rw [show segs[d + 1]'(hlen.symm ▸ hd) = segs[(⟨d + 1, hd⟩ : Fin m).val]'(hlen.symm ▸ hd) from rfl,
      show segs[d]'(hlen.symm ▸ Nat.lt_of_succ_lt hd) =
        segs[(⟨d, Nat.lt_of_succ_lt hd⟩ : Fin m).val]'(hlen.symm ▸ Nat.lt_of_succ_lt hd) from rfl,
      sfSegGet I hI hρ hK ⟨d + 1, hd⟩, sfSegGet I hI hρ hK ⟨d, Nat.lt_of_succ_lt hd⟩, mkZeroSeg_eval, mkZeroSeg_eval]
    have hxs : sfSl I (sfDel m ρ K) (d + 1) * (sfCr m (d + 1) - sfX I (sfDel m ρ K) ⟨d + 1, hd⟩) =
        sfSl I (sfDel m ρ K) d * (sfCr m (d + 1) - sfX I (sfDel m ρ K) ⟨d, Nat.lt_of_succ_lt hd⟩) := by
      rw [sfSlStep I (sfDel m ρ K) hd, mul_assoc, div_mul_cancel₀ _ (by
        linarith [(hab ⟨d + 1, hd⟩).2.1, (hab ⟨d + 1, hd⟩).2.2, (hcb (d + 1) (by omega) hd).1])]
    linarith [show sfSl I (sfDel m ρ K) (d + 1) * (x - sfX I (sfDel m ρ K) ⟨d + 1, hd⟩) - sfSl I (sfDel m ρ K) d * (x -
      sfX I (sfDel m ρ K) ⟨d, Nat.lt_of_succ_lt hd⟩) = (sfSl I (sfDel m ρ K) (d + 1) - sfSl I (sfDel m ρ K) d) * (x -
      sfCr m (d + 1)) + (sfSl I (sfDel m ρ K) (d + 1) * (sfCr m (d + 1) - sfX I (sfDel m ρ K) ⟨d + 1, hd⟩) - sfSl I
      (sfDel m ρ K) d * (sfCr m (d + 1) - sfX I (sfDel m ρ K) ⟨d, Nat.lt_of_succ_lt hd⟩)) by ring]
  refine ⟨fun d₁ d₂ h12 h2m x hxc => ?_, fun d₁ d₂ h12 h2m x hcx => ?_⟩
  · induction d₂ with
    | zero => omega
    | succ d₂ ih =>
        have hstep : (segs[d₂ + 1]'(hlen.symm ▸ h2m)).eval x < (segs[d₂]'(hlen.symm ▸ Nat.lt_of_succ_lt h2m)).eval x :=
          by
          nlinarith [hadj d₂ h2m x, (hsl d₂ (by omega)).2.2 h2m]
        by_cases he : d₁ = d₂; · subst he; exact hstep
        · exact lt_trans hstep (ih (by omega) (by omega) (lt_trans hxc (hcd d₂ (d₂ + 1) (lss d₂))))
  · induction d₂ with
    | zero => omega
    | succ d₂ ih =>
        have hdec : sfCr m (d₂ + 1) ≤ sfCr m (d₁ + 1) :=
          if he : d₁ = d₂ then he ▸ le_refl _ else (hcd (d₁ + 1) (d₂ + 1) (by omega)).le
        have hstep : (segs[d₂]'(hlen.symm ▸ Nat.lt_of_succ_lt h2m)).eval x < (segs[d₂ + 1]'(hlen.symm ▸ h2m)).eval x :=
          by
          nlinarith [hadj d₂ h2m x, (hsl d₂ (by omega)).2.2 h2m]
        by_cases he : d₁ = d₂; · subst he; exact hstep
        · exact lt_trans (ih (by omega) (by omega)) hstep
private def sfExt (m : Nat) (r : Fin (m - 1)) : ℚ := (sfCr m (m - 1 - r.val) + sfCr m (m - 2 - r.val)) / 2
private theorem sfExtBnd (m : Nat) (r : Fin (m - 1)) : sfCr m (m - 1 - r.val) < sfExt m r ∧ sfExt m r < sfCr m (m - 2 -
  r.val) ∧ 1 / 2 < sfExt m r ∧ sfExt m r < 3 / 4 := by
  have hm2 : 2 ≤ m := (by have := r.isLt; omega); obtain ⟨hcb, hcd⟩ := sfCrProps m
  have hlt := hcd (m - 2 - r.val) (m - 1 - r.val) (by omega); have hc1 := hcb (m - 1 - r.val) (by omega) (by omega)
  have h0 : sfCr m (m - 2 - r.val) < 3 / 4 := by
    simp only [sfCr]; have hdiv : ((m : ℚ) - ((m - 2 - r.val : Nat) : ℚ)) / (4 * ((m : ℚ) + 1)) < 1 / 4 :=
      (by rw [div_lt_div_iff₀ (by positivity) (by linarith)]; linarith [Nat.cast_nonneg (α := ℚ) (m - 2 - r.val)])
    linarith
  dsimp only [sfExt]; exact ⟨by linarith, by linarith, by linarith, by linarith⟩
private def wsSFBuild (m : Nat) (hm : 1 ≤ m) (I : Fin m → ℚ × ℚ) (hI : VT m I) (ρ K : ℚ) (hρ : 0 < ρ) (hρ1 : ρ ≤ 1)
  (hK : 1 ≤ K) : WSF m I ρ K := by
  let δ := sfDel m ρ K; obtain ⟨hδ, h16, h16Kδ, _⟩ := sfDelProps m hρ hK; have hm1 : (0 : ℚ) < (m : ℚ) + 1 :=
    (by exact_mod_cast Nat.succ_pos m); obtain ⟨hxloc, hab, hmono⟩ := sfXProps hI hδ h16; obtain ⟨hcb, _⟩ := sfCrProps
    m; have hsl := sfSlopeBnd hI hρ hρ1 hK; let segs := sfSegs I hI hρ hK; have hseg_len : segs.length = m :=
    (by simp [segs, sfSegs]); obtain ⟨heval_lt, heval_gt⟩ := sfEvalCmp hI hρ hρ1 hK; let pts : List ℚ := (finRange
    m).map (sfX I δ) ++ (finRange (m - 1)).map (sfExt m)
  let seq : List (Fin segs.length) := (finRange m).map (fun d => ⟨d.val, hseg_len.symm ▸ d.isLt⟩) ++
    (finRange (m - 1)).map (fun r => ⟨m - 2 - r.val, by rw [hseg_len]; omega⟩)
  have hpts_len : pts.length = m + (m - 1) := (by simp [pts])
  have hseq_len : seq.length = pts.length := (by simp [seq, pts])
  have hpt_lt : ∀ {t : Nat} (htm : t < m) (ht : t < pts.length), pts[t]'ht = sfX I δ ⟨t, htm⟩ := fun htm ht => by
    dsimp only [pts]; rw [getElem_append_left (by simp [htm])]; simp
  have hpt_ge : ∀ {t : Nat} (htm : ¬ t < m) (ht : t < pts.length),
      pts[t]'ht = sfExt m ⟨t - m, by rw [hpts_len] at ht; omega⟩ := fun htm ht => by
    dsimp only [pts]; rw [getElem_append_right (by simp; omega)]; simp
  have hsq_lt : ∀ {t : Nat} (htm : t < m) (ht : t < seq.length), (seq[t]'ht).val = t := fun htm ht => by
    dsimp only [seq]; rw [getElem_append_left (by simp [htm])]; simp
  have hsq_ge : ∀ {t : Nat} (htm : ¬ t < m) (ht : t < seq.length), (seq[t]'ht).val = m - 2 - (t - m) := fun htm ht => by
    dsimp only [seq]; rw [getElem_append_right (by simp; omega)]; simp
  have hseg_get : ∀ (d : Fin m) (hd : d.val < segs.length), segs[d.val]'hd = mZ (sfX I δ d) (7 / 8)
    (by linarith [(hab d).2.1, (hab d).2.2]) (sfSl I δ d.val) := fun d hd => sfSegGet I hI hρ hK d hd
  have hpts_ch : pts.IsChain (· < ·) := by
    have h1 := chainLtFin m (sfX I δ) fun i hi => hmono _ _ (lss i)
    have h2 := chainLtFin (m - 1) (sfExt m) fun i hi => by
      have ha := (sfExtBnd m ⟨i, Nat.lt_of_succ_lt hi⟩).2.1; have hb := (sfExtBnd m ⟨i + 1, hi⟩).1
      rw [show m - 1 - (i + 1) = m - 2 - i by omega] at hb; exact lt_trans ha hb
    by_cases h : m = 1; · subst h; simpa [pts] using h1
    · exact h1.append h2 fun x hx y hy => by
        rw [map_finRange_getLast? m hm] at hx; rw [map_finRange_head? (m - 1) (by omega)] at hy
        rw [← Option.some.inj hx, ← Option.some.inj hy]
        linarith [(hab ⟨m - 1, by omega⟩).2.1, (hab ⟨m - 1, by omega⟩).2.2, (sfExtBnd m ⟨0, by omega⟩).2.2.1]
  have hadj : IsAdjFree seq := by
    have h1 : IsAdjFree ((finRange m).map fun d : Fin m => (⟨d.val, hseg_len.symm ▸ d.isLt⟩ : Fin segs.length)) :=
      IsAdjFree.of_nodup ((nodup_finRange m).map fun _ _ h => Fin.ext (congrArg (fun x : Fin segs.length => x.val) h))
    have h2 : IsAdjFree ((finRange (m - 1)).map fun r : Fin (m - 1) =>
        (⟨m - 2 - r.val, by rw [hseg_len]; omega⟩ : Fin segs.length)) :=
      IsAdjFree.of_nodup ((nodup_finRange (m - 1)).map fun a b h => by
        have := cfv h; dsimp at this; exact Fin.ext (by omega))
    by_cases h : m = 1; · subst h; simpa [seq] using h1
    · exact h1.append h2 fun x hx y hy e => by
        rw [map_finRange_getLast? m hm] at hx; rw [map_finRange_head? (m - 1) (by omega)] at hy
        rw [← Option.some.inj hx, ← Option.some.inj hy] at e; have := cfv e; simp at this; omega
  have hw : IsStrictLowerEnvWitness segs pts seq := by
    refine ⟨hseq_len.symm, hpts_ch, hadj, fun t ht => ?_, fun t ht j hj hact_j => ?_⟩
    · by_cases htm : t < m
      · have hsq := hsq_lt htm (hseq_len ▸ ht); have hgi : segs[(seq[t]'(hseq_len ▸ ht)).val] = segs[t]'(hseg_len.symm ▸
          htm) := (by congr 1); rw [hgi, hseg_get ⟨t, htm⟩, hpt_lt htm ht]; simp only [LineSeg.active, mZ]; exact
          ⟨le_refl _, by linarith [(hab ⟨t, htm⟩).2.1, (hab ⟨t, htm⟩).2.2]⟩
      · have hsq := hsq_ge htm (hseq_len ▸ ht); have hwm : m - 2 - (t - m) < m := (by omega); have hgi :
          segs[(seq[t]'(hseq_len ▸ ht)).val] = segs[m - 2 - (t - m)]'(hseg_len.symm ▸ hwm) := (by congr 1); rw [hgi,
          hseg_get ⟨m - 2 - (t - m), hwm⟩, hpt_ge htm ht]; simp only [LineSeg.active, mZ]; have hx := hab ⟨m - 2 - (t -
          m), hwm⟩; have hp := sfExtBnd m ⟨t - m, by rw [hpts_len] at ht; omega⟩; exact ⟨by linarith, by linarith⟩
    · have hjm : j.val < m := hseg_len ▸ j.isLt; by_cases htm : t < m
      · have hsq := hsq_lt htm (hseq_len ▸ ht); have hgi : segs[(seq[t]'(hseq_len ▸ ht)).val] = segs[t]'(hseg_len.symm ▸
          htm) := (by congr 1); rw [hgi, hseg_get ⟨t, htm⟩, hpt_lt htm ht, mkZeroSeg_eval, sub_self, mul_zero];
          have hgj := hseg_get ⟨j.val, hjm⟩ j.isLt; have hjne : j.val ≠ t := fun he => hj (Fin.ext (by omega))
        have hlt : j.val < t := by
          rcases lt_or_gt_of_ne hjne with h1 | h2; · exact h1
          · exfalso; have ha := hact_j.1; rw [hgj, hpt_lt htm ht] at ha
            exact absurd (hmono ⟨t, htm⟩ ⟨j.val, hjm⟩ h2) (not_lt.mpr ha)
        rw [hgj, mkZeroSeg_eval]
        exact mul_pos (by linarith [(hsl j.val hjm).1]) (sub_pos.mpr (hmono ⟨j.val, hjm⟩ ⟨t, htm⟩ hlt))
      · have hr : t - m < m - 1 := (by rw [hpts_len] at ht; omega); let w := m - 2 - (t - m); have hwm : w < m :=
          (by omega); have hsq : (seq[t]'(hseq_len ▸ ht)).val = w := hsq_ge htm (hseq_len ▸ ht); have hgi :
          segs[(seq[t]'(hseq_len ▸ ht)).val] = segs[w]'(hseg_len.symm ▸ hwm) := (by congr 1); have hjne : j.val ≠ w :=
          fun he => hj (Fin.ext (by omega)); have hp := sfExtBnd m ⟨t - m, hr⟩
        rw [hgi, hpt_ge htm ht]; rcases lt_or_gt_of_ne hjne with h1 | h2; · exact heval_lt j.val w h1 hwm _ hp.2.1
        · exact heval_gt w j.val h2 hjm _ (by rw [show w + 1 = m - 1 - (t - m) by dsimp [w]; omega]; exact hp.1)
  refine ⟨segs, pts, seq, (1 / 4, 1 / 4 + δ), hseg_len, hpts_len, hw, ?_, ?_,
    ⟨by linarith, by linarith, by linarith⟩, ?_, ⟨?_, ?_⟩, ?_, ?_⟩
  · intro s hs; rcases mem_map.mp hs with ⟨d, _, rfl⟩; have hx := hab d; have hsd := hsl d.val d.isLt; have hdiv :
      (d.val : ℚ) / ((m : ℚ) + 1) ≤ 1 := (div_le_one hm1).mpr (by exact_mod_cast d.isLt.le.trans (Nat.le_succ m))
    have hler : (d.val : ℚ) * (ρ / ((m : ℚ) + 1)) ≤ ρ := by
      rw [show (d.val : ℚ) * (ρ / ((m : ℚ) + 1)) = (d.val : ℚ) / ((m : ℚ) + 1) * ρ by ring]
      exact le_trans (mleR hdiv hρ.le) (one_mul ρ).le
    exact ⟨by dsimp [mZ]; linarith, by dsimp [mZ]; linarith, hsd.1, by dsimp [mZ]; linarith,
      by dsimp only [LineSeg.eval, mZ]; ring⟩
  · intro i j heq; have him : i.val < m := hseg_len ▸ i.isLt; have hjm : j.val < m := hseg_len ▸ j.isLt; have h1 :=
      hseg_get ⟨i.val, him⟩ i.isLt; have h2 := hseg_get ⟨j.val, hjm⟩ j.isLt; have heq' : sfX I δ ⟨i.val, him⟩ = sfX I δ
      ⟨j.val, hjm⟩ := (by change (segs[i.val]).xL = (segs[j.val]).xL at heq; rw [h1, h2] at heq; exact heq); by_contra
      hne; rcases lt_or_gt_of_ne (vne hne) with hlt | hgt
    · exact (hmono ⟨i.val, him⟩ ⟨j.val, hjm⟩ hlt).ne heq'
    · exact (hmono ⟨j.val, hjm⟩ ⟨i.val, him⟩ hgt).ne heq'.symm
  · intro d; rw [hseg_get d (hseg_len.symm ▸ d.isLt)]
    exact ⟨(hxloc d).1, (hxloc d).2, by dsimp [mZ]; linarith [(hab d).2.2]⟩
  · intro d; refine ⟨d.val, by rw [hpts_len]; omega, ?_, hsq_lt d.isLt (by rw [hseq_len, hpts_len]; omega)⟩
    rw [hpt_lt d.isLt, hseg_get d (hseg_len.symm ▸ d.isLt)]; rfl
  · intro t ht _ hpb; by_cases htm : t < m
    · exact ⟨⟨t, htm⟩, by rw [hpt_lt htm ht, hseg_get ⟨t, htm⟩ (hseg_len.symm ▸ htm)]; rfl⟩
    · rw [hpt_ge htm ht] at hpb; exfalso; linarith [(sfExtBnd m ⟨t - m, by rw [hpts_len] at ht; omega⟩).2.2.1]
  · intro hm1'
    refine ⟨by linarith, fun d => by rw [hseg_get d (hseg_len.symm ▸ d.isLt)]; dsimp [mZ]; linarith,
      by linarith, fun x hx hbx => ?_, fun x _ hxh j hj _ => ?_⟩
    · rcases mem_append.mp hx with h1 | h2; · rcases mem_map.mp h1 with ⟨d, _, rfl⟩; exfalso; linarith [(hab d).2.1]
      · rcases mem_map.mp h2 with ⟨r, _, rfl⟩; exact (sfExtBnd m r).2.2.1
    · have hjm : j.val < m := hseg_len ▸ j.isLt; have hlt : j.val < m - 1 := (by omega)
      have hxc : x < sfCr m (m - 1) := lt_of_le_of_lt hxh (hcb (m - 1) (by omega) (by omega)).1
      exact heval_lt j.val (m - 1) hlt (Nat.sub_lt hm1' Nat.zero_lt_one) x hxc
  · intro t ht hnot _
    have htm : ¬ t < m := fun hlt => by
      rw [hpt_lt hlt ht] at hnot; exact hnot ⟨(hab ⟨t, hlt⟩).1.le, (hab ⟨t, hlt⟩).2.1.le⟩
    have hr : t - m < m - 1 := (by rw [hpts_len] at ht; omega); let w : Fin m := ⟨m - 2 - (t - m), by omega⟩
    have hsq := hsq_ge htm (hseq_len ▸ ht); have hsw : (segs[(seq[t]'(hw.hlen ▸ ht)).val]).xL = sfX I δ w := by
      have hg : segs[(seq[t]'(hw.hlen ▸ ht)).val] = segs[w.val]'(hseg_len.symm ▸ w.isLt) := (by congr 1)
      rw [hg, hseg_get w (hseg_len.symm ▸ w.isLt)]; rfl
    dsimp only; rw [hsw, hpt_ge htm ht]; have h1 : K * ((1 / 4 + δ) - sfX I δ w) ≤ K * δ := mleL
      (by linarith [(hab w).1]) (by linarith); linarith [(sfExtBnd m ⟨t - m, hr⟩).2.2.1, (hab w).2.1, (hab w).2.2]
end WSSF
private theorem witMapX {segs : List (LineSeg ℚ)} {pts : List ℚ} {seq : List (Fin segs.length)} (hw :
  IsStrictLowerEnvWitness segs pts seq) (hz : ∀ s ∈ segs, s.eval s.xL = 0) {a b : ℚ} (hab : a < b) :
  IsStrictLowerEnvWitness (segs.map (·.mapX a b hab)) (pts.map (ax a b)) (seq.map (Fin.cast (length_map _).symm)) where
  hlen := by simp [hw.hlen]
  hinc := chainMap (fun _ _ h => (axLt hab).mpr h) hw.hinc
  hadj := chainMap (fun _ _ h e => h (Fin.ext (by simpa using cfv e))) hw.hadj
  hact := fun t ht => by
    simp only [getElem_map, Fin.val_cast]; exact (mapX_active_iff _ hab _).mpr (hw.hact t (by simpa using ht))
  hmin := fun t ht j hj hact_j => by
    have ht' : t < pts.length := (by simpa using ht); let j0 : Fin segs.length := ⟨j.val, by simpa using j.isLt⟩
    have hj0 : j0 ≠ seq[t]'(hw.hlen ▸ ht') := fun h => hj (Fin.ext (by simpa [j0] using cfv h)); simp only [getElem_map,
      Fin.val_cast] at hact_j ⊢; rw [mapX_eval _ hab (hz _ (getElem_mem _)) _, mapX_eval _ hab (hz _ (getElem_mem _))
      _]; exact mlL (hw.hmin t ht' j0 hj0 ((mapX_active_iff _ hab _).mp hact_j)) (sub_pos.mpr hab)
private theorem witAppendDisj {mid : ℚ} {segs₁ segs₂ : List (LineSeg ℚ)} {pts₁ pts₂ : List ℚ} {seq₁ : List (Fin
  segs₁.length)} {seq₂ : List (Fin segs₂.length)} (hw₁ : IsStrictLowerEnvWitness segs₁ pts₁ seq₁) (hw₂ :
  IsStrictLowerEnvWitness segs₂ pts₂ seq₂) (hseg₁ : ∀ s ∈ segs₁, s.xR < mid) (hseg₂ : ∀ s ∈ segs₂, mid < s.xL) (hpts₁ :
  ∀ x ∈ pts₁, x < mid) (hpts₂ : ∀ x ∈ pts₂, mid < x) : IsStrictLowerEnvWitness (segs₁ ++ segs₂) (pts₁ ++ pts₂) (seq₁.map
  (Fin.castLE (by simp : segs₁.length ≤ (segs₁ ++ segs₂).length)) ++ seq₂.map (fun i : Fin segs₂.length =>
  (⟨segs₁.length + i.val, by simp⟩ : Fin (segs₁ ++ segs₂).length))) := by
  let seqT := seq₁.map (Fin.castLE (by simp : segs₁.length ≤ (segs₁ ++ segs₂).length)) ++
    seq₂.map (fun i : Fin segs₂.length => (⟨segs₁.length + i.val, by simp⟩ : Fin (segs₁ ++ segs₂).length))
  have hlen_tot : (pts₁ ++ pts₂).length = seqT.length := (by simp [seqT, hw₁.hlen, hw₂.hlen])
  have hgl : ∀ (q : Fin (segs₁ ++ segs₂).length) (k : Fin segs₁.length),
      q.val = k.val → (segs₁ ++ segs₂)[q.val] = segs₁[k.val] := fun q k h => by
    rw [getElem_append_left (h ▸ k.isLt)]; simp [h]
  have hgr : ∀ (q : Fin (segs₁ ++ segs₂).length) (k : Fin segs₂.length),
      q.val = segs₁.length + k.val → (segs₁ ++ segs₂)[q.val] = segs₂[k.val] := fun q k h => by
    rw [getElem_append_right (by omega)]; simp [h]
  refine ⟨hlen_tot,
    hw₁.hinc.append hw₂.hinc fun x hx y hy =>
      lt_trans (hpts₁ x (List.mem_of_getLast? hx)) (hpts₂ y (List.mem_of_head? hy)),
    (chainMap (fun _ _ h e => h (Fin.ext (by simpa using cfv e))) hw₁.hadj).append
      (chainMap (fun _ _ h e => h (Fin.ext (by have := cfv e; dsimp at this; omega))) hw₂.hadj)
      fun x hx y hy e => by
        rcases mem_map.mp (List.mem_of_getLast? hx) with ⟨a, _, rfl⟩
        rcases mem_map.mp (List.mem_of_head? hy) with ⟨b, _, rfl⟩; have := cfv e; dsimp at this; omega,
    fun t ht => ?_, fun t ht j hj hact_j => ?_⟩
  · by_cases ht1 : t < pts₁.length
    · have hsq : (seqT[t]'(hlen_tot ▸ ht)).val = (seq₁[t]'(hw₁.hlen ▸ ht1)).val :=
        (by dsimp only [seqT]; rw [getElem_append_left (by simp [← hw₁.hlen, ht1])]; simp)
      rw [hgl _ _ hsq, getElem_append_left ht1]; exact hw₁.hact t ht1
    · have ht2 : t - pts₁.length < pts₂.length := (by simp at ht; omega)
      have hsq : (seqT[t]'(hlen_tot ▸ ht)).val = segs₁.length + (seq₂[t - pts₁.length]'(hw₂.hlen ▸ ht2)).val :=
        (by dsimp only [seqT]; rw [getElem_append_right (by simp [← hw₁.hlen]; omega)]; simp [← hw₁.hlen])
      rw [hgr _ _ hsq, getElem_append_right (by omega)]; exact hw₂.hact (t - pts₁.length) ht2
  · by_cases ht1 : t < pts₁.length
    · have hpt : (pts₁ ++ pts₂)[t]'ht = pts₁[t]'ht1 := getElem_append_left ht1; have hj1 : j.val < segs₁.length := by
        by_contra hge; have hj2 : j.val - segs₁.length < segs₂.length := (by have := j.isLt; simp at this; omega)
        have hg : (segs₁ ++ segs₂)[j.val] = segs₂[j.val - segs₁.length]'hj2 := getElem_append_right (by omega)
        rw [hg, hpt] at hact_j; linarith [hact_j.1, hseg₂ _ (getElem_mem hj2), hpts₁ _ (getElem_mem ht1)]
      have hsq : (seqT[t]'(hlen_tot ▸ ht)).val = (seq₁[t]'(hw₁.hlen ▸ ht1)).val :=
        (by dsimp only [seqT]; rw [getElem_append_left (by simp [← hw₁.hlen, ht1])]; simp)
      have hgj : (segs₁ ++ segs₂)[j.val] = segs₁[j.val]'hj1 := getElem_append_left hj1; rw [hgl _ _ hsq, hgj, hpt]
      exact hw₁.hmin t ht1 ⟨j.val, hj1⟩ (fun he => hj (Fin.ext (by rw [hsq]; exact cfv he))) (by rwa [← hgj, ← hpt])
    · have ht2 : t - pts₁.length < pts₂.length := (by simp at ht; omega)
      have hpt : (pts₁ ++ pts₂)[t]'ht = pts₂[t - pts₁.length]'ht2 := getElem_append_right (by omega)
      have hj2 : segs₁.length ≤ j.val := by
        by_contra hlt; have hj1 : j.val < segs₁.length := (by omega)
        have hg : (segs₁ ++ segs₂)[j.val] = segs₁[j.val]'hj1 := getElem_append_left hj1; rw [hg, hpt] at hact_j
        linarith [hact_j.2, hseg₁ _ (getElem_mem hj1), hpts₂ _ (getElem_mem ht2)]
      have hj2l : j.val - segs₁.length < segs₂.length := (by have := j.isLt; simp at this; omega)
      have hsq : (seqT[t]'(hlen_tot ▸ ht)).val = segs₁.length + (seq₂[t - pts₁.length]'(hw₂.hlen ▸ ht2)).val :=
        (by dsimp only [seqT]; rw [getElem_append_right (by simp [← hw₁.hlen]; omega)]; simp [← hw₁.hlen])
      have hgj : (segs₁ ++ segs₂)[j.val] = segs₂[j.val - segs₁.length]'hj2l := getElem_append_right hj2
      rw [hgr _ _ hsq, hgj, hpt]; exact hw₂.hmin (t - pts₁.length) ht2 ⟨j.val - segs₁.length, hj2l⟩
        (fun he => hj (Fin.ext (by have := cfv he; dsimp at this; rw [hsq]; omega))) (by rwa [← hgj, ← hpt])
section WSBase2
private abbrev b2A (b : Bool) : ℚ := if b then 1 / 2 else 0
private abbrev b2B (b : Bool) : ℚ := if b then 1 else 1 / 2
private theorem b2_lt (b : Bool) : b2A b < b2B b := by cases b <;> norm_num [b2A, b2B]
private abbrev b2Side {m : Nat} (l : Fin (wF 2 m)) : Bool := decide (l.val ≠ 0)
private theorem b2_ax_eq (b : Bool) (u : ℚ) : ax (b2A b) (b2B b) u = (if b then 1 / 2 else 0) + u / 2 := by
  cases b <;> simp only [ax, b2A, b2B, ↓reduceIte, Bool.false_eq_true] <;> ring
private theorem b2_inv (b : Bool) (x : ℚ) : ax (b2A b) (b2B b) (2 * (x - b2A b)) = x := by
  rw [b2_ax_eq]; cases b <;> simp only [b2A, ↓reduceIte, Bool.false_eq_true] <;> ring
private theorem b2_mem_side (b : Bool) {u : ℚ} (h0 : 0 < u) (h1 : u < 1) : (b = false → ax (b2A b) (b2B b) u < 1 / 2) ∧
  (b = true → 1 / 2 < ax (b2A b) (b2B b) u) := by rw [b2_ax_eq]; cases b <;> simp <;> linarith
variable {m : Nat} {I : Fin m → ℚ × ℚ} {ρ K : ℚ}
section
variable (sf : WSF m I ρ K)
private def b2Segs : List (LineSeg ℚ) :=
  sf.segs.map (·.mapX (b2A false) (b2B false) (b2_lt false)) ++ sf.segs.map (·.mapX (b2A true) (b2B true) (b2_lt true))
private def b2Pts : List ℚ := sf.pts.map (ax (b2A false) (b2B false)) ++ sf.pts.map (ax (b2A true) (b2B true))
private def b2Seq : List (Fin (b2Segs sf).length) :=
  (sf.seq.map (Fin.cast (length_map (·.mapX (b2A false) (b2B false) (b2_lt false))).symm)).map
    (Fin.castLE (by simp [b2Segs])) ++
  (sf.seq.map (Fin.cast (length_map (·.mapX (b2A true) (b2B true) (b2_lt true))).symm)).map fun i =>
    ⟨(sf.segs.map (·.mapX (b2A false) (b2B false) (b2_lt false))).length + i.val, by
      simp only [b2Segs, length_append, length_map]
      exact Nat.add_lt_add_left (by simpa using i.isLt) _⟩
private theorem b2SegLen : (b2Segs sf).length = m * wF 2 m := by simp [b2Segs, sf.hseg_len, wF]; ring
private theorem b2PtsLen : (b2Pts sf).length = m * wF 2 m + wE 2 m := by simp [b2Pts, sf.hpts_len, wF, wE]; omega
private theorem b2SegGet (b : Bool) (d : Nat) (hd : d < m) (hp : (if b then m else 0) + d < (b2Segs sf).length) :
  (b2Segs sf)[(if b then m else 0) + d]'hp = (sf.segs[d]'(sf.hseg_len.symm ▸ hd)).mapX (b2A b) (b2B b) (b2_lt b) := by
  cases b <;> (revert hp; dsimp only [b2Segs]; intro hp)
  · simp only [Bool.false_eq_true, ↓reduceIte, Nat.zero_add] at hp ⊢
    rw [getElem_append_left (by simp [sf.hseg_len, hd])]; simp
  · simp only [↓reduceIte] at hp ⊢; rw [getElem_append_right (by simp [sf.hseg_len])]; simp [sf.hseg_len]
private theorem b2PtsGet (b : Bool) (t : Nat) (ht0 : t < sf.pts.length) (ht : (if b then sf.pts.length else 0) + t <
  (b2Pts sf).length) : (b2Pts sf)[(if b then sf.pts.length else 0) + t]'ht = ax (b2A b) (b2B b) (sf.pts[t]'ht0) := by
  cases b <;> (revert ht; dsimp only [b2Pts]; intro ht)
  · simp only [Bool.false_eq_true, ↓reduceIte, Nat.zero_add] at ht ⊢; rw [getElem_append_left (by simp [ht0])]; simp
  · simp only [↓reduceIte] at ht ⊢; rw [getElem_append_right (by simp)]; simp
private theorem b2PtsBnd : ∀ x ∈ sf.pts, 0 < x ∧ x < 1 := fun x hx => by
  obtain ⟨t, ht, rfl⟩ := mem_iff_getElem.mp hx; have ha := sf.hw.hact t ht; have hp := sf.hseg_prop _ (getElem_mem
    (sf.seq[t]'(sf.hw.hlen ▸ ht)).isLt); exact ⟨lt_of_lt_of_le hp.1 ha.1, lt_of_le_of_lt ha.2 hp.2.1⟩
private theorem b2HW : IsStrictLowerEnvWitness (b2Segs sf) (b2Pts sf) (b2Seq sf) :=
  witAppendDisj
    (witMapX sf.hw (fun s hs => (sf.hseg_prop s hs).2.2.2.2) (b2_lt false))
    (witMapX sf.hw (fun s hs => (sf.hseg_prop s hs).2.2.2.2) (b2_lt true))
    (fun s hs => by rcases mem_map.mp hs with ⟨u, hu, rfl⟩
                    exact (b2_mem_side false (lt_trans (sf.hseg_prop u hu).1 u.hx) (sf.hseg_prop u hu).2.1).1 rfl)
    (fun s hs => by rcases mem_map.mp hs with ⟨u, hu, rfl⟩
                    exact (b2_mem_side true (sf.hseg_prop u hu).1 (lt_trans u.hx (sf.hseg_prop u hu).2.1)).2 rfl)
    (fun x hx => by rcases mem_map.mp hx with ⟨p, hp, rfl⟩
                    exact (b2_mem_side false (b2PtsBnd sf p hp).1 (b2PtsBnd sf p hp).2).1 rfl)
    (fun x hx => by rcases mem_map.mp hx with ⟨p, hp, rfl⟩
                    exact (b2_mem_side true (b2PtsBnd sf p hp).1 (b2PtsBnd sf p hp).2).2 rfl)
private theorem b2SeqGet (hw : IsStrictLowerEnvWitness (b2Segs sf) (b2Pts sf) (b2Seq sf)) (b : Bool) (t : Nat) (ht0 : t
  < sf.pts.length) (ht : (if b then sf.pts.length else 0) + t < (b2Pts sf).length) : ((b2Seq sf)[(if
  b then sf.pts.length else 0) + t]'(hw.hlen ▸ ht)).val = (if b then m else 0) + (sf.seq[t]'(sf.hw.hlen ▸ ht0)).val :=
  by
  have hwt : (if b then sf.pts.length else 0) + t < (b2Seq sf).length := hw.hlen ▸ ht; have hlen := sf.hw.hlen
  cases b <;> (revert hwt; dsimp only [b2Seq]; intro hwt)
  · simp only [Bool.false_eq_true, ↓reduceIte, Nat.zero_add] at hwt ⊢
    rw [getElem_append_left (by simp only [length_map]; exact hlen ▸ ht0)]; simp
  · simp only [↓reduceIte] at hwt ⊢; rw [getElem_append_right (by simp only [length_map]; omega)]
    simp only [getElem_map, length_map, Fin.val_cast, sf.hseg_len, ← hlen, Nat.add_sub_cancel_left]
private def b2Fans (l : Fin (wF 2 m)) : ℚ × ℚ := subI (b2A (b2Side l), b2B (b2Side l)) sf.fan
private def b2FSeg (l : Fin (wF 2 m)) (d : Fin m) : Fin (b2Segs sf).length :=
  ⟨(if b2Side l then m else 0) + d.val, by rw [b2SegLen, wF]; cases b2Side l <;> simp <;> omega⟩
private def b2Mgns (m : Nat) (l : Fin (wF 2 m)) : ℚ := ax (b2A (b2Side l)) (b2B (b2Side l)) (1 / 2)
private theorem b2SegSplit (j : Fin (b2Segs sf).length) : ∃ (b : Bool) (d : Nat) (hd : d < m), j.val = (if
  b then m else 0) + d ∧ (b2Segs sf)[j.val] = (sf.segs[d]'(sf.hseg_len.symm ▸ hd)).mapX (b2A b) (b2B b) (b2_lt b) := by
  have hlen : j.val < m * 2 := (by simpa [wF] using Nat.lt_of_lt_of_eq j.isLt (b2SegLen sf)); by_cases hj : j.val < m
  · exact ⟨false, j.val, hj, by simp, by simpa using b2SegGet sf false j.val hj (by simp [j.isLt])⟩
  · have hd : j.val - m < m := (by omega); have heq : j.val = m + (j.val - m) := (by omega)
    exact ⟨true, j.val - m, hd, by simpa using heq, by
      have hg := b2SegGet sf true (j.val - m) hd (by simp [← heq, j.isLt]); simpa [← heq] using hg⟩
private theorem b2PtsSplit (hw : IsStrictLowerEnvWitness (b2Segs sf) (b2Pts sf) (b2Seq sf)) {t : Nat} (ht : t < (b2Pts
  sf).length) : ∃ (b : Bool) (t0 : Nat) (ht0 : t0 < sf.pts.length), t = (if b then sf.pts.length else 0) + t0 ∧ (b2Pts
  sf)[t]'ht = ax (b2A b) (b2B b) (sf.pts[t0]'ht0) ∧ ((b2Seq sf)[t]'(hw.hlen ▸ ht)).val = (if b then m else 0) +
  (sf.seq[t0]'(sf.hw.hlen ▸ ht0)).val := by
  have hlen : t < sf.pts.length + sf.pts.length := (by simpa [b2Pts] using ht); by_cases h0 : t < sf.pts.length
  · exact ⟨false, t, h0, by simp, by simpa using b2PtsGet sf false t h0 (by simpa using ht),
      by simpa using b2SeqGet sf hw false t h0 (by simpa using ht)⟩
  · have ht0 : t - sf.pts.length < sf.pts.length := (by omega)
    have heq : t = sf.pts.length + (t - sf.pts.length) := (by omega)
    exact ⟨true, t - sf.pts.length, ht0, by simpa using heq,
      by have hp := b2PtsGet sf true (t - sf.pts.length) ht0 (by simpa [← heq] using ht); simpa [← heq] using hp,
      by have hq := b2SeqGet sf hw true (t - sf.pts.length) ht0 (by simpa [← heq] using ht); simpa [← heq] using hq⟩
private theorem b2SegFan (l : Fin (wF 2 m)) (d : Fin m) : (b2Segs sf)[(b2FSeg sf l d).val] =
  (sf.segs[d.val]'(sf.hseg_len.symm ▸ d.isLt)).mapX (b2A (b2Side l)) (b2B (b2Side l)) (b2_lt (b2Side l)) :=
  b2SegGet sf (b2Side l) d.val d.isLt (b2FSeg sf l d).isLt
private theorem b2Mgn (l : Fin (wF 2 m)) (hm1 : 0 < m) :
    let a_l := (b2Fans sf l).1; let b_l := (b2Fans sf l).2; let c_l := b2Mgns m l
    let s_last := (b2Segs sf)[(b2FSeg sf l ⟨m - 1, Nat.sub_lt hm1 Nat.zero_lt_one⟩).val]
    b_l < c_l ∧ c_l < 1 ∧ (∀ l' : Fin (wF 2 m), l.val < l'.val → c_l < (b2Fans sf l').1) ∧
    (∀ d : Fin m, c_l < (b2Segs sf)[(b2FSeg sf l d).val].xR) ∧ K * (b_l - a_l) < c_l - b_l ∧
    (∀ x ∈ b2Pts sf, b_l < x → c_l < x) ∧
    (∀ x : ℚ, s_last.xL ≤ x → x ≤ c_l → ∀ j : Fin (b2Segs sf).length,
      j ≠ b2FSeg sf l ⟨m - 1, Nat.sub_lt hm1 Nat.zero_lt_one⟩ →
      (b2Segs sf)[j.val].active x → s_last.eval x < (b2Segs sf)[j.val].eval x) := by
  obtain ⟨hfan_m, hxR_all, hK_m, hm_pts, hm_eval⟩ := sf.hmargins hm1
  have hmlt : m - 1 < sf.segs.length := sf.hseg_len.symm ▸ Nat.sub_lt hm1 Nat.zero_lt_one
  have hzl := (sf.hseg_prop _ (getElem_mem hmlt)).2.2.2.2; dsimp only
  rw [b2SegFan sf l ⟨m - 1, Nat.sub_lt hm1 Nat.zero_lt_one⟩]; simp only [b2Fans, b2Mgns, subI, mapX_xL]
  set b := b2Side l with hb_def
  refine ⟨(axLt (b2_lt b)).mpr hfan_m, by rw [b2_ax_eq]; cases b <;> norm_num, fun l' hl' => ?_,
    fun d => by rw [b2SegFan sf l d, mapX_xR]; exact (axLt (b2_lt b)).mpr (hxR_all d),
    by simp only [b2_ax_eq]; linarith, fun x hx hbx => ?_, fun x hxs hxc j hj hact => ?_⟩
  · have h2 : l.val < 2 ∧ l'.val < 2 := ⟨by simpa [wF] using l.isLt, by simpa [wF] using l'.isLt⟩
    have hb0 : b = false := (by simp [hb_def, b2Side]; omega); have hb1 : b2Side l' = true := (by simp [b2Side]; omega)
    simp only [hb0, hb1, b2_ax_eq]; norm_num; linarith [sf.hfan_sub.1]
  · rcases mem_append.mp hx with h | h <;> rcases mem_map.mp h with ⟨p, hp, rfl⟩
    · have hpb := b2PtsBnd sf p hp; cases hb : b <;> simp only [hb] at hbx ⊢
      · exact (axLt (b2_lt false)).mpr (hm_pts p hp ((axLt (b2_lt false)).mp hbx))
      · rw [b2_ax_eq, b2_ax_eq] at hbx; exfalso; simp only [↓reduceIte, Bool.false_eq_true] at hbx
        linarith [sf.hfan_sub.1, sf.hfan_sub.2.1, hpb.2]
    · have hpb := b2PtsBnd sf p hp; cases hb : b <;> simp only [hb] at hbx ⊢
      · rw [b2_ax_eq, b2_ax_eq]; simp only [↓reduceIte, Bool.false_eq_true]; linarith [hpb.1]
      · exact (axLt (b2_lt true)).mpr (hm_pts p hp ((axLt (b2_lt true)).mp hbx))
  · obtain ⟨bj, dj, hdj, hj_eq, hj_seg⟩ := b2SegSplit sf j
    have hspj := sf.hseg_prop _ (getElem_mem (sf.hseg_len.symm ▸ hdj)); have hbj : bj = b := by
      by_contra hne
      have hxr : (if b then (1 / 2 : ℚ) else 0) < x ∧ x ≤ (if b then (1 / 2 : ℚ) else 0) + 1 / 4 :=
        (by rw [b2_ax_eq] at hxs hxc; exact ⟨by linarith [(sf.hseg_prop _ (getElem_mem hmlt)).1], by linarith⟩)
      rw [hj_seg, LineSeg.active, mapX_xL, mapX_xR, b2_ax_eq, b2_ax_eq] at hact
      cases hb : b <;> cases bj <;> simp_all <;> linarith
    subst hbj; let u := 2 * (x - b2A b); have hxu : x = ax (b2A b) (b2B b) u := (b2_inv b x).symm; have hact' :
      (sf.segs[dj]'(sf.hseg_len.symm ▸ hdj)).active u :=
      (by rw [hj_seg, hxu, mapX_active_iff _ (b2_lt b)] at hact; exact hact); have hev := hm_eval u ((axLe (b2_lt b)).mp
      (hxu ▸ hxs)) ((axLe (b2_lt b)).mp (hxu ▸ hxc)) ⟨dj, sf.hseg_len.symm ▸ hdj⟩ (fun e => hj (Fin.ext
      (by dsimp at e; dsimp [b2FSeg]; rw [← hb_def]; omega))) hact'; rw [hj_seg, hxu, mapX_eval _ (b2_lt b) hzl,
      mapX_eval _ (b2_lt b) hspj.2.2.2.2]; exact mlL hev (sub_pos.mpr (b2_lt b))
private theorem b2Span (hK : 1 ≤ K)
    (hw : IsStrictLowerEnvWitness (b2Segs sf) (b2Pts sf) (b2Seq sf)) :
    ∀ (t : Nat) (ht : t < (b2Pts sf).length),
      (∀ l : Fin (wF 2 m), ¬ ((b2Fans sf l).1 ≤ (b2Pts sf)[t] ∧ (b2Pts sf)[t] ≤ (b2Fans sf l).2)) →
      ∀ l : Fin (wF 2 m), (b2Fans sf l).2 < (b2Pts sf)[t] →
      let s_win := (b2Segs sf)[((b2Seq sf)[t]'(hw.hlen ▸ ht)).val]
      K * ((b2Fans sf l).2 - s_win.xL) < (b2Pts sf)[t] - s_win.xL := by
  intro t ht hnot l hl_lt; obtain ⟨bt, t0, ht0, _, hpt_eq, hsq_eq⟩ := b2PtsSplit sf hw ht; have hst :
    (sf.seq[t0]'(sf.hw.hlen ▸ ht0)).val < m := Nat.lt_of_lt_of_eq (sf.seq[t0]'(sf.hw.hlen ▸ ht0)).isLt sf.hseg_len
  have hwin_eq : ((b2Segs sf)[((b2Seq sf)[t]'(hw.hlen ▸ ht)).val]).xL =
      ax (b2A bt) (b2B bt) (sf.segs[(sf.seq[t0]'(sf.hw.hlen ▸ ht0)).val]).xL := by
    have hg := b2SegGet sf bt _ hst (hsq_eq ▸ ((b2Seq sf)[t]'(hw.hlen ▸ ht)).isLt)
    have hidx : (b2Segs sf)[((b2Seq sf)[t]'(hw.hlen ▸ ht)).val] =
        (b2Segs sf)[(if bt then m else 0) + (sf.seq[t0]'(sf.hw.hlen ▸ ht0)).val]'(hsq_eq ▸
          ((b2Seq sf)[t]'(hw.hlen ▸ ht)).isLt) := by congr 1
    rw [hidx, hg, mapX_xL]
  dsimp only; rw [hwin_eq, hpt_eq]; rw [hpt_eq] at hl_lt; have hpb := b2PtsBnd sf _ (getElem_mem ht0)
  by_cases hsb : b2Side l = bt
  · have hnot_sf : ¬ (sf.fan.1 ≤ sf.pts[t0] ∧ sf.pts[t0] ≤ sf.fan.2) := fun ⟨h1, h2⟩ =>
      hnot l ⟨by simp only [b2Fans, subI, hsb]; rw [hpt_eq, axLe (b2_lt bt)]; exact h1,
              by simp only [b2Fans, subI, hsb]; rw [hpt_eq, axLe (b2_lt bt)]; exact h2⟩
    have hsp := sf.hspan t0 ht0 hnot_sf (by simp only [b2Fans, subI, hsb] at hl_lt; exact (axLt (b2_lt bt)).mp hl_lt)
    dsimp only at hsp; simp only [b2Fans, subI, hsb, b2_ax_eq]; linarith
  · cases hbl : b2Side l <;> cases hbt : bt; · exact absurd (hbl.trans hbt.symm) hsb
    · simp only [b2Fans, subI, hbl, b2_ax_eq, ↓reduceIte, Bool.false_eq_true]
      have hxL := sf.hseg_prop _ (getElem_mem (sf.seq[t0]'(sf.hw.hlen ▸ ht0)).isLt); have hact := (sf.hw.hact t0 ht0).1
      have hneg := mul_neg_of_pos_of_neg (by linarith : 0 < K)
        (by linarith [sf.hfan_sub.2.2, hxL.1] : 0 + sf.fan.2 / 2 - (1 / 2 +
              sf.segs[(sf.seq[t0]'(sf.hw.hlen ▸ ht0)).val].xL / 2) < 0)
      linarith
    · simp only [b2Fans, subI, hbl, hbt, b2_ax_eq, ↓reduceIte, Bool.false_eq_true] at hl_lt; exfalso
      linarith [sf.hfan_sub.1, sf.hfan_sub.2.1, hpb.2]
    · exact absurd (hbl.trans hbt.symm) hsb
end
private def wsB2Build (m : Nat) (hm : 1 ≤ m) (I : Fin m → ℚ × ℚ) (hI : VT m I) (ρ K : ℚ) (hρ : 0 < ρ) (hρ1 : ρ ≤ 1)
  (hK : 1 ≤ K) : WSC 2 m I ρ K := by
  let sf := wsSFBuild m hm I hI ρ K hρ hρ1 hK; have hw := b2HW sf; refine ⟨b2Segs sf, b2Pts sf, b2Seq sf, b2Fans sf,
    b2FSeg sf, b2Mgns m, b2SegLen sf, b2PtsLen sf, hw, ?_, ?_, ?_, ?_, ?_, ?_, ?_, fun l hm1 => b2Mgn sf l hm1, b2Span
    sf hK hw, (sf.fan.2 - sf.fan.1) / 2,
    by linarith [sf.hfan_sub.2.1], fun l => by simp only [b2Fans, subI, b2_ax_eq]; ring⟩
  · intro s hs; rcases mem_append.mp hs with h | h <;> rcases mem_map.mp h with ⟨u, hu, rfl⟩ <;>
      obtain ⟨hxL, hxR, hs1, hs2, _⟩ := sf.hseg_prop u hu <;>
      exact ⟨by rw [mapX_xL, b2_ax_eq]; simp; linarith, by rw [mapX_xR, b2_ax_eq]; simp
                                                           linarith, hs1, hs2, mapX_zero _ _ _ _⟩
  · intro i j heq; obtain ⟨bi, di, hdi, hi_eq, hi_seg⟩ := b2SegSplit sf i; obtain ⟨bj, dj, hdj, hj_eq, hj_seg⟩ :=
      b2SegSplit sf j; rw [hi_seg, hj_seg, mapX_xL, mapX_xL, b2_ax_eq, b2_ax_eq] at heq; have hsi := sf.hseg_prop _
      (getElem_mem (sf.hseg_len.symm ▸ hdi)); have hsj := sf.hseg_prop _ (getElem_mem (sf.hseg_len.symm ▸ hdj))
    have hbi : bi = bj := by
      cases bi <;> cases bj; · rfl
      · simp only [↓reduceIte, Bool.false_eq_true] at heq; exfalso
        linarith [hsi.1, hsi.2.1, hsj.1, hsj.2.1, (sf.segs[di]'(sf.hseg_len.symm ▸ hdi)).hx]
      · simp only [↓reduceIte, Bool.false_eq_true] at heq; exfalso
        linarith [hsi.1, hsi.2.1, hsj.1, hsj.2.1, (sf.segs[dj]'(sf.hseg_len.symm ▸ hdj)).hx]
      · rfl
    subst hbi; have hv := cfv (sf.hxL_inj ⟨di, sf.hseg_len.symm ▸ hdi⟩ ⟨dj, sf.hseg_len.symm ▸ hdj⟩ (by linarith))
    dsimp at hv; exact Fin.ext (by omega)
  · refine ⟨fun l => (axLt (b2_lt (b2Side l))).mpr sf.hfan_sub.2.1,
      fun l => by simp only [b2Fans, subI, b2_ax_eq]
                  cases b2Side l <;> simp only [↓reduceIte, Bool.false_eq_true] <;> constructor <;>
                    linarith [sf.hfan_sub.1, sf.hfan_sub.2.1, sf.hfan_sub.2.2],
      fun l₁ l₂ h12 => ?_⟩
    have h2 : l₁.val < 2 ∧ l₂.val < 2 := ⟨by simpa [wF] using l₁.isLt, by simpa [wF] using l₂.isLt⟩; have hb1 : b2Side
      l₁ = false := (by simp [b2Side]; omega); have hb2 : b2Side l₂ = true := (by simp [b2Side]; omega); simp
      only [b2Fans, subI, hb1, hb2, b2_ax_eq, ↓reduceIte, Bool.false_eq_true]; linarith [sf.hfan_sub.1, sf.hfan_sub.2.2]
  · intro l₁ l₂ d₁ d₂ heq; have hv := cfv heq; dsimp [b2FSeg] at hv
    have h2 : l₁.val < 2 ∧ l₂.val < 2 := ⟨by simpa [wF] using l₁.isLt, by simpa [wF] using l₂.isLt⟩
    cases hb1 : b2Side l₁ <;> cases hb2 : b2Side l₂ <;> simp_all [b2Side] <;> exact ⟨Fin.ext (by omega),
      Fin.ext (by omega)⟩
  · intro j; obtain ⟨b, d, hd, hj_eq, _⟩ := b2SegSplit sf j
    refine ⟨⟨if b then 1 else 0, by rw [wF]; cases b <;> decide⟩, ⟨d, hd⟩, Fin.ext ?_⟩
    dsimp [b2FSeg, b2Side]; cases b <;> simp_all
  · intro l d; have hl := sf.hfan_loc d; dsimp only; rw [b2SegFan sf l d]; simp only [b2Fans, subI, mapX_xL, mapX_xR,
      ← axComp]; exact ⟨(axLt (b2_lt _)).mpr hl.1, (axLt (b2_lt _)).mpr hl.2.1, (axLt (b2_lt _)).mpr hl.2.2⟩
  · refine ⟨fun l d => ?_, fun t ht l hlo hhi => ?_⟩
    · obtain ⟨t₀, ht₀, hpt₀, hsq₀⟩ := sf.hwit_fans.1 d; let idx := (if b2Side l then sf.pts.length else 0) + t₀
      have hidx : idx < (b2Pts sf).length :=
        (by simp only [idx, b2Pts, length_append, length_map]; cases b2Side l <;> simp <;> omega)
      exact ⟨idx, hidx, by rw [b2PtsGet sf (b2Side l) t₀ ht₀ hidx, b2SegFan sf l d, mapX_xL, hpt₀],
        Fin.ext (by rw [b2SeqGet sf hw (b2Side l) t₀ ht₀ hidx, hsq₀]; rfl)⟩
    · obtain ⟨bt, t0, ht0, _, hpt_eq, _⟩ := b2PtsSplit sf hw ht; have hpb := b2PtsBnd sf _ (getElem_mem ht0)
      have hsb : b2Side l = bt := by
        rw [hpt_eq] at hlo hhi; simp only [b2Fans, subI, b2_ax_eq] at hlo hhi
        cases hb : b2Side l <;> cases hbt : bt <;> simp_all <;> exfalso <;> linarith [sf.hfan_sub.1, sf.hfan_sub.2.2]
      rw [hpt_eq] at hlo hhi; simp only [b2Fans, subI, hsb] at hlo hhi; obtain ⟨d, hd⟩ := sf.hwit_fans.2 t0 ht0 ((axLe
        (b2_lt bt)).mp hlo) ((axLe (b2_lt bt)).mp hhi); exact ⟨d, by rw [hpt_eq, hd, b2SegFan sf l d, hsb, mapX_xL]⟩
end WSBase2
section WSM1
variable {k' : Nat} {I : Fin 1 → ℚ × ℚ} {ρ K : ℚ}
section
variable (S2 : WSC (k' + 2) 2 wsTpl2 ρ K)
private abbrev m1R (l : Fin (wF (k' + 3) 1)) : Fin (wF (k' + 2) 2) :=
  ⟨l.val / 2, by have := l.isLt; simp only [wF] at this; omega⟩
private def wsM1W : ℚ := S2.fanW / (16 * (K + 2))
private def m1Seg (l : Fin (wF (k' + 3) 1)) : Fin S2.segs.length := S2.fanSeg (m1R l) ⟨l.val % 2, Nat.mod_lt _
  (by decide)⟩
private def m1Fans (I : Fin 1 → ℚ × ℚ) (l : Fin (wF (k' + 3) 1)) : ℚ × ℚ := let x := S2.segs[(m1Seg S2 l).val].xL
  let h := wsM1W S2; let mid := ((I ⟨0, by decide⟩).1 + (I ⟨0, by decide⟩).2) / 2
  (x - h * mid, x + h * (1 - mid))
private def m1Mgns (l : Fin (wF (k' + 3) 1)) : ℚ :=
  if l.val % 2 = 0 then S2.segs[(m1Seg S2 l).val].xL + S2.fanW / 16 else S2.margins (m1R l)
private theorem wsM1W_pos (hK : 1 ≤ K) : 0 < wsM1W S2 := div_pos S2.hfanW_pos (by linarith)
private theorem m1FanBnd (hI : VT 1 I) (hK : 1 ≤ K)
    (l : Fin (wF (k' + 3) 1)) :
    let a_r := (S2.fans (m1R l)).1; let b_r := (S2.fans (m1R l)).2; let x := S2.segs[(m1Seg S2 l).val].xL
    let f := m1Fans S2 I l
    f.2 - f.1 = wsM1W S2 ∧ a_r < f.1 ∧ f.2 < b_r ∧
    (l.val % 2 = 0 → a_r + S2.fanW / 8 < x ∧ x < a_r + 3 * S2.fanW / 8 ∧
      f.2 < x + S2.fanW / 16 ∧ x + S2.fanW / 16 < a_r + 7 * S2.fanW / 16 ∧ a_r + 7 * S2.fanW / 16 < b_r) ∧
    (l.val % 2 ≠ 0 → a_r + 5 * S2.fanW / 8 < x ∧ x < a_r + 7 * S2.fanW / 8 ∧ a_r + 9 * S2.fanW / 16 < f.1) := by
  intro a_r b_r x f; have hhw := S2.hfanW (m1R l); have hwp := S2.hfanW_pos; have hp := wsM1W_pos S2 hK; have hmid0 :
    (0 : ℚ) < ((I ⟨0, by decide⟩).1 + (I ⟨0, by decide⟩).2) / 2 :=
    (by linarith [hI.hbnd ⟨0, by decide⟩, hI.hord ⟨0, by decide⟩]); have hmid1 : ((I ⟨0, by decide⟩).1 + (I ⟨0,
    by decide⟩).2) / 2 < 1 := (by linarith [hI.hbnd ⟨0, by decide⟩, hI.hord ⟨0, by decide⟩])
  have h16 : 16 * wsM1W S2 < S2.fanW := by
    dsimp only [wsM1W]; rw [div_eq_mul_inv]
    have hinv : (16 * (K + 2))⁻¹ < (16 : ℚ)⁻¹ := inv_strictAnti₀ (by linarith) (by linarith); nlinarith
  have hm1 : wsM1W S2 * (((I ⟨0, by decide⟩).1 + (I ⟨0, by decide⟩).2) / 2) < wsM1W S2 := (by nlinarith)
  have hm2 : wsM1W S2 * (1 - ((I ⟨0, by decide⟩).1 + (I ⟨0, by decide⟩).2) / 2) < wsM1W S2 := (by nlinarith)
  have h0 : l.val % 2 = 0 → a_r + S2.fanW / 8 < x ∧ x < a_r + 3 * S2.fanW / 8 ∧
      a_r < f.1 ∧ f.2 < b_r ∧ f.2 < x + S2.fanW / 16 ∧ x + S2.fanW / 16 < a_r + 7 * S2.fanW / 16 ∧
      a_r + 7 * S2.fanW / 16 < b_r := fun h => by
    have hloc := S2.hfanSeg_loc (m1R l) ⟨0, by decide⟩
    have hxeq : x = S2.segs[(S2.fanSeg (m1R l) ⟨0, by decide⟩).val].xL := congrArg (fun u : Fin S2.segs.length =>
      S2.segs[u.val].xL) (by dsimp [m1Seg]; congr 1; exact Fin.ext h); simp only [subI, wsTpl2, ax, hhw] at hloc; dsimp
      only [f, m1Fans]; rw [← hxeq] at hloc; refine
      ⟨by linarith, by linarith, by linarith, by linarith, by linarith, by linarith, by linarith⟩
  have h1 : l.val % 2 ≠ 0 → a_r + 5 * S2.fanW / 8 < x ∧ x < a_r + 7 * S2.fanW / 8 ∧
      a_r < f.1 ∧ f.2 < b_r ∧ a_r + 9 * S2.fanW / 16 < f.1 := fun h => by
    have hloc := S2.hfanSeg_loc (m1R l) ⟨1, by decide⟩
    have hxeq : x = S2.segs[(S2.fanSeg (m1R l) ⟨1, by decide⟩).val].xL := congrArg (fun u : Fin S2.segs.length =>
      S2.segs[u.val].xL) (by dsimp [m1Seg]; congr 1; exact Fin.ext (by dsimp; omega))
    simp only [subI, wsTpl2, ax, hhw] at hloc; dsimp only [f, m1Fans]; rw [← hxeq] at hloc
    refine ⟨by linarith, by linarith, by linarith, by linarith, by linarith⟩
  refine ⟨by dsimp [f, m1Fans]; ring,
    by by_cases hev : l.val % 2 = 0; exact (h0 hev).2.2.1; exact (h1 hev).2.2.1,
    by by_cases hev : l.val % 2 = 0; exact (h0 hev).2.2.2.1; exact (h1 hev).2.2.2.1,
    fun hev => let z := h0 hev; ⟨z.1, z.2.1, z.2.2.2.2.1, z.2.2.2.2.2.1, z.2.2.2.2.2.2⟩,
    fun hne => let z := h1 hne; ⟨z.1, z.2.1, z.2.2.2.2⟩⟩
private theorem m1Mgn (hI : VT 1 I) (hρ1 : ρ ≤ 1) (hK : 1 ≤ K)
    (l : Fin (wF (k' + 3) 1)) :
    let a_l := (m1Fans S2 I l).1; let b_l := (m1Fans S2 I l).2; let c_l := m1Mgns S2 l
    let s_last := S2.segs[(m1Seg S2 l).val]
    b_l < c_l ∧ c_l < 1 ∧ (∀ l' : Fin (wF (k' + 3) 1), l.val < l'.val → c_l < (m1Fans S2 I l').1) ∧
    (∀ _ : Fin 1, c_l < s_last.xR) ∧ K * (b_l - a_l) < c_l - b_l ∧ (∀ x ∈ S2.pts, b_l < x → c_l < x) ∧
    (∀ x : ℚ, s_last.xL ≤ x → x ≤ c_l → ∀ j : Fin S2.segs.length,
      j ≠ m1Seg S2 l → S2.segs[j.val].active x → s_last.eval x < S2.segs[j.val].eval x) := by
  let r := m1R l; have hwp := S2.hfanW_pos; have hhw := S2.hfanW r; have hp := wsM1W_pos S2 hK; obtain ⟨hw_eq, hfl_lo,
    hfr_hi, hb0, hb1⟩ := m1FanBnd S2 hI hK l; obtain ⟨hmb, hm1_lt, hm_sep, hm_xR, hm_K, hm_pts, hm_eval⟩ := S2.hmargins
    r (by decide); have hmid0 : 0 < ((I ⟨0, by decide⟩).1 + (I ⟨0, by decide⟩).2) / 2 :=
    (by linarith only [hI.hbnd ⟨0, by decide⟩, hI.hord ⟨0, by decide⟩]); have hmid1 : 0 < 1 - ((I ⟨0, by decide⟩).1 + (I
    ⟨0, by decide⟩).2) / 2 := (by linarith only [hI.hbnd ⟨0, by decide⟩, hI.hord ⟨0, by decide⟩]); have hxb_lt :
    S2.segs[(m1Seg S2 l).val].xL < (m1Fans S2 I l).2 := (by dsimp only [m1Fans]; nlinarith only [hp, hmid1]); by_cases
    hev : l.val % 2 = 0
  · obtain ⟨hx0_lo, _, hf2_c, hc_mid, hc_br⟩ := hb0 hev
    have hs_eq : m1Seg S2 l = S2.fanSeg r ⟨0, by decide⟩ := (by dsimp [m1Seg, r]; congr 1; exact Fin.ext hev)
    have hK_ineq : (K + 1) * wsM1W S2 < S2.fanW / 16 := by
      have h1 : (K + 1) * wsM1W S2 = S2.fanW * ((K + 1) / (16 * (K + 2))) := (by dsimp only [wsM1W]; ring)
      have h2 : (K + 1) / (16 * (K + 2)) < 1 / 16 :=
        (by rw [div_lt_div_iff₀ (by linarith only [hK]) (by linarith only)]; linarith only [hK])
      nlinarith only [h1, h2, hwp]
    have hxle : (m1Fans S2 I l).2 ≤ S2.segs[(m1Seg S2 l).val].xL + wsM1W S2 :=
      (by dsimp only [m1Fans]; nlinarith only [hp, hmid0]); dsimp only; simp only [m1Mgns, hev, ↓reduceIte]
    refine ⟨hf2_c, lt_trans (by linarith only [hc_mid, hc_br] : _ < (S2.fans r).2) (S2.hfans_valid.hbnd r).2,
      fun l' hl' => ?_, fun _ => by
        rw [congrArg (fun u : Fin S2.segs.length => S2.segs[u.val].xR) hs_eq]
        exact lt_trans (by linarith only [hc_mid, hc_br]) (S2.hfanSeg_loc r ⟨0, by decide⟩).2.2,
      by rw [hw_eq]; linarith only [hK_ineq, hxle], fun x hx hbx => ?_, fun x hxs hxc j hj hact => ?_⟩
    · obtain ⟨_, hfl', _, _, hb1'⟩ := m1FanBnd S2 hI hK l'; by_cases hr' : (m1R l').val = r.val
      · have hrr' : S2.fans (m1R l') = S2.fans r := congrArg S2.fans (Fin.ext hr')
        have hf1' := (hb1' (by dsimp [m1R, r] at hr'; omega)).2.2; rw [hrr'] at hf1'; linarith only [hc_mid, hf1', hwp]
      · have hsep := S2.hfans_valid.hsep r (m1R l') (by change l.val / 2 < l'.val / 2; dsimp [m1R, r] at hr'; omega)
        linarith only [hc_mid, hc_br, hsep, hfl']
    · by_contra hle; obtain ⟨t, ht, rfl⟩ := mem_iff_getElem.mp hx
      obtain ⟨⟨dv, hdv⟩, hd⟩ := S2.hwit_fans.2 t ht r (by linarith only [hfl_lo, hw_eq, hp, hbx])
        (by linarith only [hle, hc_mid, hc_br])
      have : dv = 0 ∨ dv = 1 := (by omega); rcases this with rfl | rfl
      · linarith only [hd, hbx, hxb_lt, congrArg (fun u : Fin S2.segs.length => S2.segs[u.val].xL) hs_eq]
      · have hloc1 := S2.hfanSeg_loc r ⟨1, by decide⟩; simp only [subI, wsTpl2, ax] at hloc1
        linarith only [hd, hhw, hloc1.1, hle, hc_mid, hwp]
    · obtain ⟨r', d', rfl⟩ := S2.hfanSeg_surj j; rcases ltri r'.val r.val with hr'_lt | hr'_eq | hr'_gt
      · obtain ⟨_, _, hm_sep', _, hm_K', _, _⟩ := S2.hmargins r' (by decide); have hloc' := S2.hfanSeg_loc r' d'; simp
          only [subI] at hloc'; have hs_xL : S2.segs[(S2.fanSeg r' d').val].xL < (S2.fans r').2 := lt_trans hloc'.2.1
          (axOpen (S2.hfans_valid.hord r') (lt_trans (wsTpl2Ok.hbnd d').1 (wsTpl2Ok.hord d')) (wsTpl2Ok.hbnd d').2).2
        have hk : S2.fanW ≤ K * ((S2.fans r').2 - (S2.fans r').1) := (by rw [S2.hfanW r']; nlinarith only [hK, hwp])
        have hdx : S2.fanW < x - S2.segs[(S2.fanSeg r' d').val].xL :=
          (by linarith only [hs_xL, hm_K', hk, hm_sep' r hr'_lt, hx0_lo, hxs, hwp]); obtain ⟨_, _, hsl_j1, _, hzj⟩ :=
          S2.hseg_prop _ (getElem_mem (S2.fanSeg r' d').isLt); obtain ⟨_, _, _, hsl_l2, hzl⟩ := S2.hseg_prop _
          (getElem_mem (m1Seg S2 l).isLt); rw [eval_eq_of_zero _ hzj x, eval_eq_of_zero _ hzl x]; have h1 : S2.fanW <
          S2.segs[(S2.fanSeg r' d').val].slope * (x - S2.segs[(S2.fanSeg r' d').val].xL) :=
          (by nlinarith only [hdx, hsl_j1, hwp])
        have h2 : S2.segs[(m1Seg S2 l).val].slope * (x - S2.segs[(m1Seg S2 l).val].xL) ≤
            2 * (S2.fanW / 16) := by nlinarith only [hxs, hxc, hsl_l2, hwp, hρ1]
        linarith only [h1, h2, hwp]
      · have : r' = r := Fin.ext hr'_eq; subst this; rcases d' with ⟨_ | _ | dv, hdv⟩; · exfalso; exact hj hs_eq.symm
        · have hloc1 := S2.hfanSeg_loc r ⟨1, by decide⟩; simp only [subI, wsTpl2, ax] at hloc1
          linarith only [hxc, hc_mid, hhw, hloc1.1, hact.1, hwp]
        · omega
      · have hloc' := S2.hfanSeg_loc r' d'; simp only [subI] at hloc'; have hsub' := (axOpen (S2.hfans_valid.hord r')
          (wsTpl2Ok.hbnd d').1 (lt_trans (wsTpl2Ok.hord d') (wsTpl2Ok.hbnd d').2)).1; linarith only [hxc, hc_mid, hc_br,
          S2.hfans_valid.hsep r r' hr'_gt, hsub', hloc'.1, hact.1]
  · have hs_eq : m1Seg S2 l = S2.fanSeg r ⟨1, by decide⟩ :=
      (by dsimp [m1Seg, r]; congr 1; exact Fin.ext (by dsimp; omega))
    dsimp only; simp only [m1Mgns, hev, ↓reduceIte, hs_eq]
    have hK_lt : K * ((m1Fans S2 I l).2 - (m1Fans S2 I l).1) < S2.margins r - (m1Fans S2 I l).2 := by
      have h16 : wsM1W S2 < S2.fanW :=
        (by dsimp only [wsM1W]; rw [div_lt_iff₀ (by linarith only [hK])]; nlinarith only [hK, hwp])
      rw [hw_eq]; rw [hhw] at hm_K; linarith only [mlL h16 (by linarith only [hK] : 0 < K), hm_K, hfr_hi]
    refine ⟨by linarith only [hmb, hfr_hi], hm1_lt, fun l' hl' => ?_, fun _ => hm_xR ⟨1, by decide⟩, hK_lt,
                 fun x hx hbx => ?_, hm_eval⟩
    · have hfl' := (m1FanBnd S2 hI hK l').2.1
      linarith only [hm_sep (m1R l') (by change l.val / 2 < l'.val / 2; omega), hfl']
    · apply hm_pts x hx; by_contra hle; obtain ⟨t, ht, rfl⟩ := mem_iff_getElem.mp hx; obtain ⟨⟨dv, hdv⟩, hd⟩ :=
        S2.hwit_fans.2 t ht r (by linarith only [hfl_lo, hw_eq, hp, hbx]) (by linarith only [hle])
      have : dv = 0 ∨ dv = 1 := (by omega); rcases this with rfl | rfl
      · have hloc0 := S2.hfanSeg_loc r ⟨0, by decide⟩; simp only [subI, wsTpl2, ax] at hloc0
        linarith only [hd, hhw, hloc0.2.1, (hb1 hev).2.2, hw_eq, hp, hbx, hwp]
      · linarith only [hd, congrArg (fun u : Fin S2.segs.length => S2.segs[u.val].xL) hs_eq, hxb_lt, hbx]
private theorem m1Span (hI : VT 1 I) (hK : 1 ≤ K)
    :
    ∀ (t : Nat) (ht : t < S2.pts.length),
      (∀ l : Fin (wF (k' + 3) 1), ¬ ((m1Fans S2 I l).1 ≤ S2.pts[t] ∧ S2.pts[t] ≤ (m1Fans S2 I l).2)) →
      ∀ l : Fin (wF (k' + 3) 1), (m1Fans S2 I l).2 < S2.pts[t] →
      let s_win := S2.segs[(S2.seq[t]'(S2.hw.hlen ▸ ht)).val]
      K * ((m1Fans S2 I l).2 - s_win.xL) < S2.pts[t] - s_win.xL := by
  have hmid0 : (0 : ℚ) < ((I ⟨0, by decide⟩).1 + (I ⟨0, by decide⟩).2) / 2 :=
    (by linarith [hI.hbnd ⟨0, by decide⟩, hI.hord ⟨0, by decide⟩]); have hmid1 : ((I ⟨0, by decide⟩).1 + (I ⟨0,
    by decide⟩).2) / 2 < 1 := (by linarith [hI.hbnd ⟨0, by decide⟩, hI.hord ⟨0, by decide⟩]); intro t ht hnot l hl_lt
  have hnot_S2 : ∀ r' : Fin (wF (k' + 2) 2), ¬ ((S2.fans r').1 ≤ S2.pts[t] ∧ S2.pts[t] ≤ (S2.fans r').2) :=
    fun r' ⟨h1, h2⟩ => by
      obtain ⟨d', hd'⟩ := S2.hwit_fans.2 t ht r' h1 h2
      let l' : Fin (wF (k' + 3) 1) := ⟨2 * r'.val + d'.val, by have := r'.isLt; have := d'.isLt; simp only [wF]; omega⟩
      have hidx : m1Seg S2 l' = S2.fanSeg r' d' :=
        (by dsimp only [m1Seg, m1R]; congr 1 <;> exact Fin.ext (by dsimp [l']; omega)); have hwp := wsM1W_pos S2 hK
      have hxeq := congrArg (fun u : Fin S2.segs.length => S2.segs[u.val].xL) hidx; exact hnot l'
        ⟨by dsimp only [m1Fans]; rw [hd', ← hxeq]; nlinarith, by dsimp only [m1Fans]; rw [hd', ← hxeq]; nlinarith⟩
  obtain ⟨hw_eq, hfl, hfr, _, _⟩ := m1FanBnd S2 hI hK l; have hbr : (S2.fans (m1R l)).2 < S2.pts[t] := by
    by_contra hle; exact hnot_S2 (m1R l) ⟨by linarith [wsM1W_pos S2 hK], by linarith⟩
  have hsp := S2.hspan t ht hnot_S2 (m1R l) hbr; dsimp only at hsp
  exact lt_trans (mlL (by linarith) (by linarith : 0 < K)) hsp
end
private def wsM1Build (k' : Nat) (I : Fin 1 → ℚ × ℚ) (hI : VT 1 I) (ρ K : ℚ) (_hρ : 0 < ρ) (hρ1 : ρ ≤ 1) (hK : 1 ≤ K)
  (S2 : WSC (k' + 2) 2 wsTpl2 ρ K) : WSC (k' + 3) 1 I ρ K := by
  let fanSeg : Fin (wF (k' + 3) 1) → Fin 1 → Fin S2.segs.length := fun l _ => m1Seg S2 l
  refine ⟨S2.segs, S2.pts, S2.seq, m1Fans S2 I, fanSeg, m1Mgns S2,
    by rw [S2.hseg_len, wF]; ring, by rw [S2.hpts_len, wF, wE]; ring,
    S2.hw, S2.hseg_prop, S2.hxL_inj, ?_, ?_, ?_, ?_, ?_,
    fun l _ => m1Mgn S2 hI hρ1 hK l, m1Span S2 hI hK, wsM1W S2, wsM1W_pos S2 hK, fun l => (m1FanBnd S2 hI hK l).1⟩
  · refine ⟨fun l => by linarith [(m1FanBnd S2 hI hK l).1, wsM1W_pos S2 hK],
      fun l => let ⟨_, h1, h2, _, _⟩ := m1FanBnd S2 hI hK l
               ⟨lt_trans (S2.hfans_valid.hbnd (m1R l)).1 h1, lt_trans h2 (S2.hfans_valid.hbnd (m1R l)).2⟩,
      fun l₁ l₂ h12 => ?_⟩
    obtain ⟨_, _, hfr1, hb0, _⟩ := m1FanBnd S2 hI hK l₁; obtain ⟨_, hfl2, _, _, hb1'⟩ := m1FanBnd S2 hI hK l₂
    by_cases hr : (m1R l₁).val = (m1R l₂).val
    · have hrr : S2.fans (m1R l₂) = S2.fans (m1R l₁) := congrArg S2.fans (Fin.ext hr.symm)
      obtain ⟨_, _, h2, hc, _⟩ := hb0 (by dsimp [m1R] at hr; omega)
      have hf1' := (hb1' (by dsimp [m1R] at hr; omega)).2.2; rw [hrr] at hf1'; linarith
    · linarith [S2.hfans_valid.hsep (m1R l₁) (m1R l₂) (by change l₁.val / 2 < l₂.val / 2; dsimp [m1R] at hr; omega)]
  · intro l₁ l₂ d₁ d₂ heq; have h1 := S2.hfanSeg_inj _ _ _ _ heq; have hdiv : l₁.val / 2 = l₂.val / 2 := cfv h1.1
    have hmod : l₁.val % 2 = l₂.val % 2 := cfv h1.2; exact ⟨Fin.ext (by omega), Fin.ext (by omega)⟩
  · intro j; obtain ⟨r, d, hd⟩ := S2.hfanSeg_surj j; let l : Fin (wF (k' + 3) 1) := ⟨2 * r.val + d.val,
      by have := r.isLt; have := d.isLt; simp only [wF]; omega⟩; refine ⟨l, ⟨0, Nat.zero_lt_one⟩, ?_⟩
    dsimp only [fanSeg, m1Seg, m1R]; rw [← hd]; congr 1 <;> exact Fin.ext (by dsimp [l]; omega)
  · intro l d; rw [show d = ⟨0, Nat.zero_lt_one⟩ from Fin.ext (by omega)]; dsimp only [fanSeg]
    have hwp := wsM1W_pos S2 hK; have hord := hI.hord ⟨0, by decide⟩
    obtain ⟨hw_eq, _, hf2, _, _⟩ := m1FanBnd S2 hI hK l
    exact ⟨by simp only [subI, ax, hw_eq]; dsimp only [m1Fans]; nlinarith,
      by simp only [subI, ax, hw_eq]; dsimp only [m1Fans]; nlinarith,
      lt_trans hf2 (S2.hfanSeg_loc (m1R l) ⟨l.val % 2, Nat.mod_lt _ (by decide)⟩).2.2⟩
  · refine ⟨fun l d => by
      rw [show d = ⟨0, Nat.zero_lt_one⟩ from Fin.ext (by omega)]
      exact S2.hwit_fans.1 (m1R l) ⟨l.val % 2, Nat.mod_lt _ (by decide)⟩, fun t ht l hlo hhi => ?_⟩
    obtain ⟨_, hfl, hfr, hb0, hb1⟩ := m1FanBnd S2 hI hK l
    obtain ⟨d, hd⟩ := S2.hwit_fans.2 t ht (m1R l) (le_trans hfl.le hlo) (le_trans hhi hfr.le)
    have hd_eq : d.val = l.val % 2 := by
      have hdlt := d.isLt; by_contra hne; by_cases hev : l.val % 2 = 0
      · have hloc1 := S2.hfanSeg_loc (m1R l) ⟨1, by decide⟩; simp only [subI, wsTpl2, ax, S2.hfanW (m1R l)] at hloc1
        rw [show d = ⟨1, by decide⟩ from Fin.ext (by dsimp; omega)] at hd; obtain ⟨_, _, h2, hc, _⟩ := hb0 hev; linarith
      · have hloc0 := S2.hfanSeg_loc (m1R l) ⟨0, by decide⟩; simp only [subI, wsTpl2, ax, S2.hfanW (m1R l)] at hloc0
        rw [show d = ⟨0, by decide⟩ from Fin.ext (by dsimp; omega)] at hd; linarith [(hb1 hev).2.2]
    refine ⟨⟨0, Nat.zero_lt_one⟩, ?_⟩; rw [hd]; dsimp only [fanSeg, m1Seg]
    exact congrArg (fun d' => S2.segs[(S2.fanSeg (m1R l) d').val].xL)
      (Fin.ext hd_eq : d = ⟨l.val % 2, Nat.mod_lt _ (by decide)⟩)
end WSM1
section MergeByFst
private def mergeByFst {β : Type*} : List (ℚ × β) → List (ℚ × β) → List (ℚ × β)
  | [], ys => ys | xs, [] => xs
  | (x, u) :: xs, (y, v) :: ys =>
      if x < y then (x, u) :: mergeByFst xs ((y, v) :: ys) else (y, v) :: mergeByFst ((x, u) :: xs) ys
private theorem mergeByFst_length {β : Type*} : ∀ (xs ys : List (ℚ × β)),
  (mergeByFst xs ys).length = xs.length + ys.length
  | [], ys => by simp [mergeByFst]
  | _ :: _, [] => by simp [mergeByFst]
  | (_, _) :: xs, (y, v) :: ys => by
      simp only [mergeByFst]; split_ifs <;>
        (first | rw [List.length_cons, mergeByFst_length xs _] | rw [List.length_cons,
          mergeByFst_length _ ys]) <;> simp <;> omega
private theorem memMbf {β : Type*} : ∀ (xs ys : List (ℚ × β)) (p : ℚ × β), p ∈ mergeByFst xs ys ↔ p ∈ xs ∨ p ∈ ys
  | [], ys, _ => by simp [mergeByFst]
  | _ :: _, [], _ => by simp [mergeByFst]
  | (_, _) :: xs, (y, v) :: ys, p => by
      simp only [mergeByFst]; split_ifs <;>
        (first | rw [mem_cons, memMbf xs _] | rw [mem_cons, memMbf _ ys]) <;>
        simp only [mem_cons] <;> tauto
private theorem chainConsIff {α : Type*} (R : α → α → Prop) (x : α) (l : List α) : (x :: l).IsChain R ↔ (∀ y, l.head? =
  some y → R x y) ∧ l.IsChain R := by
  cases l with
  | nil => simp
  | cons y ys => exact ⟨fun h => let ⟨h1, h2⟩ := isChain_cons_cons.mp h; ⟨fun _ hy => by cases hy; exact h1, h2⟩,
      fun ⟨h1, h2⟩ => List.IsChain.cons_cons (h1 y rfl) h2⟩
private theorem chainMemGt {α : Type*} {R : α → α → Prop} {x : α} {xs : List α} (hc : (x :: xs).IsChain R) (htr : ∀ {a b
  c}, R a b → R b c → R a c) : ∀ z ∈ xs, R x z := by
  induction xs generalizing x with
  | nil => intro _ hz; simp at hz
  | cons y ys ih =>
      intro z hz; rcases isChain_cons_cons.mp hc with ⟨h1, h2⟩
      exact (mem_cons.mp hz).elim (fun e => e ▸ h1) (fun hz' => htr h1 (ih h2 z hz'))
private theorem mbfHeadMin {β : Type*} (xs ys : List (ℚ × β)) (hx : xs.IsChain (fun a b => a.1 < b.1)) (hy : ys.IsChain
  (fun a b => a.1 < b.1)) {m : ℚ × β} (hm : (mergeByFst xs ys).head? = some m) : (xs.head? = some m ∨ ys.head? = some m)
  ∧ ∀ z ∈ xs ++ ys, m.1 ≤ z.1 := by
  have hall : ∀ {a : ℚ × β} {as : List (ℚ × β)}, (a :: as).IsChain (fun u v => u.1 < v.1) → ∀ z ∈ a :: as, a.1 ≤ z.1 :=
    fun hc z hz => (mem_cons.mp hz).elim (fun e => e ▸ le_rfl) (fun hz' => (chainMemGt hc lt_trans z hz').le)
  rcases xs with _ | ⟨⟨x1, x2⟩, xs⟩ <;> rcases ys with _ | ⟨⟨y1, y2⟩, ys⟩; · simp [mergeByFst] at hm
  · simp [mergeByFst] at hm; subst hm; exact ⟨Or.inr rfl, fun z hz => hall hy z (by simpa using hz)⟩
  · simp [mergeByFst] at hm; subst hm; exact ⟨Or.inl rfl, fun z hz => hall hx z (by simpa using hz)⟩
  · simp only [mergeByFst] at hm
    split_ifs at hm with hxy <;> simp only [head?_cons, Option.some.injEq] at hm <;> subst hm
    · exact ⟨Or.inl rfl, fun z hz => (mem_append.mp hz).elim (hall hx z) (fun h2 => le_trans hxy.le (hall hy z h2))⟩
    · exact ⟨Or.inr rfl, fun z hz => (mem_append.mp hz).elim (fun h1 =>
        le_trans (not_lt.mp hxy) (hall hx z h1)) (hall hy z)⟩
private theorem chainMbf {β : Type*} (P : (ℚ × β) → (ℚ × β) → Prop) : ∀ (xs ys : List (ℚ × β)), xs.IsChain (fun a b =>
  a.1 < b.1 ∧ P a b) → ys.IsChain (fun a b => a.1 < b.1 ∧ P a b) → (∀ a ∈ xs, ∀ b ∈ ys, a.1 ≠ b.1) → (∀ a ∈ xs, ∀ b ∈
  ys, a.1 < b.1 → (∀ m ∈ xs ++ ys, ¬ (a.1 < m.1 ∧ m.1 < b.1)) → P a b) → (∀ a ∈ xs, ∀ b ∈ ys, b.1 < a.1 → (∀ m ∈ xs ++
  ys, ¬ (b.1 < m.1 ∧ m.1 < a.1)) → P b a) → (mergeByFst xs ys).IsChain (fun a b => a.1 < b.1 ∧ P a b)
  | [], ys, _, hy, _, _, _ => by simpa [mergeByFst] using hy
  | _ :: _, [], hx, _, _, _, _ => by simpa [mergeByFst] using hx
  | (x, u) :: xs, (y, v) :: ys, hx, hy, hdisj, hlt, hgt => by
      have hx1 : ((x, u) :: xs).IsChain (fun a b => a.1 < b.1) := hx.imp fun _ _ h => h.1; have hy1 : ((y, v) ::
        ys).IsChain (fun a b => a.1 < b.1) := hy.imp fun _ _ h => h.1; have hxm : ∀ a ∈ xs, x < a.1 := fun a ha =>
        chainMemGt hx1 lt_trans a ha; have hym : ∀ b ∈ ys, y < b.1 := fun b hb => chainMemGt hy1 lt_trans b hb
      have hx' := ((chainConsIff _ _ _).mp hx).2; have hy' := ((chainConsIff _ _ _).mp hy).2; simp only [mergeByFst]
      split_ifs with hxy
      · have ih := chainMbf P xs ((y, v) :: ys) hx' hy
          (fun a ha b hb => hdisj a (mem_cons_of_mem _ ha) b hb)
          (fun a ha b hb hab hno => hlt a (mem_cons_of_mem _ ha) b hb hab fun m hm => (mem_append.mp hm).elim (fun h1 =>
            (mem_cons.mp h1).elim (fun e => e ▸ fun ⟨h, _⟩ => by linarith only [hxm a ha, h]) (fun h1' => hno m
            (List.mem_append_left _ h1'))) (fun h2 => hno m (List.mem_append_right _ h2)))
          (fun a ha b hb hba hno => hgt a (mem_cons_of_mem _ ha) b hb hba fun m hm =>
            (mem_append.mp hm).elim (fun h1 => (mem_cons.mp h1).elim
              (fun e => e ▸ fun ⟨h, _⟩ => by
                have hby : y ≤ b.1 := (mem_cons.mp hb).elim (fun e' => e' ▸ le_rfl) (fun hb' => (hym b hb').le)
                linarith only [hxy, hby, h])
              (fun h1' => hno m (List.mem_append_left _ h1')))
              (fun h2 => hno m (List.mem_append_right _ h2)))
        rw [chainConsIff]; refine ⟨fun m hm => ?_, ih⟩
        obtain ⟨hsrc, hmin⟩ := mbfHeadMin xs ((y, v) :: ys) (hx'.imp fun _ _ h => h.1) hy1 hm
        rcases hsrc with hx_h | hy_h; · exact ((chainConsIff _ _ _).mp hx).1 m hx_h
        · simp only [head?_cons, Option.some.injEq] at hy_h; subst hy_h
          refine ⟨hxy, hlt (x, u) mem_cons_self (y, v) mem_cons_self hxy fun z hz ⟨h1, h2⟩ => ?_⟩
          rcases mem_append.mp hz with hzx | hzy
          · rcases mem_cons.mp hzx with rfl | hzx'; · exact lt_irrefl _ h1
            · linarith only [h2, hmin z (List.mem_append_left _ hzx')]
          · linarith only [h2, hmin z (List.mem_append_right _ hzy)]
      · have hyx : y < x := lt_of_le_of_ne (not_lt.mp hxy) (hdisj (x, u) mem_cons_self (y, v) mem_cons_self).symm
        have ih := chainMbf P ((x, u) :: xs) ys hx hy'
          (fun a ha b hb => hdisj a ha b (mem_cons_of_mem _ hb))
          (fun a ha b hb hab hno => hlt a ha b (mem_cons_of_mem _ hb) hab fun m hm =>
            (mem_append.mp hm).elim (fun h1 => hno m (List.mem_append_left _ h1))
              (fun h2 => (mem_cons.mp h2).elim
                (fun e => e ▸ fun ⟨h, _⟩ => by
                  have hax : x ≤ a.1 := (mem_cons.mp ha).elim (fun e' => e' ▸ le_rfl) (fun ha' => (hxm a ha').le)
                  linarith only [hyx, hax, h])
                (fun h2' => hno m (List.mem_append_right _ h2'))))
          (fun a ha b hb hba hno => hgt a ha b (mem_cons_of_mem _ hb) hba fun m hm => (mem_append.mp hm).elim (fun h1 =>
            hno m (List.mem_append_left _ h1)) (fun h2 => (mem_cons.mp h2).elim (fun e => e ▸ fun ⟨h, _⟩ =>
            by linarith only [hym b hb, h]) (fun h2' => hno m (List.mem_append_right _ h2'))))
        rw [chainConsIff]; refine ⟨fun m hm => ?_, ih⟩
        obtain ⟨hsrc, hmin⟩ := mbfHeadMin ((x, u) :: xs) ys hx1 (hy'.imp fun _ _ h => h.1) hm
        rcases hsrc with hx_h | hy_h
        · simp only [head?_cons, Option.some.injEq] at hx_h; subst hx_h
          refine ⟨hyx, hgt (x, u) mem_cons_self (y, v) mem_cons_self hyx fun z hz ⟨h1, h2⟩ => ?_⟩
          rcases mem_append.mp hz with hzx | hzy; · linarith only [h2, hmin z (List.mem_append_left _ hzx)]
          · rcases mem_cons.mp hzy with rfl | hzy'; · exact lt_irrefl _ h1
            · linarith only [h2, hmin z (List.mem_append_right _ hzy')]
        · exact ((chainConsIff _ _ _).mp hy).1 m hy_h
private theorem chainFM {ι γ : Type*} [LinearOrder ι] (L : ι → List (ℚ × γ)) (P : (ℚ × γ) → (ℚ × γ) → Prop) : ∀ (js :
  List ι), js.IsChain (· < ·) → (∀ j ∈ js, (L j).IsChain (fun a b => a.1 < b.1 ∧ P a b)) → (∀ j₁ j₂, j₁ < j₂ → ∀ a ∈ L
  j₁, ∀ b ∈ L j₂, a.1 < b.1 ∧ P a b) → (js.map L).flatten.IsChain (fun a b => a.1 < b.1 ∧ P a b)
  | [], _, _, _ => by simp
  | [j], _, hL, _ => by simpa using hL j mem_cons_self
  | j₁ :: j₂ :: js, hch, hL, hsep => by
      rcases isChain_cons_cons.mp hch with ⟨hj12, hrest⟩
      have ih := chainFM L P (j₂ :: js) hrest (fun j hj => hL j (mem_cons_of_mem _ hj)) hsep
      simp only [map_cons, flatten_cons]; refine (hL j₁ mem_cons_self).append ih fun a ha b hb => ?_
      have hb' : b ∈ ((j₂ :: js).map L).flatten := by simpa only [map_cons, flatten_cons] using List.mem_of_mem_head? hb
      rcases mem_flatten.mp hb' with ⟨B, hB, hxB⟩; rcases mem_map.mp hB with ⟨j', hj', rfl⟩; have hj_lt : j₁ < j' :=
        (mem_cons.mp hj').elim (fun e => e ▸ hj12) (fun hj'' => lt_trans hj12 (chainMemGt hrest lt_trans j' hj''))
      exact hsep j₁ j' hj_lt a (List.mem_of_getLast? ha) b hxB
end MergeByFst
private theorem axInj {a b u v : ℚ} (hab : a < b) (h : ax a b u = ax a b v) : u = v :=
  le_antisymm ((axLe hab).mp h.le) ((axLe hab).mp h.symm.le)
private theorem cfgPtsOpen {k m : Nat} {I : Fin m → ℚ × ℚ} {ρ K : ℚ} (S : WSC k m I ρ K) (t : Nat) (ht : t <
  S.pts.length) : 0 < S.pts[t] ∧ S.pts[t] < 1 := by
  have ha := S.hw.hact t ht; have hs := S.hseg_prop _ (getElem_mem (S.seq[t]'(S.hw.hlen ▸ ht)).isLt)
  exact ⟨lt_of_lt_of_le hs.1 ha.1, lt_of_le_of_lt ha.2 hs.2.1⟩
private theorem cfgFSIn {k m : Nat} {I : Fin m → ℚ × ℚ} (hI : VT m I) {ρ K : ℚ} (S : WSC k m I ρ K) (l : Fin (wF k m))
  (d : Fin m) : (S.fans l).1 < S.segs[(S.fanSeg l d).val].xL ∧ S.segs[(S.fanSeg l d).val].xL < (S.fans l).2 := by
  have hloc := S.hfanSeg_loc l d; dsimp only [subI] at hloc; have h1 := axOpen (S.hfans_valid.hord l) (hI.hbnd d).1
    (lt_trans (hI.hord d) (hI.hbnd d).2); have h2 := axOpen (S.hfans_valid.hord l) (lt_trans (hI.hbnd d).1 (hI.hord d))
    (hI.hbnd d).2; exact ⟨lt_trans h1.1 hloc.1, lt_trans hloc.2.1 h2.2⟩
private theorem cfgWitFan {k m : Nat} {I : Fin m → ℚ × ℚ} {ρ K : ℚ} (S : WSC k m I ρ K) {t : Nat} (ht : t <
  S.pts.length) {l : Fin (wF k m)} (hlo : (S.fans l).1 ≤ S.pts[t]) (hhi : S.pts[t] ≤ (S.fans l).2) : ∃ d : Fin m,
  S.pts[t] = S.segs[(S.fanSeg l d).val].xL ∧ S.seq[t]'(S.hw.hlen ▸ ht) = S.fanSeg l d := by
  obtain ⟨d, hd⟩ := S.hwit_fans.2 t ht l hlo hhi; obtain ⟨t₁, ht₁, hpt₁, hsq₁⟩ := S.hwit_fans.1 l d
  have hte : t = t₁ := by
    by_contra hne; rcases lgt hne with h1 | h2; · linarith only [chainLtGet S.pts S.hw.hinc t t₁ h1 ht₁, hd, hpt₁]
    · linarith only [chainLtGet S.pts S.hw.hinc t₁ t h2 ht, hd, hpt₁]
  exact ⟨d, hd, by subst hte; exact hsq₁⟩
private theorem flatUnifGet {α : Type*} : ∀ (L : List (List α)) (W : Nat) (_ : ∀ b ∈ L, b.length = W) (j : Nat) (hj : j
  < L.length) (p : Nat) (hp : p < W) (htot : j * W + p < L.flatten.length), L.flatten[j * W + p]'htot =
  L[j][p]'(by rw [‹∀ b ∈ L, b.length = W› L[j] (getElem_mem hj)]; exact hp)
  | [], _, _, _, hj, _, _, _ => by simp at hj
  | b :: _, W, hW, 0, _, p, hp, htot => by
      have hb := hW b mem_cons_self; simp only [Nat.zero_mul, Nat.zero_add, flatten_cons, getElem_cons_zero]
      rw [getElem_append_left (by omega)]
  | b :: bs, W, hW, j + 1, hj, p, hp, htot => by
      have hb := hW b mem_cons_self; have hge : b.length ≤ (j + 1) * W + p := (by rw [hb, Nat.succ_mul]; omega); simp
        only [flatten_cons, getElem_cons_succ]; have hsub : (j + 1) * W + p - b.length = j * W + p :=
        (by rw [hb, Nat.succ_mul]; omega); have hlen' : j * W + p < bs.flatten.length :=
        (by have : (j + 1) * W + p < b.length + bs.flatten.length := (by simpa [flatten_cons] using htot); omega); rw
        [getElem_append_right hge]
      convert flatUnifGet bs W (fun c hc => hW c (mem_cons_of_mem _ hc)) j
        (Nat.lt_of_succ_lt_succ hj) p hp hlen' using 2
section WSM2
private abbrev A2 (k' m' : Nat) : Nat := wF (k' + 3) (m' + 1)
private abbrev B2 (k' m' : Nat) : Nat := wF (k' + 2) (A2 k' m')
private abbrev C2 (k' m' : Nat) : Nat := wF (k' + 3) (m' + 2)
private abbrev mL {m' : Nat} : Fin (m' + 1) := ⟨m', Nat.lt_succ_self m'⟩
private abbrev mP0 (m' : Nat) : 0 < m' + 1 := Nat.succ_pos m'
variable {k' m' : Nat} {I : Fin (m' + 2) → ℚ × ℚ} {ρ K : ℚ}
private abbrev M2H (I : Fin (m' + 2) → ℚ × ℚ) (ρ K : ℚ) : Prop := VT (m' + 2) I ∧ 0 < ρ ∧ ρ ≤ 1 ∧ 1 ≤ K
private def Λ {m' : Nat} (I : Fin (m' + 2) → ℚ × ℚ) : ℚ := ((I ⟨m', by omega⟩).2 + (I ⟨m' + 1, by omega⟩).1) / 2
private def tp {m' : Nat} (I : Fin (m' + 2) → ℚ × ℚ) : Fin (m' + 1) → ℚ × ℚ :=
  fun d => ((I ⟨d.val, by omega⟩).1 / Λ I, (I ⟨d.val, by omega⟩).2 / Λ I)
private def gm {m' : Nat} (I : Fin (m' + 2) → ℚ × ℚ) : ℚ := ((I ⟨m' + 1, by omega⟩).1 - (I ⟨m', by omega⟩).2) / Λ I
private def ηm {m' : Nat} (I : Fin (m' + 2) → ℚ × ℚ) : ℚ := (I ⟨m', by omega⟩).2 / Λ I
private def c0m {m' : Nat} (I : Fin (m' + 2) → ℚ × ℚ) : ℚ := (1 / Λ I) / (1 - ηm I) + 1
private def δm {m' : Nat} (I : Fin (m' + 2) → ℚ × ℚ) (ρ K : ℚ) : ℚ :=
  min (ρ / 4) (min (1 / (K + 2)) (gm I * Λ I / (8 * (K + 2))))
private def ρp {m' : Nat} (I : Fin (m' + 2) → ℚ × ℚ) (ρ K : ℚ) : ℚ := δm I ρ K / 4
private def ρs2 {m' : Nat} (I : Fin (m' + 2) → ℚ × ℚ) (ρ K : ℚ) : ℚ := min (δm I ρ K / 4) (Λ I / (2 * (K + 2)))
private def Kp {m' : Nat} (I : Fin (m' + 2) → ℚ × ℚ) (ρ K : ℚ) : ℚ :=
  max (max K 2) (max (1 / Λ I + 4 / (δm I ρ K * Λ I)) (max (4 * c0m I / δm I ρ K) (K * c0m I)))
private abbrev S1 (k' : Nat) {m' : Nat} (I : Fin (m' + 2) → ℚ × ℚ) (ρ K : ℚ) :=
  WSC (k' + 3) (m' + 1) (tp I) (ρp I ρ K) (Kp I ρ K)
private def fP (S' : S1 k' I ρ K) (i : Fin (A2 k' m')) : ℚ × ℚ := ((S'.fans i).1, (S'.fans i).1 + S'.fanW / Λ I)
private def jS {k' m' : Nat} (I : Fin (m' + 2) → ℚ × ℚ) {ρ K : ℚ} (S' : S1 k' I ρ K) : Fin (A2 k' m') → ℚ × ℚ :=
  fun i => subI (fP S' i) (I ⟨m' + 1, by omega⟩)
private abbrev S2T (k' : Nat) {m' : Nat} (I : Fin (m' + 2) → ℚ × ℚ) (ρ K : ℚ) (S' : S1 k' I ρ K) :=
  WSC (k' + 2) (A2 k' m') (jS I S') (ρs2 I ρ K) (Kp I ρ K)
private abbrev oS {k' m' : Nat} {I : Fin (m' + 2) → ℚ × ℚ} {ρ K : ℚ} {S' : S1 k' I ρ K} (Ss : S2T k' I ρ K S') (j : Fin
  (B2 k' m')) := Ss.hfans_valid.hord j
private abbrev o1 {k' m' : Nat} {I : Fin (m' + 2) → ℚ × ℚ} {ρ K : ℚ} (S' : S1 k' I ρ K) (i : Fin (A2 k' m')) :=
  S'.hfans_valid.hord i
private abbrev mg1 {k' m' : Nat} {I : Fin (m' + 2) → ℚ × ℚ} {ρ K : ℚ} (S' : S1 k' I ρ K) (i : Fin (A2 k' m')) :=
  S'.hmargins i (mP0 m')
private abbrev sSep {k' m' : Nat} {I : Fin (m' + 2) → ℚ × ℚ} {ρ K : ℚ} {S' : S1 k' I ρ K} (Ss : S2T k' I ρ K S') :=
  Ss.hfans_valid.hsep
private abbrev sBnd {k' m' : Nat} {I : Fin (m' + 2) → ℚ × ℚ} {ρ K : ℚ} {S' : S1 k' I ρ K} (Ss : S2T k' I ρ K S') :=
  Ss.hfans_valid.hbnd
private abbrev sSep1 {k' m' : Nat} {I : Fin (m' + 2) → ℚ × ℚ} {ρ K : ℚ} (S' : S1 k' I ρ K) := S'.hfans_valid.hsep
private abbrev sBnd1 {k' m' : Nat} {I : Fin (m' + 2) → ℚ × ℚ} {ρ K : ℚ} (S' : S1 k' I ρ K) := S'.hfans_valid.hbnd
private abbrev sp1 {k' m' : Nat} {I : Fin (m' + 2) → ℚ × ℚ} {ρ K : ℚ} (S' : S1 k' I ρ K) {idx : Nat} (hi : idx <
  S'.segs.length) := S'.hseg_prop _ (getElem_mem hi)
private abbrev spS {k' m' : Nat} {I : Fin (m' + 2) → ℚ × ℚ} {ρ K : ℚ} {S' : S1 k' I ρ K} (Ss : S2T k' I ρ K S') {idx :
  Nat} (hi : idx < Ss.segs.length) := Ss.hseg_prop _ (getElem_mem hi)
private theorem tpOk {m' : Nat} {I : Fin (m' + 2) → ℚ × ℚ} (hI : VT (m' + 2) I) : 0 < Λ I ∧ Λ I < (I ⟨m' + 1,
  by omega⟩).1 ∧ (I ⟨m', by omega⟩).2 < Λ I ∧ Λ I < 1 ∧ 0 < gm I ∧ ηm I < 1 ∧ 1 < c0m I ∧ VT (m' + 1) (tp I) := by
  have hm := hI.hbnd ⟨m', by omega⟩; have hm1 := hI.hbnd ⟨m' + 1, by omega⟩; have ho := hI.hord ⟨m', by omega⟩
  have hs := hI.hsep ⟨m', by omega⟩ ⟨m' + 1, by omega⟩ (by simp); have hlp : 0 < Λ I :=
    (by unfold Λ; linarith only [hm.1, ho, hs]); have hln : Λ I < (I ⟨m' + 1, by omega⟩).1 :=
    (by unfold Λ; linarith only [hs]); have hpl : (I ⟨m', by omega⟩).2 < Λ I := (by unfold Λ; linarith only [hs])
  have heta : ηm I < 1 := (by unfold ηm; rwa [div_lt_one hlp])
  refine ⟨hlp, hln, hpl, by linarith only [hln, hm1.2, hI.hord ⟨m' + 1, by omega⟩],
    div_pos (by linarith only [hs]) hlp, heta, by
      unfold c0m; linarith [div_pos (one_div_pos.mpr hlp) (sub_pos.mpr heta)],
    ⟨fun d => div_lt_div_of_pos_right (hI.hord ⟨d.val, by omega⟩) hlp, fun d => ⟨div_pos (hI.hbnd ⟨d.val,
      by omega⟩).1 hlp, by
      unfold tp; dsimp only; rw [div_lt_one hlp]; by_cases h : d.val = m'
      · rwa [show (⟨d.val, by omega⟩ : Fin (m' + 2)) = ⟨m', by omega⟩ from Fin.ext h]
      · exact lt_trans (lt_trans (hI.hsep ⟨d.val, by omega⟩ ⟨m', by omega⟩ (by dsimp; omega)) ho) hpl⟩,
     fun _ _ h => div_lt_div_of_pos_right (hI.hsep _ _ h) hlp⟩⟩
private theorem paOk (h : M2H I ρ K) :
    let δ := δm I ρ K; let ρ' := ρp I ρ K; let ρs := ρs2 I ρ K; let K' := Kp I ρ K
    0 < δ ∧ δ ≤ 1 / 4 ∧ δ ≤ ρ / 4 ∧ δ ≤ 1 / (K + 2) ∧ 2 * δ * ((K + 2) / Λ I) < gm I / 2 ∧
    0 < ρ' ∧ ρ' ≤ 1 ∧ ρ' = δ / 4 ∧ ρ' ≤ ρ ∧ 0 < ρs ∧ ρs ≤ 1 ∧ ρs ≤ δ / 4 ∧ ρs * ((K + 2) / Λ I) < 1 ∧
    (1 + δ) * (1 + ρs) ≤ 1 + 2 * δ ∧ (1 + δ) * (1 + ρs) ≤ 1 + ρ ∧
    1 ≤ K ∧ K ≤ K' ∧ 2 ≤ K' ∧ 1 / Λ I + 4 / (δ * Λ I) ≤ K' ∧
    4 * c0m I / δ ≤ K' ∧ K * c0m I ≤ K' ∧ (K + 2) / Λ I < 1 / Λ I + 4 / (δ * Λ I) := by
  obtain ⟨hI, hρ, hρ1, hK⟩ := h; obtain ⟨hlp, _, _, _, hgap, _, _, _⟩ := tpOk hI; have hK2 : (0 : ℚ) < K + 2 :=
    (by linarith only [hK]); have hδ : 0 < δm I ρ K := lt_min (by positivity) (lt_min (by positivity) (by positivity))
  have hδr : δm I ρ K ≤ ρ / 4 := min_le_left _ _; have hδ14 : δm I ρ K ≤ 1 / 4 := (by linarith only [hδr, hρ1])
  have hδK : δm I ρ K ≤ 1 / (K + 2) := le_trans (min_le_right _ _) (min_le_left _ _); have hδg : δm I ρ K ≤ gm I * Λ I /
    (8 * (K + 2)) := le_trans (min_le_right _ _) (min_le_right _ _)
  have h2δg : 2 * δm I ρ K * ((K + 2) / Λ I) < gm I / 2 := by
    have h1 := mleR hδg (by positivity : 0 ≤ 2 * ((K + 2) / Λ I))
    have hEq : gm I * Λ I / (8 * (K + 2)) * (2 * ((K + 2) / Λ I)) = gm I / 4 := by
      rw [mul_div_assoc', div_mul_div_comm,
        show gm I * Λ I * (2 * (K + 2)) = gm I * (2 * Λ I * (K + 2)) by ring,
        show 8 * (K + 2) * Λ I = 4 * (2 * Λ I * (K + 2)) by ring, mul_div_mul_right _ _ (by positivity)]
    linarith only [h1, hEq, hgap]
  have hρs : 0 < ρs2 I ρ K := lt_min (by positivity) (by positivity)
  have hρsδ : ρs2 I ρ K ≤ δm I ρ K / 4 := min_le_left _ _; have hρsK : ρs2 I ρ K * ((K + 2) / Λ I) < 1 := by
    have h1 := mleR (min_le_right (δm I ρ K / 4) (Λ I / (2 * (K + 2)))) (by positivity : 0 ≤ (K + 2) / Λ I)
    have hEq : Λ I / (2 * (K + 2)) * ((K + 2) / Λ I) = 1 / 2 := by
      rw [div_mul_div_comm, show Λ I * (K + 2) = 1 * (Λ I * (K + 2)) by ring,
        show 2 * (K + 2) * Λ I = 2 * (Λ I * (K + 2)) by ring, mul_div_mul_right _ _ (by positivity)]
    unfold ρs2; linarith [h1, hEq]
  have hm2δ : (1 + δm I ρ K) * (1 + ρs2 I ρ K) ≤ 1 + 2 * δm I ρ K := by
    have := mleL (by linarith only [hρsδ] : 1 + ρs2 I ρ K ≤ 1 + δm I ρ K / 4) (by linarith only [hδ] : 0 ≤ 1 + δm I ρ K)
    nlinarith only [this, hδ, hδ14]
  have hKz : (K + 2) / Λ I < 1 / Λ I + 4 / (δm I ρ K * Λ I) := by
    have h4 : 4 * (K + 2) ≤ 4 / δm I ρ K := by
      rw [le_div_iff₀ hδ]; have := mleR hδK hK2.le; rw [one_div_mul_cancel hK2.ne'] at this; linarith only [this]
    have hdiv := div_lt_div_of_pos_right (by linarith only [h4, hK2] : K + 2 < 1 + 4 / δm I ρ K) hlp
    rwa [show (1 + 4 / δm I ρ K) / Λ I = 1 / Λ I + 4 / (δm I ρ K * Λ I) by ring] at hdiv
  refine ⟨hδ, hδ14, hδr, hδK, h2δg, by unfold ρp; positivity, by unfold ρp; linarith only [hδ14],
    rfl, by unfold ρp; linarith only [hδr, hρ], hρs, by linarith only [hρsδ, hδ14], hρsδ, hρsK, hm2δ,
    by linarith only [hm2δ, hδr, hρ], hK, le_trans (le_max_left _ _) (le_max_left _ _),
    le_trans (le_max_right _ _) (le_max_left _ _), le_trans (le_max_left _ _) (le_max_right _ _),
    le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) (le_max_right _ _),
    le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) (le_max_right _ _), hKz⟩
private theorem fpOk (h : M2H I ρ K) (S' : S1 k' I ρ K) : (∀ i, (S'.fans i).2 < (fP S' i).2 ∧ (fP S' i).2 < S'.margins
  i) ∧ VT (A2 k' m') (fP S') ∧ VT (A2 k' m') (jS I S') := by
  obtain ⟨hlp, _, _, hlt1, _, _, _, _⟩ := tpOk h.1
  obtain ⟨hδ, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hKpz, _, _, _⟩ := paOk h
  have hfb : ∀ i, (S'.fans i).2 < (fP S' i).2 ∧ (fP S' i).2 < S'.margins i := fun i => by
    have hwi := S'.hfanW i; have hmK := (mg1 S' i).2.2.2.2.1; rw [hwi] at hmK; have h1 : S'.fanW < S'.fanW / Λ I :=
      (by simpa [div_eq_mul_inv] using mlL (one_lt_one_div hlp hlt1) S'.hfanW_pos); have h2 : 1 / Λ I * S'.fanW ≤ Kp I ρ
      K * S'.fanW := mleR (by linarith only [hKpz, show (0 : ℚ) < 4 / (δm I ρ K * Λ I) by positivity]) S'.hfanW_pos.le
    have hdiv : S'.fanW / Λ I = (1 / Λ I) * S'.fanW := (by ring); dsimp only [fP]; exact
      ⟨by linarith only [hwi, h1], by linarith only [hwi, hmK, h2, S'.hfanW_pos, hdiv]⟩
  have hFV : VT (A2 k' m') (fP S') := ⟨fun i =>
    by dsimp only [fP]; linarith only [div_pos S'.hfanW_pos hlp], fun i => ⟨(sBnd1 S' i).1,
         lt_trans (hfb i).2 (mg1 S' i).2.1⟩, fun i₁ i₂ h => lt_trans (hfb i₁).2 ((mg1 S' i₁).2.2.1 i₂ h)⟩
  have ho := h.1.hord ⟨m' + 1, by omega⟩; have hb := h.1.hbnd ⟨m' + 1, by omega⟩; refine ⟨hfb, hFV, ⟨fun i => (axLt
    (hFV.hord i)).mpr ho, fun i => ⟨lt_trans (hFV.hbnd i).1 (axOpen (hFV.hord i) hb.1 (lt_trans ho hb.2)).1, lt_trans
    (axOpen (hFV.hord i) (lt_trans hb.1 ho) hb.2).2 (hFV.hbnd i).2⟩, fun i₁ i₂ h => lt_trans (axOpen (hFV.hord i₁)
    (lt_trans hb.1 ho) hb.2).2 (lt_trans (hFV.hsep i₁ i₂ h) (axOpen (hFV.hord i₂) hb.1 (lt_trans ho hb.2)).1)⟩⟩
section
variable (S' : S1 k' I ρ K) (Ss : S2T k' I ρ K S')
private def s2 : List (LineSeg ℚ) :=
  Ss.segs.map (·.scaleY (1 + δm I ρ K)) ++
    ((finRange (B2 k' m')).map fun j => S'.segs.map (·.mapX (Ss.fans j).1 (Ss.fans j).2 (oS Ss j))).flatten
private theorem sLen : (s2 S' Ss).length = (m' + 2) * C2 k' m' := by
  let α := A2 k' m'; let β := wF (k' + 2) α; have hf : ((finRange β).map fun j =>
      S'.segs.map (·.mapX (Ss.fans j).1 (Ss.fans j).2 (oS Ss j))).flatten.length = β * ((m' + 1) * α) := by
    rw [length_flatten, map_map]
    have hc : List.map (List.length ∘ fun j => S'.segs.map (·.mapX (Ss.fans j).1 (Ss.fans j).2 (oS Ss j)))
        (finRange β) = List.replicate β ((m' + 1) * α) :=
      ext_getElem (by simp) fun _ _ _ => by simp [S'.hseg_len, α]
    rw [hc, sum_replicate, smul_eq_mul]
  dsimp only [C2, B2, A2]; rw [s2, length_append, length_map, Ss.hseg_len, hf, wF]; ring
private def sIx {S' : S1 k' I ρ K} {Ss : S2T k' I ρ K S'} (q : Fin Ss.segs.length) : Fin (s2 S' Ss).length :=
  ⟨q.val, by rw [s2, length_append, length_map]; omega⟩
private def cIx {S' : S1 k' I ρ K} {Ss : S2T k' I ρ K S'} (j : Fin (B2 k' m')) (p : Fin S'.segs.length) : Fin (s2 S'
  Ss).length :=
  ⟨Ss.segs.length + j.val * S'.segs.length + p.val, by
    have hsp : j.val * S'.segs.length + p.val <
        B2 k' m' * ((m' + 1) * A2 k' m') := by
      have hpl : p.val < (m' + 1) * A2 k' m' := S'.hseg_len ▸ p.isLt; have hse := S'.hseg_len
      nlinarith only [j.isLt, hpl, hse]
    have hl : (s2 S' Ss).length = Ss.segs.length + B2 k' m' * ((m' + 1) * A2 k' m') :=
      (by rw [sLen, Ss.hseg_len]; dsimp only [C2, B2, A2]; rw [wF]; ring)
    omega⟩
private theorem gS (q : Fin Ss.segs.length) : (s2 S' Ss)[(sIx q).val] = Ss.segs[q.val].scaleY (1 + δm I ρ K) := by
  simp only [s2, sIx]; rw [getElem_append_left (by simp [q.isLt]), getElem_map]
private theorem gC (j : Fin (B2 k' m')) (p : Fin S'.segs.length) : (s2 S' Ss)[(cIx (Ss := Ss) j p).val] =
      S'.segs[p.val].mapX (Ss.fans j).1 (Ss.fans j).2 (oS Ss j) := by
  let β := B2 k' m'; let L₁ := Ss.segs.map (·.scaleY (1 + δm I ρ K)); let LL := (finRange β).map fun j' => S'.segs.map
    (·.mapX (Ss.fans j').1 (Ss.fans j').2 (oS Ss j')); have hL1 : L₁.length = Ss.segs.length := (by simp [L₁])
  have hW : ∀ b ∈ LL, b.length = S'.segs.length := fun b hb => by rcases mem_map.mp hb with ⟨_, _, rfl⟩; simp
  have hLL : LL.flatten.length = β * S'.segs.length := by
    rw [length_flatten, map_map]
    have hc : List.map (List.length ∘ fun j' => S'.segs.map (·.mapX (Ss.fans j').1 (Ss.fans j').2 (oS Ss j')))
        (finRange β) = List.replicate β S'.segs.length := ext_getElem (by simp) fun _ _ _ => by simp
    rw [hc, sum_replicate, smul_eq_mul]
  have htot : j.val * S'.segs.length + p.val < LL.flatten.length := (by rw [hLL]; nlinarith only [j.isLt, p.isLt])
  have hlt1 : Ss.segs.length + j.val * S'.segs.length + p.val < (L₁ ++ LL.flatten).length :=
    (by rw [length_append, hL1]; omega)
  have h1 : (L₁ ++ LL.flatten)[Ss.segs.length + j.val * S'.segs.length + p.val]'hlt1 =
      LL.flatten[j.val * S'.segs.length + p.val]'htot := by rw [getElem_append_right (by omega)]; congr 1; omega
  rw [flatUnifGet LL S'.segs.length hW j.val (by simp [LL, β]) p.val p.isLt htot] at h1
  simpa [s2, cIx, L₁, LL, β] using h1
private def mP (S' : S1 k' I ρ K) (i : Fin (A2 k' m')) : ℚ := (S'.fans i).1 + ((K + 2) / Λ I) * S'.fanW
private def zP (S' : S1 k' I ρ K) (i : Fin (A2 k' m')) : ℚ := (S'.fans i).1 + (1 / Λ I + 4 / (δm I ρ K * Λ I)) * S'.fanW
private def spJ {k' m' : Nat} (l : Fin (C2 k' m')) : Fin (B2 k' m') :=
  ⟨l.val / A2 k' m', Nat.div_lt_of_lt_mul (by simpa only [wF] using l.isLt)⟩
private def spI {k' m' : Nat} (l : Fin (C2 k' m')) : Fin (A2 k' m') :=
  ⟨l.val % A2 k' m', Nat.mod_lt _ (wF_ge (k' + 3) (by omega) (m' + 1) (by omega)).1⟩
private def f2 (l : Fin (C2 k' m')) : ℚ × ℚ := subI (Ss.fans (spJ l)) (fP S' (spI l))
private def fs2 (l : Fin (C2 k' m')) (d : Fin (m' + 2)) : Fin (s2 S' Ss).length :=
  if hd : d.val < m' + 1 then cIx (spJ l) (S'.fanSeg (spI l) ⟨d.val, hd⟩)
  else sIx (Ss.fanSeg (spJ l) (spI l))
private def mg2 (l : Fin (C2 k' m')) : ℚ := ax (Ss.fans (spJ l)).1 (Ss.fans (spJ l)).2 (mP S' (spI l))
private def sIt : List (ℚ × Fin (s2 S' Ss).length) :=
  (finRange Ss.pts.length).map fun t => (Ss.pts[t.val], sIx (Ss.seq[t.val]'(Ss.hw.hlen ▸ t.isLt)))
private def zIt : List (ℚ × Fin (s2 S' Ss).length) :=
  ((finRange (B2 k' m')).map fun j => (finRange (A2 k' m')).map fun i => (ax (Ss.fans j).1 (Ss.fans j).2 (zP S' i), cIx
    (Ss := Ss) j (S'.fanSeg i ⟨m', lss m'⟩))).flatten
private def cIt : List (ℚ × Fin (s2 S' Ss).length) :=
  ((finRange (B2 k' m')).map fun j => (finRange S'.pts.length).map fun t => (ax (Ss.fans j).1 (Ss.fans j).2
    S'.pts[t.val], cIx (Ss := Ss) j (S'.seq[t.val]'(S'.hw.hlen ▸ t.isLt)))).flatten
private def it2 : List (ℚ × Fin (s2 S' Ss).length) := mergeByFst (cIt S' Ss) (mergeByFst (zIt S' Ss) (sIt S' Ss))
private def p2 : List ℚ := (it2 S' Ss).map Prod.fst
private def q2 : List (Fin (s2 S' Ss).length) := (it2 S' Ss).map Prod.snd
private theorem iLen : (it2 S' Ss).length = (m' + 2) * C2 k' m' + wE (k' + 3) (m' + 2) := by
  let α := A2 k' m'; let β := wF (k' + 2) α
  have hstar : (sIt S' Ss).length = α * β + wE (k' + 2) α := (by simp [sIt, Ss.hpts_len, α, β])
  have hz : (zIt S' Ss).length = β * α := by
    rw [zIt, length_flatten, map_map]; rw [show List.map (List.length ∘ fun j => (finRange α).map fun i =>
        (ax (Ss.fans j).1 (Ss.fans j).2 (zP S' i), cIx (Ss := Ss) j (S'.fanSeg i ⟨m', lss m'⟩))) (finRange β) =
        List.replicate β α from ext_getElem (by simp) fun _ _ _ => by simp, sum_replicate, smul_eq_mul]
  have hcopy : (cIt S' Ss).length = β * ((m' + 1) * α + wE (k' + 3) (m' + 1)) := by
    rw [cIt, length_flatten, map_map]; rw [show List.map (List.length ∘ fun j => (finRange S'.pts.length).map fun t =>
        (ax (Ss.fans j).1 (Ss.fans j).2 S'.pts[t.val],
          cIx (Ss := Ss) j (S'.seq[t.val]'(S'.hw.hlen ▸ t.isLt)))) (finRange β) =
        List.replicate β ((m' + 1) * α + wE (k' + 3) (m' + 1))
        from ext_getElem (by simp) fun _ _ _ => by simp [S'.hpts_len, α], sum_replicate, smul_eq_mul]
  dsimp only [C2, B2, A2]; rw [it2, mergeByFst_length, mergeByFst_length, hcopy, hz, hstar, wF, wE]; ring
private theorem spOk {k' m' : Nat} (l l' : Fin (C2 k' m')) : l.val = (spJ l).val * A2 k' m' + (spI l).val ∧ (l.val <
  l'.val ↔ (spJ l).val < (spJ l').val ∨ spJ l = spJ l' ∧ (spI l).val < (spI l').val) ∧ (l = l' ↔ spJ l = spJ l' ∧ spI l
  = spI l') := by
  let α := A2 k' m'; have hα : 0 < α := (wF_ge (k' + 3) (by omega) (m' + 1) (by omega)).1
  have h1 : l.val = l.val / α * α + l.val % α := (by rw [Nat.mul_comm]; exact (Nat.div_add_mod l.val α).symm)
  have h2 : l'.val = l'.val / α * α + l'.val % α := (by rw [Nat.mul_comm]; exact (Nat.div_add_mod l'.val α).symm)
  have hm1 : l.val % α < α := Nat.mod_lt _ hα; have hm2 : l'.val % α < α := Nat.mod_lt _ hα
  refine ⟨h1, ⟨fun hlt => ?_, ?_⟩, ⟨fun h => h ▸ ⟨rfl, rfl⟩, fun ⟨hj, hi⟩ =>
    Fin.ext (by
      have hjv : l.val / α = l'.val / α := cfv hj; have hiv : l.val % α = l'.val % α := cfv hi
      rw [hjv, hiv] at h1; omega)⟩⟩
  · by_cases hj : l.val / α < l'.val / α; · exact Or.inl hj
    · have hje : l.val / α = l'.val / α := by
        by_contra hne; have := Nat.mul_le_mul_right α (show l'.val / α + 1 ≤ l.val / α by omega)
        rw [Nat.add_mul, Nat.one_mul] at this; omega
      exact Or.inr ⟨Fin.ext hje, by change l.val % α < l'.val % α; rw [hje] at h1; omega⟩
  · rintro (hj | ⟨hj, hi⟩)
    · have := Nat.mul_le_mul_right α (show l.val / α + 1 ≤ l'.val / α from hj); rw [Nat.add_mul, Nat.one_mul] at this
      omega
    · have hjv : l.val / α = l'.val / α := cfv hj; have : l.val % α < l'.val % α := hi; rw [hjv] at h1; omega
private theorem ixInj {S' : S1 k' I ρ K} {Ss : S2T k' I ρ K S'} : (∀ q₁ q₂, sIx (Ss := Ss) q₁ = sIx (Ss := Ss) q₂ → q₁ =
  q₂) ∧ (∀ j₁ j₂ p₁ p₂, cIx (Ss := Ss) j₁ p₁ = cIx (Ss := Ss) j₂ p₂ → j₁ = j₂ ∧ p₁ = p₂) ∧
    (∀ q j p, sIx (Ss := Ss) q ≠ cIx (Ss := Ss) j p) := by
  refine ⟨fun _ _ h => Fin.ext (by simpa [sIx] using cfv h), fun j₁ j₂ p₁ p₂ h => ?_,
    fun q _ _ h => by have := cfv h; dsimp [sIx, cIx] at this; have := q.isLt; omega⟩
  have hv := cfv h; dsimp [cIx] at hv
  have hc : j₁.val * S'.segs.length + p₁.val = j₂.val * S'.segs.length + p₂.val := (by omega)
  have hmod : p₁.val = p₂.val := by
    have hr := congrArg (· % S'.segs.length) hc; rwa [Nat.mul_comm j₁.val, Nat.mul_add_mod, Nat.mod_eq_of_lt p₁.isLt,
         Nat.mul_comm j₂.val, Nat.mul_add_mod, Nat.mod_eq_of_lt p₂.isLt] at hr
  have hs : 0 < S'.segs.length := Nat.lt_of_le_of_lt (Nat.zero_le _) p₁.isLt
  exact ⟨Fin.ext (Nat.eq_of_mul_eq_mul_right hs (by omega)), Fin.ext hmod⟩
private theorem sCs (seg : Fin (s2 S' Ss).length) : (∃ q : Fin Ss.segs.length, seg = sIx q) ∨ (∃ (j : Fin (B2 k' m'))
  (p : Fin S'.segs.length), seg = cIx (Ss := Ss) j p) := by
  by_cases hq : seg.val < Ss.segs.length; · exact Or.inl ⟨⟨seg.val, hq⟩, Fin.ext rfl⟩
  · have hlen : seg.val < Ss.segs.length + S'.segs.length * B2 k' m' := by
      have h0 := Nat.lt_of_lt_of_eq seg.isLt (sLen S' Ss); rw [Ss.hseg_len, S'.hseg_len]
      dsimp only [C2, B2, A2] at h0 ⊢; simp only [wF] at h0; ring_nf at h0 ⊢; exact h0
    have hs : 0 < S'.segs.length :=
      (by rw [S'.hseg_len]; exact Nat.mul_pos (mP0 m') (wF_ge (k' + 3) (by omega) (m' + 1) (by omega)).1)
    refine Or.inr ⟨⟨(seg.val - Ss.segs.length) / S'.segs.length, Nat.div_lt_of_lt_mul (by omega)⟩,
      ⟨(seg.val - Ss.segs.length) % S'.segs.length, Nat.mod_lt _ hs⟩, Fin.ext ?_⟩
    have hd := Nat.div_add_mod (seg.val - Ss.segs.length) S'.segs.length; dsimp only [cIx]; rw [Nat.mul_comm] at hd
    omega
private theorem iCs
    {t : Nat} (ht : t < (p2 S' Ss).length) :
    let x := (p2 S' Ss)[t]'ht; let s := (q2 S' Ss)[t]'(by simp only [p2, q2, length_map] at ht ⊢; exact ht)
    (∃ (j : Fin (B2 k' m')) (t' : Fin S'.pts.length), ax (Ss.fans j).1 (Ss.fans j).2 S'.pts[t'.val] = x ∧
      cIx (Ss := Ss) j (S'.seq[t'.val]'(S'.hw.hlen ▸ t'.isLt)) = s) ∨
    (∃ (j : Fin (B2 k' m')) (i : Fin (A2 k' m')), ax (Ss.fans j).1 (Ss.fans j).2 (zP S' i) = x ∧
      cIx (Ss := Ss) j (S'.fanSeg i ⟨m', lss m'⟩) = s) ∨
    (∃ ts : Fin Ss.pts.length, Ss.pts[ts.val] = x ∧ sIx (Ss.seq[ts.val]'(Ss.hw.hlen ▸ ts.isLt)) = s) := by
  have ht' : t < (it2 S' Ss).length := (by simpa [p2] using ht); have hm : ((p2 S' Ss)[t]'ht, (q2 S'
    Ss)[t]'(by simpa [p2, q2] using ht')) ∈ it2 S' Ss := (by simp only [p2, q2, getElem_map]; exact getElem_mem ht')
  dsimp only [it2] at hm; rw [memMbf, memMbf] at hm; rcases hm with h | h | h
  · rcases mem_flatten.mp h with ⟨_, hb, hm⟩; rcases mem_map.mp hb with ⟨j, _, rfl⟩
    rcases mem_map.mp hm with ⟨t', _, hp⟩; exact Or.inl ⟨j, t', Prod.mk.inj hp⟩
  · rcases mem_flatten.mp h with ⟨_, hb, hm⟩; rcases mem_map.mp hb with ⟨j, _, rfl⟩
    rcases mem_map.mp hm with ⟨i, _, hp⟩; exact Or.inr (Or.inl ⟨j, i, Prod.mk.inj hp⟩)
  · rcases mem_map.mp h with ⟨ts, _, hp⟩; exact Or.inr (Or.inr ⟨ts, Prod.mk.inj hp⟩)
private def uS {S' : S1 k' I ρ K} (Ss : S2T k' I ρ K S') (j : Fin (B2 k' m')) (i : Fin (A2 k' m')) : ℚ :=
  (Ss.segs[(Ss.fanSeg j i).val].xL - (Ss.fans j).1) / Ss.fanW
private theorem gmOk (h : M2H I ρ K) : (∀ j i, Ss.segs[(Ss.fanSeg j i).val].xL = ax (Ss.fans j).1 (Ss.fans j).2 (uS Ss j
  i)) ∧ (∀ j i, (S'.fans i).2 < uS Ss j i ∧ uS Ss j i < (fP S' i).2 ∧ (gm I / 2) * S'.fanW < uS Ss j i - (S'.fans i).2)
  ∧ (∀ i, (fP S' i).2 < mP S' i ∧ mP S' i < zP S' i ∧ zP S' i < S'.margins i) ∧ (∀ i x, x ∈ S'.pts → x ≤ (S'.fans i).2 ∨
  S'.margins i < x) := by
  obtain ⟨hlp, _, _, _, hgap, _, _, _⟩ := tpOk h.1
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hKpz, _, _, hKz⟩ := paOk h
  have heq : ∀ j i, Ss.segs[(Ss.fanSeg j i).val].xL = ax (Ss.fans j).1 (Ss.fans j).2 (uS Ss j i) := fun j i => by
    dsimp only [uS, ax]; rw [Ss.hfanW j, mul_div_cancel₀ _ Ss.hfanW_pos.ne']; ring
  refine ⟨heq, fun j i => ?_, fun i => ?_, fun i x hx => by
    by_cases h : (S'.fans i).2 < x; exact Or.inr ((mg1 S' i).2.2.2.2.2.1 x hx h); exact Or.inl (not_lt.mp h)⟩
  · have hsub := Ss.hfanSeg_loc j i; dsimp only at hsub; rw [heq j i] at hsub
    have h1 := (axLt (oS Ss j)).mp (by simpa [subI] using hsub.1)
    have h2 := (axLt (oS Ss j)).mp (by simpa [subI] using hsub.2.1); have hwi := S'.hfanW i
    have hge : (I ⟨m' + 1, by omega⟩).1 = Λ I + (gm I * Λ I) / 2 := by
      have hg : gm I * Λ I = (I ⟨m' + 1, by omega⟩).1 - (I ⟨m', by omega⟩).2 := div_mul_cancel₀ _ hlp.ne'
      have hl : 2 * Λ I = (I ⟨m', by omega⟩).2 + (I ⟨m' + 1, by omega⟩).1 := (by unfold Λ; ring); linarith only [hg, hl]
    have hJ1 : (S'.fans i).2 + (gm I / 2) * S'.fanW = (jS I S' i).1 := by
      dsimp only [jS, subI, fP, ax]
      rw [show (S'.fans i).1 + S'.fanW / Λ I - (S'.fans i).1 = S'.fanW / Λ I by ring, hge,
        show S'.fanW / Λ I * (Λ I + gm I * Λ I / 2) =
          (S'.fanW * Λ I) / Λ I + ((gm I / 2) * S'.fanW * Λ I) / Λ I by ring,
        mul_div_cancel_right₀ _ hlp.ne', mul_div_cancel_right₀ _ hlp.ne', ← hwi]; ring
    have hJ2 : (jS I S' i).2 < (fP S' i).2 := by
      dsimp only [jS, subI, fP, ax]; rw [show (S'.fans i).1 + S'.fanW / Λ I - (S'.fans i).1 = S'.fanW / Λ I by ring]
      nlinarith only [(h.1.hbnd ⟨m' + 1, by omega⟩).2, div_pos S'.hfanW_pos hlp]
    exact ⟨by linarith only [h1, hJ1, mul_pos (half_pos hgap) S'.hfanW_pos], lt_trans h2 hJ2,
      by linarith only [h1, hJ1]⟩
  · have hwi := S'.hfanW i; have hm := (mg1 S' i).2.2.2.2.1; rw [hwi] at hm; refine ⟨?_, ?_, ?_⟩
    · dsimp only [fP, mP]; linarith only [show S'.fanW / Λ I = (1 / Λ I) * S'.fanW
        by ring, mlR (div_lt_div_of_pos_right (by linarith only [h.2.2.2] : (1 : ℚ) < K + 2) hlp) S'.hfanW_pos]
    · dsimp only [mP, zP]; linarith only [mlR hKz S'.hfanW_pos]
    · dsimp only [zP]; linarith only [mleR hKpz S'.hfanW_pos.le, hm, hwi, S'.hfanW_pos]
include Ss in
private theorem zOp (h : M2H I ρ K) (i : Fin (A2 k' m')) : 0 < zP S' i ∧ zP S' i < 1 := by
  have ho := (gmOk S' Ss h).2.2.1 i; have hf := (fpOk h S').1 i
  exact ⟨by linarith only [(sBnd1 S' i).1, o1 S' i, hf.1, ho.1, ho.2.1], lt_trans ho.2.2 (mg1 S' i).2.1⟩
private theorem fIn (h : M2H I ρ K)
    (l : Fin (C2 k' m')) :
    let j := spJ l
    (Ss.fans j).1 < (f2 S' Ss l).1 ∧ (f2 S' Ss l).1 < (f2 S' Ss l).2 ∧
    (f2 S' Ss l).2 < (Ss.fans j).2 := by
  have hfp := (fpOk h S').2.1; let j := spJ l; let i := spI l; dsimp only [f2, subI]
  exact ⟨(axOpen (oS Ss j) (hfp.hbnd i).1 (lt_trans (hfp.hord i) (hfp.hbnd i).2)).1, (axLt (oS Ss j)).mpr (hfp.hord i),
    (axOpen (oS Ss j) (lt_trans (hfp.hbnd i).1 (hfp.hord i)) (hfp.hbnd i).2).2⟩
private theorem acJ {j j' : Fin (B2 k' m')} {p : Fin S'.segs.length} {x : ℚ} (hx : (Ss.fans j).1 ≤ x ∧ x ≤ (Ss.fans
  j).2) (hact : (S'.segs[p.val].mapX (Ss.fans j').1 (Ss.fans j').2 (oS Ss j')).active x) : j' = j := by
  have hsp := sp1 S' (p.isLt); have hL := axOpen (oS Ss j') hsp.1 (lt_trans S'.segs[p.val].hx hsp.2.1); have hR :=
    axOpen (oS Ss j') (lt_trans hsp.1 S'.segs[p.val].hx) hsp.2.1; by_contra hne; rcases lgt (vne hne) with hlt | hgt
  · simp only [LineSeg.active, mapX_xR] at hact; linarith only [hact.2, hR.2, sSep Ss j' j hlt, hx.1]
  · simp only [LineSeg.active, mapX_xL] at hact; linarith only [hact.1, hL.1, sSep Ss j j' hgt, hx.2]
private theorem qLE (h : M2H I ρ K) (j : Fin (B2 k' m')) (i : Fin (A2 k' m')) {u : ℚ} (hu : u < S'.margins i) (hu1 : u <
  1) (q : Fin Ss.segs.length) (hact : Ss.segs[q.val].xL ≤ ax (Ss.fans j).1 (Ss.fans j).2 u) : Ss.segs[q.val].xL ≤
  Ss.segs[(Ss.fanSeg j i).val].xL := by
  obtain ⟨heq, hloc, ho, _⟩ := gmOk S' Ss h; have hJV := (fpOk h S').2.2; obtain ⟨jq, iq, hqe⟩ := Ss.hfanSeg_surj q
  have hsq : Ss.segs[(Ss.fanSeg jq iq).val] = Ss.segs[q.val] := congrArg (fun x => Ss.segs[x.val]) hqe
  have hql : (Ss.fans jq).1 < Ss.segs[q.val].xL ∧ Ss.segs[q.val].xL < (Ss.fans jq).2 :=
    (by have := cfgFSIn hJV Ss jq iq; rwa [hsq] at this)
  have hax_lt : ax (Ss.fans j).1 (Ss.fans j).2 u < (Ss.fans j).2 := by
    conv_rhs => rw [show (Ss.fans j).2 = ax (Ss.fans j).1 (Ss.fans j).2 1 by simp [ax]]
    exact (axLt (oS Ss j)).mpr hu1
  rcases ltri jq.val j.val with hj_lt | hj_eq | hj_gt
  · linarith only [hql.2, sSep Ss jq j hj_lt, (cfgFSIn hJV Ss j i).1]
  · have : jq = j := Fin.ext hj_eq; subst this
    have hse : Ss.segs[q.val].xL = ax (Ss.fans jq).1 (Ss.fans jq).2 (uS Ss jq iq) := (by rw [← hsq, heq])
    rw [hse, axLe (oS Ss jq)] at hact; rw [hse, heq jq i, axLe (oS Ss jq)]; rcases ltri iq.val i.val with hi | hi | hi
    · linarith only [(hloc jq iq).2.1, (ho iq).1, (ho iq).2.1, (ho iq).2.2,
        (mg1 S' iq).2.2.1 i hi, o1 S' i, (hloc jq i).1]
    · rw [Fin.ext hi]
    · exfalso; linarith only [hact, hu, (mg1 S' i).2.2.1 iq hi, o1 S' iq, (hloc jq iq).1]
  · exfalso; linarith only [hact, hax_lt, sSep Ss j jq hj_gt, hql.1]
private theorem slZ (h : M2H I ρ K)
    (j : Fin (B2 k' m'))
    (i : Fin (A2 k' m')) (q : Fin Ss.segs.length)
    (hq_xL : Ss.segs[q.val].xL ≤ Ss.segs[(Ss.fanSeg j i).val].xL) :
    let z := ax (Ss.fans j).1 (Ss.fans j).2 (zP S' i)
    (S'.segs[(S'.fanSeg i ⟨m', lss m'⟩).val].mapX (Ss.fans j).1 (Ss.fans j).2 (oS Ss j)).eval z <
      (Ss.segs[q.val].scaleY (1 + δm I ρ K)).eval z := by
  have hlp := (tpOk h.1).1; have hTV := (tpOk h.1).2.2.2.2.2.2.2
  obtain ⟨hδ, _, _, _, _, hρ'p, hρ'1, hρ'e, _, _, _, _, _, _, _, _, _, _, _, _, _, _⟩ := paOk h
  obtain ⟨heq, hloc, ho, _⟩ := gmOk S' Ss h; have hsp_l := sp1 S' ((S'.fanSeg i ⟨m', lss m'⟩).isLt)
  have hsp_q := spS Ss (q.isLt); have hfl := cfgFSIn hTV S' i ⟨m', lss m'⟩; set d := zP S' i - uS Ss j i
  have hdz : 4 / (δm I ρ K * Λ I) * S'.fanW < d := by
    have : zP S' i - (fP S' i).2 = 4 / (δm I ρ K * Λ I) * S'.fanW := (by dsimp only [fP, zP]; ring)
    linarith only [(hloc j i).2.1, this]
  have hdl : zP S' i - S'.segs[(S'.fanSeg i ⟨m', lss m'⟩).val].xL < d + S'.fanW / Λ I :=
    (by have := (hloc j i).2.1; dsimp only [fP] at this; linarith only [this, hfl.1])
  have hdn : 0 ≤ zP S' i - S'.segs[(S'.fanSeg i ⟨m', lss m'⟩).val].xL :=
    (by linarith only [(ho i).1, (ho i).2.1, (hloc j i).1, (hloc j i).2.1, hfl.2])
  have hle : (S'.segs[(S'.fanSeg i ⟨m', lss m'⟩).val].mapX (Ss.fans j).1 (Ss.fans j).2
      (oS Ss j)).eval (ax (Ss.fans j).1 (Ss.fans j).2 (zP S' i)) ≤
      Ss.fanW * (1 + ρp I ρ K) * (d + S'.fanW / Λ I) := by
    rw [mapX_eval _ (oS Ss j) hsp_l.2.2.2.2, eval_eq_of_zero _ hsp_l.2.2.2.2, Ss.hfanW j]; have h1 := mleL (mleR
      hsp_l.2.2.2.1 hdn) Ss.hfanW_pos.le; have h2 := mleL hdl.le (mul_nonneg Ss.hfanW_pos.le
      (by linarith only [hρ'p] : 0 ≤ 1 + ρp I ρ K)); rw [mul_assoc] at h2; exact le_trans h1 h2
  have hqe : Ss.fanW * (1 + δm I ρ K) * d ≤
      (Ss.segs[q.val].scaleY (1 + δm I ρ K)).eval (ax (Ss.fans j).1 (Ss.fans j).2 (zP S' i)) := by
    rw [scaleY_eval, eval_eq_of_zero _ hsp_q.2.2.2.2]
    have hzx : ax (Ss.fans j).1 (Ss.fans j).2 (zP S' i) - Ss.segs[(Ss.fanSeg j i).val].xL =
        Ss.fanW * d := by rw [heq j i, axSub, Ss.hfanW j]
    have hnn : 0 ≤ Ss.fanW * d := mul_nonneg Ss.hfanW_pos.le (by linarith only [(hloc j i).2.1, (ho i).1, (ho i).2.1])
    have h1 := mul_le_mul hsp_q.2.2.1
      (by linarith only [hzx, hq_xL] : Ss.fanW * d ≤ ax (Ss.fans j).1 (Ss.fans j).2 (zP S' i) - Ss.segs[q.val].xL) hnn
      (by linarith only [hsp_q.2.2.1]); nlinarith only [h1, hδ]
  have hcan : (δm I ρ K - ρp I ρ K) * (4 / (δm I ρ K * Λ I)) = 3 / Λ I := by
    rw [hρ'e, show δm I ρ K - δm I ρ K / 4 = 3 / 4 * δm I ρ K by ring, mul_div_assoc',
      show 3 / 4 * δm I ρ K * 4 = 3 * δm I ρ K by ring, div_eq_mul_inv, mul_inv,
      mul_comm (δm I ρ K)⁻¹, ← mul_assoc,
      show 3 * δm I ρ K * (Λ I)⁻¹ * (δm I ρ K)⁻¹ = 3 * (Λ I)⁻¹ * (δm I ρ K * (δm I ρ K)⁻¹) by ring,
      mul_inv_cancel₀ hδ.ne', mul_one, ← div_eq_mul_inv]
  have hmg : (3 / Λ I) * S'.fanW < (δm I ρ K - ρp I ρ K) * d := by
    have := mlL hdz (by rw [hρ'e]; linarith only [hδ] : 0 < δm I ρ K - ρp I ρ K); rwa [← mul_assoc, hcan] at this
  have hρl : (1 + ρp I ρ K) * (S'.fanW / Λ I) ≤ (2 / Λ I) * S'.fanW := by
    have := mleR (by linarith only [hρ'1] : 1 + ρp I ρ K ≤ 2) (div_nonneg S'.hfanW_pos.le hlp.le)
    linarith only [this, show 2 * (S'.fanW / Λ I) = (2 / Λ I) * S'.fanW by ring]
  have hin : (1 + ρp I ρ K) * (d + S'.fanW / Λ I) < (1 + δm I ρ K) * d := by
    nlinarith only [hmg, hρl, mul_pos (div_pos one_pos hlp) S'.hfanW_pos,
      show (3 / Λ I) * S'.fanW - (2 / Λ I) * S'.fanW = (1 / Λ I) * S'.fanW by ring]
  nlinarith only [hqe, hle, mlL hin Ss.hfanW_pos]
private theorem slMC (h : M2H I ρ K)
    (j : Fin (B2 k' m'))
    (i : Fin (A2 k' m')) {u : ℚ} (hu_lo : uS Ss j i ≤ u) (hu_hi : u ≤ mP S' i)
    (p : Fin S'.segs.length) (l_p : Fin (A2 k' m')) (hlp : l_p.val ≤ i.val)
    (hb_p : S'.segs[p.val].xL < (S'.fans l_p).2) :
    let x := ax (Ss.fans j).1 (Ss.fans j).2 u
    (Ss.segs[(Ss.fanSeg j i).val].scaleY (1 + δm I ρ K)).eval x <
      (S'.segs[p.val].mapX (Ss.fans j).1 (Ss.fans j).2 (oS Ss j)).eval x := by
  obtain ⟨hδ, _, _, _, h2δg, _, _, _, _, _, _, _, _, hm2δ, _, _, _, _, _, _, _, _⟩ := paOk h
  obtain ⟨heq, hloc, _, _⟩ := gmOk S' Ss h; have hsp_p := sp1 S' (p.isLt); have hsp_s := spS Ss ((Ss.fanSeg j i).isLt)
  have hxp : S'.segs[p.val].xL ≤ (S'.fans i).2 := by
    rcases Nat.eq_or_lt_of_le hlp with h | h; · rw [Fin.ext h] at hb_p; exact hb_p.le
    · exact (lt_trans hb_p (lt_trans (sSep1 S' l_p i h) (o1 S' i))).le
  have hcg : Ss.fanW * ((u - uS Ss j i) + (gm I / 2) * S'.fanW) <
      (S'.segs[p.val].mapX (Ss.fans j).1 (Ss.fans j).2 (oS Ss j)).eval (ax (Ss.fans j).1 (Ss.fans j).2 u) := by
    rw [mapX_eval _ (oS Ss j) hsp_p.2.2.2.2, eval_eq_of_zero _ hsp_p.2.2.2.2, Ss.hfanW j]
    have h2 : (u - uS Ss j i) + (gm I / 2) * S'.fanW < u - S'.segs[p.val].xL := (by linarith only [(hloc j i).2.2, hxp])
    have hgap := (tpOk h.1).2.2.2.2.1
    have h3 := mlL (lt_of_lt_of_le h2 (le_mul_of_one_le_left (by
        nlinarith only [hu_lo, hgap, S'.hfanW_pos, h2]) hsp_p.2.2.1)) Ss.hfanW_pos
    nlinarith only [h3, hsp_p.2.2.1, Ss.hfanW_pos]
  have hsl : (Ss.segs[(Ss.fanSeg j i).val].scaleY (1 + δm I ρ K)).eval (ax (Ss.fans j).1 (Ss.fans j).2 u) ≤
      Ss.fanW * (1 + 2 * δm I ρ K) * (u - uS Ss j i) := by
    rw [scaleY_eval, eval_eq_of_zero _ hsp_s.2.2.2.2, heq j i, axSub, Ss.hfanW j]
    have h1 := mleR (mleL hsp_s.2.2.2.1 (by linarith only [hδ] : 0 ≤ 1 + δm I ρ K)) (sub_nonneg.mpr hu_lo)
    have h2 := mleR hm2δ (sub_nonneg.mpr hu_lo); have h3 := mleL (le_trans h1 h2) Ss.hfanW_pos.le; nlinarith only [h3]
  have hsp : u - uS Ss j i < ((K + 2) / Λ I) * S'.fanW :=
    (by dsimp only [mP] at hu_hi; linarith only [hu_hi, (hloc j i).1, S'.hfanW i, S'.hfanW_pos])
  have h2d : 2 * δm I ρ K * (u - uS Ss j i) < (gm I / 2) * S'.fanW := by
    have h1 := mlL hsp (by linarith only [hδ] : 0 < 2 * δm I ρ K); have h2 := mlR h2δg S'.hfanW_pos
    nlinarith only [h1, h2]
  nlinarith only [hcg, hsl, mlL h2d Ss.hfanW_pos]
private theorem slMS (h : M2H I ρ K)
    (j : Fin (B2 k' m'))
    (i : Fin (A2 k' m')) {u : ℚ} (hu_lo : uS Ss j i ≤ u) (hu_hi : u ≤ mP S' i)
    (q : Fin Ss.segs.length) (hq_ne : q ≠ Ss.fanSeg j i)
    (hq_xL : Ss.segs[q.val].xL ≤ Ss.segs[(Ss.fanSeg j i).val].xL) :
    let x := ax (Ss.fans j).1 (Ss.fans j).2 u
    (Ss.segs[(Ss.fanSeg j i).val].scaleY (1 + δm I ρ K)).eval x < (Ss.segs[q.val].scaleY (1 + δm I ρ K)).eval x := by
  obtain ⟨hlp, _, _, hlt1, _, _, _, _⟩ := tpOk h.1; obtain ⟨hδ, hδ14, _, _, _, _, _, _, _, hρs, _, _, hρsK, _, _, _, _,
    hK'2, hKpz, _, _, _⟩ := paOk h; obtain ⟨heq, hloc, ho, _⟩ := gmOk S' Ss h; have hJV := (fpOk h S').2.2
  have hgap : Ss.fanW * S'.fanW ≤ Ss.segs[(Ss.fanSeg j i).val].xL - Ss.segs[q.val].xL := by
    obtain ⟨jq, iq, hqe⟩ := Ss.hfanSeg_surj q; have hsq : Ss.segs[(Ss.fanSeg jq iq).val] = Ss.segs[q.val] := congrArg
      (fun x => Ss.segs[x.val]) hqe; have hql : (Ss.fans jq).1 < Ss.segs[q.val].xL ∧ Ss.segs[q.val].xL < (Ss.fans
      jq).2 := (by have := cfgFSIn hJV Ss jq iq; rwa [hsq] at this); by_cases hjq : jq = j
    · subst hjq; have hse : Ss.segs[q.val].xL = ax (Ss.fans jq).1 (Ss.fans jq).2 (uS Ss jq iq) := (by rw [← hsq, heq])
      have hine : iq ≠ i := fun h => hq_ne (hqe.symm.trans (congrArg (Ss.fanSeg jq) h))
      have hilt : iq.val < i.val := by
        by_contra hge; have hgt : i.val < iq.val := Nat.lt_of_le_of_ne (not_lt.mp hge) (vne hine).symm
        rw [heq jq i, hse, axLe (oS Ss jq)] at hq_xL; linarith only [hq_xL, (hloc jq i).2.1, (ho i).1, (ho i).2.1, (ho
          i).2.2, (mg1 S' i).2.2.1 iq hgt, o1 S' iq, (hloc jq iq).1]
      rw [heq jq i, hse, axSub, Ss.hfanW jq]; have hmiq := (mg1 S' iq).2.2.2.2.1; rw [S'.hfanW iq] at hmiq
      have h4 : 1 ≤ 4 / (δm I ρ K * Λ I) := (one_le_div (mul_pos hδ hlp)).mpr (by
        have := mul_le_mul hδ14 hlt1.le hlp.le (by norm_num : (0 : ℚ) ≤ 1 / 4); linarith)
      have hkm : S'.fanW + S'.fanW / Λ I ≤ Kp I ρ K * S'.fanW := by
        have := mleR (by linarith only [hKpz, h4] : 1 + 1 / Λ I ≤ Kp I ρ K) S'.hfanW_pos.le
        linarith only [this, show (1 + 1 / Λ I) * S'.fanW = S'.fanW + S'.fanW / Λ I by ring]
      have h1 := (hloc jq iq).2.1; dsimp only [fP] at h1
      exact mleL (by linarith only [h1, (hloc jq i).1, hmiq,
        (mg1 S' iq).2.2.1 i hilt, S'.hfanW iq, hkm, o1 S' i, S'.hfanW_pos]) Ss.hfanW_pos.le
    · have hjlt : jq.val < j.val := by
        by_contra hge; have hgt : j.val < jq.val := Nat.lt_of_le_of_ne (not_lt.mp hge) (vne hjq).symm
        linarith only [hq_xL, sSep Ss j jq hgt, (cfgFSIn hJV Ss j i).2, hql.1]
      have hmj := Ss.hmargins jq (wF_ge (k' + 3) (by omega) (m' + 1) (by omega)).1; have hmg := hmj.2.2.2.2.1
      rw [Ss.hfanW jq] at hmg; have hw1 : S'.fanW < 1 := (by linarith only [S'.hfanW i, (sBnd1 S' i).1, (sBnd1 S' i).2])
      linarith only [hmj.2.2.1 j hjlt, hmg, le_mul_of_one_le_left Ss.hfanW_pos.le (by linarith only [hK'2]),
        hql.2, (cfgFSIn hJV Ss j i).1, mlL hw1 Ss.hfanW_pos]
  let x := ax (Ss.fans j).1 (Ss.fans j).2 u; have hsp_q := spS Ss (q.isLt); have hsp_s := spS Ss ((Ss.fanSeg j i).isLt)
  have hxs : x - Ss.segs[(Ss.fanSeg j i).val].xL < Ss.fanW * (((K + 2) / Λ I) * S'.fanW) := by
    dsimp only [x]; rw [heq j i, axSub, Ss.hfanW j]; dsimp only [mP] at hu_hi
    exact mlL (by linarith only [hu_hi, (hloc j i).1, S'.hfanW i, S'.hfanW_pos]) Ss.hfanW_pos
  have hρx : ρs2 I ρ K * (x - Ss.segs[(Ss.fanSeg j i).val].xL) < Ss.fanW * S'.fanW := by
    have h1 := mlL hxs hρs; have h2 := mlL hρsK (mul_pos Ss.hfanW_pos S'.hfanW_pos); rw [show ρs2 I ρ K * (Ss.fanW * ((K
      + 2) / Λ I * S'.fanW)) = (ρs2 I ρ K * ((K + 2) / Λ I)) * (Ss.fanW * S'.fanW)
      by ring] at h1; linarith only [h1, h2]
  have hxnn : 0 ≤ x - Ss.segs[(Ss.fanSeg j i).val].xL :=
    (by dsimp only [x]; rw [heq j i, axSub, Ss.hfanW j]; exact mul_nonneg Ss.hfanW_pos.le (sub_nonneg.mpr hu_lo))
  dsimp only; rw [scaleY_eval, scaleY_eval, eval_eq_of_zero _ hsp_s.2.2.2.2, eval_eq_of_zero _ hsp_q.2.2.2.2]
  refine mlL ?_ (by linarith only [hδ]); have hqnn : 0 ≤ x - Ss.segs[q.val].xL := (by linarith only [hxnn, hq_xL])
  linarith only [mleR hsp_s.2.2.2.1 hxnn, mleR hsp_q.2.2.1 hqnn, hρx, hgap]
private theorem itCh (h : M2H I ρ K) : (it2 S' Ss).IsChain (fun a b => a.1 < b.1 ∧ a.2 ≠ b.2) := by
  obtain ⟨heq, hloc, ho, hx_gap⟩ := gmOk S' Ss h; obtain ⟨hsi, hci, hne⟩ := ixInj (Ss := Ss); let α := A2 k' m'
  let β := wF (k' + 2) α
  let P : (ℚ × Fin (s2 S' Ss).length) → (ℚ × Fin (s2 S' Ss).length) → Prop := fun a b => a.2 ≠ b.2
  have hstar_ch : (sIt S' Ss).IsChain (fun a b => a.1 < b.1 ∧ P a b) := by
    rw [sIt, isChain_iff_getElem]; intro t ht; simp only [length_map, length_finRange] at ht
    simp only [getElem_map, getElem_finRange]; exact ⟨chainLtGet Ss.pts Ss.hw.hinc t (t + 1) (lss t) ht,
      fun h => (isChain_iff_getElem.mp Ss.hw.hadj t (by rw [← Ss.hw.hlen]; exact ht)) (hsi _ _ h)⟩
  have hz_ch : (zIt S' Ss).IsChain (fun a b => a.1 < b.1 ∧ P a b) := by
    refine chainFM _ P (finRange β) (by rw [isChain_iff_getElem]; intro _ _; simp [Fin.lt_def])
      (fun j _ => by
        rw [isChain_iff_getElem]; intro i hi; simp only [length_map, length_finRange] at hi
        simp only [getElem_map, getElem_finRange]; refine ⟨(axLt (oS Ss j)).mpr ?_, fun h => ?_⟩
        · have h5 := (fpOk h S').1 ⟨i + 1, hi⟩; exact lt_trans (lt_trans (ho ⟨i, Nat.lt_of_succ_lt hi⟩).2.2
            ((S'.hmargins ⟨i, Nat.lt_of_succ_lt hi⟩ (mP0 m')).2.2.1 ⟨i + 1, hi⟩ (lss i)))
            (lt_trans (o1 S' ⟨i + 1, hi⟩) (lt_trans h5.1 (lt_trans (ho ⟨i + 1, hi⟩).1 (ho ⟨i + 1, hi⟩).2.1)))
        · have := cfv (S'.hfanSeg_inj _ _ _ _ (hci _ _ _ _ h).2).1; dsimp at this; omega)
      fun j₁ j₂ hj a ha b hb => by
        rcases mem_map.mp ha with ⟨i₁, _, rfl⟩; rcases mem_map.mp hb with ⟨i₂, _, rfl⟩; have h1 := zOp S' Ss h i₁
        have h2 := zOp S' Ss h i₂; exact ⟨lt_trans (axOpen (oS Ss j₁) h1.1 h1.2).2 (lt_trans (sSep Ss j₁ j₂ hj) (axOpen
          (oS Ss j₂) h2.1 h2.2).1), fun h => by have := (hci _ _ _ _ h).1; subst this; exact lt_irrefl _ hj⟩
  have hcopy_ch : (cIt S' Ss).IsChain (fun a b => a.1 < b.1 ∧ P a b) := by
    refine chainFM _ P (finRange β) (by rw [isChain_iff_getElem]; intro _ _; simp [Fin.lt_def])
      (fun j _ => by
        rw [isChain_iff_getElem]; intro t ht; simp only [length_map, length_finRange] at ht
        simp only [getElem_map, getElem_finRange]
        exact ⟨(axLt (oS Ss j)).mpr (chainLtGet S'.pts S'.hw.hinc t (t + 1) (lss t) ht),
          fun h => (isChain_iff_getElem.mp S'.hw.hadj t (by rw [← S'.hw.hlen]; exact ht)) (hci _ _ _ _ h).2⟩)
      fun j₁ j₂ hj a ha b hb => by
        rcases mem_map.mp ha with ⟨t₁, _, rfl⟩; rcases mem_map.mp hb with ⟨t₂, _, rfl⟩; have h1 := cfgPtsOpen S' t₁.val
          t₁.isLt; have h2 := cfgPtsOpen S' t₂.val t₂.isLt; exact ⟨lt_trans (axOpen (oS Ss j₁) h1.1 h1.2).2 (lt_trans
          (sSep Ss j₁ j₂ hj) (axOpen (oS Ss j₂) h2.1 h2.2).1), fun h =>
          by have := (hci _ _ _ _ h).1; subst this; exact lt_irrefl _ hj⟩
  have hmid_ch : (mergeByFst (zIt S' Ss) (sIt S' Ss)).IsChain (fun a b => a.1 < b.1 ∧ P a b) := by
    refine chainMbf P _ _ hz_ch hstar_ch ?_
      (fun z hz y hy _ _ => by rcases mem_flatten.mp hz with ⟨_, hb, hm⟩; rcases mem_map.mp hb with ⟨_, _, rfl⟩
                               rcases mem_map.mp hm with ⟨_, _, rfl⟩; rcases mem_map.mp hy with ⟨_, _, rfl⟩
                               exact (hne _ _ _).symm)
      (fun z hz y hy _ _ => by rcases mem_flatten.mp hz with ⟨_, hb, hm⟩; rcases mem_map.mp hb with ⟨_, _, rfl⟩
                               rcases mem_map.mp hm with ⟨_, _, rfl⟩; rcases mem_map.mp hy with ⟨_, _, rfl⟩
                               exact hne _ _ _)
    intro z hz y hy hEq; rcases mem_flatten.mp hz with ⟨_, hb, hm⟩; rcases mem_map.mp hb with ⟨j, _, rfl⟩
    rcases mem_map.mp hm with ⟨i, _, rfl⟩; rcases mem_map.mp hy with ⟨ts, _, rfl⟩; have hzb := zOp S' Ss h i
    have hop := axOpen (oS Ss j) hzb.1 hzb.2; dsimp only at hEq
    obtain ⟨i', hi'⟩ := Ss.hwit_fans.2 ts.val ts.isLt j (hEq ▸ hop.1.le) (hEq ▸ hop.2.le); rw [hi', heq j i'] at hEq
    have hu := axInj (oS Ss j) hEq; rcases ltri i'.val i.val with hlt | hEq_v | hgt
    · linarith only [hu, (hloc j i').2.1, (ho i').1, (ho i').2.1, (ho i').2.2, (mg1 S' i').2.2.1 i hlt, o1 S' i,
        ((fpOk h S').1 i).1, (ho i).1, (ho i).2.1]
    · have hEq_f := Fin.ext hEq_v; subst hEq_f; linarith only [hu, (hloc j i').2.1, (ho i').1, (ho i').2.1]
    · linarith only [hu, (ho i).2.2, (mg1 S' i).2.2.1 i' hgt, o1 S' i', (hloc j i').1]
  refine chainMbf P _ _ hcopy_ch hmid_ch ?_ ?_ ?_
  · intro a ha b hb hEq; rcases mem_flatten.mp ha with ⟨_, hba, ham⟩; rcases mem_map.mp hba with ⟨j, _, rfl⟩; rcases
      mem_map.mp ham with ⟨t, _, rfl⟩; have hop := axOpen (oS Ss j) (cfgPtsOpen S' t.val t.isLt).1 (cfgPtsOpen S' t.val
      t.isLt).2; rw [memMbf] at hb; rcases hb with hbz | hbs
    · rcases mem_flatten.mp hbz with ⟨_, hbz', hzm⟩; rcases mem_map.mp hbz' with ⟨j', _, rfl⟩
      rcases mem_map.mp hzm with ⟨i', _, rfl⟩; have hop' := axOpen (oS Ss j') (zOp S' Ss h i').1 (zOp S' Ss h i').2
      have hje : j = j' := by
        by_contra hn; rcases lgt (vne hn) with h | h; · linarith only [hEq, hop.2, sSep Ss j j' h, hop'.1]
        · linarith only [hEq, hop.1, sSep Ss j' j h, hop'.2]
      subst hje; have hu := axInj (oS Ss j) hEq; rcases hx_gap i' S'.pts[t.val] (getElem_mem t.isLt) with h1 | h2
      · linarith only [hu, h1, ((fpOk h S').1 i').1, (ho i').1, (ho i').2.1]
      · linarith only [hu, h2, (ho i').2.2]
    · rcases mem_map.mp hbs with ⟨ts, _, rfl⟩; dsimp only at hEq
      obtain ⟨i', hi'⟩ := Ss.hwit_fans.2 ts.val ts.isLt j (hEq ▸ hop.1.le) (hEq ▸ hop.2.le); rw [hi', heq j i'] at hEq
      have hu := axInj (oS Ss j) hEq; rcases hx_gap i' S'.pts[t.val] (getElem_mem t.isLt) with h1 | h2
      · linarith only [hu, h1, (hloc j i').1]
      · linarith only [hu, h2, (hloc j i').2.1, (ho i').1, (ho i').2.1, (ho i').2.2]
  · intro a ha b hb hab hno hEq; rcases mem_flatten.mp ha with ⟨_, hba, ham⟩; rcases mem_map.mp hba with ⟨j, _, rfl⟩
    rcases mem_map.mp ham with ⟨t, _, rfl⟩; rw [memMbf] at hb; rcases hb with hbz | hbs
    · rcases mem_flatten.mp hbz with ⟨_, hbz', hzm⟩; rcases mem_map.mp hbz' with ⟨j', _, rfl⟩
      rcases mem_map.mp hzm with ⟨i', _, rfl⟩; obtain ⟨hje, _⟩ := hci _ _ _ _ hEq; subst hje; dsimp only at hab
      rw [axLt (oS Ss j)] at hab; have hleb : S'.pts[t.val] ≤ (S'.fans i').2 :=
        (hx_gap i' S'.pts[t.val] (getElem_mem t.isLt)).elim id fun h2 => by linarith only [hab, h2, (ho i').2.2]
      obtain ⟨ts, hts, hpt, _⟩ := Ss.hwit_fans.1 j i'; apply hno (Ss.pts[ts], sIx (Ss.seq[ts]'(Ss.hw.hlen ▸ hts)))
        (List.mem_append_right _ ((memMbf _ _ _).mpr (Or.inr (mem_map.mpr ⟨⟨ts, hts⟩, mem_finRange _, rfl⟩))))
      dsimp only; rw [hpt, heq j i', axLt (oS Ss j), axLt (oS Ss j)]
      exact ⟨lt_of_le_of_lt hleb (hloc j i').1, lt_trans (hloc j i').2.1 (lt_trans (ho i').1 (ho i').2.1)⟩
    · rcases mem_map.mp hbs with ⟨_, _, rfl⟩; exact hne _ _ _ hEq.symm
  · intro a ha b hb hba hno hEq; rcases mem_flatten.mp ha with ⟨_, hba', ham⟩; rcases mem_map.mp hba' with ⟨j, _, rfl⟩
    rcases mem_map.mp ham with ⟨t, _, rfl⟩; rw [memMbf] at hb; rcases hb with hbz | hbs
    · rcases mem_flatten.mp hbz with ⟨_, hbz', hzm⟩; rcases mem_map.mp hbz' with ⟨j', _, rfl⟩
      rcases mem_map.mp hzm with ⟨i', _, rfl⟩; obtain ⟨hje, hpe⟩ := hci _ _ _ _ hEq.symm; subst hje; dsimp only at hba
      rw [axLt (oS Ss j)] at hba; obtain ⟨t₀, ht₀, hpt₀, hsq₀⟩ := S'.hwit_fans.1 i' ⟨m', lss m'⟩
      have hTV := (tpOk h.1).2.2.2.2.2.2.2; have htb := cfgFSIn hTV S' i' ⟨m', lss m'⟩; have ht0lt : t₀ < t.val := by
        by_contra hge; have hle : S'.pts[t.val] ≤ S'.pts[t₀] := (Nat.eq_or_lt_of_le (not_lt.mp hge)).elim
          (fun e => by simp [e]) (fun h => (chainLtGet S'.pts S'.hw.hinc t.val t₀ h ht₀).le)
        linarith only [hba, hle, hpt₀ ▸ htb.2, ((fpOk h S').1 i').1, (ho i').1, (ho i').2.1]
      have hne1 : t₀ + 1 ≠ t.val := fun hs =>
        (isChain_iff_getElem.mp S'.hw.hadj t₀ (by rw [← S'.hw.hlen]; omega)) (by
          have : S'.seq[t₀ + 1]'(by rw [← S'.hw.hlen]; omega) = S'.seq[t.val]'(S'.hw.hlen ▸ t.isLt) := (by congr 1)
          rw [this, hsq₀]; exact hpe.symm)
      have hgtb : (S'.fans i').2 < S'.pts[t₀ + 1] := by
        by_contra hle; have hlo : (S'.fans i').1 ≤ S'.pts[t₀ + 1] := le_trans htb.1.le (le_trans hpt₀.symm.le
          (chainLtGet S'.pts S'.hw.hinc t₀ (t₀ + 1) (lss t₀) (by omega)).le)
        obtain ⟨d', hd'⟩ := S'.hwit_fans.2 (t₀ + 1) (by omega) i' hlo (not_lt.mp hle)
        have hltp : S'.segs[(S'.fanSeg i' ⟨m', lss m'⟩).val].xL < S'.segs[(S'.fanSeg i' d').val].xL :=
          (by rw [← hpt₀, ← hd']; exact chainLtGet S'.pts S'.hw.hinc t₀ (t₀ + 1) (lss t₀) (by omega))
        by_cases hdm : d'.val = m'; · rw [show d' = ⟨m', lss m'⟩ from Fin.ext hdm] at hltp; exact lt_irrefl _ hltp
        · have hs := (axLt (o1 S' i')).mpr (hTV.hsep d' ⟨m', lss m'⟩ (by dsimp; omega)); have h1 := S'.hfanSeg_loc i' d'
          have h2 := S'.hfanSeg_loc i' ⟨m', lss m'⟩; dsimp only [subI] at h1 h2; linarith only [hltp, h1.2.1, h2.1, hs]
      have hgtm := (mg1 S' i').2.2.2.2.2.1 _ (getElem_mem (by omega)) hgtb
      let t₁ : Fin S'.pts.length := ⟨t₀ + 1, by omega⟩; apply hno (ax (Ss.fans j).1 (Ss.fans j).2 S'.pts[t₁.val],
          cIx (Ss := Ss) j (S'.seq[t₁.val]'(S'.hw.hlen ▸ t₁.isLt)))
        (List.mem_append_left _ (mem_flatten.mpr ⟨_, mem_map.mpr ⟨j, mem_finRange _, rfl⟩,
          mem_map.mpr ⟨t₁, mem_finRange _, rfl⟩⟩))
      dsimp only; rw [axLt (oS Ss j), axLt (oS Ss j)]
      exact ⟨lt_trans (ho i').2.2 hgtm, chainLtGet S'.pts S'.hw.hinc (t₀ + 1) t.val (by omega) t.isLt⟩
    · rcases mem_map.mp hbs with ⟨_, _, rfl⟩; exact hne _ _ _ hEq
private theorem c0B (hI : VT (m' + 2) I)
    {i l_p : Fin (A2 k' m')} (hlp : l_p.val ≤ i.val) {d : Fin (m' + 1)} :
    let x_p := S'.segs[(S'.fanSeg l_p d).val].xL
    (1 - ηm I) * S'.fanW < (S'.fans i).2 - x_p ∧ (fP S' i).2 - x_p ≤ c0m I * ((S'.fans i).2 - x_p) := by
  obtain ⟨hlp', _, _, _, _, heta, _, hTV⟩ := tpOk hI; have h1η : 0 < 1 - ηm I := sub_pos.mpr heta
  have hlo : (1 - ηm I) * S'.fanW < (S'.fans i).2 - S'.segs[(S'.fanSeg l_p d).val].xL := by
    by_cases hlt : l_p.val < i.val
    · have hηp : 0 < ηm I := div_pos (lt_trans (hI.hbnd ⟨m', by omega⟩).1 (hI.hord ⟨m', by omega⟩)) hlp'
      linarith only [mlR (by linarith only [hηp] : 1 - ηm I < 1) S'.hfanW_pos,
        S'.hfanW i, (cfgFSIn hTV S' l_p d).2, sSep1 S' l_p i hlt]
    · have : l_p = i := Fin.ext (by omega); subst this; have hdm : (tp I d).2 ≤ ηm I := by
        by_cases h : d.val = m'; · rw [show d = ⟨m', by omega⟩ from Fin.ext h]; rfl
        · exact (div_lt_div_of_pos_right (lt_trans (hI.hsep ⟨d.val, by omega⟩ ⟨m', by omega⟩ (by dsimp; omega))
            (hI.hord ⟨m', by omega⟩)) hlp').le
      have hloc := S'.hfanSeg_loc l_p d; dsimp only [subI, ax] at hloc; rw [S'.hfanW l_p] at hloc
      linarith only [hloc.2.1, mleR hdm S'.hfanW_pos.le, S'.hfanW l_p]
  refine ⟨hlo, ?_⟩
  have hdiff : (fP S' i).2 - (S'.fans i).2 = (1 / Λ I - 1) * S'.fanW := (by dsimp only [fP]; rw [← S'.hfanW i]; ring)
  have h2 : (1 / Λ I - 1) * S'.fanW ≤ ((1 / Λ I) / (1 - ηm I)) * ((1 - ηm I) * S'.fanW) :=
    (by rw [← mul_assoc, div_mul_cancel₀ _ h1η.ne']; exact mleR (by linarith) S'.hfanW_pos.le); have h3 := mleL hlo.le
    (div_nonneg (one_div_nonneg.mpr hlp'.le) h1η.le); have hsub : (fP S' i).2 - (S'.fans i).2 ≤ ((1 / Λ I) / (1 - ηm I))
    * ((S'.fans i).2 - S'.segs[(S'.fanSeg l_p d).val].xL) := le_trans (hdiff ▸ h2) h3; change _ ≤ ((1 / Λ I) / (1 - ηm
    I) + 1) * _; rw [add_mul, one_mul]; linarith only [hsub]
private theorem exAr {x_w slope_w slope_q b_iq u_val x_pt δ ρ' c0 K' : ℚ} (hδ : 0 < δ) (hδ14 : δ ≤ 1 / 4) (hρ'1 : ρ' ≤
  1) (hρ'e : ρ' = δ / 4) (hc0 : 1 < c0) (hKC : 4 * c0 / δ ≤ K') (hbw : 0 < b_iq - x_w) (hsw : slope_w ≤ 1 + ρ') (hsq : 1
  ≤ slope_q) (haw : x_w ≤ x_pt) (hug : u_val < x_pt) (hsp : K' * (b_iq - x_w) < x_pt - x_w) (hlo : x_w ≤ u_val) (huc :
  u_val - x_w < c0 * (b_iq - x_w)) : slope_w * (x_pt - x_w) < (1 + δ) * slope_q * (x_pt - u_val) := by
  have hKd : 3 * c0 / δ ≤ K' - c0 := by
    have hcd : c0 ≤ c0 / δ := (le_div_iff₀ hδ).mpr (by linarith only [mleL hδ14 (by linarith only [hc0] : 0 ≤ c0), hc0])
    linarith only [hKC, hcd, show 4 * c0 / δ - c0 / δ = 3 * c0 / δ by ring]
  have hu3 : (3 * c0 / δ) * (b_iq - x_w) < x_pt - u_val :=
    lt_of_le_of_lt (mleR hKd hbw.le) (by linarith only [hsp, huc])
  have hgm : 2 * c0 * (b_iq - x_w) < (δ - ρ') * (x_pt - u_val) := by
    have hm := mlL hu3 (by rw [hρ'e]; linarith only [hδ] : 0 < δ - ρ')
    have hEq : (δ - ρ') * (3 * c0 / δ) = (9 / 4 : ℚ) * c0 := by
      rw [hρ'e, show δ - δ / 4 = 3 / 4 * δ by ring, mul_div_assoc',
        show 3 / 4 * δ * (3 * c0) = (9 / 4 * c0) * δ by ring, mul_div_cancel_right₀ _ hδ.ne']
    rw [← mul_assoc, hEq] at hm; exact lt_trans (mlR (by linarith only [hc0]) hbw) hm
  have huc' : (1 + ρ') * (u_val - x_w) ≤ 2 * c0 * (b_iq - x_w) :=
    (by rw [mul_assoc]; exact mul_le_mul (by linarith only [hρ'1]) huc.le (sub_nonneg.mpr hlo) (by linarith))
  have hlhs : slope_w * (x_pt - x_w) ≤ (1 + ρ') * ((x_pt - u_val) + (u_val - x_w)) :=
    (by linarith only [mleR hsw (sub_nonneg.mpr haw)]); have hrhs : (1 + δ) * (x_pt - u_val) ≤ (1 + δ) * slope_q * (x_pt
    - u_val) := mleR (by simpa using mleL hsq (by linarith only [hδ] : 0 ≤ 1 + δ)) (sub_pos.mpr hug).le; linarith
    only [hlhs, hrhs, hgm, huc', show (1 + ρ') * ((x_pt - u_val) + (u_val - x_w)) + (δ - ρ') * (x_pt - u_val) = (1 + δ)
    * (x_pt - u_val) + (1 + ρ') * (u_val - x_w) by ring]
private theorem hwEq (h : M2H I ρ K) (jq : Fin (B2 k' m')) (iq : Fin (A2 k' m')) (t' : Fin S'.pts.length) (q : Fin
  Ss.segs.length) (hqe : Ss.fanSeg jq iq = q) (hact : Ss.segs[q.val].active (ax (Ss.fans jq).1 (Ss.fans jq).2
  S'.pts[t'.val])) : Ss.fanW * S'.segs[(S'.seq[t'.val]'(S'.hw.hlen ▸ t'.isLt)).val].eval S'.pts[t'.val] < (1 + δm I ρ K)
  * Ss.segs[q.val].slope * (ax (Ss.fans jq).1 (Ss.fans jq).2 S'.pts[t'.val] - Ss.segs[q.val].xL) := by
  obtain ⟨_, _, _, _, _, hη1, hC0, hTV⟩ := tpOk h.1; obtain ⟨hδ, hδ14, _, _, _, _, hρ'1, hρ'e, _, _, _, _, _, _, _, _,
    _, _, _, hKpC0, _, _⟩ := paOk h; obtain ⟨heq, hloc, ho, _⟩ := gmOk S' Ss h; have h1δ : 0 < 1 + δm I ρ K :=
    (by linarith only [hδ]); have hsq : Ss.segs[(Ss.fanSeg jq iq).val] = Ss.segs[q.val] := congrArg (fun x =>
    Ss.segs[x.val]) hqe; have hsp_w := sp1 S' ((S'.seq[t'.val]'(S'.hw.hlen ▸ t'.isLt)).isLt); have hsp_q := spS Ss
    (q.isLt); have hxe : Ss.segs[q.val].xL = ax (Ss.fans jq).1 (Ss.fans jq).2 (uS Ss jq iq) := (by rw [← hsq, heq]); rw
    [hxe, axSub, Ss.hfanW jq]; have hgb : (S'.fans iq).2 < S'.pts[t'.val] := lt_of_lt_of_le (hloc jq iq).1 ((axLe (oS Ss
    jq)).mp (hxe ▸ hact.1)); have hgu : uS Ss jq iq < S'.pts[t'.val] := lt_trans (hloc jq iq).2.1 (lt_trans (ho iq).1
    (lt_trans (ho iq).2.1 (lt_trans (ho iq).2.2 ((mg1 S' iq).2.2.2.2.2.1 _ (getElem_mem t'.isLt) hgb)))); by_cases hin :
    ∃ i₁, (S'.fans i₁).1 ≤ S'.pts[t'.val] ∧ S'.pts[t'.val] ≤ (S'.fans i₁).2
  · obtain ⟨i₁, h1, h2⟩ := hin; obtain ⟨d₁, hd₁, hsq₁⟩ := cfgWitFan S' t'.isLt h1 h2; have hsat :
      S'.segs[(S'.seq[t'.val]'(S'.hw.hlen ▸ t'.isLt)).val] = S'.segs[(S'.fanSeg i₁ d₁).val] := congrArg (fun x =>
      S'.segs[x.val]) hsq₁; rw [eval_eq_of_zero _ hsp_w.2.2.2.2, hsat, ← hd₁, sub_self, mul_zero, mul_zero]; exact
      mul_pos (mul_pos h1δ (by linarith only [hsp_q.2.2.1])) (mul_pos Ss.hfanW_pos (sub_pos.mpr hgu))
  · rw [show (1 + δm I ρ K) * Ss.segs[q.val].slope * (Ss.fanW * (S'.pts[t'.val] - uS Ss jq iq)) =
      Ss.fanW * ((1 + δm I ρ K) * Ss.segs[q.val].slope * (S'.pts[t'.val] - uS Ss jq iq)) by ring]
    apply mlL _ Ss.hfanW_pos; obtain ⟨iw, dw, hpw⟩ := S'.hfanSeg_surj (S'.seq[t'.val]'(S'.hw.hlen ▸ t'.isLt))
    have hsw : S'.segs[(S'.fanSeg iw dw).val].xL = S'.segs[(S'.seq[t'.val]'(S'.hw.hlen ▸ t'.isLt)).val].xL := congrArg
      (fun x => S'.segs[x.val].xL) hpw; have hil := cfgFSIn hTV S' iw dw; rw [hsw] at hil; rw [eval_eq_of_zero _
      hsp_w.2.2.2.2]; generalize hxw : S'.segs[(S'.seq[t'.val]'(S'.hw.hlen ▸ t'.isLt)).val].xL = xw at hil ⊢;
      have hact_w : xw ≤ S'.pts[t'.val] := hxw ▸ (S'.hw.hact t'.val t'.isLt).1; by_cases hgt' : iq.val < iw.val
    · have hgtu : uS Ss jq iq < xw :=
        (by linarith only [(hloc jq iq).2.1, (ho iq).1, (ho iq).2.1, (ho iq).2.2, (mg1 S' iq).2.2.1 iw hgt', hil.1])
      have hnn := sub_nonneg.mpr hact_w; have h1 := mleR hsp_w.2.2.2.1 hnn
      have h3 := mul_lt_mul' (by rw [hρ'e]; linarith only [hδ] : 1 + ρp I ρ K ≤ 1 + δm I ρ K)
        (by linarith only [hgtu] : S'.pts[t'.val] - xw < S'.pts[t'.val] - uS Ss jq iq) hnn h1δ
      have h4 := mleR (mleL hsp_q.2.2.1 h1δ.le) (sub_pos.mpr hgu).le; linarith only [h1, h3, h4]
    · have hc := c0B S' h.1 (not_lt.mp hgt') (d := dw); dsimp only at hc; rw [hsw, hxw] at hc; have hsp_w' : Kp I ρ K *
        ((S'.fans iq).2 - xw) < S'.pts[t'.val] - xw := hxw ▸ S'.hspan t'.val t'.isLt (fun l' h => hin ⟨l', h⟩) iq hgb
      have hle_b : xw ≤ (S'.fans iq).2 := (Nat.eq_or_lt_of_le (not_lt.mp hgt')).elim (fun e =>
        by have : iw = iq := Fin.ext e; rw [← this]
           exact hil.2.le) (fun h => (lt_trans hil.2 (lt_trans (sSep1 S' iw iq h) (o1 S' iq))).le)
      exact exAr hδ hδ14 hρ'1 hρ'e hC0 hKpC0
        (by linarith only [hc.1, mul_pos (sub_pos.mpr hη1) S'.hfanW_pos]) hsp_w.2.2.2.1 hsp_q.2.2.1
        hact_w hgu hsp_w' (by linarith only [(hloc jq iq).1, hle_b]) (by linarith only [(hloc jq iq).2.1, hc.2])
private theorem hwCS (h : M2H I ρ K) (j : Fin (B2 k' m')) (t' : Fin S'.pts.length) (q : Fin Ss.segs.length) (hact :
  (Ss.segs[q.val].scaleY (1 + δm I ρ K)).active (ax (Ss.fans j).1 (Ss.fans j).2 S'.pts[t'.val])) :
  (S'.segs[(S'.seq[t'.val]'(S'.hw.hlen ▸ t'.isLt)).val].mapX (Ss.fans j).1 (Ss.fans j).2 (oS Ss j)).eval (ax (Ss.fans
  j).1 (Ss.fans j).2 S'.pts[t'.val]) < (Ss.segs[q.val].scaleY (1 + δm I ρ K)).eval (ax (Ss.fans j).1 (Ss.fans j).2
  S'.pts[t'.val]) := by
  obtain ⟨hδ, _, _, _, _, _, hρ'1, _, _, _, _, _, _, _, _, _, _, hK'2, _, _, _, _⟩ := paOk h; have h1δ : 0 < 1 + δm I ρ
    K := (by linarith only [hδ]); rw [scaleY_active_iff] at hact; obtain ⟨jq, iq, hqe⟩ := Ss.hfanSeg_surj q; have hsq :
    Ss.segs[(Ss.fanSeg jq iq).val] = Ss.segs[q.val] := congrArg (fun x => Ss.segs[x.val]) hqe; have hql : (Ss.fans jq).1
    < Ss.segs[q.val].xL ∧ Ss.segs[q.val].xL < (Ss.fans jq).2 :=
    (by have := cfgFSIn (fpOk h S').2.2 Ss jq iq; rwa [hsq] at this); have hpb := cfgPtsOpen S' t'.val t'.isLt
  have hxf := axOpen (oS Ss j) hpb.1 hpb.2; have hsp_w := sp1 S' ((S'.seq[t'.val]'(S'.hw.hlen ▸ t'.isLt)).isLt)
  have hsp_q := spS Ss (q.isLt); rw [mapX_eval _ (oS Ss j) hsp_w.2.2.2.2, Ss.hfanW j, scaleY_eval, eval_eq_of_zero _
    hsp_q.2.2.2.2, ← mul_assoc]; rcases ltri jq.val j.val with hlt | heqj | hgt
  · have hmj := Ss.hmargins jq (wF_ge (k' + 3) (by omega) (m' + 1) (by omega)).1; have hKj := hmj.2.2.2.2.1
    rw [Ss.hfanW jq] at hKj
    have h2k : 2 * Ss.fanW < ax (Ss.fans j).1 (Ss.fans j).2 S'.pts[t'.val] - Ss.segs[q.val].xL :=
      (by have := mleR hK'2 Ss.hfanW_pos.le; linarith only [hKj, hql.2, hmj.2.2.1 j hlt, hxf.1, this])
    have hwl : S'.segs[(S'.seq[t'.val]'(S'.hw.hlen ▸ t'.isLt)).val].eval S'.pts[t'.val] < 2 * (1 + δm I ρ K) := by
      rw [eval_eq_of_zero _ hsp_w.2.2.2.2]; have h1 := mul_le_mul (by linarith only [hsp_w.2.2.2.1, hρ'1] : _ ≤ (2 : ℚ))
        (by linarith only [(S'.hw.hact t'.val t'.isLt).1, hsp_w.1, hpb.2] : _ ≤ (1 : ℚ)) (sub_nonneg.mpr (S'.hw.hact
        t'.val t'.isLt).1) (by linarith); linarith only [h1, hδ]
    have hqg : (1 + δm I ρ K) * 2 * Ss.fanW < (1 + δm I ρ K) * Ss.segs[q.val].slope *
        (ax (Ss.fans j).1 (Ss.fans j).2 S'.pts[t'.val] - Ss.segs[q.val].xL) := by
      have h1 := mlL h2k h1δ; have h2 := mleR (mleL hsp_q.2.2.1 h1δ.le)
        (by linarith only [h2k, Ss.hfanW_pos] : 0 ≤ ax (Ss.fans j).1 (Ss.fans j).2 S'.pts[t'.val] - Ss.segs[q.val].xL)
      nlinarith only [h1, h2]
    have hmw := mlL hwl Ss.hfanW_pos
    linarith only [hqg, hmw, show Ss.fanW * (2 * (1 + δm I ρ K)) = (1 + δm I ρ K) * 2 * Ss.fanW by ring]
  · have : jq = j := Fin.ext heqj; subst this; exact hwEq S' Ss h jq iq t' q hqe hact
  · exfalso; linarith only [hxf.2, sSep Ss j jq hgt, hql.1, hact.1]
private theorem hw2 (h : M2H I ρ K) : IsStrictLowerEnvWitness (s2 S' Ss) (p2 S' Ss) (q2 S' Ss) := by
  have hTV := (tpOk h.1).2.2.2.2.2.2.2; have hδ := (paOk h).1; obtain ⟨heq, hloc, ho, _⟩ := gmOk S' Ss h; have hch :=
    itCh S' Ss h; have hlen : (p2 S' Ss).length = (q2 S' Ss).length := (by simp [p2, q2]); have hsa : ∀ {u v : Fin (s2
    S' Ss).length}, u = v → (s2 S' Ss)[u.val] = (s2 S' Ss)[v.val] := fun h => h ▸ rfl; refine ⟨hlen, chainMap (fun _ _ h
    => h.1) hch, chainMap (fun _ _ h => h.2) hch, fun t ht => ?_, fun t ht seg hne hact => ?_⟩
  · rcases iCs S' Ss ht with ⟨j, t', hx, hs⟩ | ⟨j, i, hx, hs⟩ | ⟨ts, hx, hs⟩
    · rw [hsa hs.symm, ← hx, gC]; exact (mapX_active_iff _ (oS Ss j) _).mpr (S'.hw.hact t'.val t'.isLt)
    · rw [hsa hs.symm, ← hx, gC, mapX_active_iff _ (oS Ss j)]; exact ⟨(lt_trans (cfgFSIn hTV S' i ⟨m', lss m'⟩).2
        (lt_trans ((fpOk h S').1 i).1 (lt_trans (ho i).1 (ho i).2.1))).le,
        (lt_trans (ho i).2.2 ((mg1 S' i).2.2.2.1 ⟨m', lss m'⟩)).le⟩
    · rw [hsa hs.symm, ← hx, gS]; exact (scaleY_active_iff _ _ _).mpr (Ss.hw.hact ts.val ts.isLt)
  · rcases sCs S' Ss seg with ⟨q, rfl⟩ | ⟨j', p', rfl⟩ <;>
      rcases iCs S' Ss ht with ⟨j, t', hx, hs⟩ | ⟨j, i, hx, hs⟩ | ⟨ts, hx, hs⟩
    · rw [gS, ← hx] at hact; rw [hsa hs.symm, ← hx, gC, gS]; exact hwCS S' Ss h j t' q hact
    · rw [gS, scaleY_active_iff, ← hx] at hact; rw [hsa hs.symm, ← hx, gC, gS]
      exact slZ S' Ss h j i q (qLE S' Ss h j i (ho i).2.2 (zOp S' Ss h i).2 q hact.1)
    · rw [gS, scaleY_active_iff, ← hx] at hact; rw [hsa hs.symm, ← hx, gS, gS, scaleY_eval, scaleY_eval]
      exact mlL (Ss.hw.hmin ts.val ts.isLt q (fun h => hne (by rw [← hs, h])) hact) (by linarith only [hδ])
    · rw [gC, ← hx] at hact; rw [hsa hs.symm, ← hx, gC, gC]; have hf := axOpen (oS Ss j) (cfgPtsOpen S' t'.val
        t'.isLt).1 (cfgPtsOpen S' t'.val t'.isLt).2; have hje := acJ S' Ss ⟨hf.1.le, hf.2.le⟩ hact; subst hje; rw
        [mapX_eval _ (oS Ss j') (sp1 S' (_)).2.2.2.2, mapX_eval _ (oS Ss j') (sp1 S' (_)).2.2.2.2]; exact mlL
        (S'.hw.hmin t'.val t'.isLt p' (fun h => hne (by rw [← hs, h])) ((mapX_active_iff _ (oS Ss j') _).mp hact))
        (sub_pos.mpr (oS Ss j'))
    · rw [gC, ← hx] at hact; rw [hsa hs.symm, ← hx, gC, gC]; have hf := axOpen (oS Ss j) (zOp S' Ss h i).1 (zOp S' Ss h
        i).2; have hje := acJ S' Ss ⟨hf.1.le, hf.2.le⟩ hact; subst hje; rw [mapX_eval _ (oS Ss j') (sp1 S' (_)).2.2.2.2,
        mapX_eval _ (oS Ss j') (sp1 S' (_)).2.2.2.2]; exact mlL ((mg1 S' i).2.2.2.2.2.2 (zP S' i) (lt_trans (cfgFSIn hTV
        S' i ⟨m', lss m'⟩).2 (lt_trans ((fpOk h S').1 i).1 (lt_trans (ho i).1 (ho i).2.1))).le (ho i).2.2.le p' (fun h
        => hne (by rw [← hs, h]; rfl)) ((mapX_active_iff _ (oS Ss j') _).mp hact)) (sub_pos.mpr (oS Ss j'))
    · rw [gC, ← hx] at hact; rw [hsa hs.symm, ← hx, gS, gC]; have hsp := sp1 S' (p'.isLt); have hL := axOpen (oS Ss j')
        hsp.1 (lt_trans S'.segs[p'.val].hx hsp.2.1); have hR := axOpen (oS Ss j') (lt_trans hsp.1 S'.segs[p'.val].hx)
        hsp.2.1; simp only [LineSeg.active, mapX_xL, mapX_xR] at hact; obtain ⟨i_s, hi_s, hsq_s⟩ := cfgWitFan Ss ts.isLt
        (le_trans hL.1.le hact.1) (le_trans hact.2 hR.2.le); have hsat : Ss.segs[(Ss.seq[ts.val]'(Ss.hw.hlen ▸
        ts.isLt)).val] = Ss.segs[(Ss.fanSeg j' i_s).val] := congrArg (fun x => Ss.segs[x.val]) hsq_s; rw [scaleY_eval,
        hsat, hi_s, (spS Ss (_)).2.2.2.2, mul_zero]; obtain ⟨ip, dp, rfl⟩ := S'.hfanSeg_surj p'; have hpi := cfgFSIn hTV
        S' ip dp
      have hun : S'.segs[(S'.fanSeg ip dp).val].xL < uS Ss j' i_s := by
        by_contra hge
        have hgt : i_s.val < ip.val := by
          by_contra hle; have hlb : S'.segs[(S'.fanSeg ip dp).val].xL ≤ (S'.fans i_s).2 :=
            (Nat.eq_or_lt_of_le (not_lt.mp hle)).elim (fun e => (congrArg (fun a =>
              (S'.fans a).2) (Fin.ext e) ▸ hpi.2).le)
              (fun h => (lt_trans hpi.2 (lt_trans (sSep1 S' ip i_s h) (o1 S' i_s))).le)
          linarith only [hge, hlb, (hloc j' i_s).1]
        have hlt := (axLt (oS Ss j')).mpr
          (show uS Ss j' i_s < S'.segs[(S'.fanSeg ip dp).val].xL by
            linarith only [(hloc j' i_s).2.1, (ho i_s).1, (ho i_s).2.1, (ho i_s).2.2, (mg1 S' i_s).2.2.1 ip hgt, hpi.1])
        linarith only [hact.1, hlt, hi_s, heq j' i_s]
      rw [heq j' i_s, mapX_eval _ (oS Ss j') hsp.2.2.2.2, eval_eq_of_zero _ hsp.2.2.2.2]
      exact mul_pos (sub_pos.mpr (oS Ss j')) (mul_pos (by linarith only [hsp.2.2.1]) (sub_pos.mpr hun))
private theorem mg2Ok (h : M2H I ρ K)
    (l : Fin (C2 k' m')) :
    let a_l := (f2 S' Ss l).1; let b_l := (f2 S' Ss l).2; let c_l := mg2 S' Ss l
    let s_last := (s2 S' Ss)[(fs2 S' Ss l ⟨m' + 1, lss (m' + 1)⟩).val]
    b_l < c_l ∧ c_l < 1 ∧ (∀ l' : Fin (C2 k' m'), l.val < l'.val → c_l < (f2 S' Ss l').1) ∧
    (∀ d : Fin (m' + 2), c_l < (s2 S' Ss)[(fs2 S' Ss l d).val].xR) ∧
    K * (b_l - a_l) < c_l - b_l ∧ (∀ x ∈ p2 S' Ss, b_l < x → c_l < x) ∧
    (∀ x : ℚ, s_last.xL ≤ x → x ≤ c_l → ∀ seg : Fin (s2 S' Ss).length, seg ≠ fs2 S' Ss l ⟨m' + 1, lss (m' + 1)⟩ →
      (s2 S' Ss)[seg.val].active x → s_last.eval x < (s2 S' Ss)[seg.val].eval x) := by
  have hlp := (tpOk h.1).1; have hTV := (tpOk h.1).2.2.2.2.2.2.2; obtain ⟨heq, hloc, ho, _⟩ := gmOk S' Ss h; let j :=
    spJ l; let i := spI l; have hfi := fIn S' Ss h l; have hcb : (fP S' i).2 < mP S' i ∧ mP S' i < S'.margins i := ⟨(ho
    i).1, lt_trans (ho i).2.1 (ho i).2.2⟩; have hmp : 0 < mP S' i ∧ mP S' i < 1 := ⟨lt_trans (sBnd1 S' i).1 (((fpOk h
    S').2.1.hord i).trans hcb.1), lt_trans hcb.2 (mg1 S' i).2.1⟩; have hcB : mg2 S' Ss l < (Ss.fans j).2 := (axOpen (oS
    Ss j) hmp.1 hmp.2).2; have hsl : (s2 S' Ss)[(fs2 S' Ss l ⟨m' + 1, lss (m' + 1)⟩).val] = Ss.segs[(Ss.fanSeg j
    i).val].scaleY (1 + δm I ρ K) :=
    (by simp only [fs2, show ¬ (m' + 1 < m' + 1) by omega, ↓reduceDIte]; exact gS S' Ss _); refine ⟨(axLt (oS Ss j)).mpr
    hcb.1, lt_trans hcB (sBnd Ss j).2, fun l' hl' => ?_, fun d => ?_, ?_, fun x hx hbx => ?_, fun x hxs hxc seg hne hact
    => ?_⟩
  · rcases (spOk l l').2.1.mp hl' with hj | ⟨hj, hi⟩
    · exact lt_trans hcB (lt_trans (sSep Ss j _ hj) (fIn S' Ss h l').1)
    · dsimp only [f2, mg2, subI]; rw [← hj, axLt (oS Ss j)]; exact lt_trans hcb.2 ((mg1 S' i).2.2.1 _ hi)
  · by_cases hd : d.val < m' + 1
    · simp only [fs2, hd, ↓reduceDIte, gC, mapX_xR]
      exact (axLt (oS Ss j)).mpr (lt_trans hcb.2 ((mg1 S' i).2.2.2.1 ⟨d.val, hd⟩))
    · rw [show d = ⟨m' + 1, lss (m' + 1)⟩ from Fin.ext (by dsimp; have := d.isLt; omega)]; simp only [fs2, show ¬ (m' +
        1 < m' + 1) by omega, ↓reduceDIte, gS, scaleY_xR]; exact lt_trans hcB (Ss.hfanSeg_loc j i).2.2
  · dsimp only [f2, mg2, subI, fP, mP]; rw [axSub, axSub, Ss.hfanW j]
    rw [show (S'.fans i).1 + S'.fanW / Λ I - (S'.fans i).1 = S'.fanW / Λ I by ring,
      show (S'.fans i).1 + (K + 2) / Λ I * S'.fanW - ((S'.fans i).1 + S'.fanW / Λ I) =
        ((K + 1) / Λ I) * S'.fanW by ring]
    have hlt := mlR (div_lt_div_of_pos_right (by linarith : K < K + 1) hlp) S'.hfanW_pos; have hm := mlL hlt
      Ss.hfanW_pos; linarith only [hm, show K * (Ss.fanW * (S'.fanW / Λ I)) = Ss.fanW * ((K / Λ I) * S'.fanW) by ring]
  · obtain ⟨t, ht, rfl⟩ := mem_iff_getElem.mp hx; dsimp only [f2, mg2, subI] at hbx hfi ⊢
    rcases iCs S' Ss ht with ⟨j', t', hxe, _⟩ | ⟨j', i', hxe, _⟩ | ⟨ts, hxe, _⟩
    · have hop := axOpen (oS Ss j') (cfgPtsOpen S' t'.val t'.isLt).1 (cfgPtsOpen S' t'.val t'.isLt).2
      rw [← hxe] at hbx ⊢; rcases ltri j'.val j.val with hj | hj | hj
      · exfalso; linarith only [hbx, hop.2, sSep Ss j' j hj, hfi.1, hfi.2.1]
      · have hjf := Fin.ext hj; subst hjf; rw [axLt (oS Ss j)] at hbx ⊢
        exact lt_trans hcb.2 ((mg1 S' i).2.2.2.2.2.1 _ (getElem_mem t'.isLt) (lt_trans ((fpOk h S').1 i).1 hbx))
      · exact lt_trans hcB (lt_trans (sSep Ss j j' hj) hop.1)
    · have hop := axOpen (oS Ss j') (zOp S' Ss h i').1 (zOp S' Ss h i').2; rw [← hxe] at hbx ⊢
      rcases ltri j'.val j.val with hj | hj | hj; · exfalso; linarith only [hbx, hop.2, sSep Ss j' j hj, hfi.1, hfi.2.1]
      · have hjf := Fin.ext hj; subst hjf; rw [axLt (oS Ss j)] at hbx ⊢; rcases ltri i'.val i.val with hi | hi | hi
        · exfalso; linarith only [hbx, (ho i').2.2, (mg1 S' i').2.2.1 i hi, o1 S' i, ((fpOk h S').1 i).1]
        · have hif := Fin.ext hi; subst hif; exact (ho i).2.1
        · linarith only [hcb.2, (mg1 S' i).2.2.1 i' hi, o1 S' i', ((fpOk h S').1 i').1, (ho i').1, (ho i').2.1]
      · exact lt_trans hcB (lt_trans (sSep Ss j j' hj) hop.1)
    · rw [← hxe] at hbx ⊢; by_cases hgt : (Ss.fans j).2 < Ss.pts[ts.val]; · exact lt_trans hcB hgt
      · obtain ⟨i', hi'⟩ := Ss.hwit_fans.2 ts.val ts.isLt j (by linarith only [hbx, hfi.1, hfi.2.1]) (not_lt.mp hgt)
        rw [hi', heq j i', axLt (oS Ss j)] at hbx ⊢; have hilt : i.val < i'.val := by
          by_contra hle; rcases Nat.eq_or_lt_of_le (not_lt.mp hle) with hi | hi
          · have hif := Fin.ext hi; subst hif; linarith only [hbx, (hloc j i).2.1]
          · linarith only [hbx, (hloc j i').2.1, (ho i').1, (ho i').2.1, (ho i').2.2,
              (mg1 S' i').2.2.1 i hi, o1 S' i, ((fpOk h S').1 i).1]
        exact lt_trans hcb.2 (lt_trans ((mg1 S' i).2.2.1 i' hilt) (lt_trans (o1 S' i') (hloc j i').1))
  · simp only [hsl, scaleY_xL] at hxs; let u := (x - (Ss.fans j).1) / Ss.fanW; have hxe : x = ax (Ss.fans j).1 (Ss.fans
      j).2 u := (by dsimp only [u, ax]; rw [Ss.hfanW j, mul_div_cancel₀ _ Ss.hfanW_pos.ne']; ring); have hulo : uS Ss j
      i ≤ u := (axLe (oS Ss j)).mp (by rw [← hxe, ← heq j i]; exact hxs); have huhi : u ≤ mP S' i := (axLe (oS Ss j)).mp
      (by rw [← hxe]; exact hxc)
    have hxf : (Ss.fans j).1 < x ∧ x < (Ss.fans j).2 := by
      rw [hxe]; exact axOpen (oS Ss j) (lt_of_lt_of_le (lt_trans (sBnd1 S' i).1 (lt_trans (o1 S' i) (hloc j i).1)) hulo)
        (lt_of_le_of_lt huhi hmp.2)
    rcases sCs S' Ss seg with ⟨q, rfl⟩ | ⟨j', p', rfl⟩
    · rw [hsl, gS]; rw [gS, scaleY_active_iff] at hact
      have hqne : q ≠ Ss.fanSeg j i := fun h => hne (by
        simp only [fs2, show ¬ (m' + 1 < m' + 1) by omega, ↓reduceDIte]; rw [h])
      rw [hxe]; exact slMS S' Ss h j i hulo huhi q hqne
        (qLE S' Ss h j i (lt_of_le_of_lt huhi hcb.2) (lt_of_le_of_lt huhi hmp.2) q (hxe ▸ hact.1))
    · rw [hsl, gC]; rw [gC] at hact; have hje := acJ S' Ss ⟨hxf.1.le, hxf.2.le⟩ hact; subst hje
      obtain ⟨ip, dp, rfl⟩ := S'.hfanSeg_surj p'; have hpi := cfgFSIn hTV S' ip dp; have hiple : ip.val ≤ i.val := by
        by_contra hgt; rw [hxe, mapX_active_iff _ (oS Ss j)] at hact
        linarith only [hact.1, hpi.1, (mg1 S' i).2.2.1 ip (Nat.lt_of_not_le hgt), hcb.2, huhi]
      rw [hxe]; exact slMC S' Ss h j i hulo huhi (S'.fanSeg ip dp) ip hiple hpi.2
private theorem sp2Ok (h : M2H I ρ K)
    :
    ∀ (t : Nat) (ht : t < (p2 S' Ss).length),
      (∀ l : Fin (C2 k' m'), ¬ ((f2 S' Ss l).1 ≤ (p2 S' Ss)[t] ∧ (p2 S' Ss)[t] ≤ (f2 S' Ss l).2)) →
      ∀ l : Fin (C2 k' m'), (f2 S' Ss l).2 < (p2 S' Ss)[t] →
      let s_win := (s2 S' Ss)[((q2 S' Ss)[t]'(by simp only [p2, q2, length_map] at ht ⊢; exact ht)).val]
      K * ((f2 S' Ss l).2 - s_win.xL) < (p2 S' Ss)[t] - s_win.xL := by
  obtain ⟨hlp, _, _, hlt1, _, hη1, _, hTV⟩ := tpOk h.1; obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hKK', _,
    _, _, hKC0, hKz⟩ := paOk h; obtain ⟨_, _, ho, _⟩ := gmOk S' Ss h; have hKp : 0 < K := (by linarith only [h.2.2.2]);
    intro t ht _ l hbl; let j := spJ l; let i := spI l; have hfi := fIn S' Ss h l; have hsa : ∀ {u v : Fin (s2 S'
    Ss).length}, u = v → (s2 S' Ss)[u.val] = (s2 S' Ss)[v.val] := fun h => h ▸ rfl; rcases iCs S' Ss ht with ⟨j', t',
    hxe, hse⟩ | ⟨j', i', hxe, hse⟩ | ⟨ts, hxe, hse⟩
  · dsimp only; rw [hsa hse.symm, ← hxe, gC, mapX_xL]; rw [← hxe] at hbl; have hpb := cfgPtsOpen S' t'.val t'.isLt
    have hxf := axOpen (oS Ss j') hpb.1 hpb.2; rcases ltri j'.val j.val with hj | hj | hj
    · exfalso; linarith only [hbl, hxf.2, sSep Ss j' j hj, hfi.1, hfi.2.1]
    · have hjf := Fin.ext hj; subst hjf; dsimp only [f2, subI] at hbl ⊢; rw [axLt (oS Ss j)] at hbl; rw [axSub, axSub,
        Ss.hfanW j, mul_left_comm K]; apply mlL _ Ss.hfanW_pos; have hbw : (S'.fans i).2 < S'.pts[t'.val] := lt_trans
        ((fpOk h S').1 i).1 hbl; by_cases hin : ∃ i₁, (S'.fans i₁).1 ≤ S'.pts[t'.val] ∧ S'.pts[t'.val] ≤ (S'.fans i₁).2
      · obtain ⟨i₁, h1, h2⟩ := hin; obtain ⟨d₁, hd₁, hsq₁⟩ := cfgWitFan S' t'.isLt h1 h2; have hsat :
          S'.segs[(S'.seq[t'.val]'(S'.hw.hlen ▸ t'.isLt)).val].xL = S'.segs[(S'.fanSeg i₁ d₁).val].xL := congrArg (fun x
          => S'.segs[x.val].xL) hsq₁; rw [hsat, ← hd₁, sub_self]; exact mul_neg_of_pos_of_neg hKp (sub_neg.mpr hbl)
      · have hspe := S'.hspan t'.val t'.isLt (fun l' h => hin ⟨l', h⟩) i hbw; dsimp only at hspe; obtain ⟨iw, dw,
          hpw⟩ := S'.hfanSeg_surj (S'.seq[t'.val]'(S'.hw.hlen ▸ t'.isLt)); have hsat : S'.segs[(S'.fanSeg iw dw).val].xL
          = S'.segs[(S'.seq[t'.val]'(S'.hw.hlen ▸ t'.isLt)).val].xL := congrArg (fun x => S'.segs[x.val].xL) hpw
        by_cases hiw : iw.val ≤ i.val
        · have hc := c0B S' h.1 hiw (d := dw); rw [hsat] at hc; have h1 := mleL hc.2 hKp.le; have h2 := mleR hKC0
            (by linarith only [hc.1, mul_pos (sub_pos.mpr hη1) S'.hfanW_pos] : 0 ≤ (S'.fans i).2 -
                  S'.segs[(S'.seq[t'.val]'(S'.hw.hlen ▸ t'.isLt)).val].xL)
          linarith only [h1, h2, hspe]
        · have hlt := lt_trans (ho i).1 (lt_trans (ho i).2.1 (lt_trans (ho i).2.2 (lt_trans ((mg1 S' i).2.2.1 iw
            (Nat.lt_of_not_le hiw)) (hsat ▸ (cfgFSIn hTV S' iw dw).1)))); exact lt_of_lt_of_le (mul_neg_of_pos_of_neg
            hKp (sub_neg.mpr hlt)) (sub_nonneg.mpr (S'.hw.hact t'.val t'.isLt).1)
    · have hsp := sp1 S' ((S'.seq[t'.val]'(S'.hw.hlen ▸ t'.isLt)).isLt); have hgt := lt_trans hfi.2.2 (lt_trans (sSep Ss
        j j' hj) (axOpen (oS Ss j') hsp.1 (lt_trans S'.segs[(S'.seq[t'.val]'(S'.hw.hlen ▸ t'.isLt)).val].hx
        hsp.2.1)).1); exact lt_of_lt_of_le (mul_neg_of_pos_of_neg hKp (sub_neg.mpr hgt)) (sub_nonneg.mpr ((axLe (oS Ss
        j')).mpr (S'.hw.hact t'.val t'.isLt).1))
  · dsimp only; rw [hsa hse.symm, ← hxe, gC, mapX_xL]; rw [← hxe] at hbl; have hop := axOpen (oS Ss j') (zOp S' Ss h
      i').1 (zOp S' Ss h i').2; have hlw := cfgFSIn hTV S' i' ⟨m', lss m'⟩; rcases ltri j'.val j.val with hj | hj | hj
    · exfalso; linarith only [hbl, hop.2, sSep Ss j' j hj, hfi.1, hfi.2.1]
    · have hjf := Fin.ext hj; subst hjf; dsimp only [f2, subI] at hbl ⊢; rw [axLt (oS Ss j)] at hbl; rw [axSub, axSub,
        Ss.hfanW j, mul_left_comm K]; apply mlL _ Ss.hfanW_pos; rcases ltri i'.val i.val with hi | hi | hi
      · exfalso; linarith only [hbl, (ho i').2.2, (mg1 S' i').2.2.1 i hi, o1 S' i, ((fpOk h S').1 i).1]
      · have hif := Fin.ext hi; subst hif; have hdl : (fP S' i).2 - S'.segs[(S'.fanSeg i ⟨m', lss m'⟩).val].xL < S'.fanW
          / Λ I := (by dsimp only [fP]; linarith only [hlw.1]); have hdr : (1 / Λ I + 4 / (δm I ρ K * Λ I) - 1) *
          S'.fanW < zP S' i - S'.segs[(S'.fanSeg i ⟨m', lss m'⟩).val].xL :=
          (by dsimp only [zP]; linarith only [hlw.2, S'.hfanW i]); have hKlt : K / Λ I < 1 / Λ I + 4 / (δm I ρ K * Λ I)
          - 1 :=
          (by linarith only [hKz, show (K + 2) / Λ I = K / Λ I + 2 * (1 / Λ I) by ring, one_lt_one_div hlp hlt1])
        have h1 := mlL hdl hKp; have h2 := mlR hKlt S'.hfanW_pos; linarith only [h1, h2, hdr, show K * (S'.fanW / Λ I) =
          (K / Λ I) * S'.fanW by ring]
      · have hlt := lt_trans (ho i).1 (lt_trans (ho i).2.1 (lt_trans (ho i).2.2 (lt_trans ((mg1 S' i).2.2.1 i' hi)
          hlw.1))); exact lt_trans (mul_neg_of_pos_of_neg hKp (sub_neg.mpr hlt))
          (by linarith only [(ho i').1, (ho i').2.1, ((fpOk h S').1 i').1, hlw.2])
    · have hsp := sp1 S' ((S'.fanSeg i' ⟨m', lss m'⟩).isLt); have hgt := lt_trans hfi.2.2 (lt_trans (sSep Ss j j' hj)
        (axOpen (oS Ss j') hsp.1 (lt_trans S'.segs[(S'.fanSeg i' ⟨m', lss m'⟩).val].hx hsp.2.1)).1)
      refine lt_trans (mul_neg_of_pos_of_neg hKp (sub_neg.mpr hgt)) ?_; rw [axSub, Ss.hfanW j']
      apply mul_pos Ss.hfanW_pos; linarith only [(ho i').1, (ho i').2.1, ((fpOk h S').1 i').1, hlw.2]
  · dsimp only; rw [hsa hse.symm, ← hxe, gS, scaleY_xL]; rw [← hxe] at hbl
    by_cases hin : ∃ j_s, (Ss.fans j_s).1 ≤ Ss.pts[ts.val] ∧ Ss.pts[ts.val] ≤ (Ss.fans j_s).2
    · obtain ⟨j_s, h1, h2⟩ := hin; obtain ⟨i_s, hi_s, hsq_s⟩ := cfgWitFan Ss ts.isLt h1 h2; have hsat :
        Ss.segs[(Ss.seq[ts.val]'(Ss.hw.hlen ▸ ts.isLt)).val].xL = Ss.segs[(Ss.fanSeg j_s i_s).val].xL := congrArg (fun x
        => Ss.segs[x.val].xL) hsq_s; rw [hsat, ← hi_s, sub_self]; exact mul_neg_of_pos_of_neg hKp (sub_neg.mpr hbl)
    · have hBj : (Ss.fans j).2 < Ss.pts[ts.val] := by
        by_contra hle; exact hin ⟨j, le_trans hfi.1.le (le_trans hfi.2.1.le hbl.le), not_lt.mp hle⟩
      have hspe := Ss.hspan ts.val ts.isLt (fun j' h => hin ⟨j', h⟩) j hBj; dsimp only at hspe
      set xL := Ss.segs[(Ss.seq[ts.val]'(Ss.hw.hlen ▸ ts.isLt)).val].xL; by_cases hbx : (Ss.fans j).2 ≤ xL
      · exact lt_of_lt_of_le (mul_neg_of_pos_of_neg hKp (sub_neg.mpr (lt_of_lt_of_le hfi.2.2 hbx)))
          (sub_nonneg.mpr (Ss.hw.hact ts.val ts.isLt).1)
      · exact lt_trans (lt_of_lt_of_le (mlL (sub_lt_sub_right hfi.2.2 xL) hKp)
          (mleR hKK' (sub_pos.mpr (not_le.mp hbx)).le)) hspe
end
private def wsM2Build (k' m' : Nat) (I : Fin (m' + 2) → ℚ × ℚ) (hI : VT (m' + 2) I) (ρ K : ℚ) (hρ : 0 < ρ) (hρ1 : ρ ≤ 1)
  (hK : 1 ≤ K) (S' : S1 k' I ρ K) (Ss : S2T k' I ρ K S') : WSC (k' + 3) (m' + 2) I ρ K := by
  have hM : M2H I ρ K := ⟨hI, hρ, hρ1, hK⟩; have hTV := (tpOk hI).2.2.2.2.2.2.2
  obtain ⟨hδ, _, _, _, _, _, _, _, hρ'ρ, _, _, _, _, _, hmρ, _, _, _, _, _, _, _⟩ := paOk hM
  obtain ⟨heq, hloc, ho, hx_gap⟩ := gmOk S' Ss hM; have hhw := hw2 S' Ss hM; have hfp := (fpOk hM S').2.1
  have hstar_ne_copy_xL : ∀ (q : Fin Ss.segs.length) (j : Fin (B2 k' m'))
      (p : Fin S'.segs.length), Ss.segs[q.val].xL ≠ ax (Ss.fans j).1 (Ss.fans j).2 S'.segs[p.val].xL := by
    intro q j p hEq; have hsp := sp1 S' (p.isLt); have hop := axOpen (oS Ss j) hsp.1 (lt_trans S'.segs[p.val].hx
      hsp.2.1); obtain ⟨jq, iq, hqe⟩ := Ss.hfanSeg_surj q; have hql : (Ss.fans jq).1 < Ss.segs[q.val].xL ∧
      Ss.segs[q.val].xL < (Ss.fans jq).2 := (by simpa only [hqe] using cfgFSIn (fpOk hM S').2.2 Ss jq iq); rcases ltri
      jq.val j.val with h | h | h
    · linarith only [hEq, hql.2, sSep Ss jq j h, hop.1]
    · have hjf := Fin.ext h; subst hjf; rw [← hqe, heq jq iq] at hEq; have hu := axInj (oS Ss jq) hEq; obtain ⟨ip, dp,
        rfl⟩ := S'.hfanSeg_surj p; have hpl := cfgFSIn hTV S' ip dp; rcases ltri ip.val iq.val with hi | hi | hi
      · linarith only [hu, hpl.2, sSep1 S' ip iq hi, o1 S' iq, (hloc jq iq).1]
      · have hif := Fin.ext hi; subst hif; linarith only [hu, hpl.2, (hloc jq ip).1]
      · linarith only [hu, (hloc jq iq).2.1, (ho iq).1, (ho iq).2.1, (ho iq).2.2, (mg1 S' iq).2.2.1 ip hi, hpl.1]
    · linarith only [hEq, hop.2, sSep Ss j jq h, hql.1]
  refine ⟨s2 S' Ss, p2 S' Ss, q2 S' Ss, f2 S' Ss, fs2 S' Ss, mg2 S' Ss,
    sLen S' Ss, by simp [p2, iLen], hhw, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    fun l _ => mg2Ok S' Ss hM l, sp2Ok S' Ss hM,
    Ss.fanW * (S'.fanW / Λ I), mul_pos Ss.hfanW_pos (div_pos S'.hfanW_pos (tpOk hI).1),
    fun l => by dsimp only [f2, subI]; rw [axSub, Ss.hfanW _]; simp only [fP]; ring⟩
  · intro s hs; simp only [s2, mem_append, mem_map, mem_flatten] at hs
    rcases hs with ⟨u, hu, rfl⟩ | ⟨b, ⟨j, _, rfl⟩, hsb⟩
    · obtain ⟨h1, h2, h3, h4, h5⟩ := Ss.hseg_prop u hu
      exact ⟨h1, h2, by simp only [scaleY_slope]; nlinarith only [hδ, h3],
        by simp only [scaleY_slope]; nlinarith only [hδ, h4, hmρ],
        by rw [scaleY_eval]; dsimp only [LineSeg.scaleY]; rw [h5, mul_zero]⟩
    · rcases mem_map.mp hsb with ⟨u, hu, rfl⟩; obtain ⟨h1, h2, h3, h4, _⟩ := S'.hseg_prop u hu
      exact ⟨lt_trans (sBnd Ss j).1 (axOpen (oS Ss j) h1 (lt_trans u.hx h2)).1, lt_trans (axOpen (oS Ss j) (lt_trans h1
        u.hx) h2).2 (sBnd Ss j).2, h3, le_trans h4 (by linarith only [hρ'ρ]), mapX_zero _ _ _ _⟩
  · intro s₁ s₂ hEq
    rcases sCs S' Ss s₁ with ⟨q₁, rfl⟩ | ⟨j₁, p₁, rfl⟩ <;> rcases sCs S' Ss s₂ with ⟨q₂, rfl⟩ | ⟨j₂, p₂, rfl⟩
    · simp only [gS, scaleY_xL] at hEq; exact congrArg (sIx) (Ss.hxL_inj q₁ q₂ hEq)
    · simp only [gS, gC, scaleY_xL, mapX_xL] at hEq; exact absurd hEq (hstar_ne_copy_xL q₁ j₂ p₂)
    · simp only [gS, gC, scaleY_xL, mapX_xL] at hEq; exact absurd hEq.symm (hstar_ne_copy_xL q₂ j₁ p₁)
    · simp only [gC, mapX_xL] at hEq
      have ho1 := axOpen (oS Ss j₁) (sp1 S' (p₁.isLt)).1 (lt_trans S'.segs[p₁.val].hx (sp1 S' (p₁.isLt)).2.1)
      have ho2 := axOpen (oS Ss j₂) (sp1 S' (p₂.isLt)).1 (lt_trans S'.segs[p₂.val].hx (sp1 S' (p₂.isLt)).2.1)
      have hje : j₁ = j₂ := by
        by_contra hn; rcases lgt (vne hn) with h | h; · linarith only [hEq, ho1.2, sSep Ss j₁ j₂ h, ho2.1]
        · linarith only [hEq, ho2.2, sSep Ss j₂ j₁ h, ho1.1]
      subst hje; rw [S'.hxL_inj p₁ p₂ (axInj (oS Ss j₁) hEq)]
  · refine ⟨fun l => (fIn S' Ss hM l).2.1,
      fun l => let h := fIn S' Ss hM l
               ⟨lt_trans (sBnd Ss _).1 h.1, lt_trans h.2.2 (sBnd Ss _).2⟩,
      fun l₁ l₂ h12 => ?_⟩
    rcases (spOk l₁ l₂).2.1.mp h12 with hj | ⟨hj, hi⟩
    · exact lt_trans (fIn S' Ss hM l₁).2.2 (lt_trans (sSep Ss _ _ hj) (fIn S' Ss hM l₂).1)
    · dsimp only [f2, subI]; rw [← hj, axLt (oS Ss _)]; exact hfp.hsep _ _ hi
  · intro l₁ l₂ d₁ d₂ hEq; dsimp only [fs2] at hEq; split_ifs at hEq with hd1 hd2
    · obtain ⟨hj, hs⟩ := (ixInj (Ss := Ss)).2.1 _ _ _ _ hEq; obtain ⟨hi, hd'⟩ := S'.hfanSeg_inj _ _ _ _ hs
      exact ⟨(spOk l₁ l₂).2.2.mpr ⟨hj, hi⟩, Fin.ext (by simpa using cfv hd')⟩
    · exact absurd hEq ((ixInj (Ss := Ss)).2.2 _ _ _).symm
    · exact absurd hEq ((ixInj (Ss := Ss)).2.2 _ _ _)
    · obtain ⟨hj, hi⟩ := Ss.hfanSeg_inj _ _ _ _ ((ixInj (Ss := Ss)).1 _ _ hEq)
      exact ⟨(spOk l₁ l₂).2.2.mpr ⟨hj, hi⟩, Fin.ext (by omega)⟩
  · intro seg; let α := A2 k' m'; have hα : 0 < α := (wF_ge (k' + 3) (by omega) (m' + 1) (by omega)).1
    have mkL : ∀ (j : Fin (wF (k' + 2) α)) (i : Fin α),
        ∃ l : Fin (C2 k' m'), spJ l = j ∧ spI l = i := fun j i => by
      let l : Fin (C2 k' m') := ⟨j.val * α + i.val, by dsimp only [C2]; rw [wF]; nlinarith only [j.isLt, i.isLt]⟩
      exact ⟨l, Fin.ext (by
          dsimp [spJ, l, α]; rw [Nat.mul_comm, Nat.mul_add_div hα, Nat.div_eq_of_lt i.isLt, Nat.add_zero]),
        Fin.ext (by dsimp [spI, l, α]; rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt i.isLt])⟩
    rcases sCs S' Ss seg with ⟨q, rfl⟩ | ⟨j, p, rfl⟩
    · obtain ⟨jq, iq, hqe⟩ := Ss.hfanSeg_surj q; obtain ⟨l, h1, h2⟩ := mkL jq iq
      exact ⟨l, ⟨m' + 1, lss (m' + 1)⟩, by simp only [fs2, show ¬ (m' + 1 < m' + 1) by omega, ↓reduceDIte, h1, h2, hqe]⟩
    · obtain ⟨ip, dp, hpe⟩ := S'.hfanSeg_surj p; obtain ⟨l, h1, h2⟩ := mkL j ip
      exact ⟨l, ⟨dp.val, by omega⟩, by simp only [fs2, dp.isLt, ↓reduceDIte, h1, h2, hpe]⟩
  · intro l d; dsimp only [f2, fs2]; let j := spJ l; let i := spI l; by_cases hd : d.val < m' + 1
    · simp only [hd, ↓reduceDIte, gC, subI, mapX_xL, mapX_xR]; have hld := S'.hfanSeg_loc i ⟨d.val, hd⟩
      simp only [subI] at hld; have hsub : ∀ z : ℚ, ax (fP S' (spI l)).1 (fP S' (spI l)).2 z =
          ax (S'.fans (spI l)).1 (S'.fans (spI l)).2 (z / Λ I) := fun z => by
        simp only [fP, ax]; rw [show (S'.fans (spI l)).1 + S'.fanW / Λ I - (S'.fans (spI l)).1 = S'.fanW / Λ I
          by ring, S'.hfanW (spI l)]; ring
      simp_rw [← axComp, hsub]; exact ⟨(axLt (oS Ss j)).mpr hld.1, (axLt (oS Ss j)).mpr hld.2.1,
        (axLt (oS Ss j)).mpr (lt_trans ((fpOk hM S').1 i).2 ((mg1 S' i).2.2.2.1 ⟨d.val, hd⟩))⟩
    · rw [show d = ⟨m' + 1, lss (m' + 1)⟩ from Fin.ext (by dsimp; have := d.isLt; omega)]
      simp only [show ¬ (m' + 1 < m' + 1) by omega, ↓reduceDIte, gS, subI, scaleY_xL, scaleY_xR]
      have hls := Ss.hfanSeg_loc j i; dsimp only [jS, subI] at hls; simp_rw [← axComp]
      exact ⟨hls.1, hls.2.1, lt_trans (fIn S' Ss hM l).2.2 hls.2.2⟩
  · refine ⟨fun l d => ?_, fun t ht l hlo hhi => ?_⟩
    · dsimp only [fs2]; by_cases hd : d.val < m' + 1
      · simp only [hd, ↓reduceDIte, gC, mapX_xL]; obtain ⟨t', ht', hpt, hsq⟩ := S'.hwit_fans.1 (spI l) ⟨d.val, hd⟩
        let it := (ax (Ss.fans (spJ l)).1 (Ss.fans (spJ l)).2 S'.pts[t'],
          cIx (Ss := Ss) (spJ l) (S'.seq[t']'(S'.hw.hlen ▸ ht')))
        have hm : it ∈ it2 S' Ss := (memMbf _ _ _).mpr <| Or.inl <| mem_flatten.mpr ⟨_, mem_map.mpr ⟨spJ l, mem_finRange
          _, rfl⟩, mem_map.mpr ⟨⟨t', ht'⟩, mem_finRange _, rfl⟩⟩; obtain ⟨t, ht, hte⟩ := mem_iff_getElem.mp hm; exact
          ⟨t, by simp [p2, ht], by simp [p2, hte, it, hpt], by simp [q2, hte, it, hsq]⟩
      · simp only [hd, ↓reduceDIte, gS, scaleY_xL]; obtain ⟨ts, hts, hpt, hsq⟩ := Ss.hwit_fans.1 (spJ l) (spI l)
        let it := (Ss.pts[ts], sIx (Ss.seq[ts]'(Ss.hw.hlen ▸ hts))); have hm : it ∈ it2 S' Ss := (memMbf _ _ _).mpr <|
          Or.inr <| (memMbf _ _ _).mpr <| Or.inr <| mem_map.mpr ⟨⟨ts, hts⟩, mem_finRange _, rfl⟩; obtain ⟨t, ht, hte⟩ :=
          mem_iff_getElem.mp hm; exact ⟨t, by simp [p2, ht], by simp [p2, hte, it, hpt], by simp [q2, hte, it, hsq]⟩
    · let j := spJ l; let i := spI l; have hfi := fIn S' Ss hM l; dsimp only [f2, subI] at hlo hhi hfi
      rcases iCs S' Ss ht with ⟨j', t', hxe, _⟩ | ⟨j', i', hxe, _⟩ | ⟨ts, hxe, _⟩
      · have hop := axOpen (oS Ss j') (cfgPtsOpen S' t'.val t'.isLt).1 (cfgPtsOpen S' t'.val t'.isLt).2
        have hje : j' = j := by
          by_contra hn; rcases lgt (vne hn) with h | h; · linarith only [hlo, hxe, hop.2, sSep Ss j' j h, hfi.1]
          · linarith only [hhi, hxe, hop.1, sSep Ss j j' h, hfi.2.2]
        subst hje; rw [← hxe] at hlo hhi; rw [axLe (oS Ss j)] at hlo hhi; have hlb : S'.pts[t'.val] ≤ (S'.fans i).2 :=
          (hx_gap i S'.pts[t'.val] (getElem_mem t'.isLt)).elim id fun h2 => by
            linarith only [hhi, h2, (ho i).1, (ho i).2.1, (ho i).2.2]
        obtain ⟨d', hd'⟩ := S'.hwit_fans.2 t'.val t'.isLt i hlo hlb
        exact ⟨⟨d'.val, by omega⟩, by simp only [fs2, d'.isLt, ↓reduceDIte, gC, mapX_xL, ← hxe, hd', Fin.eta, j, i]⟩
      · exfalso; have hop := axOpen (oS Ss j') (zOp S' Ss hM i').1 (zOp S' Ss hM i').2; have hje : j' = j := by
          by_contra hn; rcases lgt (vne hn) with h | h; · linarith only [hlo, hxe, hop.2, sSep Ss j' j h, hfi.1]
          · linarith only [hhi, hxe, hop.1, sSep Ss j j' h, hfi.2.2]
        subst hje; rw [← hxe] at hlo hhi; rw [axLe (oS Ss j)] at hlo hhi; rcases ltri i'.val i.val with h | h | h
        · dsimp only [fP] at hlo; linarith only [hlo, (ho i').2.2, (mg1 S' i').2.2.1 i h]
        · have hif := Fin.ext h; subst hif; linarith only [hhi, (ho i).1, (ho i).2.1]
        · linarith only [hhi, (mg1 S' i).2.2.1 i' h, (ho i').1, (ho i').2.1,
            ((fpOk hM S').1 i').1, o1 S' i', (ho i).1, (ho i).2.1, (ho i).2.2]
      · rw [← hxe] at hlo hhi ⊢; obtain ⟨i', hi'⟩ := Ss.hwit_fans.2 ts.val ts.isLt j (le_trans hfi.1.le hlo) (le_trans
          hhi hfi.2.2.le); rw [hi', heq j i', axLe (oS Ss j)] at hlo hhi
        have hie : i' = i := Fin.ext (by
          by_contra hn; rcases lgt hn with h | h
          · dsimp only [fP] at hlo
            linarith only [hlo, (hloc j i').2.1, (ho i').1, (ho i').2.1, (ho i').2.2, (mg1 S' i').2.2.1 i h]
          · linarith only [hhi, (hloc j i').1, (ho i).1, (ho i).2.1, (ho i).2.2, (mg1 S' i).2.2.1 i' h, o1 S' i'])
        subst hie; exact ⟨⟨m' + 1, lss (m' + 1)⟩, by
          simp only [fs2, show ¬ (m' + 1 < m' + 1) by omega, ↓reduceDIte, gS, scaleY_xL, hi', j, i]⟩
end WSM2
private def wsBuild (k m : Nat) (hk : 2 ≤ k) (hm : 1 ≤ m) (I : Fin m → ℚ × ℚ) (hI : VT m I) (ρ K : ℚ) (hρ : 0 < ρ)
  (hρ1 : ρ ≤ 1) (hK : 1 ≤ K) : WSC k m I ρ K :=
  match k, m with
  | 0, _ | 1, _ => absurd hk (by omega) | 2, m => wsB2Build m hm I hI ρ K hρ hρ1 hK | _ + 3, 0 => absurd hm (by omega)
  | k' + 3, 1 => wsM1Build k' I hI ρ K hρ hρ1 hK
      (wsBuild (k' + 2) 2 (by omega) (by decide) wsTpl2 wsTpl2Ok ρ K hρ hρ1 hK)
  | k' + 3, m' + 2 => by
      let hTV := (tpOk hI).2.2.2.2.2.2.2
      obtain ⟨_, _, _, _, _, hρ'p, hρ'1, _, _, hρsp, hρs1, _, _, _, _, _, hKK', _, _, _, _, _⟩ := paOk ⟨hI, hρ, hρ1, hK⟩
      let S' := wsBuild (k' + 3) (m' + 1) (by omega) (Nat.succ_pos m') (tp I) hTV
        (ρp I ρ K) (Kp I ρ K) hρ'p hρ'1 (le_trans hK hKK')
      let Ss := wsBuild (k' + 2) (wF (k' + 3) (m' + 1)) (by omega)
        (wF_ge (k' + 3) (by omega) (m' + 1) (Nat.succ_pos m')).1
        (jS I S') (fpOk ⟨hI, hρ, hρ1, hK⟩ S').2.2
        (ρs2 I ρ K) (Kp I ρ K) hρsp hρs1 (le_trans hK hKK')
      exact wsM2Build k' m' I hI ρ K hρ hρ1 hK S' Ss
termination_by (k, m)
/-! ## Section 3C–D: Ackermann Witness Lower Bounds `Ω(n α(n))` and `Θ(n α(n))` (`Wiernik–Sharir '88`) -/
private theorem wsExtFanIneq : ∀ (k : Nat), 2 ≤ k → ∀ (m : Nat), 1 ≤ m → (k - 1) * (m - 1) * wF k m ≤ 2 * wE k m
  | 0, hk, _, _ | 1, hk, _, _ => absurd hk (by omega)
  | 2, _, _, _ => by simp only [wF, wE]; omega
  | _ + 3, _, 0, hm => absurd hm (by omega)
  | _ + 3, _, 1, _ => by simp
  | k' + 3, _, m' + 2, _ => by
      let α := wF (k' + 3) (m' + 1); let β := wF (k' + 2) α
      have hα := wF_ge (k' + 3) (by omega) (m' + 1) (Nat.succ_pos m')
      have hα2 : 2 * (k' + 2) ≤ α := (by have := hα.2 (by omega); rwa [show k' + 3 - 1 = k' + 2 by omega] at this)
      have ih1 := wsExtFanIneq (k' + 3) (by omega) (m' + 1) (Nat.succ_pos m'); have ih2 := wsExtFanIneq (k' + 2)
        (by omega) α hα.1; rw [show k' + 3 - 1 = k' + 2 by omega, show m' + 2 - 1 = m' + 1 by omega]; simp only [wF,
        wE]; rw [show k' + 3 - 1 = k' + 2 by omega, show m' + 1 - 1 = m' by omega] at ih1; rw [show k' + 2 - 1 = k' + 1
        by omega] at ih2
      have h1 : (k' + 2) * m' * α * β ≤ 2 * (β * wE (k' + 3) (m' + 1)) := by
        calc (k' + 2) * m' * α * β ≤ 2 * wE (k' + 3) (m' + 1) * β := Nat.mul_le_mul_right β ih1
          _ = 2 * (β * wE (k' + 3) (m' + 1)) := by ring
      have hrem : (k' + 2) * α * β ≤ (k' + 1) * (α - 1) * β + 2 * (α * β) := by
        have hstep : (k' + 2) * α ≤ (k' + 1) * (α - 1) + 2 * α := (by have := Nat.sub_add_cancel hα.1; nlinarith)
        calc (k' + 2) * α * β ≤ ((k' + 1) * (α - 1) + 2 * α) * β := Nat.mul_le_mul_right β hstep
          _ = (k' + 1) * (α - 1) * β + 2 * (α * β) := by ring
      have hsp : (k' + 2) * (m' + 1) * (α * β) = (k' + 2) * m' * α * β + (k' + 2) * α * β := (by ring)
      change (k' + 2) * (m' + 1) * (α * β) ≤ 2 * (wE (k' + 2) α + β * wE (k' + 3) (m' + 1) + α * β); linarith
private theorem wF_ackP : ∀ (d m : Nat), 1 ≤ m → wF (d + 2) m + 2 ≤ ackP d (m + 1)
  | 0, m, hm => by
      rw [Nat.zero_add, ackP_zero]; simp only [wF]
      exact Nat.le_trans (by decide : 4 ≤ 2 ^ 2) (Nat.pow_le_pow_right (by omega) (by omega))
  | _ + 1, 0, hm => absurd hm (by omega)
  | d + 1, 1, _ => by
      have ih := wF_ackP d 2 (by decide); have h8 : 8 ≤ ackP (d + 1) 1 := by
        rw [ackP_col_one]; exact Nat.le_trans (by decide : 8 ≤ 2 ^ 3) (Nat.pow_le_pow_right (by omega) (by omega))
      have hm := Nat.mul_le_mul (by omega : 2 ≤ ackP (d + 1) 1) (ackP_mono_right d (by omega : 3 ≤ ackP (d + 1) 1 - 1))
      rw [← ackP_succ_succ d 1] at hm; rw [show d + 1 + 2 = d + 3 by omega]; simp only [wF]
      have : 2 * (wF (d + 2) 2 + 2) ≤ 2 * ackP d 3 := Nat.mul_le_mul_left 2 ih; omega
  | d + 1, m' + 2, _ => by
      let α := wF (d + 3) (m' + 1); let β := wF (d + 2) α
      have hα := wF_ge (d + 3) (by omega) (m' + 1) (Nat.succ_pos m'); have hα2 : 2 ≤ α :=
        (by have := hα.2 (by omega); rw [show d + 3 - 1 = d + 2 by omega] at this; omega); have ihm := wF_ackP (d + 1)
        (m' + 1) (Nat.succ_pos m'); rw [show d + 1 + 2 = d + 3 by omega, show m' + 1 + 1 = m' + 2 by omega] at ihm
      have ihd := wF_ackP d α hα.1; have hmono := ackP_mono_right d (by omega : α + 1 ≤ ackP (d + 1) (m' + 2) - 1); rw
        [show d + 1 + 2 = d + 3 by omega]; simp only [wF]
      calc α * β + 2 ≤ α * (β + 1) := by nlinarith
        _ ≤ ackP (d + 1) (m' + 2) * ackP d (ackP (d + 1) (m' + 2) - 1) :=
          Nat.mul_le_mul (by omega) (by dsimp [β]; omega)
        _ = ackP (d + 1) (m' + 3) := (ackP_succ_succ d (m' + 2)).symm
private theorem wF_pow : ∀ (d : Nat), 2 ^ (d + 1) ≤ wF (d + 2) 2
  | 0 => by simp [wF]
  | d + 1 => by
      have ih := wF_pow d; let α := wF (d + 3) 1
      have hαl : 2 ^ (d + 2) ≤ α := (by rw [show α = 2 * wF (d + 2) 2 by simp [α, wF], Nat.pow_succ]; omega)
      have hβl : 2 ≤ wF (d + 2) α := by
        cases d with
        | zero => simp [wF]
        | succ d' =>
            have h1 := (wF_ge (d' + 3) (by omega) α (wF_ge (d' + 4) (by omega) 1 (by decide)).1).2 (by omega)
            rw [show d' + 3 - 1 = d' + 2 by omega] at h1; rw [show d' + 1 + 2 = d' + 3 by omega]; omega
      rw [show d + 1 + 2 = d + 3 by omega]; simp only [wF]
      calc 2 ^ (d + 2) = 2 ^ (d + 1) * 2 := Nat.pow_succ 2 (d + 1)
        _ ≤ 2 ^ (d + 2) * 2 := Nat.mul_le_mul_right 2 (Nat.pow_le_pow_right (by omega) (by omega))
        _ ≤ α * wF (d + 2) α := Nat.mul_le_mul hαl hβl
/-- **Wiernik–Sharir (1988) Infinite `Ω(n α(n))` Family over `ℚ²` (`doi:10.1007/BF02187894`):** For every `d : Nat`,
constructs an explicit `N`-segment witness `(segs, pts, seq)` in `ℚ²` with `2 ^ (d + 2) ≤ N` and `N * invAck N ≤ 8 *
seq.length`. -/
theorem wsBuild_family_omega_n_alpha (d : Nat) : ∃ (segs : List (LineSeg ℚ)) (pts : List ℚ) (seq : List (Fin
  segs.length)), 2 ^ (d + 2) ≤ segs.length ∧ IsStrictLowerEnvWitness segs pts seq ∧ segs.length * invAck segs.length ≤ 8
  * seq.length := by
  let C := wsBuild (d + 2) 2 (by omega) (by decide) wsTpl2 wsTpl2Ok 1 1 (by decide) le_rfl le_rfl
  refine ⟨C.segs, C.pts, C.seq, by rw [C.hseg_len, Nat.pow_succ, Nat.mul_comm (2 ^ (d + 1)) 2]
                                   exact Nat.mul_le_mul_left 2 (wF_pow d), C.hw, ?_⟩
  have hineq := wsExtFanIneq (d + 2) (by omega) 2 (by decide)
  rw [show d + 2 - 1 = d + 1 by omega, show 2 - 1 = 1 by decide, Nat.mul_one] at hineq
  have hmul : (d + 1) * C.segs.length ≤ 4 * C.seq.length := by
    have h1 : (d + 1) * C.segs.length = 2 * ((d + 1) * wF (d + 2) 2) := (by rw [C.hseg_len]; ring)
    have h2 : wE (d + 2) 2 ≤ C.seq.length := (by rw [← C.hw.hlen, C.hpts_len]; omega); omega
  have hNa : C.segs.length ≤ ackP (d + 1) 2 := by
    have hu := wF_ackP (d + 1) 1 (by decide); rw [show (1 : Nat) + 1 = 2 by rfl, show d + 1 + 2 = d + 3 by omega] at hu
    simp only [wF] at hu; rw [C.hseg_len]; omega
  have hinv : invAck C.segs.length ≤ 2 * (d + 1) := by have := (invAck_le_succ_iff C.segs.length (d + 1)).mpr hNa; omega
  calc C.segs.length * invAck C.segs.length ≤ C.segs.length * (2 * (d + 1)) := Nat.mul_le_mul_left _ hinv
    _ = 2 * ((d + 1) * C.segs.length) := by ring
    _ ≤ 2 * (4 * C.seq.length) := Nat.mul_le_mul_left 2 hmul
    _ = 8 * C.seq.length := by ring
private def wsTile {k m : Nat} {I : Fin m → ℚ × ℚ} {ρ K : ℚ} (C : WSC k m I ρ K) : (q : Nat) → { r : Σ segs : List
  (LineSeg ℚ), List ℚ × List (Fin segs.length) // r.1.length = q * C.segs.length ∧ r.2.2.length = q * C.seq.length ∧
  IsStrictLowerEnvWitness r.1 r.2.1 r.2.2 ∧ (∀ s ∈ r.1, s.xR < (q : ℚ)) ∧ (∀ x ∈ r.2.1, x < (q : ℚ)) }
  | 0 => ⟨⟨[], [], []⟩, by simp, by simp,
      ⟨rfl, by simp, by simp [IsAdjFree], fun _ h => by simp at h, fun _ h => by simp at h⟩,
      fun _ h => by simp at h, fun _ h => by simp at h⟩
  | q' + 1 =>
      let prev := wsTile C q'; have hp := prev.property; have hab : (q' : ℚ) < (q' : ℚ) + 1 := (by linarith)
      have hwc := witMapX C.hw (fun s hs => (C.hseg_prop s hs).2.2.2.2) hab
      have hcomb := witAppendDisj hp.2.2.1 hwc hp.2.2.2.1
        (fun s hs => by rcases mem_map.mp hs with ⟨u, hu, rfl⟩; simp only [mapX_xL, ax]
                        nlinarith [(C.hseg_prop u hu).1])
        hp.2.2.2.2
        (fun x hx => by rcases mem_map.mp hx with ⟨p, hpm, rfl⟩; obtain ⟨t, ht, rfl⟩ := mem_iff_getElem.mp hpm
                        simp only [ax]; nlinarith [(cfgPtsOpen C t ht).1])
      ⟨⟨_, _, _⟩, by simp [hp.1, Nat.succ_mul, Nat.add_comm], by simp [hp.2.1, Nat.succ_mul, Nat.add_comm], hcomb,
        fun s hs => (mem_append.mp hs).elim (fun h => lt_trans (hp.2.2.2.1 s h) (by push_cast; linarith))
          (fun h => by rcases mem_map.mp h with ⟨u, hu, rfl⟩; simp only [mapX_xR, ax]; push_cast
                       nlinarith [(C.hseg_prop u hu).2.1]),
        fun x hx => (mem_append.mp hx).elim (fun h => lt_trans (hp.2.2.2.2 x h) (by push_cast; linarith))
          (fun h => by rcases mem_map.mp h with ⟨p, hpm, rfl⟩; obtain ⟨t, ht, rfl⟩ := mem_iff_getElem.mp hpm
                       simp only [ax]; push_cast; nlinarith [(cfgPtsOpen C t ht).2])⟩
private theorem disjZeroWit (n : Nat) : ∃ (segs : List (LineSeg ℚ)) (pts : List ℚ) (seq : List (Fin segs.length)),
  segs.length = n ∧ seq.length = n ∧ IsStrictLowerEnvWitness segs pts seq := by
  let segs := (finRange n).map fun i => mZ (2 * (i.val : ℚ)) (2 * (i.val : ℚ) + 1) (by linarith) 0
  let pts := (finRange n).map fun i => 2 * (i.val : ℚ) + 1 / 2; let seq : List (Fin segs.length) := (finRange n).map
    fun i => ⟨i.val, by simp [segs]⟩; refine ⟨segs, pts, seq,
    by simp [segs], by simp [seq], by simp [pts, seq], chainLtFin n _ fun i _ => by push_cast; linarith, ?_, ?_, ?_⟩
  · rw [IsAdjFree, isChain_iff_getElem]; intro i hi heq; have := cfv heq
    simp only [seq, getElem_map, getElem_finRange, Fin.val_mk, Fin.val_cast] at this; omega
  · intro t ht; have htn : t < n := (by simpa [pts] using ht)
    simp only [segs, pts, seq, getElem_map, getElem_finRange, Fin.val_mk, Fin.val_cast, LineSeg.active, mZ]
    constructor <;> linarith
  · intro t ht j hj hact; exfalso; have htn : t < n := (by simpa [pts] using ht); have hne : j.val ≠ t := fun e => hj
      (Fin.ext (by simp [seq, e])); simp only [segs, pts, getElem_map, getElem_finRange, Fin.val_cast, LineSeg.active,
      mZ] at hact; rcases lgt hne with h | h
    · have : (j.val : ℚ) + 1 ≤ (t : ℚ) := (by exact_mod_cast h); linarith [hact.2]
    · have : (t : ℚ) + 1 ≤ (j.val : ℚ) := (by exact_mod_cast h); linarith [hact.1]
/-- **Wiernik–Sharir (1988) Universal All-`n` Lower Bound in `ℚ²` (`doi:10.1007/BF02187894`):** For every `n : Nat`,
there exist `n` rational line segments in `ℚ²` realizing a strict lower envelope of length `seq.length` with `n * invAck
n ≤ 16 * seq.length`. -/
theorem wiernik_sharir88_lower_envelope_omega_n_alpha_rat (n : Nat) : ∃ (segs : List (LineSeg ℚ)) (pts : List ℚ) (seq :
  List (Fin segs.length)), segs.length = n ∧ IsStrictLowerEnvWitness segs pts seq ∧ n * invAck n ≤ 16 * seq.length := by
  by_cases hsmall : invAck n ≤ 4
  · obtain ⟨segs, pts, seq, hlen, hseq, hw⟩ := disjZeroWit n; exact ⟨segs, pts, seq, hlen, hw, by rw [hseq]; nlinarith⟩
  · let d := invAck n - 3; have hgt : ackP (d + 1) 2 < n := by
      by_contra hle; have := (invAck_le_succ_iff n (d + 1)).mpr (Nat.not_lt.mp hle); omega
    let C := wsBuild (d + 2) 2 (by omega) (by decide) wsTpl2 wsTpl2Ok 1 1 (by decide) le_rfl le_rfl
    have hNa : C.segs.length ≤ ackP (d + 1) 2 := by
      have hu := wF_ackP (d + 1) 1 (by decide); rw [show (1 : Nat) + 1 = 2
        by rfl, show d + 1 + 2 = d + 3 by omega] at hu; simp only [wF] at hu; rw [C.hseg_len]; omega
    have hNp : 0 < C.segs.length :=
      (by rw [C.hseg_len]; exact Nat.mul_pos (by decide) (wF_ge (d + 2) (by omega) 2 (by decide)).1); let q := n /
      C.segs.length; let r := n % C.segs.length; have hqp : 1 ≤ q := (Nat.le_div_iff_mul_le hNp).mpr (by omega)
    have hqr : q * C.segs.length + r = n := (by rw [Nat.mul_comm]; exact Nat.div_add_mod n C.segs.length); let tiled :=
      wsTile C q; obtain ⟨hts, htq, htw, _, htp⟩ := tiled.property; let pads := (finRange r).map fun u => mZ ((q : ℚ) +
      1 + u.val) ((q : ℚ) + 2 + u.val) (by linarith) 0; let allSegs := tiled.val.1 ++ pads; let allSeq : List (Fin
      allSegs.length) := tiled.val.2.2.map (Fin.castLE (by simp [allSegs]))
    have hall_hw : IsStrictLowerEnvWitness allSegs tiled.val.2.1 allSeq := by
      refine ⟨by simp [allSeq, htw.hlen], htw.hinc, chainMap (fun _ _ h e =>
                   h (Fin.ext (by simpa using cfv e))) htw.hadj, ?_, ?_⟩
      · intro t ht; have hsq : (allSeq[t]'(by
            simp [allSeq, ← htw.hlen, ht])).val = (tiled.val.2.2[t]'(htw.hlen ▸ ht)).val := by simp [allSeq]
        have hg : allSegs[(allSeq[t]'(by
            simp [allSeq, ← htw.hlen, ht])).val] = tiled.val.1[(tiled.val.2.2[t]'(htw.hlen ▸ ht)).val] := by
          dsimp only [allSegs]; rw [getElem_append_left (hsq ▸ (tiled.val.2.2[t]'(htw.hlen ▸ ht)).isLt)]; simp [hsq]
        rw [hg]; exact htw.hact t ht
      · intro t ht j hj hact_j; have hltj : j.val < tiled.val.1.length := by
          by_contra hge; have hjp : j.val - tiled.val.1.length < pads.length := by
            have := j.isLt; simp [allSegs] at this; omega
          have hpm : allSegs[j.val] ∈ pads := (getElem_append_right (by omega) : allSegs[j.val] = pads[_]'hjp) ▸
            getElem_mem hjp; rcases mem_map.mp hpm with ⟨u, _, hue⟩; rw [← hue] at hact_j; simp only [LineSeg.active,
            mZ] at hact_j; linarith [htp _ (getElem_mem ht), Nat.cast_nonneg (α := ℚ) u.val]
        have hsq : (allSeq[t]'(by simp [allSeq, ← htw.hlen, ht])).val = (tiled.val.2.2[t]'(htw.hlen ▸ ht)).val :=
          (by simp [allSeq])
        have hgw : allSegs[(allSeq[t]'(by
            simp [allSeq, ← htw.hlen, ht])).val] = tiled.val.1[(tiled.val.2.2[t]'(htw.hlen ▸ ht)).val] := by
          dsimp only [allSegs]; rw [getElem_append_left (hsq ▸ (tiled.val.2.2[t]'(htw.hlen ▸ ht)).isLt)]; simp [hsq]
        have hgj : allSegs[j.val] = tiled.val.1[j.val]'hltj := getElem_append_left hltj
        rw [hgw, hgj]; exact htw.hmin t ht ⟨j.val, hltj⟩
          (fun e => hj (Fin.ext (by have := cfv e; dsimp at this; rw [hsq]; exact this))) (hgj ▸ hact_j)
    refine ⟨allSegs, tiled.val.2.1, allSeq, by simp [allSegs, pads, hts, hqr], hall_hw, ?_⟩
    have hn_lt : n < 2 * (q * C.segs.length) := by
      have hrm : r < C.segs.length := Nat.mod_lt n hNp
      have hqm : C.segs.length ≤ q * C.segs.length := Nat.le_mul_of_pos_left _ hqp; omega
    have hineq := wsExtFanIneq (d + 2) (by omega) 2 (by decide)
    rw [show d + 2 - 1 = d + 1 by omega, show 2 - 1 = 1 by decide, Nat.mul_one] at hineq
    have hmul : (d + 1) * C.segs.length ≤ 4 * C.seq.length := by
      have h1 : (d + 1) * C.segs.length = 2 * ((d + 1) * wF (d + 2) 2) := (by rw [C.hseg_len]; ring)
      have h2 : wE (d + 2) 2 ≤ C.seq.length := (by rw [← C.hw.hlen, C.hpts_len]; omega); omega
    rw [show allSeq.length = q * C.seq.length by simp [allSeq, htq], show invAck n = d + 3 by omega]
    calc n * (d + 3) ≤ 2 * (q * C.segs.length) * (2 * (d + 1)) := Nat.mul_le_mul hn_lt.le (by omega)
      _ = 4 * (q * ((d + 1) * C.segs.length)) := by ring
      _ ≤ 4 * (q * (4 * C.seq.length)) := Nat.mul_le_mul_left 4 (Nat.mul_le_mul_left q hmul)
      _ = 16 * (q * C.seq.length) := by ring
/-- **Wiernik–Sharir (1988) Main `Ω(n α(n))` Lower Bound in `ℝ²` (`doi:10.1007/BF02187894`):** For every `n : Nat`,
there exists a family of `n` real line segments in `ℝ²` realizing a strict lower envelope of complexity `seq.length`
with `n * invAck n ≤ 16 * seq.length`. -/
theorem wiernik_sharir88_lower_envelope_omega_n_alpha (n : Nat) : ∃ (segs : List (LineSeg ℝ)) (pts : List ℝ) (seq : List
  (Fin segs.length)), segs.length = n ∧ IsStrictLowerEnvWitness segs pts seq ∧ n * invAck n ≤ 16 * seq.length := by
  obtain ⟨segs, pts, seq, hlen, hw, hineq⟩ := wiernik_sharir88_lower_envelope_omega_n_alpha_rat n; exact ⟨segs.map
    LineSeg.liftReal, pts.map (fun q : ℚ => (q : ℝ)), seq.map (Fin.cast (length_map LineSeg.liftReal).symm),
    by simp [hlen], liftReal_witness hw, by simpa using hineq⟩
/-- **Hart–Sharir (1986) / Wiernik–Sharir (1988) Tight Two-Sided `Θ(n α(n))` Envelope Theorem (`doi:10.1007/BF02579170`,
`doi:10.1007/BF02187894`):** Combines the universal `O(n α(n))` upper bound (`≤ dsLambda 3 n ≤ 22 n α(2n)`) for all
segments in `ℚ²` and `ℝ²` with matching `Ω(n α(n))` realizability (`n α(n) ≤ 16 * |seq|`) for every `n : Nat`. -/
theorem lower_envelope_segments_theta (n : Nat) : (∀ {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
  (segs : List (LineSeg K)) (pts : List K) (seq : List (Fin segs.length)), segs.length = n → IsStrictLowerEnvWitness
  segs pts seq → seq.length ≤ dsLambda 3 n ∧ seq.length ≤ 22 * n * invAck (2 * n)) ∧ (∃ (segs : List (LineSeg ℚ)) (pts :
  List ℚ) (seq : List (Fin segs.length)), segs.length = n ∧ IsStrictLowerEnvWitness segs pts seq ∧ n * invAck n ≤ 16 *
  seq.length) ∧ (∃ (segs : List (LineSeg ℝ)) (pts : List ℝ) (seq : List (Fin segs.length)), segs.length = n ∧
  IsStrictLowerEnvWitness segs pts seq ∧ n * invAck n ≤ 16 * seq.length) :=
  ⟨fun _ _ _ hlen hw => by rw [← hlen]; exact lower_envelope_segments_upper hw,
   wiernik_sharir88_lower_envelope_omega_n_alpha_rat n, wiernik_sharir88_lower_envelope_omega_n_alpha n⟩
end Sec3Internal
/-! ## Section 4: Hershberger (1989) `O(n log n)` Lower-Envelope Algorithm (`doi:10.1016/0020-0190(89)90136-1`) -/
/-- Pointwise extended-rational evaluation of a single line segment `s` at abscissa `x` (`⊤` when inactive). -/
def segEnv (s : LineSeg ℚ) (x : ℚ) : WithTop ℚ := if s.active x then (s.eval x : WithTop ℚ) else ⊤
/-- Exact mathematical lower envelope of a list of line segments `segs` evaluated at abscissa `x`. -/
def segListEnv (segs : List (LineSeg ℚ)) (x : ℚ) : WithTop ℚ := segs.foldr (fun s acc => min (segEnv s x) acc) ⊤
/-- Segment tagged with its canonical integer identifier `id` for tie-free lexicographic ordering. -/
structure TaggedSeg where
  id : Nat
  seg : LineSeg ℚ
/-- Output piece of a piecewise-linear lower envelope `[xL, xR]` realized by segment `ts`. -/
structure EnvPiece where
  xL : ℚ
  xR : ℚ
  hx : xL < xR
  ts : TaggedSeg
  hsub : ts.seg.xL ≤ xL ∧ xR ≤ ts.seg.xR
/-- Exact height evaluation of a piecewise-linear envelope `P : List EnvPiece` at abscissa `x`. -/
def pwEnvEval (P : List EnvPiece) (x : ℚ) : WithTop ℚ :=
  P.foldr (fun p acc => min (if p.xL ≤ x ∧ x ≤ p.xR then (p.ts.seg.eval x : WithTop ℚ) else ⊤) acc) ⊤
section
open List (mem_cons mem_cons_self mem_cons_of_mem mem_append mem_append_left mem_append_right mem_singleton
  mem_flatMap getElem_of_mem getElem_mem getElem_map getElem_ofFn getElem_take getElem_drop foldr_cons cons_append
  flatMap_cons flatMap_append map_cons map_append length_cons length_append length_map length_ofFn pairwise_cons
  pairwise_append pairwise_singleton pairwise_iff_getElem rel_of_pairwise_cons isChain_cons_cons isChain_iff_getElem
  perm_middle perm_append_comm nodup_cons take_append_drop isEmpty_iff IsChain Pairwise Perm Nodup)
private abbrev EP := EnvPiece
private abbrev LEP := List EnvPiece
private structure Germ where
  y : ℚ
  m : ℚ
  id : Nat
  deriving DecidableEq
private instance : LinearOrder Germ where
  le a b := a.y < b.y ∨ (a.y = b.y ∧ (a.m < b.m ∨ (a.m = b.m ∧ a.id ≤ b.id)))
  le_refl _ := Or.inr ⟨rfl, Or.inr ⟨rfl, le_rfl⟩⟩
  le_trans _ _ _ h1 h2 := by
    rcases h1 with h1 | ⟨e1, h1 | ⟨m1, i1⟩⟩ <;> rcases h2 with h2 | ⟨e2, h2 | ⟨m2, i2⟩⟩ <;>
      first | exact Or.inl (by linarith) | exact Or.inr ⟨by linarith, Or.inl (by linarith)⟩
            | exact Or.inr ⟨by linarith, Or.inr ⟨by linarith, by omega⟩⟩
  le_antisymm a b h1 h2 := by
    cases a; cases b; rcases h1 with h1 | ⟨e1, h1 | ⟨m1, i1⟩⟩ <;> rcases h2 with h2 | ⟨e2, h2 | ⟨m2, i2⟩⟩ <;>
      first | linarith | (congr; exact le_antisymm i1 i2)
  le_total a b := (lt_trichotomy a.y b.y).elim (Or.inl ∘ Or.inl) fun h => h.elim (fun hy => (lt_trichotomy a.m b.m).elim
    (fun hm => Or.inl (Or.inr ⟨hy, Or.inl hm⟩)) fun h2 => h2.elim (fun hm => (le_total a.id b.id).imp (fun k => Or.inr
    ⟨hy, Or.inr ⟨hm, k⟩⟩) (fun k => Or.inr ⟨hy.symm, Or.inr ⟨hm.symm, k⟩⟩)) (fun hm => Or.inr (Or.inr ⟨hy.symm, Or.inl
    hm⟩))) (Or.inr ∘ Or.inl)
  toDecidableLE a b := inferInstanceAs (Decidable (a.y < b.y ∨ (a.y = b.y ∧ (a.m < b.m ∨ (a.m = b.m ∧ a.id ≤ b.id)))))
private theorem e71 {a b : Germ} (h : a ≤ b) : a.y ≤ b.y := by rcases h with h | ⟨h, _⟩ <;> linarith
private abbrev e77 (R : LEP) : Prop := (R.map (·.ts.id)).Nodup
private abbrev IsRay (R : LEP) : Prop := (∃ L : ℚ, ∀ r ∈ R, r.xL = L) ∨ (∃ M : ℚ, ∀ r ∈ R, r.xR = M)
private def e81 (t : TaggedSeg) (x : ℚ) : Germ := ⟨t.seg.eval x, t.seg.slope, t.id⟩
private def e68 (p : EP) (x : ℚ) : WithTop ℚ := if p.xL ≤ x ∧ x ≤ p.xR then (p.ts.seg.eval x : WithTop ℚ) else ⊤
private def e66 (p : EP) (x : ℚ) : WithTop Germ := if p.xL ≤ x ∧ x < p.xR then (e81 p.ts x : WithTop Germ) else ⊤
private abbrev e80 {α : Type*} [LinearOrder α] (f : EP → WithTop α) (P : LEP) : WithTop α :=
  P.foldr (fun p acc => min (f p) acc) ⊤
private abbrev e83 (P : LEP) (x : ℚ) : WithTop Germ := e80 (fun p => e66 p x) P
private theorem e38 {p : EP} {x : ℚ} (h : p.xL ≤ x ∧ x ≤ p.xR) :
    e68 p x = (p.ts.seg.eval x : WithTop ℚ) := by simp only [e68, h, and_self, ↓reduceIte]
private theorem e43 {p : EP} {x : ℚ} (h : p.xL ≤ x ∧ x < p.xR) :
    e66 p x = (e81 p.ts x : WithTop Germ) := by simp only [e66, h, and_self, ↓reduceIte]
private theorem e36 {p : EP} {x : ℚ} (h : ¬ (p.xL ≤ x ∧ x < p.xR)) : e66 p x = ⊤ := by simp only [e66, h, ↓reduceIte]
private theorem e33 {α : Type*} [LinearOrder α] (f : EP → WithTop α) : ∀ P Q : LEP, e80 f (P ++ Q) = min (e80 f P) (e80
  f Q)
  | [], _ => by simp [e80]
  | _ :: ps, Q => by simp only [e80, cons_append, foldr_cons, e33 f ps Q, min_assoc]
private theorem e51 {α : Type*} [LinearOrder α] (f : EP → WithTop α) {P Q : LEP} (h : P.Perm Q) : e80 f P = e80 f Q :=
  by
  induction h with
  | nil => rfl | cons _ _ ih => simp only [e80, foldr_cons, ih]
  | swap _ _ _ => simp only [e80, foldr_cons]; exact min_left_comm _ _ _ | trans _ _ h1 h2 => exact h1.trans h2
private theorem e20 {α : Type*} [LinearOrder α] (f : EP → WithTop α) : ∀ {P : LEP} {p : EP}, p ∈ P → e80 f P ≤ f p
  | [], _, hp => by simp at hp
  | _ :: _, _, hp => (mem_cons.mp hp).elim (· ▸ min_le_left _ _) (le_trans (min_le_right _ _) ∘ e20 f)
private theorem e63 {α : Type*} [LinearOrder α] (f : EP → WithTop α) : ∀ {P : LEP} {y : WithTop α}, (∀ p ∈ P, y ≤ f p) →
  y ≤ e80 f P
  | [], _, _ => le_top | p :: _, _, h => le_min (h p mem_cons_self) (e63 f fun q hq => h q (mem_cons_of_mem p hq))
private theorem e19 {α : Type*} [LinearOrder α] (f : EP → WithTop α) : ∀ {P : LEP}, e80 f P ≠ ⊤ → ∃ p ∈ P, f p = e80 f P
  | [], h => absurd rfl h
  | p :: ps, h => by
      simp only [e80, foldr_cons] at h ⊢; rcases le_total (f p) (e80 f ps) with hle | hge
      · exact ⟨p, mem_cons_self, (min_eq_left hle).symm⟩
      · rw [min_eq_right hge] at h ⊢; obtain ⟨q, hq, e⟩ := e19 f h; exact ⟨q, mem_cons_of_mem p hq, e⟩
private abbrev e54 (a b : EP) : Prop := a.xR ≤ b.xL ∧ ¬ (a.xR = b.xL ∧ a.ts = b.ts)
private def e79 (R : LEP) (r : EP) : Prop := ∃ s ∈ R, r.ts = s.ts ∧ s.xL ≤ r.xL ∧ r.xR ≤ s.xR
private theorem e79.trans {R S : LEP} {a : EP} (h1 : e79 R a) (h2 : ∀ u ∈ R, e79 S u) : e79 S a :=
  let ⟨u, hu, e1, l1, r1⟩ := h1; let ⟨s, hs, e2, l2, r2⟩ := h2 u hu
  ⟨s, hs, e1.trans e2, le_trans l2 l1, le_trans r1 r2⟩
private structure e76 (R P : LEP) : Prop where
  sub : ∀ p ∈ P, e79 R p
  chain : P.IsChain e54
  germ : ∀ x : ℚ, e83 P x = e83 R x
private structure e78 (R P : LEP) (a : ℚ) : Prop where
  le : ∀ r ∈ P, a ≤ r.xL
  ch : P.IsChain e54
  sub : ∀ r ∈ P, e79 R r
private theorem e78.mono {R P : LEP} {a b : ℚ} (h : a ≤ b) (ht : e78 R P b) : e78 R P a :=
  ⟨fun r hr => le_trans h (ht.le r hr), ht.ch, ht.sub⟩
private theorem e39 {R₁ R₂ P : LEP} (h : R₁.Perm R₂) (hv : e76 R₁ P) : e76 R₂ P :=
  ⟨fun p hp => let ⟨s, hs, k⟩ := hv.sub p hp; ⟨s, h.mem_iff.mp hs, k⟩, hv.chain,
   fun x => (hv.germ x).trans (e51 (fun p => e66 p x) h)⟩
private def e82 : List ℚ → ℚ | [] => 1 | d :: ds => if 0 < d then min d (e82 ds) else e82 ds
private theorem e53 : ∀ l : List ℚ, 0 < e82 l ∧ ∀ d ∈ l, 0 < d → e82 l ≤ d
  | [] => ⟨zero_lt_one, fun _ h => by simp at h⟩
  | d :: ds => by
      obtain ⟨hp, hl⟩ := e53 ds; dsimp only [e82]; split_ifs with hd
      · exact ⟨lt_min hd hp, fun u hu h0 =>
          (mem_cons.mp hu).elim (· ▸ min_le_left _ _) (le_trans (min_le_right _ _) ∘ (hl u · h0))⟩
      · exact ⟨hp, fun u hu h0 => (mem_cons.mp hu).elim (fun e => absurd (e ▸ h0) hd) (hl u · h0)⟩
private theorem e10 {R P : LEP} (hv : e76 R P) (x : ℚ) : pwEnvEval P x = pwEnvEval R x := by
  change e80 (fun p => e68 p x) P = e80 (fun p => e68 p x) R
  refine le_antisymm (e63 _ fun s hs => ?_) (e63 _ fun p hp => ?_)
  · by_cases hxs : s.xL ≤ x ∧ x ≤ s.xR
    · rw [e38 hxs]; have pick : ∀ y : ℚ, s.xL ≤ y ∧ y < s.xR →
          ∃ p ∈ P, p.xL ≤ y ∧ y < p.xR ∧ p.ts.seg.eval y ≤ s.ts.seg.eval y := fun y hy => by
        have hle : e83 P y ≤ (e81 s.ts y : WithTop Germ) := (by rw [hv.germ y, ← e43 hy]; exact e20 _ hs)
        obtain ⟨p, hp, hpe⟩ := e19 _ (ne_top_of_le_ne_top WithTop.coe_ne_top hle); have hle' := hpe.trans_le hle
        have hpy : p.xL ≤ y ∧ y < p.xR := (by by_contra hc; rw [e36 hc] at hle'; exact WithTop.not_top_le_coe _ hle')
        rw [e43 hpy, WithTop.coe_le_coe] at hle'; exact ⟨p, hp, hpy.1, hpy.2, e71 hle'⟩
      rcases lt_or_eq_of_le hxs.2 with hxlt | hxeq
      · obtain ⟨p, hp, h1, h2, hev⟩ := pick x ⟨hxs.1, hxlt⟩
        exact le_trans (e20 _ hp) (by rw [e38 ⟨h1, h2.le⟩, WithTop.coe_le_coe]; exact hev)
      · let ds := (x - s.xL) :: P.flatMap fun p =>
          [x - p.xR, (p.ts.seg.eval x - s.ts.seg.eval x) / (|p.ts.seg.slope - s.ts.seg.slope| + 1)]
        obtain ⟨hmpos, hmle⟩ := e53 ds; let δ := e82 ds / 2; let y := x - δ
        have hδ : 0 < δ ∧ δ = e82 ds / 2 ∧ y = x - δ := ⟨half_pos hmpos, rfl, rfl⟩
        have hsL : s.xL < y := (by have := hmle (x - s.xL) mem_cons_self (by linarith [s.hx]); linarith)
        obtain ⟨p, hp, hpL, hpRy, hevy⟩ := pick y ⟨hsL.le, by linarith⟩; have hpR : x ≤ p.xR := by
          by_contra hc; have := hmle (x - p.xR) (mem_cons_of_mem _ (mem_flatMap.mpr ⟨p, hp, by simp⟩))
            (by linarith [not_le.mp hc]); linarith
        have hevx : p.ts.seg.eval x ≤ s.ts.seg.eval x := by
          by_contra hc; have hlt := not_le.mp hc; let M := |p.ts.seg.slope - s.ts.seg.slope| + 1
          have hMd : M = |p.ts.seg.slope - s.ts.seg.slope| + 1 := rfl
          have hM : 0 < M := (by linarith [abs_nonneg (p.ts.seg.slope - s.ts.seg.slope)])
          have hδlt : δ < (p.ts.seg.eval x - s.ts.seg.eval x) / M := by
            have := hmle _ (mem_cons_of_mem _ (mem_flatMap.mpr ⟨p, hp, mem_cons_of_mem _ mem_cons_self⟩))
              (div_pos (by linarith) hM); linarith
          have hmul := (lt_div_iff₀ hM).mp hδlt
          have hdiff : (p.ts.seg.eval x - s.ts.seg.eval x) - (p.ts.seg.eval y - s.ts.seg.eval y) =
              (p.ts.seg.slope - s.ts.seg.slope) * δ := by simp only [LineSeg.eval, y]; ring
          nlinarith [le_abs_self (p.ts.seg.slope - s.ts.seg.slope)]
        exact le_trans (e20 _ hp) (by rw [e38 ⟨by linarith, hpR⟩, WithTop.coe_le_coe]; exact hevx)
    · simp only [e68, hxs, ↓reduceIte]; exact le_top
  · obtain ⟨s, hs, hts, hL, hR⟩ := hv.sub p hp; refine le_trans (e20 _ hs) ?_; by_cases hxp : p.xL ≤ x ∧ x ≤ p.xR
    · rw [e38 ⟨le_trans hL hxp.1, le_trans hxp.2 hR⟩, e38 hxp, hts]
    · simp only [e68, hxp, ↓reduceIte]; exact le_top
private theorem e21 : ∀ {P : LEP}, P.IsChain (fun a b => a.xR ≤ b.xL) → P.Pairwise (fun a b => a.xR ≤ b.xL)
  | [], _ => Pairwise.nil | [_], _ => pairwise_singleton _ _
  | _ :: b :: _, hch => by
      rcases isChain_cons_cons.mp hch with ⟨hab, hr⟩; have ih := e21 hr; exact pairwise_cons.mpr ⟨fun q hq =>
        (mem_cons.mp hq).elim (· ▸ hab) (fun h => le_trans hab (le_trans b.hx.le (rel_of_pairwise_cons ih h))), ih⟩
private theorem e42 {a : EP} {as : LEP} (h : (a :: as).IsChain e54) : ∀ p ∈ a :: as, a.xL ≤ p.xL := fun _ hr =>
  (mem_cons.mp hr).elim (· ▸ le_rfl)
  (fun hm => le_trans a.hx.le (rel_of_pairwise_cons (e21 (h.imp fun _ _ k => k.1)) hm))
private theorem e55 {R : LEP} (hnd : e77 R) {a b : EP} (ha : a ∈ R) (hb : b ∈ R) (hid : a.ts.id = b.ts.id) : a = b := by
  obtain ⟨i, hi, rfl⟩ := getElem_of_mem ha; obtain ⟨j, hj, rfl⟩ := getElem_of_mem hb; have hi' : i < (R.map
    (·.ts.id)).length := (by simp [hi]); have hj' : j < (R.map (·.ts.id)).length := (by simp [hj]); have hij : i = j :=
    (Nodup.getElem_inj_iff hnd).mp (by simpa using hid : (R.map (·.ts.id))[i] = (R.map (·.ts.id))[j]); subst hij; rfl
private def e61 (p : EP) (a b : ℚ) (hab : a < b) (ha : p.xL ≤ a) (hb : b ≤ p.xR) : EP :=
  ⟨a, b, hab, p.ts, ⟨le_trans p.hsub.1 ha, le_trans hb p.hsub.2⟩⟩
private theorem e47 (p : EP) (m : ℚ) (h1 : p.xL < m) (h2 : m < p.xR) (x : ℚ) : min (e66 (e61 p p.xL m h1 le_rfl h2.le)
  x) (e66 (e61 p m p.xR h2 h1.le le_rfl) x) = e66 p x := by
  let p1 := e61 p p.xL m h1 le_rfl h2.le; let p2 := e61 p m p.xR h2 h1.le le_rfl
  by_cases ha : p.xL ≤ x ∧ x < m <;> by_cases hb : m ≤ x ∧ x < p.xR; · linarith
  · rw [e43 (p := p1) ha, e36 (p := p2) hb, e43 ⟨ha.1, lt_trans ha.2 h2⟩, min_top_right]; rfl
  · rw [e36 (p := p1) ha, e43 (p := p2) hb, e43 ⟨le_trans h1.le hb.1, hb.2⟩, min_top_left]; rfl
  · have hc : ¬ (p.xL ≤ x ∧ x < p.xR) := fun ⟨l, r⟩ => (lt_or_ge x m).elim (fun c => ha ⟨l, c⟩) (fun c => hb ⟨c, r⟩)
    rw [e36 (p := p1) ha, e36 (p := p2) hb, e36 hc, min_self]
private def e72 (p : EP) : LEP → LEP
  | [] => [p]
  | q :: qs => if h : p.xR = q.xL ∧ p.ts.id = q.ts.id ∧ q.xR ≤ p.ts.seg.xR then
      ⟨p.xL, q.xR, lt_trans p.hx (h.1 ▸ q.hx), p.ts, ⟨p.hsub.1, h.2.2⟩⟩ :: qs else p :: q :: qs
private theorem e30 {R : LEP} (hnd : e77 R) (p : EP) (Q : LEP) (hQ : e78 R Q p.xR) (hpIn : e79 R p) : (e72 p Q).length ≤
  Q.length + 1 ∧ e78 R (e72 p Q) p.xL ∧ (∀ x : ℚ, e83 (e72 p Q) x = min (e66 p x) (e83 Q x)) := by
  cases Q with
  | nil => exact ⟨by simp [e72], ⟨fun r hr => by rw [mem_singleton.mp hr], by simp [e72],
      fun r hr => by rw [mem_singleton.mp hr]; exact hpIn⟩, fun _ => rfl⟩
  | cons q qs =>
      dsimp only [e72]; split_ifs with h
      · obtain ⟨s₁, hs₁, he1, hL1, _⟩ := hpIn; obtain ⟨s₂, hs₂, he2, _, hR2⟩ := hQ.sub q mem_cons_self
        have hs_eq := e55 hnd hs₁ hs₂ (by rw [← congrArg TaggedSeg.id he1, ← congrArg TaggedSeg.id he2, h.2.1])
        subst hs_eq; have hts : p.ts = q.ts := he1.trans he2.symm
        set pq : EP := ⟨p.xL, q.xR, lt_trans p.hx (h.1 ▸ q.hx), p.ts, ⟨p.hsub.1, h.2.2⟩⟩
        have hpqCh : (pq :: qs).IsChain e54 := by
          cases qs with
          | nil => simp
          | cons _ _ => rcases isChain_cons_cons.mp hQ.ch with ⟨hq2, hr⟩
                        exact IsChain.cons_cons (by simpa [e54, pq, hts] using hq2) hr
        have hpqGm : ∀ x : ℚ, e66 pq x = min (e66 p x) (e66 q x) := fun x => by
          have h2 : p.xR < q.xR := h.1 ▸ q.hx; have hp_eq : e61 pq pq.xL p.xR p.hx le_rfl h2.le = p := (by cases p; rfl)
          have hq_eq : e61 pq p.xR pq.xR h2 p.hx.le le_rfl = q := (by cases q; cases hts; cases h.1; rfl)
          simpa [hp_eq, hq_eq] using (e47 pq p.xR p.hx h2 x).symm
        exact ⟨by simp, ⟨fun r hr => (mem_cons.mp hr).elim (· ▸ le_rfl) (fun hrs =>
                    le_trans p.hx.le (hQ.le r (mem_cons_of_mem q hrs))), hpqCh, fun r hr =>
                      (mem_cons.mp hr).elim (· ▸ ⟨s₁, hs₁, he1, hL1, hR2⟩) (fun hrs =>
                        hQ.sub r (mem_cons_of_mem q hrs))⟩, fun x => by simp only [foldr_cons]; rw [hpqGm, min_assoc]⟩
      · have hnt : e54 p q :=
          ⟨hQ.le q mem_cons_self, fun ⟨hx, hts⟩ => h ⟨hx, congrArg TaggedSeg.id hts, hts ▸ q.hsub.2⟩⟩
        exact ⟨by simp, ⟨fun r hr => (mem_cons.mp hr).elim (· ▸ le_rfl) (le_trans p.hx.le ∘ hQ.le r),
                    IsChain.cons_cons hnt hQ.ch, fun r hr => (mem_cons.mp hr).elim (· ▸ hpIn) (hQ.sub r)⟩, fun _ => rfl⟩
private theorem h6 {t₁ t₂ : TaggedSeg} (hne : t₁.id ≠ t₂.id) {x₁ x₂ x₃ : ℚ} (h12 : x₁ < x₂) (h23 : x₂ < x₃) (h1 : e81 t₁
  x₁ ≤ e81 t₂ x₁) (h2 : e81 t₂ x₂ ≤ e81 t₁ x₂) (h3 : e81 t₁ x₃ ≤ e81 t₂ x₃) : False := by
  have he1 : t₁.seg.eval x₁ ≤ t₂.seg.eval x₁ := e71 h1; have he2 : t₂.seg.eval x₂ ≤ t₁.seg.eval x₂ := e71 h2
  have he3 : t₁.seg.eval x₃ ≤ t₂.seg.eval x₃ := e71 h3
  have h12' : (t₁.seg.eval x₂ - t₂.seg.eval x₂) - (t₁.seg.eval x₁ - t₂.seg.eval x₁) =
      (t₁.seg.slope - t₂.seg.slope) * (x₂ - x₁) := by simp only [LineSeg.eval]; ring
  have h23' : (t₁.seg.eval x₃ - t₂.seg.eval x₃) - (t₁.seg.eval x₂ - t₂.seg.eval x₂) =
      (t₁.seg.slope - t₂.seg.slope) * (x₃ - x₂) := by simp only [LineSeg.eval]; ring
  rcases lt_trichotomy t₁.seg.slope t₂.seg.slope with hsl | heq | hsg; · nlinarith
  · have hm : ∀ {u v : TaggedSeg} {x : ℚ}, e81 u x ≤ e81 v x → u.seg.eval x = v.seg.eval x →
        u.seg.slope = v.seg.slope → u.id ≤ v.id := fun h e1 e2 => by
      rcases h with a | ⟨_, a | ⟨_, i⟩⟩ <;> [ (dsimp [e81] at a; linarith); (dsimp [e81] at a; linarith); exact i ]
    exact hne (le_antisymm (hm h1 (by nlinarith) heq) (hm h2 (by nlinarith) heq.symm))
  · nlinarith
private theorem e57 {α : Type*} : ∀ (t : Nat) (x y : α) (i : Nat) (hi : i < t), (altWord x y t)[i]'(by simp [hi]) = if i
  % 2 = 0 then x else y
  | 0, _, _, _, hi => by omega
  | _ + 1, _, _, 0, _ => by simp [altWord]
  | t + 1, x, y, i + 1, hi => by
      simp only [altWord, List.getElem_cons_succ, e57 t y x i (Nat.lt_of_succ_lt_succ hi)]
      by_cases h : i % 2 = 0 <;> simp [h, show (i + 1) % 2 = 0 ↔ ¬ i % 2 = 0 by omega]
private theorem e11 {R P : LEP} (hnd : e77 R) (hv : e76 R P) : ∃ f : Fin P.length → Fin R.length, IsAdjFree (List.ofFn
  f) ∧ ∀ {k : Nat} {a b : Fin R.length}, a ≠ b → (altWord a b k).Sublist (List.ofFn f) → R[a.val].ts.id ≠ R[b.val].ts.id
  ∧ ∃ w : Fin k → ℚ, (∀ r₁ r₂ : Fin k, r₁ < r₂ → w r₁ < w r₂) ∧ ∀ (r : Fin k) (c d : Fin R.length), (if r.val % 2 =
  0 then (a, b) else (b, a)) = (c, d) → R[c.val].xL < w r ∧ w r < R[c.val].xR ∧ (R[d.val].xL < w r → w r < R[d.val].xR →
  e81 R[c.val].ts (w r) ≤ e81 R[d.val].ts (w r)) := by
  have hf_ex : ∀ i : Fin P.length, ∃ k : Fin R.length,
      P[i.val].ts = R[k.val].ts ∧ R[k.val].xL ≤ P[i.val].xL ∧ P[i.val].xR ≤ R[k.val].xR :=
    fun i => let ⟨s, hs, h⟩ := hv.sub P[i.val] (getElem_mem i.isLt)
             let ⟨k, hk, e⟩ := getElem_of_mem hs; ⟨⟨k, hk⟩, e ▸ h⟩
  choose f hf using hf_ex; have hpw := pairwise_iff_getElem.mp (e21 (hv.chain.imp fun _ _ h => h.1))
  refine ⟨f, ?_, fun {k} {a} {b} hab hsub => ⟨fun e => by
      have ha : a.val < (R.map (·.ts.id)).length := (by simp); have hb : b.val < (R.map (·.ts.id)).length := (by simp)
      exact hab (Fin.ext ((Nodup.getElem_inj_iff hnd).mp
        (by simpa using e : (R.map (·.ts.id))[a.val] = (R.map (·.ts.id))[b.val]))), ?_⟩⟩
  · rw [IsAdjFree, isChain_iff_getElem]; intro i hi he; simp only [length_ofFn, getElem_ofFn] at hi he
    obtain ⟨hle, hne⟩ := isChain_iff_getElem.mp hv.chain i hi; have hi0 : i < P.length := (by omega)
    have hts : P[i].ts = P[i + 1].ts := (by rw [(hf ⟨i, hi0⟩).1, he, ← (hf ⟨i + 1, hi⟩).1])
    have hlt : P[i].xR < P[i + 1].xL := lt_of_le_of_ne hle fun e => hne ⟨e, hts⟩; let m := (P[i].xR + P[i + 1].xL) / 2
    have hm : P[i].xR < m ∧ m < P[i + 1].xL := ⟨by dsimp [m]; linarith, by dsimp [m]; linarith⟩
    have htop : e83 P m = ⊤ := top_le_iff.mp (e63 _ fun q hq => by
      obtain ⟨j, hj, rfl⟩ := getElem_of_mem hq
      rw [e36 fun ⟨hq1, hq2⟩ => by
        rcases lt_trichotomy j i with hji | rfl | hij; · linarith [hpw j i hj hi0 hji, P[i].hx]
        · linarith
        · rcases eq_or_lt_of_le (Nat.succ_le_of_lt hij) with rfl | hlt2; · linarith
          · linarith [hpw (i + 1) j hi hj hlt2, P[i + 1].hx]])
    have hleR : e83 R m ≤ e66 R[(f ⟨i, hi0⟩).val] m := e20 _ (getElem_mem _); have hL1 := (hf ⟨i, hi0⟩).2.1; have hR2 :=
      (hf ⟨i + 1, hi⟩).2.2; rw [← he] at hR2; rw [e43 ⟨by linarith [P[i].hx], by linarith [P[i + 1].hx]⟩, ← hv.germ m,
      htop] at hleR; exact WithTop.not_top_le_coe _ hleR
  · obtain ⟨idx0, hinc, hget⟩ := sublistStrictIdx hsub; let idx : Fin k → Fin P.length := fun r =>
      ⟨(idx0 ⟨r.val, by simp [r.isLt]⟩).val, by simpa [length_ofFn] using (idx0 ⟨r.val, by simp [r.isLt]⟩).isLt⟩
    refine ⟨fun r => (P[(idx r).val].xL + P[(idx r).val].xR) / 2, fun r₁ r₂ hlt => by
      linarith [hpw _ _ (idx r₁).isLt (idx r₂).isLt
        (hinc ⟨r₁.val, by simp [r₁.isLt]⟩ ⟨r₂.val, by simp [r₂.isLt]⟩ hlt), P[(idx r₁).val].hx, P[(idx r₂).val].hx],
      fun r c d hrc => ?_⟩
    have hfr : f (idx r) = c := by
      have hc : (if r.val % 2 = 0 then a else b) = c := (by split_ifs at hrc ⊢ <;> exact congrArg Prod.fst hrc)
      rw [← hc]; simpa [idx, getElem_ofFn, e57 k a b r.val r.isLt] using hget ⟨r.val, by simp [r.isLt]⟩
    subst hfr; set i := idx r; let m := (P[i.val].xL + P[i.val].xR) / 2; have hmi : P[i.val].xL < m ∧ m < P[i.val].xR :=
      ⟨by dsimp [m]; linarith [P[i.val].hx], by dsimp [m]; linarith [P[i.val].hx]⟩
    have hmid : e83 P m = (e81 P[i.val].ts m : WithTop Germ) := le_antisymm
      (by rw [← e43 ⟨hmi.1.le, hmi.2⟩]; exact e20 _ (getElem_mem i.isLt))
      (e63 _ fun q hq => by
        obtain ⟨j, hj, rfl⟩ := getElem_of_mem hq; rcases lt_trichotomy j i.val with hji | rfl | hij
        · rw [e36 fun ⟨_, h⟩ => by linarith [hpw j i.val hj i.isLt hji]]; exact le_top
        · rw [e43 ⟨hmi.1.le, hmi.2⟩]
        · rw [e36 fun ⟨h, _⟩ => by linarith [hpw i.val j i.isLt hj hij]]; exact le_top)
    refine ⟨by linarith [(hf i).2.1], by linarith [(hf i).2.2], fun hl hr => ?_⟩
    have hle : e83 R m ≤ e66 R[d.val] m := e20 _ (getElem_mem d.isLt)
    rwa [← hv.germ m, hmid, (hf i).1, e43 ⟨hl.le, hr⟩, WithTop.coe_le_coe] at hle
private theorem e52 {R P : LEP} (hnd : e77 R) (hv : e76 R P) : P.length ≤ dsLambda 3 R.length ∧ P.length ≤ 22 * R.length
  * invAck (2 * R.length) := by
  obtain ⟨f, hadj, halt⟩ := e11 hnd hv
  have hds3 : IsDSSeq 3 (List.ofFn f) := ⟨hadj, fun a b hab hsub => by
    obtain ⟨hne, w, hinc, hw⟩ := halt hab hsub; have h0 := hw ⟨0, by decide⟩ a b rfl; have h1 := hw ⟨1, by decide⟩ b a
      rfl; have h2 := hw ⟨2, by decide⟩ a b rfl; have h3 := hw ⟨3, by decide⟩ b a rfl; have h4 := hw ⟨4, by decide⟩ a b
      rfl; have x01 := hinc ⟨0, by decide⟩ ⟨1, by decide⟩ (by decide); have x12 := hinc ⟨1, by decide⟩ ⟨2, by decide⟩
      (by decide); have x23 := hinc ⟨2, by decide⟩ ⟨3, by decide⟩ (by decide); have x34 := hinc ⟨3, by decide⟩ ⟨4,
      by decide⟩ (by decide)
    exact h6 hne.symm x12 x23 (h1.2.2 (by linarith [h0.1]) (by linarith [h4.2.1]))
      (h2.2.2 (by linarith [h1.1]) (by linarith [h3.2.1])) (h3.2.2 (by linarith [h0.1]) (by linarith [h4.2.1]))⟩
  rw [← length_ofFn (f := f)]
  exact ⟨le_dsLambda_of_isDSSeq 3 R.length _ hds3, (hart_sharir_lambda3_upper R.length).1 _ hds3⟩
private theorem e37 {R P : LEP} (hnd : e77 R) (hv : e76 R P) (hray : IsRay R) : P.length ≤ 2 * R.length := by
  obtain ⟨f, hadj, halt⟩ := e11 hnd hv
  have hds2 : IsDSSeq 2 (List.ofFn f) := ⟨hadj, fun a b hab hsub => by
    obtain ⟨hne, w, hinc, hw⟩ := halt hab hsub; have h0 := hw ⟨0, by decide⟩ a b rfl; have h1 := hw ⟨1, by decide⟩ b a
      rfl; have h2 := hw ⟨2, by decide⟩ a b rfl; have h3 := hw ⟨3, by decide⟩ b a rfl; have x01 := hinc ⟨0, by decide⟩
      ⟨1, by decide⟩ (by decide); have x12 := hinc ⟨1, by decide⟩ ⟨2, by decide⟩ (by decide)
    have x23 := hinc ⟨2, by decide⟩ ⟨3, by decide⟩ (by decide); rcases hray with ⟨L, hL⟩ | ⟨M, hM⟩
    · have := hL R[a.val] (getElem_mem a.isLt); have := hL R[b.val] (getElem_mem b.isLt)
      exact h6 hne x01 x12 (h0.2.2 (by linarith [h0.1]) (by linarith [h3.2.1]))
        (h1.2.2 (by linarith [h0.1]) (by linarith [h2.2.1])) (h2.2.2 (by linarith [h1.1]) (by linarith [h3.2.1]))
    · have := hM R[a.val] (getElem_mem a.isLt); have := hM R[b.val] (getElem_mem b.isLt)
      exact h6 hne.symm x12 x23 (h1.2.2 (by linarith [h0.1]) (by linarith [h2.2.1]))
        (h2.2.2 (by linarith [h1.1]) (by linarith [h3.2.1])) (h3.2.2 (by linarith [h0.1]) (by linarith [h3.2.1]))⟩
  have hds := le_dsLambda_of_isDSSeq 2 R.length _ hds2; rw [dsLambda_two_eq, length_ofFn] at hds
  exact Nat.le_trans hds (by by_cases h0 : R.length = 0 <;> simp [h0])
private def e74 (p : EP) (b : ℚ) (ps : LEP) (h : p.xL ≤ b) : LEP :=
  if hb : b < p.xR then e61 p b p.xR hb h le_rfl :: ps else ps
private theorem e41 {R : LEP} (p : EP) (b : ℚ) (ps : LEP) (hab : p.xL < b) (hbR : b ≤ p.xR) (hch : (p :: ps).IsChain
  e54) (hIn : ∀ u ∈ p :: ps, e79 R u) : e78 R (e74 p b ps hab.le) b ∧ (∀ x, min (e66 (e61 p p.xL b hab le_rfl hbR) x)
  (e83 (e74 p b ps hab.le) x) = e83 (p :: ps) x) := by
  have hp_ps : ∀ u ∈ ps, p.xR ≤ u.xL := fun u hu => rel_of_pairwise_cons (e21 (hch.imp fun _ _ h => h.1)) hu
  dsimp only [e74]; split_ifs with hb
  · have hch' : (e61 p b p.xR hb hab.le le_rfl :: ps).IsChain e54 := by
      cases ps with
      | nil => simp
      | cons _ _ => rcases isChain_cons_cons.mp hch with ⟨hpq, hr⟩
                    exact IsChain.cons_cons (by simpa [e54, e61] using hpq) hr
    exact ⟨⟨fun u hu => (mem_cons.mp hu).elim (· ▸ le_rfl) (le_trans hbR ∘ hp_ps u), hch',
      fun u hu => (mem_cons.mp hu).elim (fun e => let ⟨s, hs, hts, hL, hR⟩ := hIn p mem_cons_self
        e ▸ ⟨s, hs, hts, le_trans hL hab.le, hR⟩) (fun h => hIn u (mem_cons_of_mem p h))⟩,
      fun x => by simp only [foldr_cons]; rw [← min_assoc, e47 p b hab hb x]⟩
  · have hbeq : b = p.xR := le_antisymm hbR (not_lt.mp hb)
    exact ⟨⟨fun u hu => le_trans hbR (hp_ps u hu), hch.tail, fun u hu => hIn u (mem_cons_of_mem p hu)⟩,
      fun x => by simp only [foldr_cons]; congr 1; simp only [e66, e61, hbeq]⟩
private theorem e16 {a b : EP} (hL : a.xL = b.xL) (hR : a.xR = b.xR) (h : ∀ x, a.xL ≤ x → x < a.xR → e81 a.ts x ≤ e81
  b.ts x) (x : ℚ) : min (e66 a x) (e66 b x) = e66 a x := by
  by_cases hx : a.xL ≤ x ∧ x < a.xR
  · rw [e43 hx, e43 (by rwa [← hL, ← hR])]; exact min_eq_left (WithTop.coe_le_coe.mpr (h x hx.1 hx.2))
  · rw [e36 hx, e36 (by rwa [← hL, ← hR]), min_self]
private def e70 (u v : EP) (hL : u.xL = v.xL) (hR : u.xR = v.xR) (rest : LEP) : LEP :=
  let dm := u.ts.seg.slope - v.ts.seg.slope
  if dm = 0 then e72 u rest
  else let xs := -(u.ts.seg.intercept - v.ts.seg.intercept) / dm
       if hx : u.xL < xs ∧ xs < u.xR then e72 (e61 u u.xL xs hx.1 le_rfl hx.2.le)
         (e72 (e61 v xs v.xR (hR ▸ hx.2) (hL ▸ hx.1.le) le_rfl) rest) else e72 u rest
private def e84 (u v : EP) (hL : u.xL = v.xL) (hR : u.xR = v.xR) (rest : LEP) : LEP :=
  if e81 u.ts u.xL ≤ e81 v.ts u.xL then e70 u v hL hR rest else e70 v u hL.symm hR.symm rest
private theorem e31 {R : LEP} (hnd : e77 R) (u v : EP) (hL : u.xL = v.xL)
    (hR : u.xR = v.xR) (hord : e81 u.ts u.xL ≤ e81 v.ts u.xL) (rest : LEP)
    (hrest : e78 R rest u.xR) (hu : e79 R u) (hv : e79 R v) :
    let res := e70 u v hL hR rest
    res.length ≤ rest.length + 2 ∧ e78 R res u.xL ∧
    (∀ x, e83 res x = min (min (e66 u x) (e66 v x)) (e83 rest x)) := by
  have hua_le : u.ts.seg.eval u.xL ≤ v.ts.seg.eval u.xL := e71 hord
  have one : (∀ x, u.xL ≤ x → x < u.xR → e81 u.ts x ≤ e81 v.ts x) →
      (e72 u rest).length ≤ rest.length + 2 ∧ e78 R (e72 u rest) u.xL ∧
      (∀ x, e83 (e72 u rest) x = min (min (e66 u x) (e66 v x)) (e83 rest x)) := fun hgm => by
    have hp := e30 hnd u rest hrest hu
    exact ⟨Nat.le_trans hp.1 (Nat.le_succ _), hp.2.1, fun x => by rw [hp.2.2 x, e16 hL hR hgm x]⟩
  dsimp only [e70]; by_cases hdm : u.ts.seg.slope - v.ts.seg.slope = 0
  · simp only [hdm, ↓reduceIte]; have hsm : u.ts.seg.slope = v.ts.seg.slope := sub_eq_zero.mp hdm
    have hcst : ∀ x, u.ts.seg.eval x - v.ts.seg.eval x = u.ts.seg.eval u.xL - v.ts.seg.eval u.xL :=
      fun x => by simp only [LineSeg.eval, hsm]; ring
    exact one fun x _ _ => by
      rcases hord with h | ⟨h, h2 | ⟨_, hi⟩⟩; · exact Or.inl (by dsimp [e81] at h ⊢; linarith [hcst x])
      · dsimp [e81] at h2; linarith
      · exact Or.inr ⟨by dsimp [e81] at h ⊢; linarith [hcst x], Or.inr ⟨hsm, hi⟩⟩
  · simp only [hdm, ↓reduceIte]
    set xs := -(u.ts.seg.intercept - v.ts.seg.intercept) / (u.ts.seg.slope - v.ts.seg.slope)
    have hsub : ∀ x, u.ts.seg.eval x - v.ts.seg.eval x = (u.ts.seg.slope - v.ts.seg.slope) * (x - xs) :=
      fun x => by dsimp only [xs]; simp only [LineSeg.eval]; rw [mul_sub, mul_div_cancel₀ _ hdm]; ring
    split_ifs with hx
    · have hdm_pos : 0 < u.ts.seg.slope - v.ts.seg.slope :=
        (lt_or_gt_of_ne hdm).elim (fun _ => by nlinarith [hsub u.xL, hx.1]) id
      let u1 := e61 u u.xL xs hx.1 le_rfl hx.2.le; let u2 := e61 u xs u.xR hx.2 hx.1.le le_rfl
      let v1 := e61 v v.xL xs (hL ▸ hx.1) le_rfl (hR ▸ hx.2).le
      let v2 := e61 v xs v.xR (hR ▸ hx.2) (hL ▸ hx.1.le) le_rfl; have hp2 := e30 hnd v2 rest (hrest.mono hR.ge)
        (let ⟨s, hs, e, l, r⟩ := hv; ⟨s, hs, e, le_trans l (by dsimp [v2, e61]; linarith [hL, hx.1]), r⟩)
      have hp1 := e30 hnd u1 _ hp2.2.1 (let ⟨s, hs, e, l, r⟩ := hu; ⟨s, hs, e, l, le_trans hx.2.le r⟩)
      refine ⟨le_trans hp1.1 (Nat.succ_le_succ hp2.1), hp1.2.1, fun x => ?_⟩; rw [hp1.2.2 x, hp2.2.2 x, ← min_assoc]
      congr 1; have hm1 := e16 (a := u1) (b := v1) hL rfl (fun y _ hy2 =>
        Or.inl (show u.ts.seg.eval y < v.ts.seg.eval y by dsimp [u1, e61] at hy2; nlinarith [hsub y])) x
      have hm2 := e16 (a := v2) (b := u2) rfl hR.symm (fun y hy1 _ => by
        dsimp [v2, e61] at hy1
        exact (lt_or_eq_of_le (show v.ts.seg.eval y ≤ u.ts.seg.eval y by nlinarith [hsub y])).elim Or.inl
          fun e => Or.inr ⟨e, Or.inl (show v.ts.seg.slope < u.ts.seg.slope by linarith)⟩) x
      rw [← e47 u xs hx.1 hx.2 x, ← e47 v xs (hL ▸ hx.1) (hR ▸ hx.2) x]
      calc min (e66 u1 x) (e66 v2 x)
          = min (min (e66 u1 x) (e66 v1 x)) (min (e66 v2 x) (e66 u2 x)) := by rw [hm1, hm2]
        _ = _ := by dsimp only [u1, u2, v1, v2]; ac_rfl
    · exact one fun x h1 _ => (lt_or_eq_of_le h1).elim (fun _ => Or.inl (show u.ts.seg.eval x < v.ts.seg.eval x by
        rcases lt_or_gt_of_ne hdm with hdm_neg | hdm_pos
        · have : xs ≤ u.xL := (by by_contra hc; have := not_le.mp hc; nlinarith [hsub u.xL]); nlinarith [hsub x]
        · have hxa : u.xL < xs := by
            by_contra hc; rcases lt_or_eq_of_le (not_lt.mp hc) with _ | _; · nlinarith [hsub u.xL]
            · have : u.ts.seg.eval u.xL = v.ts.seg.eval u.xL := (by nlinarith [hsub u.xL])
              rcases hord with h1'' | ⟨_, h2'' | ⟨h3'', _⟩⟩ <;> dsimp [e81] at * <;> linarith
          have : u.xR ≤ xs := not_lt.mp fun h => hx ⟨hxa, h⟩; nlinarith [hsub x])) (· ▸ hord)
private theorem e56 {R : LEP} (hnd : e77 R) (u v : EP) (hL : u.xL = v.xL)
    (hR : u.xR = v.xR) (rest : LEP) (hrest : e78 R rest u.xR) (hu : e79 R u) (hv : e79 R v) :
    let res := e84 u v hL hR rest
    res.length ≤ rest.length + 2 ∧ e78 R res u.xL ∧
    (∀ x, e83 res x = min (min (e66 u x) (e66 v x)) (e83 rest x)) := by
  dsimp only [e84]; split_ifs with hle; · exact e31 hnd u v hL hR hle rest hrest hu hv
  · have hc := e31 hnd v u hL.symm hR.symm (hL ▸ (le_total _ _).resolve_left hle) rest (hR ▸ hrest) hv hu
    exact ⟨hc.1, hL.symm ▸ hc.2.1, fun x => by rw [hc.2.2 x, min_comm (e66 v x)]⟩
private def e67 : LEP → LEP → Nat
  | p :: _, q :: _ => if p.xL < q.xL then 1 else if q.xL < p.xL then 2 else 0 | _, _ => 0
private def e50 (P Q : LEP) : Nat := 3 * (P.length + Q.length) + e67 P Q
private theorem e28 (P Q : LEP) : e50 P Q ≤ 3 * (P.length + Q.length) + 2 := by
  have : e67 P Q ≤ 2 := (by cases P <;> cases Q <;> simp [e67]; split_ifs <;> omega); dsimp [e50]; omega
private theorem e18 (p q : EP) (ps qs : LEP) (hpL : p.xL < q.xL) : e50 (e74 p (min p.xR q.xL) ps (lt_min p.hx hpL).le)
  (q :: qs) < e50 (p :: ps) (q :: qs) := by
  dsimp only [e74]; split_ifs with h
  · have hm : min p.xR q.xL = q.xL :=
      min_eq_right (le_of_not_ge fun c => by rw [min_eq_left c] at h; exact lt_irrefl _ h)
    simp only [e50, e67, length_cons, e61, hm, hpL, lt_irrefl, ↓reduceIte]; omega
  · exact lt_of_le_of_lt (e28 _ _) (by simp only [e50, length_cons]; omega)
private theorem e14 (p q : EP) (ps qs : LEP) (hpeq : p.xL = q.xL) :
    let b := min p.xR q.xR; have hab : p.xL < b := lt_min p.hx (hpeq ▸ q.hx)
    e50 (e74 p b ps hab.le) (e74 q b qs (hpeq ▸ hab.le)) < e50 (p :: ps) (q :: qs) := by
  dsimp only [e74]; split_ifs with h1 h2 h3
  · exact absurd (lt_min h1 h2) (lt_irrefl _)
  all_goals exact lt_of_le_of_lt (e28 _ _) (by simp only [e50, length_cons]; omega)
private def e73 : LEP → LEP → LEP × Nat
  | [], Q => (Q, Q.length + 1) | p :: ps, [] => (p :: ps, (p :: ps).length + 1)
  | p :: ps, q :: qs =>
      if hqL : q.xL < p.xL then let r := e73 (q :: qs) (p :: ps); (r.1, r.2 + 1)
      else if hpL : p.xL < q.xL then
        let b := min p.xR q.xL; let res := e73 (e74 p b ps (lt_min p.hx hpL).le) (q :: qs)
        (e72 (e61 p p.xL b (lt_min p.hx hpL) le_rfl (min_le_left _ _)) res.1, res.2 + 1)
      else
        have hpeq : p.xL = q.xL := le_antisymm (not_lt.mp hqL) (not_lt.mp hpL); let b := min p.xR q.xR
        have hab : p.xL < b := lt_min p.hx (hpeq ▸ q.hx)
        let res := e73 (e74 p b ps hab.le) (e74 q b qs (hpeq ▸ hab.le))
        (e84 (e61 p p.xL b hab le_rfl (min_le_left _ _))
          (e61 q p.xL b hab hpeq.ge (min_le_right _ _)) rfl rfl res.1, res.2 + 1)
termination_by P Q => e50 P Q
decreasing_by
  · simp [e50, e67, hqL, not_lt.mpr hqL.le]; omega
  · exact e18 p q ps qs hpL
  · exact e14 p q ps qs hpeq
private theorem e45 {R : LEP} (hnd : e77 R) :
    ∀ (m : Nat) (P Q : LEP) (z : ℚ), e50 P Q = m → e78 R P z → e78 R Q z → let res := e73 P Q
      res.2 ≤ e50 P Q + 1 ∧ res.1.length ≤ 2 * e50 P Q ∧ e78 R res.1 z ∧
      (∀ x, e83 res.1 x = min (e83 P x) (e83 Q x)) := by
  intro m; induction m using Nat.strong_induction_on with
  | h m ih =>
      intro P Q z hm hP hQ; cases P with
      | nil => exact ⟨by simp [e73, e50]; omega, by simp [e73, e50]; omega,
          by simpa [e73] using hQ, fun _ => by simp [e73]⟩
      | cons p ps => cases Q with
        | nil => exact ⟨by simp [e73, e50]; omega, by simp [e73, e50]; omega,
            by simpa [e73] using hP, fun _ => by simp [e73]⟩
        | cons q qs =>
            dsimp only; rw [e73]; split_ifs with hqL hpL
            · have hdec : e50 (q :: qs) (p :: ps) < e50 (p :: ps) (q :: qs) :=
                (by simp [e50, e67, hqL, not_lt.mpr hqL.le]; omega)
              have hih := ih _ (hm ▸ hdec) (q :: qs) (p :: ps) z rfl hQ hP
              exact ⟨by have := hih.1; dsimp only at this ⊢; omega, by have := hih.2.1; dsimp only at this ⊢
                                                                       omega, hih.2.2.1, fun x =>
                                                                         (hih.2.2.2 x).trans (min_comm _ _)⟩
            · have hab : p.xL < min p.xR q.xL := lt_min p.hx hpL; have hdec := e18 p q ps qs hpL; have htr := e41 p (min
                p.xR q.xL) ps hab (min_le_left _ _) hP.ch hP.sub; have hih := ih _ (hm ▸ hdec) _ (q :: qs) (min p.xR
                q.xL) rfl htr.1 (e78.mono (min_le_right _ _) ⟨e42 hQ.ch, hQ.ch, hQ.sub⟩)
              have hpush := e30 hnd (e61 p p.xL (min p.xR q.xL) hab le_rfl (min_le_left _ _)) _
                hih.2.2.1 (let ⟨s, hs, e, l, r⟩ := hP.sub p mem_cons_self; ⟨s, hs, e, l, le_trans (min_le_left _ _) r⟩)
              exact ⟨by have := hih.1; dsimp only at this ⊢; omega,
                by have := hpush.1; have := hih.2.1; dsimp only at this ⊢; omega,
                hpush.2.1.mono (hP.le p mem_cons_self), fun x => by rw [hpush.2.2, hih.2.2.2, ← min_assoc, htr.2 x]⟩
            · have hpeq : p.xL = q.xL := le_antisymm (not_lt.mp hqL) (not_lt.mp hpL); have hab : p.xL < min p.xR q.xR :=
                lt_min p.hx (hpeq ▸ q.hx); set b := min p.xR q.xR; set P' := e74 p b ps hab.le; set Q' := e74 q b qs
                (hpeq ▸ hab.le); have hdec := e14 p q ps qs hpeq; have htrP := e41 p b ps hab (min_le_left _ _) hP.ch
                hP.sub; have htrQ := e41 q b qs (hpeq ▸ hab) (min_le_right _ _) hQ.ch hQ.sub; have hih := ih _ (hm ▸
                hdec) P' Q' b rfl htrP.1 htrQ.1; set u := e61 p p.xL b hab le_rfl (min_le_left _ _); set v := e61 q p.xL
                b hab hpeq.ge (min_le_right _ _)
              have hcmp := e56 hnd u v rfl rfl (e73 P' Q').1 hih.2.2.1
                (let ⟨s, hs, e, l, r⟩ := hP.sub p mem_cons_self; ⟨s, hs, e, l, le_trans (min_le_left _ _) r⟩)
                (let ⟨s, hs, e, l, r⟩ := hQ.sub q mem_cons_self;
                  ⟨s, hs, e, le_trans l hpeq.ge, le_trans (min_le_right _ _) r⟩)
              have hqs : v = e61 q q.xL b (hpeq ▸ hab) le_rfl (min_le_right _ _) := (by simp only [v, e61, hpeq])
              have h1 := hih.1; have h2 := hih.2.1; have h3 := hcmp.1; dsimp only [P', Q', b, u, v] at hdec h1 h2 h3 ⊢
              exact ⟨by omega, by omega, hcmp.2.1.mono (hP.le p mem_cons_self),
                fun x => by rw [hcmp.2.2 x, hqs, hih.2.2.2 x, ← htrP.2 x, ← htrQ.2 x]; ac_rfl⟩
private theorem e44 {R P Q : LEP} (hnd : e77 R) (hPc : P.IsChain e54) (hQc : Q.IsChain e54) (hPi : ∀ p ∈ P, e79 R p)
  (hQi : ∀ q ∈ Q, e79 R q) (hg : ∀ x, min (e83 P x) (e83 Q x) = e83 R x) : (e73 P Q).2 ≤ 3 * (P.length + Q.length) + 3 ∧
  (e73 P Q).1.length ≤ 10 * (P.length + Q.length) ∧ e76 R (e73 P Q).1 := by
  have headLe : ∀ L : LEP, L.IsChain e54 → ∃ z : ℚ, ∀ r ∈ L, z ≤ r.xL := fun L hL =>
    match L with | [] => ⟨0, fun _ h => by simp at h⟩ | a :: _ => ⟨a.xL, e42 hL⟩
  obtain ⟨z1, hz1⟩ := headLe P hPc; obtain ⟨z2, hz2⟩ := headLe Q hQc; have hm := e45 hnd (e50 P Q) P Q (min z1 z2) rfl
    ⟨fun r hr => le_trans (min_le_left _ _) (hz1 r hr), hPc, hPi⟩ ⟨fun r hr => le_trans (min_le_right _ _) (hz2 r hr),
    hQc, hQi⟩; have hmb : e50 P Q ≤ 5 * (P.length + Q.length) :=
    (by cases P <;> cases Q <;> simp [e50, e67]; split_ifs <;> omega); have hml := e28 P Q
  exact ⟨by have := hm.1; omega, by have := hm.2.1
                                    omega, hm.2.2.1.sub, hm.2.2.1.ch, fun x => (hm.2.2.2 x).trans (hg x)⟩
private theorem e40 {n m : Nat} (hn : 2 ≤ n) (hm : m ≤ (n + 1) / 2) : Nat.clog 2 m + 1 ≤ Nat.clog 2 n := by
  have h1 := Nat.clog_pos (by omega : 1 < 2) (by omega : 1 < n); have hpow := Nat.le_pow_clog (by omega : 1 < 2) n
  have h2 : 2 ^ Nat.clog 2 n = 2 * 2 ^ (Nat.clog 2 n - 1) := (by rw [← Nat.pow_succ']; congr 1; omega)
  have hc := (Nat.clog_le_iff_le_pow (by omega : 1 < 2)).mpr (show m ≤ 2 ^ (Nat.clog 2 n - 1) by omega); omega
private theorem e46 (y : Nat) : Nat.clog 2 y ≤ y := (Nat.clog_le_iff_le_pow (by omega : 1 < 2)).mpr (by
  induction y with | zero => decide | succ y ih => have := Nat.one_le_pow y 2 (by omega); rw [Nat.pow_succ]; omega)
private theorem h7 : ∀ i : Nat, 2 ^ (2 ^ i) ≤ ackP i 2
  | 0 => by simp
  | i + 1 => by
      have h2 := Nat.pow_le_pow_right (by omega : 0 < 2) (Nat.pow_le_pow_right (by omega : 0 < 2)
        (by omega : i + 1 ≤ i + 3)); have hack0 : 2 ^ (2 ^ (i + 3)) = ackP 0 (2 ^ (i + 3) - 1) :=
        (by rw [ackP_zero]; congr 1; have := Nat.one_le_pow (i + 3) 2 (by omega); omega); rw [ackP_succ_succ i 1,
        ackP_col_one (i + 1)]; exact h2.trans (hack0 ▸ ((ackP_mono_left (Nat.zero_le i) _).trans (Nat.le_mul_of_pos_left
        _ (Nat.one_le_pow _ 2 (by omega)))))
private theorem h9 : ∀ k : Nat, (k + 1) ^ 2 ≤ 4 * 2 ^ k
  | 0 | 1 | 2 | 3 => by decide
  | k + 4 => by
      have ih := h9 (k + 3); have : (k + 4 + 1) ^ 2 ≤ 2 * (k + 3 + 1) ^ 2 := (by nlinarith [Nat.zero_le k])
      rw [Nat.pow_succ 2]; linarith
private theorem e12 {n : Nat} (hn : 1 ≤ n) : invAck (2 * n) * (Nat.clog 2 (Nat.clog 2 (2 * n) + 1) + 1) ≤ 64 * (Nat.log
  2 n + 1) := by
  let L := Nat.clog 2 (2 * n) + 1; let c := Nat.clog 2 (L + 1); have hL_pos := Nat.clog_pos (by omega : 1 < 2)
    (by omega : 1 < 2 * n); have hc_pos := Nat.clog_pos (by omega : 1 < 2) (by omega : 1 < L + 1); have hia0 : invAck (2
    * n) ≤ Nat.clog 2 (Nat.clog 2 (2 * n)) + 1 := (invAck_le_succ_iff (2 * n) _).mpr ((Nat.le_pow_clog (by omega)
    _).trans ((Nat.pow_le_pow_right (by omega) (Nat.le_pow_clog (by omega) _)).trans (h7 _))); have hia : invAck (2 * n)
    ≤ c + 1 := (by have := Nat.clog_mono_right 2 (show Nat.clog 2 (2 * n) ≤ L + 1 by dsimp [L]; omega); omega)
  have hpow_lt : 2 ^ (c - 1) < L + 1 := by
    by_contra hge; have := (Nat.clog_le_iff_le_pow (by omega : 1 < 2)).mpr (not_lt.mp hge); omega
  have h2c : 2 ^ c ≤ 2 * L :=
    (by have : 2 ^ c = 2 * 2 ^ (c - 1) := (by nth_rw 1 [show c = (c - 1) + 1 by omega]; rw [Nat.pow_succ']); omega)
  have hclog2n : Nat.clog 2 (2 * n) ≤ Nat.log 2 n + 2 := (Nat.clog_le_iff_le_pow (by omega : 1 < 2)).mpr (by
    have := Nat.lt_pow_succ_log_self (by omega : 1 < 2) n
    rw [show Nat.log 2 n + 2 = (Nat.log 2 n + 1) + 1 by omega, Nat.pow_succ]; omega)
  calc invAck (2 * n) * (Nat.clog 2 L + 1) ≤ (c + 1) * (c + 1) :=
        Nat.mul_le_mul hia (Nat.succ_le_succ (Nat.clog_mono_right 2 (Nat.le_succ L)))
    _ = (c + 1) ^ 2 := by ring
    _ ≤ 4 * 2 ^ c := h9 c
    _ ≤ 4 * (2 * L) := Nat.mul_le_mul_left 4 h2c
    _ ≤ 64 * (Nat.log 2 n + 1) := by dsimp [L]; omega
private def e49 {α : Type*} : List α → List α × List α
  | [] => ([], []) | [x] => ([x], []) | x :: y :: xs => let p := e49 xs; (x :: p.1, y :: p.2)
private theorem e17 {α : Type*} : ∀ xs : List α, (e49 xs).1.length = (xs.length + 1) / 2 ∧ (e49 xs).2.length = xs.length
  / 2 ∧ ((e49 xs).1 ++ (e49 xs).2).Perm xs
  | [] | [_] => by simp [e49]
  | x :: y :: xs => by
      obtain ⟨h1, h2, hp⟩ := e17 xs; have hpm := ((perm_middle (l₁ := (e49 xs).1)).cons x).trans ((hp.cons y).cons x)
      exact ⟨by simp [e49, h1]; omega, by simp [e49, h2]; omega, by simpa [e49] using hpm⟩
private theorem e27 {α β : Type*} (f : α → β) : ∀ xs : List α, e49 (xs.map f) = ((e49 xs).1.map f, (e49 xs).2.map f)
  | [] | [_] => rfl | _ :: _ :: xs => by simp [e49, e27 f xs]
private theorem e48 {α β : Type*} (f : α → List β) {l₁ l₂ : List α} (h : l₁.Perm l₂) : (l₁.flatMap f).Perm (l₂.flatMap
  f) := by
  induction h with
  | nil => exact Perm.nil | cons a _ ih => simpa [flatMap_cons] using ih.append_left (f a)
  | swap a b l =>
      simpa [flatMap_cons, List.append_assoc] using (perm_append_comm (l₁ := f b) (l₂ := f a)).append_right _
  | trans _ _ ih1 ih2 => exact ih1.trans ih2
private def e58 : List ℚ → List ℚ → List ℚ × Nat
  | [], ys => (ys, ys.length + 1) | xs, [] => (xs, xs.length + 1)
  | x :: xs, y :: ys => if x < y then let r := e58 xs (y :: ys); (x :: r.1, r.2 + 1)
      else if y < x then let r := e58 (x :: xs) ys; (y :: r.1, r.2 + 1)
      else let r := e58 xs ys; (x :: r.1, r.2 + 1)
private theorem e25 : ∀ (xs ys : List ℚ), xs.Pairwise (· < ·) → ys.Pairwise (· < ·) → (∀ z, z ∈ (e58 xs ys).1 ↔ z ∈ xs ∨
  z ∈ ys) ∧ (e58 xs ys).1.Pairwise (· < ·) ∧ (e58 xs ys).1.length ≤ xs.length + ys.length ∧ (e58 xs ys).2 ≤ xs.length +
  ys.length + 1
  | [], ys, _, hy => ⟨by simp [e58], by simpa [e58] using hy, by simp [e58], by simp [e58]⟩
  | _ :: _, [], hx, _ => ⟨by simp [e58], by simpa [e58] using hx, by simp [e58], by simp [e58]⟩
  | x :: xs, y :: ys, hx, hy => by
      rw [pairwise_cons] at hx hy; rw [e58]; split_ifs with hxy hyx
      · obtain ⟨hm, hpw, hl, hw⟩ := e25 xs (y :: ys) hx.2 (pairwise_cons.mpr hy)
        exact ⟨fun z => by simp [hm, or_assoc], pairwise_cons.mpr ⟨fun z hz =>
          ((hm z).mp hz).elim (hx.1 z) fun h => (mem_cons.mp h).elim (· ▸ hxy) (lt_trans hxy ∘ hy.1 z), hpw⟩,
          by simp at hl ⊢; omega, by simp at hw ⊢; omega⟩
      · obtain ⟨hm, hpw, hl, hw⟩ := e25 (x :: xs) ys (pairwise_cons.mpr hx) hy.2
        exact ⟨fun z => by simp [hm]; tauto, pairwise_cons.mpr ⟨fun z hz =>
          ((hm z).mp hz).elim (fun h => (mem_cons.mp h).elim (· ▸ hyx) (lt_trans hyx ∘ hx.1 z)) (hy.1 z), hpw⟩,
          by simp at hl ⊢; omega, by simp at hw ⊢; omega⟩
      · have hye : x = y := le_antisymm (not_lt.mp hyx) (not_lt.mp hxy); obtain ⟨hm, hpw, hl, hw⟩ := e25 xs ys hx.2 hy.2
        exact ⟨fun z => by simp [hm, hye]; tauto, pairwise_cons.mpr ⟨fun z hz =>
          ((hm z).mp hz).elim (hx.1 z) (fun h => hye ▸ hy.1 z h), hpw⟩, by simp at hl ⊢; omega, by simp at hw ⊢; omega⟩
private def e59 (xs : List ℚ) : List ℚ × Nat := if xs.length < 2 then (xs, 1)
  else let p := e49 xs; let r1 := e59 p.1; let r2 := e59 p.2; let m := e58 r1.1 r2.1
       (m.1, xs.length + r1.2 + r2.2 + m.2)
termination_by xs.length
decreasing_by all_goals (have := e17 xs; omega)
private theorem e24 : ∀ (n : Nat) (xs : List ℚ), xs.length = n → (∀ z, z ∈ (e59 xs).1 ↔ z ∈ xs) ∧ (e59 xs).1.Pairwise (·
  < ·) ∧ (e59 xs).1.length ≤ xs.length ∧ (e59 xs).2 ≤ 4 * xs.length * (Nat.clog 2 xs.length + 1) + 1 := by
  intro n; induction n using Nat.strong_induction_on with
  | h n ih =>
      intro xs h; rw [e59]; split_ifs with hlt
      · refine ⟨fun _ => Iff.rfl, ?_, le_rfl, by omega⟩
        cases xs with | nil => simp | cons _ as => cases as with | nil => simp | cons _ _ => simp at hlt; omega
      · have hge : 2 ≤ xs.length := (by omega); obtain ⟨hl1, hl2, hperm⟩ := e17 xs; set p := e49 xs; have hsum :
          p.1.length + p.2.length = xs.length := (by omega); obtain ⟨hm1, hpw1, hle1, hw1⟩ := ih p.1.length (by omega)
          p.1 rfl; obtain ⟨hm2, hpw2, hle2, hw2⟩ := ih p.2.length (by omega) p.2 rfl; obtain ⟨hmm, hpwm, hlem, hwm⟩ :=
          e25 (e59 p.1).1 (e59 p.2).1 hpw1 hpw2; have hc1 := Nat.mul_le_mul_left (4 * p.1.length) (e40 hge (le_of_eq
          hl1)); have hc2 := Nat.mul_le_mul_left (4 * p.2.length) (e40 hge
          (by omega : p.2.length ≤ (xs.length + 1) / 2)); exact ⟨fun z =>
          by rw [hmm, hm1, hm2, ← mem_append, hperm.mem_iff], hpwm, by dsimp only; omega, by dsimp only; nlinarith⟩
private def e69 (lvls : List (LEP)) : LEP × Nat := if lvls.length < 2 then (lvls.headD [], 1)
  else let p := e49 lvls; let r1 := e69 p.1; let r2 := e69 p.2; let m := e73 r1.1 r2.1
       (m.1, lvls.length + r1.2 + r2.2 + m.2)
termination_by lvls.length
decreasing_by all_goals (have := e17 lvls; omega)
private theorem e15 {K r1 r2 rt l1 l2 l w1 w2 wm c1 c2 c : Nat} (hr : r1 + r2 = rt) (hl : l1 + l2 = l) (hge : 2 ≤ l)
  (hc1 : c1 + 1 ≤ c) (hc2 : c2 + 1 ≤ c) (hw1 : w1 ≤ 3 * K * r1 * c1 + 4 * l1 * (c1 + 1) + 1) (hw2 : w2 ≤ 3 * K * r2 * c2
  + 4 * l2 * (c2 + 1) + 1) (hwm : wm ≤ 3 * (K * r1 + K * r2) + 3) : l + w1 + w2 + wm ≤ 3 * K * rt * c + 4 * l * (c + 1)
  + 1 := by
  have hk1 : 3 * K * r1 * c1 + 3 * K * r1 ≤ 3 * K * r1 * c :=
    (by simpa [Nat.mul_add] using Nat.mul_le_mul_left (3 * K * r1) hc1); have hk2 : 3 * K * r2 * c2 + 3 * K * r2 ≤ 3 * K
    * r2 * c := (by simpa [Nat.mul_add] using Nat.mul_le_mul_left (3 * K * r2) hc2); have hks : 3 * K * r1 * c + 3 * K *
    r2 * c = 3 * K * rt * c := (by rw [← Nat.add_mul, ← Nat.mul_add, hr]); have hl1 := Nat.mul_le_mul_left (4 * l1) hc1
  have hl2 := Nat.mul_le_mul_left (4 * l2) hc2; have hls : 4 * l1 * c + 4 * l2 * c = 4 * l * c :=
    (by rw [← Nat.add_mul, ← Nat.mul_add, hl]); nlinarith
private theorem e34 (K : Nat) :
    ∀ (n : Nat) (lvls : List (LEP × LEP)), lvls.length = n →
      e77 (lvls.flatMap Prod.fst) → (∀ lv ∈ lvls, e76 lv.1 lv.2) →
      (∀ (R P : LEP), (∀ r ∈ R, r ∈ lvls.flatMap Prod.fst) → R.length ≤ (lvls.flatMap Prod.fst).length →
        e77 R → e76 R P → P.length ≤ K * R.length) →
      let Rt := lvls.flatMap Prod.fst; let out := e69 (lvls.map Prod.snd)
      e76 Rt out.1 ∧
      out.2 ≤ 3 * K * Rt.length * Nat.clog 2 lvls.length + 4 * lvls.length * (Nat.clog 2 lvls.length + 1) + 1 := by
  intro n; induction n using Nat.strong_induction_on with
  | h n ih =>
      intro lvls h hnd hlv hB; dsimp only; rw [e69]; split_ifs with hlt
      · rw [length_map] at hlt; cases lvls with
        | nil => exact ⟨⟨fun _ h => by simp at h, by simp, fun _ => by simp⟩, by simp⟩
        | cons lv lvs => cases lvs with
          | nil => exact ⟨by simpa using hlv lv mem_cons_self, by simp⟩ | cons _ _ => simp at hlt; omega
      · rw [length_map] at hlt ⊢; have hge : 2 ≤ lvls.length := (by omega); rw [e27]; obtain ⟨hl1, hl2, hperm⟩ := e17
          lvls; set p := e49 lvls; have hpf := e48 Prod.fst hperm; have hnd_app : e77 ((p.1.flatMap Prod.fst) ++
          (p.2.flatMap Prod.fst)) := (by simpa [e77, flatMap_append] using (hpf.map _).nodup_iff.mpr hnd); have hnd1 :
          e77 (p.1.flatMap Prod.fst) := Nodup.of_append_left (by dsimp [e77] at hnd_app; rwa [map_append] at hnd_app)
        have hnd2 : e77 (p.2.flatMap Prod.fst) := Nodup.of_append_right
          (by dsimp [e77] at hnd_app; rwa [map_append] at hnd_app); have hRlen : (p.1.flatMap Prod.fst).length +
          (p.2.flatMap Prod.fst).length = (lvls.flatMap Prod.fst).length :=
          (by simpa [flatMap_append, length_append] using hpf.length_eq); have hsub1 : ∀ r ∈ p.1.flatMap Prod.fst, r ∈
          lvls.flatMap Prod.fst := fun r hr => hpf.mem_iff.mp (by rw [flatMap_append]; exact mem_append_left _ hr)
        have hsub2 : ∀ r ∈ p.2.flatMap Prod.fst, r ∈ lvls.flatMap Prod.fst := fun r hr => hpf.mem_iff.mp
          (by rw [flatMap_append]; exact mem_append_right _ hr); obtain ⟨hv1, hw1⟩ := ih p.1.length (by omega) p.1 rfl
          hnd1 (fun lv hl => hlv lv (hperm.mem_iff.mp (mem_append_left _ hl))) (fun R P hR hRl => hB R P (fun r hr =>
          hsub1 r (hR r hr)) (by omega)); obtain ⟨hv2, hw2⟩ := ih p.2.length (by omega) p.2 rfl hnd2 (fun lv hl => hlv
          lv (hperm.mem_iff.mp (mem_append_right _ hl))) (fun R P hR hRl => hB R P (fun r hr => hsub2 r (hR r hr))
          (by omega))
        obtain ⟨hmw, _, hmv⟩ := e44 hnd_app hv1.chain hv2.chain
          (fun q hq => let ⟨s, hs, k⟩ := hv1.sub q hq; ⟨s, mem_append_left _ hs, k⟩)
          (fun q hq => let ⟨s, hs, k⟩ := hv2.sub q hq; ⟨s, mem_append_right _ hs, k⟩)
          (fun x => by rw [hv1.germ x, hv2.germ x, ← e33 (fun r => e66 r x)])
        have hlen1 := hB _ _ hsub1 (by omega) hnd1 hv1; have hlen2 := hB _ _ hsub2 (by omega) hnd2 hv2
        exact ⟨e39 (by simpa [flatMap_append] using hpf) hmv, e15 hRlen (by omega) hge (e40 hge (le_of_eq hl1)) (e40 hge
          (by omega : p.2.length ≤ (lvls.length + 1) / 2)) hw1 hw2 (by dsimp only; omega)⟩
private def e65 : List (LEP) → List (LEP) → List (LEP) × Nat
  | [], B => (B, 1) | A, [] => (A, 1)
  | a :: as, b :: bs => let r := e65 as bs; ((a ++ b) :: r.1, a.length + r.2 + 1)
private def e75 : List (LEP × LEP) → List (LEP × LEP) → List (LEP × LEP)
  | [], B => B | A, [] => A | (r1, p1) :: as, (r2, p2) :: bs => (r1 ++ r2, p1 ++ p2) :: e75 as bs
private theorem e13 {R₁ R₂ P Q : LEP} {mid : ℚ} (hv1 : e76 R₁ P) (hv2 : e76 R₂ Q) (h1 : ∀ r ∈ R₁, r.xR < mid) (h2 : ∀ r
  ∈ R₂, mid < r.xL) : e76 (R₁ ++ R₂) (P ++ Q) := by
  have hch : ∀ A B : LEP, A.IsChain e54 → B.IsChain e54 →
      (∀ a ∈ A, a.xR < mid) → (∀ b ∈ B, mid < b.xL) → (A ++ B).IsChain e54 := fun A B hA hB ha hb => by
    induction A with
    | nil => exact hB
    | cons a as iha => cases as with
      | nil => cases B with | nil => simp | cons b _ =>
          have hlt := lt_trans (ha a mem_cons_self) (hb b mem_cons_self)
          exact IsChain.cons_cons ⟨hlt.le, fun ⟨e, _⟩ => ne_of_lt hlt e⟩ hB
      | cons _ _ => rcases isChain_cons_cons.mp hA with ⟨h12, hr⟩
                    exact IsChain.cons_cons h12 (iha hr fun u hu => ha u (mem_cons_of_mem a hu))
  exact ⟨fun p hp => (mem_append.mp hp).elim (fun h => let ⟨s, hs, k⟩ := hv1.sub p h; ⟨s, mem_append_left _ hs, k⟩)
      (fun h => let ⟨s, hs, k⟩ := hv2.sub p h; ⟨s, mem_append_right _ hs, k⟩),
    hch P Q hv1.chain hv2.chain (fun a ha => let ⟨s, hs, _, _, hR⟩ := hv1.sub a ha; lt_of_le_of_lt hR (h1 s hs))
      (fun b hb => let ⟨s, hs, _, hL, _⟩ := hv2.sub b hb; lt_of_lt_of_le (h2 s hs) hL),
    fun x => by rw [e83, e33, e83, e33]; exact congrArg₂ min (hv1.germ x) (hv2.germ x)⟩
private theorem e35 {mid : ℚ} : ∀ (A B : List (LEP × LEP)), (∀ lv ∈ A, e76 lv.1 lv.2) → (∀ lv ∈ B, e76 lv.1 lv.2) → (∀ r
  ∈ A.flatMap Prod.fst, r.xR < mid) → (∀ r ∈ B.flatMap Prod.fst, mid < r.xL) → (e75 A B).map Prod.snd = (e65 (A.map
  Prod.snd) (B.map Prod.snd)).1 ∧ (e75 A B).length = max A.length B.length ∧ ((e75 A B).flatMap Prod.fst).Perm
  (A.flatMap Prod.fst ++ B.flatMap Prod.fst) ∧ (∀ lv ∈ e75 A B, e76 lv.1 lv.2) ∧ (((e75 A B).map Prod.snd).flatMap
  id).length = ((A.map Prod.snd).flatMap id).length + ((B.map Prod.snd).flatMap id).length ∧ (e65 (A.map Prod.snd)
  (B.map Prod.snd)).2 ≤ A.length + ((A.map Prod.snd).flatMap id).length + 1
  | [], _, _, hB, _, _ => ⟨by simp [e75, e65], by simp [e75], by simp [e75], hB,
      by simp [e75], by simp [e65]⟩
  | _ :: _, [], hA, _, _, _ => ⟨by simp [e75, e65], by simp [e75], by simp [e75], hA,
      by simp [e75], by simp [e65]⟩
  | (r1, p1) :: as, (r2, p2) :: bs, hA, hB, hlt, hgt => by
      obtain ⟨hza, hlen, hperm, hval, hflat, hw⟩ := e35 as bs (fun lv h => hA lv (mem_cons_of_mem _ h)) (fun lv h => hB
        lv (mem_cons_of_mem _ h)) (fun r hr => hlt r (by rw [flatMap_cons]; exact mem_append_right _ hr)) (fun r hr =>
        hgt r (by rw [flatMap_cons]; exact mem_append_right _ hr))
      refine ⟨by simp [e75, e65, hza], by simp [e75, hlen], ?_, ?_, ?_, ?_⟩
      · simp only [e75, flatMap_cons, List.append_assoc]
        exact ((hperm.append_left r2).trans (by simpa [List.append_assoc] using
          (perm_append_comm (l₁ := r2) (l₂ := as.flatMap Prod.fst)).append_right (bs.flatMap Prod.fst))).append_left r1
      · intro lv hlv; rcases mem_cons.mp hlv with rfl | hrest
        · exact e13 (hA _ mem_cons_self) (hB _ mem_cons_self)
            (fun r hr => hlt r (by rw [flatMap_cons]; exact mem_append_left _ hr))
            (fun r hr => hgt r (by rw [flatMap_cons]; exact mem_append_left _ hr))
        · exact hval lv hrest
      · simp only [e75, map_cons, flatMap_cons, id, length_append] at hflat ⊢; omega
      · simp only [map_cons, e65, length_cons, flatMap_cons, id, length_append] at hw ⊢; omega
private def e64 (mid : ℚ) : LEP → LEP × LEP × LEP × LEP × LEP
  | [] => ([], [], [], [], [])
  | r :: rs =>
      let (sL, rL, rR, sM, sR) := e64 mid rs
      if r.xR < mid then (r :: sL, rL, rR, sM, sR)
      else if mid < r.xL then (sL, rL, rR, sM, r :: sR)
      else if h : r.xL < mid ∧ mid < r.xR then (sL, e61 r r.xL mid h.1 le_rfl h.2.le :: rL,
        e61 r mid r.xR h.2 h.1.le le_rfl :: rR, r :: sM, sR) else (sL, rL, rR, sM, sR)
private theorem e23 (mid : ℚ) : ∀ R : LEP, (∀ r ∈ R, r.xL ≠ mid ∧ r.xR ≠ mid) → let (sL, rL, rR, sM, sR) := e64 mid R
    (sL ++ sM ++ sR).Perm R ∧ (∀ r ∈ sL, r.xR < mid) ∧ (∀ r ∈ sR, mid < r.xL) ∧
    rL.length = sM.length ∧ rR.length = sM.length ∧
    rL.map (·.ts.id) = sM.map (·.ts.id) ∧ rR.map (·.ts.id) = sM.map (·.ts.id) ∧
    (∀ r ∈ rL, r.xR = mid ∧ e79 sM r) ∧ (∀ r ∈ rR, r.xL = mid ∧ e79 sM r) ∧
    (∀ x, min (e83 rL x) (e83 rR x) = e83 sM x) := by
  intro R hne; induction R with
  | nil => simp [e64]
  | cons r rs ih =>
      rcases hpp : e64 mid rs with ⟨sL, rL, rR, sM, sR⟩; have ih' := ih fun u hu => hne u (mem_cons_of_mem r hu)
      rw [hpp] at ih'; obtain ⟨hperm, hL, hR, hlenL, hlenR, hidL, hidR, hrL, hrR, hgm⟩ := ih'
      dsimp only [e64]; rw [hpp]; dsimp only; split_ifs with h1 h2 h3
      · exact ⟨hperm.cons r, fun u hu => (mem_cons.mp hu).elim (· ▸ h1) (hL u), hR, hlenL, hlenR,
          hidL, hidR, hrL, hrR, hgm⟩
      · exact ⟨(perm_middle (l₁ := sL ++ sM)).trans (hperm.cons r), hL,
          fun u hu => (mem_cons.mp hu).elim (· ▸ h2) (hR u), hlenL, hlenR, hidL, hidR, hrL, hrR, hgm⟩
      · refine ⟨by simpa [List.append_assoc] using ((perm_middle (l₁ := sL)).append_right _).trans (hperm.cons r),
          hL, hR, by simp [hlenL], by simp [hlenR], by simp [e61, hidL], by simp [e61, hidR],
          fun u hu => (mem_cons.mp hu).elim (· ▸ ⟨rfl, r, mem_cons_self, rfl, le_rfl, h3.2.le⟩)
            (fun h => let ⟨a, s, hs, k⟩ := hrL u h; ⟨a, s, mem_cons_of_mem _ hs, k⟩),
          fun u hu => (mem_cons.mp hu).elim (· ▸ ⟨rfl, r, mem_cons_self, rfl, h3.1.le, le_rfl⟩)
            (fun h => let ⟨a, s, hs, k⟩ := hrR u h; ⟨a, s, mem_cons_of_mem _ hs, k⟩), fun x => ?_⟩
        have hg := hgm x; dsimp only [e83, e80] at hg ⊢; simp only [foldr_cons]
        rw [← e47 r mid h3.1 h3.2 x, ← hg]; ac_rfl
      · exfalso; obtain ⟨hn1, hn2⟩ := hne r mem_cons_self
        exact h3 ⟨lt_of_le_of_ne (not_lt.mp h2) hn1, lt_of_le_of_ne (not_lt.mp h1) hn2.symm⟩
private def e60 (R : LEP) (xs : List ℚ) : List LEP × Nat := if R.isEmpty then ([], 0) else if h : xs.length < 2 then
    ([], 0) else
    let k := xs.length / 2; let mid := (xs[k - 1]'(by omega) + xs[k]'(by omega)) / 2
    let (sL, rL, rR, _, sR) := e64 mid R; let eL := e69 (rL.map fun r => [r])
    let eR := e69 (rR.map fun r => [r]); let mMid := e73 eL.1 eR.1
    let left := e60 sL (xs.take k); let right := e60 sR (xs.drop k); let comb := e65 left.1 right.1
    (mMid.1 :: comb.1, xs.length + R.length + eL.2 + eR.2 + mMid.2 + left.2 + right.2 + comb.2)
termination_by xs.length
decreasing_by all_goals (simp; omega)
private theorem e32 {R : LEP} (hnd : e77 R) (hray : IsRay R) :
    let out := e69 (R.map fun r => [r])
    e76 R out.1 ∧ out.1.length ≤ 2 * R.length ∧ out.2 ≤ 10 * R.length * (Nat.clog 2 R.length + 1) + 1 := by
  have hfl : ∀ l : LEP, (l.map fun u => ([u], [u])).flatMap Prod.fst = l := fun l => by
    induction l with | nil => rfl | cons _ _ ih => simp [ih]
  obtain ⟨hv, hw⟩ := e34 2 (R.map fun u => ([u], [u])).length (R.map fun u => ([u], [u])) rfl
    (by rw [hfl]; exact hnd) (fun lv hlv => by
      obtain ⟨u, _, hu⟩ := List.mem_map.mp hlv; cases hu
      exact ⟨fun p hp => by rw [mem_singleton.mp hp]; exact ⟨u, mem_cons_self, rfl, le_rfl, le_rfl⟩,
        by simp, fun _ => rfl⟩)
    (fun A P hA _ hAnd hAv => e37 hAnd hAv (hray.imp
      (fun ⟨L, hL⟩ => ⟨L, fun u hu => hL u (by have := hA u hu; rwa [hfl] at this)⟩)
      (fun ⟨M, hM⟩ => ⟨M, fun u hu => hM u (by have := hA u hu; rwa [hfl] at this)⟩)))
  have hsnd : (R.map fun u => ([u], [u])).map Prod.snd = R.map fun u => [u] := (by simp [Function.comp_def])
  rw [hfl, hsnd] at hv hw; rw [length_map] at hw; exact ⟨hv, e37 hnd hv hray, by nlinarith⟩
private theorem e26 {s sL sM sR m mL mR wL wR wEL wER wM wC lenL flatL : Nat} (hS : sL + sM + sR = s) (hM : mL + mR = m)
  (hge : 2 ≤ m) (hcL : Nat.clog 2 mL + 1 ≤ Nat.clog 2 m) (hcR : Nat.clog 2 mR + 1 ≤ Nat.clog 2 m) (hlL : lenL ≤ Nat.clog
  2 mL) (hfL : flatL ≤ 40 * sL) (hwEL : wEL ≤ 10 * sM * (Nat.clog 2 sM + 1) + 1) (hwER : wER ≤ 10 * sM * (Nat.clog 2 sM
  + 1) + 1) (hwM : wM ≤ 12 * sM + 3) (hwC : wC ≤ lenL + flatL + 1) (hwL : wL ≤ 48 * (Nat.clog 2 mL + 1) * (sL + mL) + 32
  * sL * (Nat.clog 2 sL + 1)) (hwR : wR ≤ 48 * (Nat.clog 2 mR + 1) * (sR + mR) + 32 * sR * (Nat.clog 2 sR + 1)) : m + s
  + wEL + wER + wM + wL + wR + wC ≤ 48 * (Nat.clog 2 m + 1) * (s + m) + 32 * s * (Nat.clog 2 s + 1) := by
  have hlenL_m : lenL ≤ m := le_trans hlL (le_trans (e46 mL) (by omega)); have ha1 := Nat.mul_le_mul_right (sL + mL)
    (Nat.mul_le_mul_left 48 hcL); have ha2 := Nat.mul_le_mul_right (sR + mR) (Nat.mul_le_mul_left 48 hcR); have hb1 :=
    Nat.mul_le_mul_left (32 * sL) (Nat.succ_le_succ (Nat.clog_mono_right 2 (show sL ≤ s by omega))); have hb2 :=
    Nat.mul_le_mul_left (32 * sR) (Nat.succ_le_succ (Nat.clog_mono_right 2 (show sR ≤ s by omega))); have hbM :=
    Nat.mul_le_mul_left (20 * sM) (Nat.succ_le_succ (Nat.clog_mono_right 2 (show sM ≤ s by omega))); nlinarith
private theorem e29 : ∀ (n : Nat) (R : LEP) (xs : List ℚ), xs.length = n →
    e77 R → xs.Pairwise (· < ·) → (∀ r ∈ R, r.xL ∈ xs ∧ r.xR ∈ xs) →
    let res := e60 R xs
    ∃ lvls : List (LEP × LEP), lvls.map Prod.snd = res.1 ∧ lvls.length ≤ Nat.clog 2 xs.length ∧
      (lvls.flatMap Prod.fst).Perm R ∧ (∀ lv ∈ lvls, e76 lv.1 lv.2) ∧ (res.1.flatMap id).length ≤ 40 * R.length ∧
      res.2 ≤ 48 * (Nat.clog 2 xs.length + 1) * (R.length + xs.length) + 32 * R.length * (Nat.clog 2 R.length + 1) := by
  intro n; induction n using Nat.strong_induction_on with
  | h n ih =>
      intro R xs h hnd hpw hmem; dsimp only; rw [e60]; split_ifs with hemp hlt
      · have hR := isEmpty_iff.mp hemp; subst hR
        exact ⟨[], by simp, by simp, by simp, fun _ h => by simp at h, by simp, by simp⟩
      · exfalso; cases R with | nil => simp at hemp | cons r _ =>
          obtain ⟨h1, h2⟩ := hmem r mem_cons_self; cases xs with | nil => simp at h1 | cons _ as =>
          cases as with | nil => simp at h1 h2; linarith [r.hx] | cons _ _ => simp at hlt; omega
      · have hge : 2 ≤ xs.length := (by omega); set k := xs.length / 2; have hk1 : k - 1 < xs.length := (by omega)
        have hk2 : k < xs.length := (by omega); have hlt_k : xs[k - 1] < xs[k] := pairwise_iff_getElem.mp hpw (k - 1) k
          hk1 hk2 (by omega); let mid := (xs[k - 1] + xs[k]) / 2; have hmid : xs[k - 1] < mid ∧ mid < xs[k] :=
          ⟨by dsimp [mid]; linarith, by dsimp [mid]; linarith⟩
        have hL_xs : ∀ x ∈ xs.take k, x < mid := fun x hx => by
          obtain ⟨i, hi, rfl⟩ := getElem_of_mem hx; rw [getElem_take]
          exact (eq_or_lt_of_le (show i ≤ k - 1 by simp at hi; omega)).elim (· ▸ hmid.1)
            fun hlt' => lt_trans (pairwise_iff_getElem.mp hpw i (k - 1) (by omega) hk1 hlt') hmid.1
        have hR_xs : ∀ x ∈ xs.drop k, mid < x := fun x hx => by
          obtain ⟨i, hi, rfl⟩ := getElem_of_mem hx; rw [getElem_drop]
          exact (Nat.eq_zero_or_pos i).elim (fun e => by simpa [e] using hmid.2)
            fun _ => lt_trans hmid.2 (pairwise_iff_getElem.mp hpw k (k + i) hk2 (by simp at hi; omega) (by omega))
        have hne_mid : ∀ r ∈ R, r.xL ≠ mid ∧ r.xR ≠ mid := fun r hr => by
          have f : ∀ x ∈ xs, x ≠ mid := fun x hx => by
            rw [← take_append_drop k xs] at hx; exact (mem_append.mp hx).elim (ne_of_lt ∘ hL_xs x) (ne_of_gt ∘ hR_xs x)
          exact ⟨f _ (hmem r hr).1, f _ (hmem r hr).2⟩
        obtain ⟨hpermR, hSL, hSR, hlenL, hlenR, hidL, hidR, hrL, hrR, hgmM⟩ := e23 mid R hne_mid; set p := e64 mid R
        set sL := p.1; set rL := p.2.1; set rR := p.2.2.1; set sM := p.2.2.2.1; set sR := p.2.2.2.2; have hnd_all :=
          (hpermR.map (·.ts.id)).nodup_iff.mpr hnd; rw [map_append, map_append] at hnd_all; have hndL : e77 sL :=
          Nodup.of_append_left (Nodup.of_append_left hnd_all); have hndM : e77 sM := Nodup.of_append_right
          (Nodup.of_append_left hnd_all); have hndR : e77 sR := Nodup.of_append_right hnd_all; set eL := e69 (rL.map
          fun r => [r]); set eR := e69 (rR.map fun r => [r]); set mMid := e73 eL.1 eR.1; obtain ⟨hvL, hlen_eL, hw_eL⟩ :=
          e32 (by dsimp [e77] at hndM ⊢; rwa [hidL]) (Or.inr ⟨mid, fun r hr => (hrL r hr).1⟩); obtain ⟨hvR, hlen_eR,
          hw_eR⟩ := e32 (by dsimp [e77] at hndM ⊢; rwa [hidR]) (Or.inl ⟨mid, fun r hr => (hrR r hr).1⟩); obtain ⟨hwM0,
          hlenM, hvMid⟩ := e44 hndM hvL.chain hvR.chain (fun a ha => (hvL.sub a ha).trans fun u hu => (hrL u hu).2) (fun
          b hb => (hvR.sub b hb).trans fun v hv => (hrR v hv).2) (fun x => by rw [hvL.germ x, hvR.germ x, hgmM x]);
          have hpw_sp := pairwise_append.mp (by rwa [take_append_drop k xs] : (xs.take k ++ xs.drop k).Pairwise (· < ·))
        have inL : ∀ x ∈ xs, x < mid → x ∈ xs.take k := fun x hx _ => by
          rw [← take_append_drop k xs] at hx; exact (mem_append.mp hx).resolve_right fun h => by linarith [hR_xs x h]
        have inR : ∀ x ∈ xs, mid < x → x ∈ xs.drop k := fun x hx _ => by
          rw [← take_append_drop k xs] at hx; exact (mem_append.mp hx).resolve_left fun h => by linarith [hL_xs x h]
        have hxsL_len : (xs.take k).length = k := (by simp; omega)
        have hxsR_len : (xs.drop k).length = xs.length - k := (by simp)
        obtain ⟨lL, hlL_eq, hlL_d, hlL_perm, hlL_val, hlL_f, hlL_w⟩ :=
          ih (xs.take k).length (by omega) sL (xs.take k) rfl hndL hpw_sp.1 fun r hr =>
            have hm := hmem r (hpermR.mem_iff.mp (mem_append_left _ (mem_append_left _ hr)))
            ⟨inL _ hm.1 (lt_trans r.hx (hSL r hr)), inL _ hm.2 (hSL r hr)⟩
        obtain ⟨lR, hlR_eq, hlR_d, hlR_perm, hlR_val, hlR_f, hlR_w⟩ :=
          ih (xs.drop k).length (by omega) sR (xs.drop k) rfl hndR hpw_sp.2.1 fun r hr =>
            have hm := hmem r (hpermR.mem_iff.mp (mem_append_right _ hr))
            ⟨inR _ hm.1 (hSR r hr), inR _ hm.2 (lt_trans (hSR r hr) r.hx)⟩
        obtain ⟨hzp_eq, hzp_len, hzp_perm, hzp_val, hzp_flat, hzp_w⟩ := e35 lL lR hlL_val hlR_val (fun r hr => hSL r
          (hlL_perm.mem_iff.mp hr)) (fun r hr => hSR r (hlR_perm.mem_iff.mp hr))
        rw [hlL_eq, hlR_eq] at hzp_eq hzp_flat hzp_w
        have hcL := e40 hge (by omega : (xs.take k).length ≤ (xs.length + 1) / 2)
        have hcR := e40 hge (by omega : (xs.drop k).length ≤ (xs.length + 1) / 2)
        have hRlen : sL.length + sM.length + sR.length = R.length :=
          (by have := hpermR.length_eq; simp only [length_append] at this; omega)
        have hlenM' : mMid.1.length ≤ 40 * sM.length :=
          (by rw [hlenL] at hlen_eL; rw [hlenR] at hlen_eR; dsimp only [mMid, eL, eR] at hlenM ⊢; omega)
        have hwM' : mMid.2 ≤ 12 * sM.length + 3 :=
          (by rw [hlenL] at hlen_eL; rw [hlenR] at hlen_eR; dsimp only [mMid, eL, eR] at hwM0 ⊢; omega)
        refine ⟨(sM, mMid.1) :: e75 lL lR, by dsimp only; rw [map_cons, hzp_eq],
          by simp only [length_cons, hzp_len]; omega, ?_, ?_, ?_, ?_⟩
        · simp only [flatMap_cons]; have h2 : (sM ++ (sL ++ sR)).Perm R := by
            simpa [List.append_assoc] using ((perm_append_comm (l₁ := sM) (l₂ := sL)).append_right sR).trans hpermR
          exact ((hzp_perm.trans (hlL_perm.append hlR_perm)).append_left sM).trans h2
        · intro lv hlv; exact (mem_cons.mp hlv).elim (· ▸ hvMid) (hzp_val lv)
        · dsimp only; rw [flatMap_cons, id, length_append, ← hzp_eq, hzp_flat]
          exact le_trans (Nat.add_le_add hlenM' (Nat.add_le_add hlL_f hlR_f)) (by omega)
        · rw [hlenL] at hw_eL; rw [hlenR] at hw_eR
          exact e26 hRlen (by omega : (xs.take k).length + (xs.drop k).length = xs.length) hge hcL hcR
            hlL_d hlL_f hw_eL hw_eR hwM' hzp_w hlL_w hlR_w
private def e62 (k : Nat) : List (LineSeg ℚ) → LEP
  | [] => [] | s :: ss => ⟨s.xL, s.xR, s.hx, ⟨k, s⟩, ⟨le_rfl, le_rfl⟩⟩ :: e62 (k + 1) ss
private theorem e22 : ∀ (k : Nat) (segs : List (LineSeg ℚ)), (e62 k segs).length = segs.length ∧ e77 (e62 k segs) ∧ (∀ r
  ∈ e62 k segs, k ≤ r.ts.id ∧ r.xL = r.ts.seg.xL ∧ r.xR = r.ts.seg.xR ∧ r.ts.seg ∈ segs) ∧ (∀ x, pwEnvEval (e62 k segs)
  x = segListEnv segs x) := by
  intro k segs; induction segs generalizing k with
  | nil => simp [e77, e62, pwEnvEval, segListEnv]
  | cons s ss ih =>
      obtain ⟨hl, hnd, hmem, hev⟩ := ih (k + 1)
      refine ⟨by simp [e62, hl], nodup_cons.mpr ⟨fun hm => by
          obtain ⟨r, hr, he⟩ := List.mem_map.mp hm; have := (hmem r hr).1; dsimp at he; omega, hnd⟩,
        fun r hr => (mem_cons.mp hr).elim (· ▸ ⟨le_rfl, rfl, rfl, mem_cons_self⟩)
          (fun h => let ⟨a, b, c, d⟩ := hmem r h; ⟨by omega, b, c, mem_cons_of_mem _ d⟩),
        fun x => by simp only [e62, pwEnvEval, foldr_cons, segListEnv, segEnv, LineSeg.active]
                    congr 1; exact hev x⟩
/-- **Hershberger (1989) Optimal `O(n log n)` Lower-Envelope Algorithm (`doi:10.1016/0020-0190(89)90136-1`):** Computes
an exact piecewise-linear lower envelope of `segs : List (LineSeg ℚ)` together with an explicit structural work counter
via `sortDedupQ`, `itreeBuild`, and balanced binary level-merging `mergeEnvs`. -/
def hershberger89Env (segs : List (LineSeg ℚ)) : List EnvPiece × Nat := if segs.isEmpty then ([], 0)
  else
    let xsRaw := segs.flatMap fun s => [s.xL, s.xR]; let xsSorted := e59 xsRaw; let R₀ := e62 0 segs
    let tree := e60 R₀ xsSorted.1; let mrg := e69 tree.1
    (mrg.1, 2 * segs.length + xsSorted.2 + segs.length + tree.2 + mrg.2)
/-- **Hershberger (1989) Correctness, `λ_3(n)` Tight Size Bound, and `O(n log n)` Work Theorem:** There exists an
explicit constant `C > 0` (`C = 8192`) such that for every `segs : List (LineSeg ℚ)`, `res := hershberger89Env segs`
satisfies exact pointwise equality `pwEnvEval res.1 x = segListEnv segs x`, output complexity `res.1.length ≤ dsLambda 3
segs.length ≤ 22 * n * invAck (2 * n)`, and `O(n log n)` work. -/
theorem hershberger89_envelope_correct_and_nlogn :
    ∃ C : Nat, 0 < C ∧ ∀ segs : List (LineSeg ℚ), let res := hershberger89Env segs
      (∀ x : ℚ, pwEnvEval res.1 x = segListEnv segs x) ∧ res.1.length ≤ dsLambda 3 segs.length ∧
      res.1.length ≤ 22 * segs.length * invAck (2 * segs.length) ∧
      res.2 ≤ C * segs.length * (Nat.log 2 segs.length + 1) := by
  refine ⟨8192, by omega, fun segs => ?_⟩; by_cases hemp : segs.isEmpty
  · have h0 := isEmpty_iff.mp hemp; subst h0; simp [hershberger89Env, pwEnvEval, segListEnv]
  · have hn_pos : 1 ≤ segs.length := (by cases segs with | nil => simp at hemp | cons _ _ => simp); set n := segs.length
    set B := Nat.log 2 n + 1; set L := n * B; set xsRaw := segs.flatMap fun s => [s.xL, s.xR]
    have hxsRaw_len : xsRaw.length = 2 * n := by
      have : ∀ l : List (LineSeg ℚ), (l.flatMap fun s => [s.xL, s.xR]).length = 2 * l.length := fun l => by
        induction l with | nil => rfl | cons _ _ ih => simp [ih]; omega
      exact this segs
    obtain ⟨hxs_mem, hxs_st, hxs_len, hxs_w⟩ := e24 xsRaw.length xsRaw rfl
    obtain ⟨hR_len, hR_nd, hR_mem, hR_ev⟩ := e22 0 segs; set R₀ := e62 0 segs; set xs := (e59 xsRaw).1
    have hmem_xs : ∀ r ∈ R₀, r.xL ∈ xs ∧ r.xR ∈ xs := fun r hr => let ⟨_, hL, hR, hs⟩ := hR_mem r hr
      ⟨(hxs_mem _).mpr (mem_flatMap.mpr ⟨r.ts.seg, hs, by simp [hL]⟩),
       (hxs_mem _).mpr (mem_flatMap.mpr ⟨r.ts.seg, hs, by simp [hR]⟩)⟩
    obtain ⟨lvls, hlv_eq, hlv_d, hlv_perm, hlv_val, _, htree_w⟩ := e29 xs.length R₀ xs rfl hR_nd hxs_st hmem_xs
    have hnd_l : e77 (lvls.flatMap Prod.fst) := (hlv_perm.map _).nodup_iff.mpr hR_nd
    have hfl : (lvls.flatMap Prod.fst).length = n := (by rw [hlv_perm.length_eq, hR_len])
    obtain ⟨hm_val, hm_w⟩ := e34 (22 * invAck (2 * n)) lvls.length lvls rfl hnd_l hlv_val
      (fun R P _ hRl hRnd hRv => by
        rw [hfl] at hRl
        calc P.length ≤ 22 * R.length * invAck (2 * R.length) := (e52 hRnd hRv).2
          _ ≤ 22 * R.length * invAck (2 * n) := Nat.mul_le_mul_left _ (invAck_mono (by omega))
          _ = 22 * invAck (2 * n) * R.length := by ring)
    rw [hlv_eq] at hm_val hm_w; rw [hxsRaw_len] at hxs_w; rw [hR_len] at htree_w; rw [hfl] at hm_w; have hfin := e39
      hlv_perm hm_val; have hds3 := e52 hR_nd hfin; rw [hR_len] at hds3; have hltp := Nat.lt_pow_succ_log_self
      (by omega : 1 < 2) n; have hclog2n : Nat.clog 2 (2 * n) ≤ B + 1 := (Nat.clog_le_iff_le_pow (by omega : 1 < 2)).mpr
      (by dsimp [B]; rw [Nat.pow_succ]; omega); have hclog_n : Nat.clog 2 n ≤ B := (Nat.clog_le_iff_le_pow
      (by omega : 1 < 2)).mpr (le_of_lt hltp); have hxs_le : xs.length ≤ 2 * n := hxs_len.trans (le_of_eq hxsRaw_len);
      have hclog_xs : Nat.clog 2 xs.length ≤ B + 1 := (Nat.clog_mono_right 2 hxs_le).trans hclog2n; have hcl_l :=
      (Nat.clog_mono_right 2 (hlv_d.trans ((Nat.clog_mono_right 2 hxs_le).trans (Nat.le_succ _)))).trans (Nat.le_succ _)
    have hm1 : 3 * (22 * invAck (2 * n)) * n * Nat.clog 2 lvls.length ≤ 4224 * L := by
      calc 3 * (22 * invAck (2 * n)) * n * Nat.clog 2 lvls.length
          = 66 * n * (invAck (2 * n) * Nat.clog 2 lvls.length) := by ring
        _ ≤ 66 * n * (invAck (2 * n) * (Nat.clog 2 (Nat.clog 2 (2 * n) + 1) + 1)) :=
            Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hcl_l)
        _ ≤ 66 * n * (64 * B) := Nat.mul_le_mul_left _ (e12 hn_pos)
        _ = 4224 * L := by dsimp [L]; ring
    have hB_le_n : B ≤ n := by have := Nat.log_lt_of_lt_pow (by omega) (Nat.lt_two_pow_self (n := n)); dsimp [B]; omega
    have hcl_self := e46 lvls.length; have hwork : (hershberger89Env segs).2 ≤ 8192 * n * B := by
      dsimp only [hershberger89Env]; simp only [hemp, Bool.false_eq_true, ↓reduceIte]
      have h1 := Nat.mul_le_mul_left (8 * n) (show Nat.clog 2 (2 * n) + 1 ≤ 3 * B by omega)
      have h2 := Nat.mul_le_mul (Nat.mul_le_mul_left 48 (show Nat.clog 2 xs.length + 1 ≤ 3 * B by omega))
        (show n + xs.length ≤ 3 * n by omega)
      have h3 := Nat.mul_le_mul_left (32 * n) (show Nat.clog 2 n + 1 ≤ 2 * B by dsimp [B]; omega)
      have h4 := Nat.mul_le_mul (Nat.mul_le_mul_left 4 (show lvls.length ≤ 2 * B by omega))
        (show Nat.clog 2 lvls.length + 1 ≤ 3 * n by omega)
      have hL1 : 1 ≤ L := Nat.mul_pos hn_pos (by omega); have hnL : n ≤ L := Nat.le_mul_of_pos_right n (by omega); dsimp
        only [L] at *; nlinarith
    dsimp only [hershberger89Env] at hwork ⊢; simp only [hemp, Bool.false_eq_true, ↓reduceIte] at hwork ⊢
    exact ⟨fun x => (e10 hfin x).trans (hR_ev x), hds3.1, hds3.2, hwork⟩
end
end PNP.WiernikSharirLowerEnvelopeTheorem
