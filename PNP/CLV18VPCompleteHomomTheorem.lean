/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.CLV18SpikedBlockTreeCore
import PNP.MultDisjointCircuitEquivCore

/-!
# `CLV18` Theorems 11 & 21: `VP`-Completeness of Undirected `IH` & Directed `DH = IDH`

Formalizes Theorems 11 & 21 (`Lemmas 12, 14, 15, 22, 23`) of Chaugule, Limaye, & Varre (*ECCC TR18-135*,
https://eccc.weizmann.ac.il/report/2018/135/, *COCOON 2019* `doi:10.1007/978-3-030-26176-4_8`, *ACM ToCT* 13(4)
`doi:10.1145/3470858`) over every `[CommRing R]` (`[CLV18-E2]`, `0` Baur-Strassen, `0` black boxes).
-/

namespace PNP.CLV18VPCompleteHomomTheorem

open scoped BigOperators
open PNP.IdealProofSystem PNP.AlgebraicNaturalProofsCore PNP.VSBRDepthReduction
open PNP.VSBRBalancedCompilation PNP.VSBRMainTheorem PNP.MultDisjointCircuitEquivCore PNP.CLV18SpikedBlockTreeCore

/-! ## Section 1: `VP`-Completeness Predicates & Polynomial Growth Helpers -/

/-- A function `f` is `VP`-hard under `p`-projections over `R`. -/
def IsVPHard (R : Type) [CommRing R] (C : PolyFamily R) : Prop := ∀ P : PolyFamily R, InVP R P → IsPProjection R P C
/-- A function `C` is `VP`-complete under `p`-projections over `R`. -/
def IsVPComplete (R : Type) [CommRing R] (C : PolyFamily R) : Prop := InVP R C ∧ IsVPHard R C
/-- Sum of two polynomially bounded functions is polynomially bounded. -/
theorem isPolyBounded_add {f g : Nat → Nat} (hf : IsPolyBounded f) (hg : IsPolyBounded g) :
    IsPolyBounded (fun n => f n + g n) := by
  obtain ⟨cf, kf, hfb⟩ := hf; obtain ⟨cg, kg, hgb⟩ := hg; refine ⟨cf + cg, kf + kg, fun n => ?_⟩
  simpa [Nat.add_mul] using Nat.add_le_add
    ((hfb n).trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega) (Nat.le_add_right kf kg))))
    ((hgb n).trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega) (Nat.le_add_left kg kf))))
/-- Product of two polynomially bounded functions is polynomially bounded. -/
theorem isPolyBounded_mul {f g : Nat → Nat} (hf : IsPolyBounded f) (hg : IsPolyBounded g) :
    IsPolyBounded (fun n => f n * g n) := by
  obtain ⟨cf, kf, hfb⟩ := hf; obtain ⟨cg, kg, hgb⟩ := hg
  exact ⟨cf * cg, kf + kg, fun n => (Nat.mul_le_mul (hfb n) (hgb n)).trans (le_of_eq (by rw [pow_add]; ring))⟩
/-- Any constant function is polynomially bounded. -/
theorem isPolyBounded_const (c : Nat) : IsPolyBounded (fun _ => c) := ⟨c, 0, fun _ => by simp⟩
/-- A function dominated pointwise by a polynomially bounded function is polynomially bounded. -/
theorem isPolyBounded_of_le {f g : Nat → Nat} (hle : ∀ n, f n ≤ g n) (hg : IsPolyBounded g) :
    IsPolyBounded f := let ⟨c, k, hgb⟩ := hg; ⟨c, k, fun n => (hle n).trans (hgb n)⟩
/-- Upper bound `2 ^ ceilLog2 n ≤ 2 * (n + 1)`. -/
theorem pow_ceilLog2_le (n : Nat) : 2 ^ ceilLog2 n ≤ 2 * (n + 1) := by
  unfold ceilLog2; split_ifs; simp; omega
  rw [Nat.pow_succ']; have := Nat.pow_log_le_self 2 (by omega : n - 1 ≠ 0); omega
/-- Linear upper bound `Nat.log 2 (n + 2) + 1 ≤ n / 2 + 2`. -/
theorem log_add_two_succ_le (n : Nat) : Nat.log 2 (n + 2) + 1 ≤ n / 2 + 2 := by
  have hge : ∀ k : Nat, 2 * k + 3 < 2 ^ (k + 2) := fun k => by
    induction k with | zero => decide | succ k _ => have := Nat.one_le_two_pow (n := k + 2); rw [Nat.pow_succ]; omega
  exact Nat.succ_le_of_lt (Nat.log_lt_of_lt_pow (by omega) (by have := hge (n / 2); omega))

/-! ## Section 2: Repaired Rigidity (`Lemmas 14 & 22`) -/

private def packCid (h s j idx slot : Nat) : Nat := (j * 2 ^ h + idx) * max 1 s + slot
private def unpackCid (h s c : Nat) : Nat × Nat × Nat :=
  ((c / max 1 s) / 2 ^ h, (c / max 1 s) % 2 ^ h, c % max 1 s)
private theorem unpack_packCid (h s j idx slot : Nat) (hi : idx < 2 ^ h) (hs : slot < max 1 s) :
    unpackCid h s (packCid h s j idx slot) = (j, idx, slot) := by
  have d : ∀ a b M, 0 < M → b < M → (a * M + b) / M = a ∧ (a * M + b) % M = b := fun a b M hM hb =>
    ⟨by rw [Nat.mul_comm, Nat.mul_add_div hM, Nat.div_eq_of_lt hb, Nat.add_zero],
     by rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hb]⟩
  have p1 := d (j * 2 ^ h + idx) slot (max 1 s) (by omega) hs
  have p2 := d j idx (2 ^ h) Nat.one_le_two_pow hi
  simp only [unpackCid, packCid, p1.1, p1.2, p2.1, p2.2]
private theorem mbtSlots_le (s j : Nat) : mbtSlots s j ≤ max 1 s := by unfold mbtSlots; split_ifs <;> simp
private theorem mbtdCycleLen_pos (j idx : Nat) : 0 < mbtdCycleLen j idx := by unfold mbtdCycleLen; split_ifs <;> omega
private theorem mbt_dec_inj {h s : Nat} {u v : Fin (MBT h s).numV} (e : mbtDecode h s u = mbtDecode h s v) : u = v :=
  (mbtEnum h s).symm.injective (Subtype.ext e)
private theorem mbtd_dec_inj {h s : Nat} {u v : Fin (MBTd h s).numV} (e : mbtdDecode h s u = mbtdDecode h s v) :
    u = v := (mbtdEnum h s).symm.injective (Subtype.ext e)
private theorem mbt_ucyc_odd {j idx : Nat} (hev : j % 2 = 0) : 3 ≤ mbtUCycleLen j idx ∧ mbtUCycleLen j idx % 2 = 1 :=
  by unfold mbtUCycleLen; simp [hev]; exact repairedCycleLen_odd_ge3 j hev (decide (idx % 2 = 1))
private theorem mbt_mem_core {h s : Nat} (j idx slot : Nat) (hj : j < 2 * h + 1) (hi : idx < atLayerSize j)
    (hs : slot < mbtSlots s j) : (j, idx, slot, 1) ∈ mbtVertList h s := (mem_mbtVertList_iff ..).mpr ⟨hj, hi, hs, by
  by_cases hev : j % 2 = 0; · have := (mbt_ucyc_odd (j := j) (idx := idx) hev).1; simp [hev]; omega
  · simp [hev]⟩
private theorem mbt_mem_even {h s : Nat} (j idx slot pos : Nat) (hj : j < 2 * h + 1) (hev : j % 2 = 0)
    (hi : idx < atLayerSize j) (hs : slot < mbtSlots s j) (hp : pos < mbtUCycleLen j idx + 1) :
    (j, idx, slot, pos) ∈ mbtVertList h s := (mem_mbtVertList_iff ..).mpr ⟨hj, hi, hs, by simp [hev, hp]⟩
private theorem mbtd_mem {h s : Nat} (j idx slot p : Nat) (hj : j < 2 * h + 1) (hi : idx < atLayerSize j)
    (hs : slot < mbtSlots s j) (hp : p < mbtdCycleLen j idx) : (j, idx, slot, p) ∈ mbtdVertList h s :=
  (mem_mbtdVertList_iff ..).mpr ⟨hj, hi, hs, hp⟩
private theorem dec_mbt {h s : Nat} (x : Fin (MBT h s).numV) : let d := mbtDecode h s x
    d.1 < 2 * h + 1 ∧ d.2.1 < atLayerSize d.1 ∧ d.2.2.1 < mbtSlots s d.1 ∧
    (if d.1 % 2 = 0 then d.2.2.2 < mbtUCycleLen d.1 d.2.1 + 1 else d.2.2.2 = 1) :=
  (mem_mbtVertList_iff ..).mp (mbtDecode_mem h s x)
private theorem dec_mbtd {h s : Nat} (x : Fin (MBTd h s).numV) : let d := mbtdDecode h s x
    d.1 < 2 * h + 1 ∧ d.2.1 < atLayerSize d.1 ∧ d.2.2.1 < mbtSlots s d.1 ∧ d.2.2.2 < mbtdCycleLen d.1 d.2.1 :=
  (mem_mbtdVertList_iff ..).mp (mbtdDecode_mem h s x)
private theorem atLayerSize_even_succ {m idx b : Nat} (hi : idx < atLayerSize (2 * m)) (hb : b < 2) :
    2 * idx + b < atLayerSize (2 * m + 2) := by
  simp only [atLayerSize, Nat.mul_div_right _ (by omega : 0 < 2)] at hi
  simp only [atLayerSize, show (2 * m + 2) / 2 = m + 1 by omega, Nat.pow_succ]; omega
private theorem mbtVertex_ne {h j1 i1 p1 j2 i2 p2 : Nat} (hm1 : (j1, i1, 0, p1) ∈ mbtVertList h 1)
    (hm2 : (j2, i2, 0, p2) ∈ mbtVertList h 1) (hne : j1 ≠ j2 ∨ i1 ≠ i2 ∨ p1 ≠ p2) :
    mbtVertex h 1 j1 i1 0 p1 ≠ mbtVertex h 1 j2 i2 0 p2 := fun he => by
  have hd := congrArg (mbtDecode h 1) he; rw [mbtDecode_mbtVertex hm1, mbtDecode_mbtVertex hm2] at hd
  simp only [Prod.mk.injEq] at hd; rcases hne with h | h | h <;> omega
private theorem treeCoreAdjB_iff (c : Nat) (a b : Nat × Nat × Nat × Nat) :
    treeCoreAdjB c a b = true ↔ a.2.2.2 = c ∧ b.2.2.2 = c ∧ b.1 = a.1 + 1 ∧ ((a.1 % 2 = 0 ∧ b.2.1 = a.2.1) ∨
      (a.1 % 2 = 1 ∧ (b.2.1 = 2 * a.2.1 ∨ b.2.1 = 2 * a.2.1 + 1) ∧ b.2.2.1 = a.2.2.1)) := by
  simp only [treeCoreAdjB, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq]; tauto
private theorem mbtAdjB_iff (a b : Nat × Nat × Nat × Nat) : mbtAdjB a b = true ↔ treeCoreAdjB 1 a b = true ∨
    (a.1 % 2 = 0 ∧ a.1 = b.1 ∧ a.2.1 = b.2.1 ∧ a.2.2.1 = b.2.2.1 ∧ let L := mbtUCycleLen a.1 a.2.1
      (a.2.2.2 = 0 ∧ b.2.2.2 = L) ∨ (a.2.2.2 < L ∧ b.2.2.2 = (a.2.2.2 + 1) % L)) := by
  simp only [mbtAdjB, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq]; tauto
private theorem mbtdAdjB_iff (a b : Nat × Nat × Nat × Nat) : mbtdAdjB a b = true ↔ treeCoreAdjB 0 a b = true ∨
    (a.1 = b.1 ∧ a.2.1 = b.2.1 ∧ a.2.2.1 = b.2.2.1 ∧ b.2.2.2 = (a.2.2.2 + 1) % mbtdCycleLen a.1 a.2.1) := by
  simp only [mbtdAdjB, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq]; tauto
private theorem mbt_noncore_adj {h s j idx slot p : Nat} (hj : j < 2 * h + 1) (hev : j % 2 = 0)
    (hi : idx < atLayerSize j) (hs : slot < mbtSlots s j) (hp1 : p ≠ 1) (hpL : p < mbtUCycleLen j idx + 1)
    {w : Fin (MBT h s).numV} (hadj : (MBT h s).adj (mbtVertex h s j idx slot p) w = true) :
    let L := mbtUCycleLen j idx; let q := (mbtDecode h s w).2.2.2
    w = mbtVertex h s j idx slot q ∧ ((p = 0 ∧ q = L) ∨ (p < L ∧ q = (p + 1) % L) ∨
      (q = 0 ∧ p = L) ∨ (q < L ∧ (q + 1) % L = p)) := by
  rw [MBT_adj_iff, mbtDecode_mbtVertex (mbt_mem_even j idx slot p hj hev hi hs hpL)] at hadj
  have hL3 := (mbt_ucyc_odd (j := j) (idx := idx) hev).1; set dw := mbtDecode h s w
  rcases hadj with ha | ha <;> rcases (mbtAdjB_iff _ _).mp ha with hc | ⟨_, h1, h2, h3, hc⟩
  · exact absurd ((treeCoreAdjB_iff 1 _ _).mp hc).1 hp1
  · dsimp only at h1 h2 h3 hc
    have hlt : dw.2.2.2 < mbtUCycleLen j idx + 1 := by
      rcases hc with ⟨_, hl⟩ | ⟨_, hm⟩; rw [hl]; omega; rw [hm]; exact Nat.lt_succ_of_lt (Nat.mod_lt _ (by omega))
    exact ⟨mbt_dec_inj (by
        rw [mbtDecode_mbtVertex (mbt_mem_even j idx slot _ hj hev hi hs hlt)]
        exact Prod.ext h1.symm (Prod.ext h2.symm (Prod.ext h3.symm rfl))),
      hc.elim Or.inl (fun hb => Or.inr (Or.inl hb))⟩
  · exact absurd ((treeCoreAdjB_iff 1 _ _).mp hc).2.1 hp1
  · dsimp only at h1 h2 h3 hc; have hLe : mbtUCycleLen dw.1 dw.2.1 = mbtUCycleLen j idx := by rw [h1, h2]
    have hlt : dw.2.2.2 < mbtUCycleLen j idx + 1 := by rcases hc with ⟨_, _⟩ | ⟨_, _⟩; omega; rw [← hLe]; omega
    refine ⟨mbt_dec_inj (by
      rw [mbtDecode_mbtVertex (mbt_mem_even j idx slot _ hj hev hi hs hlt)]
      exact Prod.ext h1 (Prod.ext h2 (Prod.ext h3 rfl))), ?_⟩
    rcases hc with ⟨hw0, hpl⟩ | ⟨hlt', hm⟩
    · exact Or.inr (Or.inr (Or.inl ⟨hw0, hLe ▸ hpl⟩))
    · rw [hLe] at hlt' hm; exact Or.inr (Or.inr (Or.inr ⟨hlt', hm.symm⟩))
private theorem mbt_cinfo {h s cid len pos : Nat} {x : Fin (MBT h s).numV}
    (hx : (if (mbtDecode h s x).2.2.2 = 1 then none else some (packCid h s (mbtDecode h s x).1
      (mbtDecode h s x).2.1 (mbtDecode h s x).2.2.1, mbtUCycleLen (mbtDecode h s x).1 (mbtDecode h s x).2.1,
      (mbtDecode h s x).2.2.2)) = some (cid, len, pos)) : let dx := mbtDecode h s x
    dx.1 < 2 * h + 1 ∧ dx.1 % 2 = 0 ∧ dx.2.1 < atLayerSize dx.1 ∧ dx.2.2.1 < mbtSlots s dx.1 ∧
    pos ≠ 1 ∧ pos = dx.2.2.2 ∧ pos < len + 1 ∧ len = mbtUCycleLen dx.1 dx.2.1 ∧ 3 ≤ len ∧ len % 2 = 1 ∧
    unpackCid h s cid = (dx.1, dx.2.1, dx.2.2.1) ∧ cid = packCid h s dx.1 dx.2.1 dx.2.2.1 := by
  obtain ⟨hjx, hix, hsx, hpx⟩ := dec_mbt x
  by_cases hd1 : (mbtDecode h s x).2.2.2 = 1; simp [hd1] at hx
  simp only [hd1, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hx; rcases hx with ⟨rfl, rfl, rfl⟩
  have hev : (mbtDecode h s x).1 % 2 = 0 := by by_contra ho; simp [ho] at hpx; exact hd1 hpx
  have hL := mbt_ucyc_odd (j := (mbtDecode h s x).1) (idx := (mbtDecode h s x).2.1) hev
  exact ⟨hjx, hev, hix, hsx, hd1, rfl, by simp [hev] at hpx; omega, rfl, hL.1, hL.2,
    unpack_packCid h s _ _ _ (lt_of_lt_of_le hix (Nat.pow_le_pow_right (by omega) (by omega)))
      (lt_of_lt_of_le hsx (mbtSlots_le s _)), rfl⟩
private theorem mbt_cinfo_ex {h s cid len : Nat}
    (hex : ∃ x : Fin (MBT h s).numV, (if (mbtDecode h s x).2.2.2 = 1 then none else some (packCid h s
      (mbtDecode h s x).1 (mbtDecode h s x).2.1 (mbtDecode h s x).2.2.1,
      mbtUCycleLen (mbtDecode h s x).1 (mbtDecode h s x).2.1, (mbtDecode h s x).2.2.2)) = some (cid, len, 0)) :
    let t := unpackCid h s cid
    t.1 < 2 * h + 1 ∧ t.1 % 2 = 0 ∧ t.2.1 < atLayerSize t.1 ∧ t.2.2 < mbtSlots s t.1 ∧
    len = mbtUCycleLen t.1 t.2.1 ∧ 3 ≤ len ∧ cid = packCid h s t.1 t.2.1 t.2.2 := by
  obtain ⟨x, hx⟩ := hex; obtain ⟨hj, hev, hi, hs, _, _, _, hle, hL3, _, hup, hce⟩ := mbt_cinfo hx
  rw [hup]; exact ⟨hj, hev, hi, hs, hle, hL3, hce⟩
/-- `BipartiteSpikedSpec` instance on repaired `MBT h s`. -/
def mbtSpec (h s : Nat) : BipartiteSpikedSpec (MBT h s) where
  color u := (mbtDecode h s u).1 % 2 == 0; isCore u := (mbtDecode h s u).2.2.2 == 1
  cycleInfo u := let d := mbtDecode h s u
    if d.2.2.2 = 1 then none else some (packCid h s d.1 d.2.1 d.2.2.1, mbtUCycleLen d.1 d.2.1, d.2.2.2)
  attachVert cid := let t := unpackCid h s cid; mbtVertex h s t.1 t.2.1 t.2.2 1
  cycleVert cid pos := let t := unpackCid h s cid; mbtVertex h s t.1 t.2.1 t.2.2 pos
  core_bipartite u v hu hv hadj := by
    have hnot : ∀ a b : Nat × Nat × Nat × Nat, a.2.2.2 = 1 → b.2.2.2 = 1 →
        mbtAdjB a b = true → a.1 % 2 ≠ b.1 % 2 := fun a b ha1 hb1 hab => by
      rcases (mbtAdjB_iff a b).mp hab with hc | ⟨hev, _, _, _, hc⟩
      · have := ((treeCoreAdjB_iff 1 a b).mp hc).2.2.1; omega
      · have hL3 := (mbt_ucyc_odd (j := a.1) (idx := a.2.1) hev).1; dsimp only at hc
        rcases hc with ⟨h0, _⟩ | ⟨_, hm⟩; rw [ha1] at h0; cases h0
        rw [ha1, hb1, Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le (by decide : 2 < 3) hL3)] at hm; omega
    intro heq
    have hm : (mbtDecode h s u).1 % 2 = (mbtDecode h s v).1 % 2 := by
      by_cases hx : (mbtDecode h s u).1 % 2 = 0 <;> simp_all
    rcases (MBT_adj_iff ..).mp hadj with h1 | h2 <;>
      [exact hnot _ _ (by simpa using hu) (by simpa using hv) h1 hm;
       exact hnot _ _ (by simpa using hv) (by simpa using hu) h2 hm.symm]
  nonCore_exists x hx := ⟨packCid h s (mbtDecode h s x).1 (mbtDecode h s x).2.1 (mbtDecode h s x).2.2.1,
    mbtUCycleLen (mbtDecode h s x).1 (mbtDecode h s x).2.1, (mbtDecode h s x).2.2.2,
    by simp [show (mbtDecode h s x).2.2.2 ≠ 1 by simpa using hx]⟩
  nonCore_spec x cid len pos hci := by
    obtain ⟨hj, hev, hi, hs, hp1, hpe, hpl, hle, hL3, hLo, hup, _⟩ := mbt_cinfo hci
    have hx_e : mbtVertex h s (mbtDecode h s x).1 (mbtDecode h s x).2.1 (mbtDecode h s x).2.2.1 pos = x :=
      hpe ▸ mbt_dec_inj (mbtDecode_mbtVertex (mbtDecode_mem h s x))
    have hm1 : ∀ w, (MBT h s).adj x w = true → let q := (mbtDecode h s w).2.2.2
        w = mbtVertex h s (unpackCid h s cid).1 (unpackCid h s cid).2.1 (unpackCid h s cid).2.2 q ∧
        ((pos = 0 ∧ q = len) ∨ (pos < len ∧ q = (pos + 1) % len) ∨
          (q = 0 ∧ pos = len) ∨ (q < len ∧ (q + 1) % len = pos)) := fun w ha => by
      simpa [hup, ← hpe, ← hle] using mbt_noncore_adj hj hev hi hs (hpe ▸ hp1)
        (hpe ▸ (hle ▸ hpl : pos < mbtUCycleLen _ _ + 1)) (hx_e.symm ▸ ha)
    refine ⟨by simpa [← hpe] using hp1, hL3, hLo, hp1, by omega, by rw [hup]; exact hx_e.symm, ?_, ?_, ?_⟩
    · intro hl w ha; obtain ⟨hw, hc⟩ := hm1 w ha; rw [hw]
      rcases hc with ⟨_, _⟩ | ⟨_, _⟩ | ⟨hq0, _⟩ | ⟨_, hm⟩ <;> [omega; omega; exact hq0 ▸ rfl;
        exact absurd (hm ▸ Nat.mod_lt _ (by omega) : pos < len) (by omega)]
    · intro h0 w ha; obtain ⟨hw, hc⟩ := hm1 w ha; rw [hw]
      rcases hc with ⟨_, hqL⟩ | ⟨_, hm⟩ | ⟨_, _⟩ | ⟨_, hm⟩
      · exact Or.inr (Or.inr (by rw [hqL]))
      · exact Or.inl (by rw [h0, Nat.mod_eq_of_lt (by omega)] at hm; exact hm ▸ rfl)
      · omega
      · exact Or.inr (Or.inl (by rw [h0] at hm; congr 1; by_contra hn; rw [Nat.mod_eq_of_lt (by omega)] at hm; omega))
    · intro hp2 hlt w ha; obtain ⟨hw, hc⟩ := hm1 w ha; rw [hw]
      rcases hc with ⟨_, _⟩ | ⟨_, hm⟩ | ⟨_, _⟩ | ⟨_, hm⟩ <;> try (exfalso; omega)
      · right; rw [hm]; split_ifs with hnx <;>
          [rw [hnx, Nat.mod_self]; rw [Nat.mod_eq_of_lt (Nat.lt_of_le_of_ne (by omega) hnx)]]
      · left; by_cases hql : (mbtDecode h s w).2.2.2 + 1 < len
        · rw [Nat.mod_eq_of_lt hql] at hm; split_ifs <;> congr 1 <;> omega
        · have : (mbtDecode h s w).2.2.2 + 1 = len := by omega
          rw [this, Nat.mod_self] at hm; omega
  cycleVert_one _ := rfl
  attachVert_core cid := by
    dsimp only; set t := unpackCid h s cid
    by_cases hv : (t.1, t.2.1, t.2.2, 1) ∈ mbtVertList h s <;> simp [mbtDecode, mbtVertex, hv]
  cycleVert_zero cid len pos x hci := by
    obtain ⟨hj, hev, hi, hs, _, _, _, hle, hL3, _, _, hce⟩ := mbt_cinfo hci
    exact ⟨mbtVertex h s _ _ _ 0,
      by rw [mbtDecode_mbtVertex (mbt_mem_even _ _ _ 0 hj hev hi hs (by omega))]; simp [hce, hle]⟩
  cycleVert_inj cid len p1 p2 hp1 hp2 hex heq := by
    obtain ⟨hj, hev, hi, hs, hle, _, _⟩ := mbt_cinfo_ex hex; have hdec := congrArg (mbtDecode h s) heq
    rw [mbtDecode_mbtVertex (mbt_mem_even _ _ _ p1 hj hev hi hs (by omega)),
      mbtDecode_mbtVertex (mbt_mem_even _ _ _ p2 hj hev hi hs (by omega))] at hdec
    exact (Prod.ext_iff.mp (Prod.ext_iff.mp (Prod.ext_iff.mp hdec).2).2).2
  cycleVert_info cid len p hex hp1 hple := by
    obtain ⟨hj, hev, hi, hs, hle, _, hce⟩ := mbt_cinfo_ex hex; dsimp only
    rw [mbtDecode_mbtVertex (mbt_mem_even _ _ _ p hj hev hi hs (by omega))]; simp [hp1, ← hle, ← hce]
  cycle_adj_iff cid len hex p1 p2 hp1 hp2 := by
    obtain ⟨hj, hev, hi, hs, hle, _, _⟩ := mbt_cinfo_ex hex; dsimp only
    rw [MBT_adj_iff, mbtDecode_mbtVertex (mbt_mem_even _ _ _ p1 hj hev hi hs (by omega)),
      mbtDecode_mbtVertex (mbt_mem_even _ _ _ p2 hj hev hi hs (by omega)), mbtAdjB_iff, mbtAdjB_iff]
    simp only [treeCoreAdjB_iff, hev, ← hle, true_and, and_self]; constructor
    · rintro (hc | hc)
      · rcases hc with ⟨_, _, _, _⟩ | (⟨_, _⟩ | ⟨_, hm'⟩) <;> [omega; omega; exact Or.inl hm'.symm]
      · rcases hc with ⟨_, _, _, _⟩ | (⟨_, _⟩ | ⟨_, hm'⟩) <;> [omega; omega; exact Or.inr hm'.symm]
    · rintro (h | h) <;> [exact Or.inl (Or.inr (Or.inr ⟨hp1, h.symm⟩)); exact Or.inr (Or.inr (Or.inr ⟨hp2, h.symm⟩))]
/-- Slot tree of remaining height `r`: each internal node chooses an odd-layer slot in `Fin W`. -/
inductive SlotTree (W : Nat) : Nat → Type where
  | leaf : SlotTree W 0 | node {r : Nat} (slot : Fin W) (left right : SlotTree W r) : SlotTree W (r + 1)
  deriving DecidableEq
/-- Exhaustive duplicate-free list of all `SlotTree W r` instances. -/
def allSlotTrees (W : Nat) : (r : Nat) → List (SlotTree W r)
  | 0 => [.leaf] | r + 1 => (List.finRange W).flatMap fun sl => (allSlotTrees W r).flatMap fun l =>
      (allSlotTrees W r).map fun rt => .node sl l rt
/-- Every `SlotTree W r` appears uniquely in `allSlotTrees W r`. -/
theorem mem_and_nodup_allSlotTrees (W r : Nat) :
    (∀ tr : SlotTree W r, tr ∈ allSlotTrees W r) ∧ (allSlotTrees W r).Nodup := by
  induction r with | zero => exact ⟨fun | .leaf => by simp [allSlotTrees], by simp [allSlotTrees]⟩ | succ r ih =>
    unfold allSlotTrees; refine ⟨fun | .node sl l rt => ?_, ?_⟩
    · simp only [List.mem_flatMap, List.mem_map]; exact ⟨sl, List.mem_finRange sl, l, ih.1 l, rt, ih.1 rt, rfl⟩
    · refine List.nodup_flatMap.mpr ⟨fun _ _ => List.nodup_flatMap.mpr ⟨fun _ _ => ih.2.map fun _ _ h => by
        injection h, ih.2.pairwise_of_forall_ne fun _ _ _ _ hn => List.disjoint_left.mpr fun _ h1 h2 => by
        simp only [List.mem_map] at h1 h2; obtain ⟨_, _, rfl⟩ := h1; obtain ⟨_, _, h2⟩ := h2
        injection h2 with _ _ e; exact hn e.symm⟩, (List.nodup_finRange W).pairwise_of_forall_ne fun _ _ _ _ hn =>
        List.disjoint_left.mpr fun _ h1 h2 => by
          simp only [List.mem_flatMap, List.mem_map] at h1 h2; obtain ⟨_, _, _, _, rfl⟩ := h1
          obtain ⟨_, _, _, _, h2⟩ := h2; injection h2 with _ e; exact hn e.symm⟩
/-- Slot chosen by `tr : SlotTree W h` at `(j, idx)` given initial even slot `s_prev` (`0` at root). -/
def slotOf {W : Nat} : ∀ {r : Nat}, SlotTree W r → Nat → Nat → Nat → Nat
  | 0, .leaf, s_prev, j, _ => if j = 0 then s_prev else 0
  | _, .node sl left right, s_prev, j, idx => if j = 0 then s_prev else if j = 1 then sl.1
      else if idx < 2 ^ ((j - 2) / 2) then slotOf left sl.1 (j - 2) idx
      else slotOf right sl.1 (j - 2) (idx - 2 ^ ((j - 2) / 2))
/-- For `1 ≤ W`, `slotOf tr s_prev j idx < W` whenever `s_prev < W`. -/
theorem slotOf_lt {W r : Nat} (tr : SlotTree W r) {s_prev j idx : Nat} (hs : s_prev < W) :
    slotOf tr s_prev j idx < W := by
  induction tr generalizing s_prev j idx with
  | leaf => simp only [slotOf]; split_ifs <;> omega
  | node sl _ _ ihL ihR =>
    simp only [slotOf]; split_ifs <;> first | exact hs | exact sl.isLt | exact ihL sl.isLt | exact ihR sl.isLt
/-- Distinct `SlotTree`s produce distinct slot functions on `j < 2 * r + 1, idx < atLayerSize j`. -/
theorem slotOf_inj {W r : Nat} (t1 t2 : SlotTree W r) (s_prev : Nat)
    (heq : ∀ j < 2 * r + 1, ∀ idx < atLayerSize j, slotOf t1 s_prev j idx = slotOf t2 s_prev j idx) : t1 = t2 := by
  induction r generalizing s_prev with | zero => cases t1; cases t2; rfl | succ r ih =>
    cases t1 with | node s1 l1 r1 => cases t2 with | node s2 l2 r2 =>
    obtain rfl : s1 = s2 := Fin.ext (by simpa [slotOf] using heq 1 (by omega) 0 (by simp [atLayerSize]))
    have hsz : ∀ j, atLayerSize (j + 2) = 2 * 2 ^ (j / 2) := fun j => by
      simp only [atLayerSize, show (j + 2) / 2 = j / 2 + 1 by omega, Nat.pow_succ]; ring
    rw [ih l1 l2 s1.1 fun j hj idx hi => by
      simpa [slotOf, (show idx < 2 ^ (j / 2) from hi)] using
        heq (j + 2) (by omega) idx (by rw [hsz]; simp only [atLayerSize] at hi; omega),
      ih r1 r2 s1.1 fun j hj idx hi => by
      simpa [slotOf, (show ¬ (2 ^ (j / 2) + idx < 2 ^ (j / 2)) by omega), Nat.add_sub_cancel_left] using
        heq (j + 2) (by omega) (2 ^ (j / 2) + idx) (by rw [hsz]; simp only [atLayerSize] at hi; omega)]
private theorem buildSlotTree {h s : Nat} (inv mid : Nat → Nat → Nat → Prop)
    (hstep : ∀ m idx sp, m < h → idx < atLayerSize (2 * m) → sp < mbtSlots s (2 * m) → inv m idx sp →
      ∃ sc < max 1 s, sc < mbtSlots s (2 * m + 2) ∧ mid m idx sc ∧
        inv (m + 1) (2 * idx) sc ∧ inv (m + 1) (2 * idx + 1) sc) (hroot : inv 0 0 0) :
    ∃ tr : SlotTree (max 1 s) h, ∀ j < 2 * h + 1, ∀ idx < atLayerSize j,
      if j % 2 = 0 then inv (j / 2) idx (slotOf tr 0 j idx) else mid (j / 2) idx (slotOf tr 0 j idx) := by
  have hgen : ∀ r m idx sp, m + r = h → idx < atLayerSize (2 * m) → sp < mbtSlots s (2 * m) → inv m idx sp →
      ∃ tr : SlotTree (max 1 s) r, ∀ k < 2 * r + 1, ∀ off < atLayerSize k,
        if k % 2 = 0 then inv ((2 * m + k) / 2) (idx * 2 ^ (k / 2) + off) (slotOf tr sp k off)
        else mid ((2 * m + k) / 2) (idx * 2 ^ (k / 2) + off) (slotOf tr sp k off) := by
    intro r; induction r with
    | zero =>
        intro m idx sp _ _ _ hi; refine ⟨.leaf, fun k hk off hoff => ?_⟩; obtain rfl : k = 0 := by omega
        obtain rfl : off = 0 := Nat.lt_one_iff.mp (by simpa [atLayerSize] using hoff)
        simpa [slotOf, Nat.pow_zero, show (2 * m + 0) / 2 = m by omega] using hi
    | succ r ih =>
        intro m idx sp hmr hi hsp hinv
        obtain ⟨sc, hsc_lt, hsc_m, hmid, hi0, hi1⟩ := hstep m idx sp (by omega) hi hsp hinv
        obtain ⟨tL, htL⟩ := ih (m + 1) (2 * idx) sc (by omega) (atLayerSize_even_succ hi (by omega : 0 < 2)) hsc_m hi0
        obtain ⟨tR, htR⟩ := ih (m + 1) (2 * idx + 1) sc (by omega)
          (atLayerSize_even_succ hi (by omega : 1 < 2)) hsc_m hi1
        refine ⟨.node ⟨sc, hsc_lt⟩ tL tR, fun k hk off hoff => ?_⟩; rcases k with _ | _ | k'
        · obtain rfl : off = 0 := Nat.lt_one_iff.mp (by simpa [atLayerSize] using hoff)
          simpa [slotOf, Nat.pow_zero, show (2 * m + 0) / 2 = m by omega] using hinv
        · obtain rfl : off = 0 := Nat.lt_one_iff.mp (by simpa [atLayerSize] using hoff)
          simpa [slotOf, show (2 * m + 1) / 2 = m by omega] using hmid
        · have hsub : off < atLayerSize (k' + 2) := hoff; simp only [atLayerSize] at hsub
          have hpow : 2 ^ ((k' + 2) / 2) = 2 * 2 ^ (k' / 2) := by
            rw [show (k' + 2) / 2 = k' / 2 + 1 by omega, Nat.pow_succ']
          by_cases hleft : off < 2 ^ (k' / 2)
          · simpa [slotOf, hleft, show (k' + 2) % 2 = k' % 2 by omega, show 2 * m + (k' + 2) = 2 * (m + 1) + k' by
              omega, show idx * 2 ^ ((k' + 2) / 2) + off = 2 * idx * 2 ^ (k' / 2) + off by rw [hpow]; ring] using
              htL k' (by omega) off (by simpa [atLayerSize] using hleft)
          · have heq_ii : idx * 2 ^ ((k' + 2) / 2) + off = (2 * idx + 1) * 2 ^ (k' / 2) + (off - 2 ^ (k' / 2)) := by
              rw [hpow]; nth_rw 1 [← Nat.sub_add_cancel (Nat.le_of_not_lt hleft)]; ring
            simpa [slotOf, hleft, show (k' + 2) % 2 = k' % 2 by omega,
              show 2 * m + (k' + 2) = 2 * (m + 1) + k' by omega, heq_ii] using
              htR k' (by omega) (off - 2 ^ (k' / 2)) (by simp only [atLayerSize]; rw [hpow] at hsub; omega)
  obtain ⟨tr, htr⟩ := hgen h 0 0 0 (Nat.zero_add h) (by simp [atLayerSize]) (by simp [mbtSlots]) hroot
  exact ⟨tr, fun j hj idx hi => by simpa [atLayerSize] using htr j hj idx hi⟩
private theorem mbt_core_edges {h s : Nat} :
    (∀ j < 2 * h, j % 2 = 0 → ∀ idx < atLayerSize j, ∀ sp < mbtSlots s j, ∀ sc < mbtSlots s (j + 1),
      (MBT h s).adj (mbtVertex h s j idx sp 1) (mbtVertex h s (j + 1) idx sc 1) = true) ∧
    (∀ j < 2 * h, j % 2 = 1 → ∀ idx < atLayerSize j, ∀ sc < mbtSlots s j, ∀ b < 2,
      (MBT h s).adj (mbtVertex h s j idx sc 1) (mbtVertex h s (j + 1) (2 * idx + b) sc 1) = true) := by
  refine ⟨fun j hj hev idx hi sp hsp sc hsc => ?_, fun j hj hodd idx hi sc hsc b hb => ?_⟩
  · rw [MBT_adj_iff, mbtDecode_mbtVertex (mbt_mem_core j idx sp (by omega) hi hsp),
      mbtDecode_mbtVertex (mbt_mem_core (j + 1) idx sc (by omega)
        (by simpa [atLayerSize, show (j + 1) / 2 = j / 2 by omega] using hi) hsc), mbtAdjB_iff]
    left; left; simp [treeCoreAdjB_iff, hev]
  · have hsc2 : sc < mbtSlots s (j + 1) := by simp [mbtSlots, show j ≠ 0 by omega] at hsc; simp [mbtSlots, hsc]
    rw [MBT_adj_iff, mbtDecode_mbtVertex (mbt_mem_core j idx sc (by omega) hi hsc), mbtDecode_mbtVertex
      (mbt_mem_core (j + 1) (2 * idx + b) sc (by omega)
        (by simp only [atLayerSize] at hi ⊢; rw [show (j + 1) / 2 = j / 2 + 1 by omega, Nat.pow_succ]; omega)
        hsc2), mbtAdjB_iff]
    left; left; simp [treeCoreAdjB_iff, hodd]; omega
private theorem step_even_odd_even {h s m idx sp : Nat} (hm : m < h) (hi : idx < atLayerSize (2 * m))
    (hsp : sp < mbtSlots s (2 * m)) (v : Fin (MBT h s).numV)
    (hv1 : (MBT h s).adj (mbtVertex h s (2 * m) idx sp 1) v = true) {d20i d20s d21i d21s : Nat}
    (hv20 : (MBT h s).adj v (mbtVertex h s (2 * m + 2) d20i d20s 1) = true)
    (hv21 : (MBT h s).adj v (mbtVertex h s (2 * m + 2) d21i d21s 1) = true)
    (hi20 : d20i < atLayerSize (2 * m + 2)) (hs20 : d20s < mbtSlots s (2 * m + 2))
    (hi21 : d21i < atLayerSize (2 * m + 2)) (hs21 : d21s < mbtSlots s (2 * m + 2))
    (hb0 : d20i % 2 = 0) (hb1 : d21i % 2 = 1) : ∃ sc < max 1 s,
    v = mbtVertex h s (2 * m + 1) idx sc 1 ∧ d20i = 2 * idx ∧ d21i = 2 * idx + 1 ∧ d20s = sc ∧ d21s = sc := by
  obtain ⟨_, _, hsv, hpv⟩ := dec_mbt v
  have hd_step : ∀ a b : Nat × Nat × Nat × Nat, mbtAdjB a b = true ∨ mbtAdjB b a = true →
      (b.1 = a.1 + 1 ∨ a.1 = b.1 + 1 ∨ (a.1 % 2 = 0 ∧ a.1 = b.1)) := fun a b hab => by
    rcases hab with h | h <;> rcases (mbtAdjB_iff _ _).mp h with hc | hc <;>
      [exact Or.inl ((treeCoreAdjB_iff 1 _ _).mp hc).2.2.1; exact Or.inr (Or.inr ⟨hc.1, hc.2.1⟩);
       exact Or.inr (Or.inl ((treeCoreAdjB_iff 1 _ _).mp hc).2.2.1); exact Or.inr (Or.inr ⟨hc.2.1 ▸ hc.1, hc.2.1.symm⟩)]
  rw [MBT_adj_iff, mbtDecode_mbtVertex (mbt_mem_core (2 * m) idx sp (by omega) hi hsp)] at hv1
  rw [MBT_adj_iff, mbtDecode_mbtVertex (mbt_mem_core (2 * m + 2) d20i d20s (by omega) hi20 hs20)] at hv20
  rw [MBT_adj_iff, mbtDecode_mbtVertex (mbt_mem_core (2 * m + 2) d21i d21s (by omega) hi21 hs21)] at hv21
  have hdv1 : (mbtDecode h s v).1 = 2 * m + 1 := by have h1 := hd_step _ _ hv1; have h2 := hd_step _ _ hv20; omega
  have hdv_pos : (mbtDecode h s v).2.2.2 = 1 := by simpa [show (mbtDecode h s v).1 % 2 ≠ 0 by omega] using hpv
  have ho_core : ∀ a b : Nat × Nat × Nat × Nat, a.1 = 2 * m + 1 → (mbtAdjB a b = true ∨ mbtAdjB b a = true) →
      treeCoreAdjB 1 a b = true ∨ treeCoreAdjB 1 b a = true := fun a b ha hab => by
    rcases hab with h | h <;> rcases (mbtAdjB_iff _ _).mp h with hc | hc <;>
      first | exact Or.inl hc | exact Or.inr hc | (exfalso; obtain ⟨h0, heq, _⟩ := hc; omega)
  have hdv_idx : (mbtDecode h s v).2.1 = idx := by
    rcases ho_core _ _ hdv1 (Or.elim hv1 Or.inr Or.inl) with hc | hc
    · have := ((treeCoreAdjB_iff 1 _ _).mp hc).2.2.1; omega
    · rcases ((treeCoreAdjB_iff 1 _ _).mp hc).2.2.2 with ⟨_, e⟩ | ⟨_, _⟩ <;> [exact e; omega]
  have hch : ∀ ci cs, (mbtAdjB (mbtDecode h s v) (2 * m + 2, ci, cs, 1) = true ∨
      mbtAdjB (2 * m + 2, ci, cs, 1) (mbtDecode h s v) = true) →
      (ci = 2 * idx ∨ ci = 2 * idx + 1) ∧ cs = (mbtDecode h s v).2.2.1 := fun ci cs hab => by
    rcases ho_core _ _ hdv1 hab with hc | hc
    · rcases ((treeCoreAdjB_iff 1 _ _).mp hc).2.2.2 with ⟨_, _⟩ | ⟨_, hb, hs⟩; omega
      exact ⟨by simpa [hdv_idx] using hb, hs⟩
    · have := ((treeCoreAdjB_iff 1 _ _).mp hc).2.2.1; omega
  have hc20 := hch d20i d20s hv20; have hc21 := hch d21i d21s hv21
  refine ⟨(mbtDecode h s v).2.2.1, lt_of_lt_of_le hsv (mbtSlots_le s _), mbt_dec_inj (by
    rw [mbtDecode_mbtVertex (by rw [← hdv1, ← hdv_idx, ← hdv_pos]; exact mbtDecode_mem h s v)]
    ext <;> first | exact hdv1 | exact hdv_idx | rfl | exact hdv_pos), by omega, by omega, hc20.2, hc21.2⟩
private theorem heven_rig_mbt {h s : Nat} (hh : 1 ≤ h) (φ : Fin (MAT h).numV → Fin (MBT h s).numV)
    (hinj : Function.Injective φ) (hadj_pres : ∀ u v, (MAT h).adj u v = true → (MBT h s).adj (φ u) (φ v) = true) :
    ∀ j < 2 * h + 1, j % 2 = 0 → ∀ idx < atLayerSize j, ∃ idx' < atLayerSize j, ∃ slot < mbtSlots s j,
      idx' % 2 = idx % 2 ∧ ∀ pos ≤ mbtUCycleLen j idx,
        φ (mbtVertex h 1 j idx 0 pos) = mbtVertex h s j idx' slot pos := by
  intro j hj hev idx hi; let L := mbtUCycleLen j idx; have hL := mbt_ucyc_odd (j := j) (idx := idx) hev
  let c : Fin (L + 1) → Fin (MAT h).numV := fun p => mbtVertex h 1 j idx 0 p.1
  have hm_c : ∀ p ≤ L, (j, idx, 0, p) ∈ mbtVertList h 1 := fun p hp =>
    mbt_mem_even j idx 0 p hj hev hi (by unfold mbtSlots; split_ifs <;> omega) (by omega)
  have hc_inj : Function.Injective (φ ∘ c) := fun a b hab => Fin.ext (by
    have hdec := congrArg (mbtDecode h 1) (hinj hab)
    rw [mbtDecode_mbtVertex (hm_c a.1 (by omega)), mbtDecode_mbtVertex (hm_c b.1 (by omega))] at hdec
    exact (Prod.ext_iff.mp (Prod.ext_iff.mp (Prod.ext_iff.mp hdec).2).2).2)
  have hcyc_e : (MAT h).adj (c ⟨0, by omega⟩) (c ⟨L, Nat.lt_succ_self L⟩) = true ∧
      ∀ i : Fin L, (MAT h).adj (c ⟨i.1, by omega⟩)
        (c ⟨(i.1 + 1) % L, Nat.lt_trans (Nat.mod_lt _ (by omega)) (Nat.lt_succ_self L)⟩) = true := by
    refine ⟨?_, fun i => ?_⟩
    · change (MBT h 1).adj (mbtVertex h 1 j idx 0 0) (mbtVertex h 1 j idx 0 L) = true
      rw [MBT_adj_iff, mbtDecode_mbtVertex (hm_c 0 (by omega)), mbtDecode_mbtVertex (hm_c L le_rfl), mbtAdjB_iff]
      exact Or.inl (Or.inr ⟨hev, rfl, rfl, rfl, Or.inl ⟨rfl, rfl⟩⟩)
    · change (MBT h 1).adj (mbtVertex h 1 j idx 0 i.1) (mbtVertex h 1 j idx 0 ((i.1 + 1) % L)) = true
      rw [MBT_adj_iff, mbtDecode_mbtVertex (hm_c i.1 (by omega)),
        mbtDecode_mbtVertex (hm_c ((i.1 + 1) % L) (Nat.le_of_lt (Nat.mod_lt _ (by omega)))), mbtAdjB_iff]
      exact Or.inl (Or.inr ⟨hev, rfl, rfl, rfl, Or.inr ⟨i.isLt, rfl⟩⟩)
  obtain ⟨w₀, hw₀_adj, z₀, hz₀_ne, hz₀_adj, hw₀_out⟩ : ∃ w₀, (MAT h).adj (c ⟨1, by omega⟩) w₀ = true ∧
      ∃ z₀, z₀ ≠ c ⟨1, by omega⟩ ∧ (MAT h).adj w₀ z₀ = true ∧ ∀ i : Fin (L + 1), w₀ ≠ c i := by
    by_cases hj0 : j = 0
    · subst hj0; obtain rfl : idx = 0 := by simp [atLayerSize] at hi; omega
      have hw1 := mbt_mem_core (h := h) (s := 1) 1 0 0 (by omega) (by simp [atLayerSize]) (by simp [mbtSlots])
      have h2m := mbt_mem_core (h := h) (s := 1) 2 0 0 (by omega) (by simp [atLayerSize]) (by simp [mbtSlots])
      exact ⟨mbtVertex h 1 1 0 0 1,
        mbt_core_edges.1 0 (by omega) rfl 0 hi 0 (by simp [mbtSlots]) 0 (by simp [mbtSlots]),
        mbtVertex h 1 2 0 0 1, mbtVertex_ne h2m (hm_c 1 (by omega)) (Or.inl (by omega)),
        mbt_core_edges.2 1 (by omega) rfl 0 (by simp [atLayerSize]) 0 (by simp [mbtSlots]) 0 (by omega),
        fun i => mbtVertex_ne hw1 (hm_c i.1 (by omega)) (Or.inl (by omega))⟩
    · have hj2 : 2 ≤ j := by omega
      let idxP := idx / 2; let sib := if idx % 2 = 0 then idx + 1 else idx - 1
      have hp2 : 2 ^ (j / 2) = 2 * 2 ^ (j / 2 - 1) := by
        conv_lhs => rw [← Nat.sub_add_cancel (by omega : 1 ≤ j / 2), Nat.pow_succ']
      have hidxP : idxP < atLayerSize (j - 1) := by
        simp only [atLayerSize, show (j - 1) / 2 = j / 2 - 1 by omega]
        have : idx < 2 ^ (j / 2) := hi; rw [hp2] at this; omega
      have hsib : sib < atLayerSize j := by
        have : atLayerSize j = 2 * 2 ^ (j / 2 - 1) := by simp [atLayerSize, hp2]
        rw [this] at hi ⊢; dsimp [sib]; split_ifs <;> omega
      have hmS : ∀ k, 0 < mbtSlots 1 k := fun k => by unfold mbtSlots; split_ifs <;> omega
      have hw1 := mbt_mem_core (h := h) (s := 1) (j - 1) idxP 0 (by omega) hidxP (hmS _)
      have hsb := mbt_mem_core (h := h) (s := 1) j sib 0 hj hsib (hmS _)
      refine ⟨mbtVertex h 1 (j - 1) idxP 0 1, ?_, mbtVertex h 1 j sib 0 1,
        mbtVertex_ne hsb (hm_c 1 (by omega)) (Or.inr (Or.inl (by dsimp [sib]; split_ifs <;> omega))), ?_,
        fun i => mbtVertex_ne hw1 (hm_c i.1 (by omega)) (Or.inl (by omega))⟩
      · change (MBT h 1).adj (mbtVertex h 1 j idx 0 1) (mbtVertex h 1 (j - 1) idxP 0 1) = true
        rw [UGraph.adj_symm, show idx = 2 * idxP + (if idx % 2 = 0 then 0 else 1) by dsimp [idxP]; split_ifs <;> omega]
        simpa [Nat.sub_add_cancel (by omega : 1 ≤ j)] using mbt_core_edges.2 (j - 1) (by omega) (by omega)
          idxP hidxP 0 (by simp [mbtSlots]) (if idx % 2 = 0 then 0 else 1) (by split_ifs <;> omega)
      · change (MBT h 1).adj (mbtVertex h 1 (j - 1) idxP 0 1) (mbtVertex h 1 j sib 0 1) = true
        rw [show sib = 2 * idxP + (if idx % 2 = 0 then 1 else 0) by dsimp [idxP, sib]; split_ifs <;> omega]
        simpa [Nat.sub_add_cancel (by omega : 1 ≤ j)] using mbt_core_edges.2 (j - 1) (by omega) (by omega)
          idxP hidxP 0 (by simp [mbtSlots]) (if idx % 2 = 0 then 1 else 0) (by split_ifs <;> omega)
  have hnot_leaf : ∀ cid len, (mbtSpec h s).cycleInfo (φ w₀) = some (cid, len, len) → False := fun cid len hci => by
    obtain ⟨_, _, _, _, _, _, hlf, _, _⟩ := (mbtSpec h s).nonCore_spec _ _ _ _ hci
    exact hz₀_ne (hinj ((hlf rfl _ (hadj_pres _ _ (by rw [UGraph.adj_symm]; exact hw₀_adj))).trans
      (hlf rfl _ (hadj_pres _ _ hz₀_adj)).symm).symm)
  obtain ⟨cid, ⟨x₀, hx₀⟩, _, _, hck, hpos⟩ := bipartite_spikedCycle_rigidity (mbtSpec h s) hL.1 hL.2 (φ ∘ c) hc_inj
    (fun i => hadj_pres _ _ (hcyc_e.2 i)) (hadj_pres _ _ hcyc_e.1) (φ w₀)
    (hadj_pres _ _ hw₀_adj) (fun i h' => hw₀_out i (hinj h')) hnot_leaf
  obtain ⟨_, hev', hi', hs', _, _, _, hLe, _, _, hup, _⟩ := mbt_cinfo hx₀
  have hrinj := repairedCycleLen_inj hev' hev (by simpa [mbtUCycleLen, hev', hev, L] using hLe.symm)
    (fun h0 => by rw [h0, atLayerSize] at hi'; simp [show (mbtDecode h s x₀).2.1 = 0 by omega])
    (fun h0 => by subst h0; simp [atLayerSize] at hi; simp [hi])
  refine ⟨(mbtDecode h s x₀).2.1, hrinj.1 ▸ hi', (mbtDecode h s x₀).2.2.1, hrinj.1 ▸ hs', ?_, fun pos hp => ?_⟩
  · by_cases h1 : (mbtDecode h s x₀).2.1 % 2 = 1 <;> by_cases h2 : idx % 2 = 1 <;>
      first | omega | exact absurd hrinj.2 (by simp [h1, h2])
  · rcases Nat.lt_or_eq_of_le hp with hlt | rfl <;>
      [exact (hpos ⟨pos, hlt⟩).trans (by simp [mbtSpec, hup, hrinj.1]);
       exact hck.trans (by simp [mbtSpec, hup, hrinj.1])]
/-- **Undirected Rigidity (`CLV18 Lemma 14`, `[CLV18-E1]`, `[CLV18-E8]`):**
For `1 ≤ h`, every injective homomorphism `φ : MAT h → MBT h s` pins every layer, branch
index, and cycle position identically, varying solely via a `SlotTree (max 1 s) h`. -/
theorem clv18_lemma14_ih_rigidity {h s : Nat} (hh : 1 ≤ h)
    (φ : Fin (MAT h).numV → Fin (MBT h s).numV) (hhom : isInjUGraphHomB (MAT h) (MBT h s) φ = true) :
    ∃ tr : SlotTree (max 1 s) h, ∀ j < 2 * h + 1, ∀ idx < atLayerSize j, ∀ pos,
      (j, idx, 0, pos) ∈ mbtVertList h 1 →
      φ (mbtVertex h 1 j idx 0 pos) = mbtVertex h s j idx (slotOf tr 0 j idx) pos := by
  have hmem := hhom; rw [isInjUGraphHomB, Bool.and_eq_true, isInjectiveFinB_eq_true_iff] at hmem
  obtain ⟨hghom, hinj⟩ := hmem
  have hadj_pres : ∀ u v, (MAT h).adj u v = true → (MBT h s).adj (φ u) (φ v) = true := fun u v huv => by
    rw [isUGraphHomB, List.all_eq_true] at hghom; rcases (UGraph.adj_eq_true_iff ..).mp huv with he | he
    · simpa [UGraph.adj_eq_true_iff] using hghom _ he
    · rw [UGraph.adj_symm]; simpa [UGraph.adj_eq_true_iff] using hghom _ he
  have hev_rig := heven_rig_mbt hh φ hinj hadj_pres
  let inv (m idx sp : Nat) : Prop :=
    ∀ pos ≤ mbtUCycleLen (2 * m) idx, φ (mbtVertex h 1 (2 * m) idx 0 pos) = mbtVertex h s (2 * m) idx sp pos
  let mid (m idx sc : Nat) : Prop := φ (mbtVertex h 1 (2 * m + 1) idx 0 1) = mbtVertex h s (2 * m + 1) idx sc 1
  obtain ⟨idx0, hi0, sl0, hsl0, _, hreq⟩ := hev_rig 0 (by omega) rfl 0 (by simp [atLayerSize])
  obtain rfl : idx0 = 0 := by simp [atLayerSize] at hi0; omega
  obtain rfl : sl0 = 0 := by simp [mbtSlots] at hsl0; omega
  obtain ⟨tr, htr⟩ := buildSlotTree (h := h) (s := s) inv mid (fun m idx sp hm hi hsp hinv => by
    have hx0 := atLayerSize_even_succ hi (by omega : 0 < 2); have hx1 := atLayerSize_even_succ hi (by omega : 1 < 2)
    obtain ⟨d20i, hi20, d20s, hs20, hb20, h20eq⟩ := hev_rig (2 * m + 2) (by omega) (by omega) (2 * idx) hx0
    obtain ⟨d21i, hi21, d21s, hs21, hb21, h21eq⟩ := hev_rig (2 * m + 2) (by omega) (by omega) (2 * idx + 1) hx1
    have ho1 : atLayerSize (2 * m) = atLayerSize (2 * m + 1) := by simp [atLayerSize, show (2 * m + 1) / 2 = m by omega]
    have hL : ∀ j' idx', j' % 2 = 0 → 1 ≤ mbtUCycleLen j' idx' := fun j' idx' hj' => by
      have := (mbt_ucyc_odd (j := j') (idx := idx') hj').1; omega
    obtain ⟨sc, hsc_lt, hv_eq, h20i, h21i, h20s, h21s⟩ := step_even_odd_even hm hi hsp
      (φ (mbtVertex h 1 (2 * m + 1) idx 0 1))
      (by rw [← hinv 1 (hL _ _ (by omega))]; exact hadj_pres _ _ (mbt_core_edges.1 (2 * m) (by omega) (by omega)
        idx hi 0 (by unfold mbtSlots; split_ifs <;> omega) 0 (by simp [mbtSlots])))
      (by rw [← h20eq 1 (hL _ _ (by omega))]; exact hadj_pres _ _ (mbt_core_edges.2 (2 * m + 1) (by omega) (by omega)
        idx (ho1 ▸ hi) 0 (by simp [mbtSlots]) 0 (by omega)))
      (by rw [← h21eq 1 (hL _ _ (by omega))]; exact hadj_pres _ _ (mbt_core_edges.2 (2 * m + 1) (by omega) (by omega)
        idx (ho1 ▸ hi) 0 (by simp [mbtSlots]) 1 (by omega)))
      hi20 hs20 hi21 hs21 (by omega) (by omega)
    rw [h20i, h20s] at h20eq; rw [h21i, h21s] at h21eq; rw [h20s] at hs20
    exact ⟨sc, hsc_lt, hs20, hv_eq, h20eq, h21eq⟩) hreq
  refine ⟨tr, fun j hj idx hi pos hpm => ?_⟩
  have htp := (mem_mbtVertList_iff ..).mp hpm; have hq := htr j hj idx hi
  by_cases hev : j % 2 = 0
  · simp [hev] at hq htp; dsimp only [inv] at hq; rw [show 2 * (j / 2) = j by omega] at hq; exact hq pos (by omega)
  · simp [hev] at hq; dsimp only [mid] at hq
    have hp1 : pos = 1 := by simpa [hev] using htp.2.2.2
    subst hp1; rw [show 2 * (j / 2) + 1 = j by omega] at hq; exact hq
private theorem mbtdCycleLen_step_ne (j idx₁ idx₂ : Nat) : mbtdCycleLen j idx₁ ≠ mbtdCycleLen (j + 1) idx₂ := by
  unfold mbtdCycleLen; by_cases hj0 : j = 0; · subst hj0; simp
  · by_cases hjm : j % 2 = 1 <;> [simp [hj0, hjm, show (j + 1) % 2 ≠ 1 by omega];
      simp [hj0, hjm, show (j + 1) % 2 = 1 by omega]] <;> split_ifs <;> decide
private theorem hcyc_pin_mbtd {h s : Nat} (φ : Fin (MATd h).numV → Fin (MBTd h s).numV)
    (hadj_pres : ∀ u v, (MATd h).adj u v = true → (MBTd h s).adj (φ u) (φ v) = true) :
    ∀ j idx, j < 2 * h + 1 → idx < atLayerSize j →
      ∃ j' idx' slot' p0', (j', idx', slot', p0') ∈ mbtdVertList h s ∧ mbtdCycleLen j' idx' = mbtdCycleLen j idx ∧
        ∀ p < mbtdCycleLen j idx,
          φ (mbtdVertex h 1 j idx 0 p) = mbtdVertex h s j' idx' slot' ((p0' + p) % mbtdCycleLen j idx) := by
  have hlen_eq : ∀ j1 i1 j2 i2, mbtdCycleLen j1 i1 ∣ mbtdCycleLen j2 i2 →
      mbtdCycleLen j1 i1 = mbtdCycleLen j2 i2 := fun j1 i1 j2 i2 hdvd => by
    unfold mbtdCycleLen at hdvd ⊢; split_ifs at hdvd ⊢ <;> first | rfl | exact absurd hdvd (by decide)
  intro j idx hj hi; let L := mbtdCycleLen j idx; have hLpos := mbtdCycleLen_pos j idx
  have hm := fun p hp => mbtd_mem (h := h) (s := 1) j idx 0 p hj hi (by unfold mbtSlots; split_ifs <;> omega) hp
  have hstep : ∀ p : Nat, (MBTd h s).adj (φ (mbtdVertex h 1 j idx 0 (p % L)))
      (φ (mbtdVertex h 1 j idx 0 ((p + 1) % L))) = true := fun p => hadj_pres _ _ (by
    change (MBTd h 1).adj (mbtdVertex h 1 j idx 0 (p % L)) (mbtdVertex h 1 j idx 0 ((p + 1) % L)) = true
    rw [MBTd_adj_iff, mbtdDecode_mbtdVertex (hm _ (Nat.mod_lt _ hLpos)),
      mbtdDecode_mbtdVertex (hm _ (Nat.mod_lt _ hLpos)), mbtdAdjB_iff]; right; simp [Nat.mod_add_mod])
  let fj (p : Nat) : Nat := (mbtdDecode h s (φ (mbtdVertex h 1 j idx 0 (p % L)))).1
  have hfj_step : ∀ p, fj p ≤ fj (p + 1) := fun p => by
    rcases (mbtdAdjB_iff _ _).mp ((MBTd_adj_iff h s _ _).mp (hstep p)) with hc | hcyc
    · have := ((treeCoreAdjB_iff 0 _ _).mp hc).2.2.1; dsimp [fj]; omega
    · dsimp [fj]; exact le_of_eq hcyc.1
  have hfj_mono : ∀ a b, a ≤ b → fj a ≤ fj b := fun a b hab => by
    induction b with | zero => rw [show a = 0 by omega] | succ b ih =>
      rcases Nat.lt_or_eq_of_le hab with _ | rfl; exact (ih (by omega)).trans (hfj_step b); rfl
  have hfj_const : ∀ p, fj p = fj 0 := fun p => by
    have heq0 : fj (p % L) = fj p := by dsimp [fj]; rw [Nat.mod_mod]
    have heqL : fj L = fj 0 := by simp [fj, Nat.mod_self]
    rw [← heq0]; exact Nat.le_antisymm ((hfj_mono _ L (Nat.le_of_lt (Nat.mod_lt _ hLpos))).trans (le_of_eq heqL))
      (hfj_mono 0 _ (Nat.zero_le _))
  set d0 := mbtdDecode h s (φ (mbtdVertex h 1 j idx 0 0))
  let L' := mbtdCycleLen d0.1 d0.2.1
  have hwalk : ∀ p : Nat, (mbtdDecode h s (φ (mbtdVertex h 1 j idx 0 (p % L)))).1 = d0.1 ∧
      (mbtdDecode h s (φ (mbtdVertex h 1 j idx 0 (p % L)))).2.1 = d0.2.1 ∧
      (mbtdDecode h s (φ (mbtdVertex h 1 j idx 0 (p % L)))).2.2.1 = d0.2.2.1 ∧
      (mbtdDecode h s (φ (mbtdVertex h 1 j idx 0 (p % L)))).2.2.2 = (d0.2.2.2 + p) % L' := fun p => by
    induction p with
    | zero => exact ⟨rfl, rfl, rfl, by
        rw [Nat.zero_mod, Nat.add_zero]; exact (Nat.mod_eq_of_lt (dec_mbtd _).2.2.2).symm⟩
    | succ p ih =>
        rcases (mbtdAdjB_iff _ _).mp ((MBTd_adj_iff h s _ _).mp (hstep p)) with hc | hcyc
        · exfalso; have := ((treeCoreAdjB_iff 0 _ _).mp hc).2.2.1
          have h1 := hfj_const p; have h2 := hfj_const (p + 1); dsimp [fj] at h1 h2; omega
        · refine ⟨hcyc.1.symm.trans ih.1, hcyc.2.1.symm.trans ih.2.1, hcyc.2.2.1.symm.trans ih.2.2.1, ?_⟩
          rw [hcyc.2.2.2, ih.1, ih.2.1, ih.2.2.2]; simp [L', Nat.mod_add_mod, Nat.add_assoc]
  have hwrap : d0.2.2.2 = (d0.2.2.2 + L) % L' := by
    have hw := (hwalk L).2.2.2
    rw [show mbtdVertex h 1 j idx 0 (L % L) = mbtdVertex h 1 j idx 0 0 by simp] at hw; exact hw
  have hLL' : L' = L := hlen_eq d0.1 d0.2.1 j idx (by
    have hmd := (Nat.modEq_iff_dvd' (Nat.le_add_right d0.2.2.2 L)).mp
      (show d0.2.2.2 ≡ d0.2.2.2 + L [MOD L'] by
        dsimp [Nat.ModEq]; rw [Nat.mod_eq_of_lt (dec_mbtd _).2.2.2]; exact hwrap)
    rwa [Nat.add_sub_cancel_left] at hmd)
  refine ⟨d0.1, d0.2.1, d0.2.2.1, d0.2.2.2, mbtdDecode_mem h s _, hLL', fun p hp => ?_⟩
  have hw := hwalk p; rw [Nat.mod_eq_of_lt hp, hLL'] at hw
  obtain ⟨ht1, ht2, ht3, _⟩ := dec_mbtd (φ (mbtdVertex h 1 j idx 0 0))
  have hpm' := mbtd_mem (h := h) (s := s) d0.1 d0.2.1 d0.2.2.1 ((d0.2.2.2 + p) % L) ht1 ht2 ht3
    (show (d0.2.2.2 + p) % L < L' by rw [hLL']; exact Nat.mod_lt _ hLpos)
  exact mbtd_dec_inj (by
    rw [mbtdDecode_mbtdVertex hpm']; ext <;> first | exact hw.1 | exact hw.2.1 | exact hw.2.2.1 | exact hw.2.2.2)
/-- **Directed Rigidity (`CLV18 Lemma 22`, `[CLV18-E7]`):**
For `1 ≤ h`, every directed homomorphism `φ : MATd h → MBTd h s` pins every layer, branch
index, and cycle position identically via a `SlotTree (max 1 s) h`, forcing `DH = IDH`. -/
theorem clv18_lemma22_dh_rigidity {h s : Nat} (hh : 1 ≤ h)
    (φ : Fin (MATd h).numV → Fin (MBTd h s).numV) (hhom : isDGraphHomB (MATd h) (MBTd h s) φ = true) :
    (∃ tr : SlotTree (max 1 s) h, ∀ j < 2 * h + 1, ∀ idx < atLayerSize j, ∀ pos,
      (j, idx, 0, pos) ∈ mbtdVertList h 1 →
      φ (mbtdVertex h 1 j idx 0 pos) = mbtdVertex h s j idx (slotOf tr 0 j idx) pos) ∧ Function.Injective φ := by
  have hadj_pres : ∀ u v, (MATd h).adj u v = true → (MBTd h s).adj (φ u) (φ v) = true := fun u v huv => by
    rw [isDGraphHomB, List.all_eq_true] at hhom
    simpa [DGraph.adj_eq_true_iff] using hhom (u, v) ((DGraph.adj_eq_true_iff ..).mp huv)
  have hcyc_pin := hcyc_pin_mbtd φ hadj_pres
  have hedge_pin : ∀ j idx j' idx' s' p0' bIdx, j < 2 * h → idx < atLayerSize j →
      (j', idx', s', p0') ∈ mbtdVertList h s → mbtdCycleLen j' idx' = mbtdCycleLen j idx →
      φ (mbtdVertex h 1 j idx 0 0) = mbtdVertex h s j' idx' s' p0' →
      (if j % 2 = 0 then bIdx = idx else bIdx = 2 * idx ∨ bIdx = 2 * idx + 1) → bIdx < atLayerSize (j + 1) →
      ∃ j'' idx'' s'', (j'', idx'', s'', 0) ∈ mbtdVertList h s ∧ mbtdCycleLen j'' idx'' = mbtdCycleLen (j + 1) bIdx ∧
        p0' = 0 ∧ j'' = j' + 1 ∧
        (if j' % 2 = 0 then idx'' = idx' else (idx'' = 2 * idx' ∨ idx'' = 2 * idx' + 1) ∧ s'' = s') ∧
        ∀ p < mbtdCycleLen (j + 1) bIdx, φ (mbtdVertex h 1 (j + 1) bIdx 0 p) = mbtdVertex h s j'' idx'' s'' p := by
    intro j idx j' idx' s' p0' bIdx hj hi hm' hLe hfeq hb hb_lt
    obtain ⟨j'', idx'', s'', p0'', hm'', hLe'', hfeq''⟩ := hcyc_pin (j + 1) bIdx (by omega) hb_lt
    have hm1 := mbtd_mem (h := h) (s := 1) j idx 0 0 (by omega) hi
      (by unfold mbtSlots; split_ifs <;> omega) (mbtdCycleLen_pos j idx)
    have hm2 := mbtd_mem (h := h) (s := 1) (j + 1) bIdx 0 0 (by omega) hb_lt
      (by unfold mbtSlots; split_ifs <;> omega) (mbtdCycleLen_pos _ _)
    have hed : (MBTd h s).adj (φ (mbtdVertex h 1 j idx 0 0)) (φ (mbtdVertex h 1 (j + 1) bIdx 0 0)) = true :=
      hadj_pres _ _ (by
        change (MBTd h 1).adj (mbtdVertex h 1 j idx 0 0) (mbtdVertex h 1 (j + 1) bIdx 0 0) = true
        rw [MBTd_adj_iff, mbtdDecode_mbtdVertex hm1, mbtdDecode_mbtdVertex hm2, mbtdAdjB_iff]
        left; rw [treeCoreAdjB_iff]; refine ⟨rfl, rfl, rfl, ?_⟩
        by_cases hev : j % 2 = 0 <;> simp [hev] at hb <;>
          [exact Or.inl ⟨hev, hb⟩; exact Or.inr ⟨by omega, hb, by simp⟩])
    have hp0''_lt : p0'' < mbtdCycleLen (j + 1) bIdx := by
      rw [← hLe'']; exact ((mem_mbtdVertList_iff ..).mp hm'').2.2.2
    rw [hfeq, hfeq'' 0 (mbtdCycleLen_pos _ _), Nat.add_zero, Nat.mod_eq_of_lt hp0''_lt, MBTd_adj_iff,
      mbtdDecode_mbtdVertex hm', mbtdDecode_mbtdVertex hm'', mbtdAdjB_iff] at hed
    rcases hed with hc | hcyc
    · rw [treeCoreAdjB_iff] at hc; dsimp only at hc; obtain ⟨hp0', hp0''_e, hj'', hbr⟩ := hc; subst hp0''_e
      refine ⟨j'', idx'', s'', hm'', hLe'', hp0', hj'', ?_, fun p hp => ?_⟩
      · rcases hbr with ⟨hev', hi''⟩ | ⟨_, hch, hss⟩; simp [hev', hi'']; simp [show j' % 2 ≠ 0 by omega, hch, hss]
      · simpa [Nat.mod_eq_of_lt hp] using hfeq'' p hp
    · dsimp only at hcyc; exfalso; rw [hcyc.1, hcyc.2.1] at hLe
      exact mbtdCycleLen_step_ne j idx bIdx (hLe.symm.trans hLe'')
  let inv (m idx sp : Nat) : Prop :=
    ∀ p < mbtdCycleLen (2 * m) idx, φ (mbtdVertex h 1 (2 * m) idx 0 p) = mbtdVertex h s (2 * m) idx sp p
  let mid (m idx sc : Nat) : Prop :=
    ∀ p < mbtdCycleLen (2 * m + 1) idx, φ (mbtdVertex h 1 (2 * m + 1) idx 0 p) = mbtdVertex h s (2 * m + 1) idx sc p
  obtain ⟨j0, i0, s0, p0, hm0, hLe0, hfeq0⟩ := hcyc_pin 0 0 (by omega) (by simp [atLayerSize])
  have hj0 : j0 = 0 := by simp [mbtdCycleLen] at hLe0; split_ifs at hLe0 <;> omega
  subst hj0
  have hi0 : i0 = 0 := by have := ((mem_mbtdVertList_iff ..).mp hm0).2.1; simp [atLayerSize] at this; omega
  have hs0 : s0 = 0 := by have := ((mem_mbtdVertList_iff ..).mp hm0).2.2.1; simp [mbtSlots] at this; omega
  subst hi0 hs0
  obtain ⟨_, _, _, _, _, hp0, _, _, _⟩ := hedge_pin 0 0 0 0 0 p0 0 (by omega) (by simp [atLayerSize]) hm0 hLe0
    (by simpa [Nat.zero_add, Nat.mod_eq_of_lt ((mem_mbtdVertList_iff ..).mp hm0).2.2.2] using
      hfeq0 0 (by simp [mbtdCycleLen])) (by simp) (by simp [atLayerSize])
  subst hp0
  obtain ⟨tr, htr⟩ := buildSlotTree (h := h) (s := s) inv mid (fun m idx sp hm hi hsp hinv => by
    have hm0 := mbtd_mem (h := h) (s := s) (2 * m) idx sp 0 (by omega) hi hsp (mbtdCycleLen_pos _ _)
    have ho1 : idx < atLayerSize (2 * m + 1) := by simpa [atLayerSize, show (2 * m + 1) / 2 = m by omega] using hi
    obtain ⟨_, i1, sc, hm1, hLe1, _, hj1, hi1, hmid_raw⟩ := hedge_pin (2 * m) idx (2 * m) idx sp 0 idx
      (by omega) hi hm0 rfl (hinv 0 (mbtdCycleLen_pos _ _)) (by simp) ho1
    have hi1e : i1 = idx := by simpa [Nat.mul_mod_right] using hi1
    subst hj1; rw [hi1e] at hm1 hLe1 hmid_raw
    have hsc_lt : sc < max 1 s := lt_of_lt_of_le ((mem_mbtdVertList_iff ..).mp hm1).2.2.1 (mbtSlots_le s _)
    have hch : ∀ b < 2, inv (m + 1) (2 * idx + b) sc := fun b hb => by
      obtain ⟨_, i2, _, _, hLe2, _, hj2, hbr2, hev2⟩ := hedge_pin (2 * m + 1) idx (2 * m + 1) idx sc 0
        (2 * idx + b) (by omega) ho1 hm1 hLe1 (hmid_raw 0 (mbtdCycleLen_pos _ _))
        (by simp; omega) (atLayerSize_even_succ hi hb)
      simp only [show (2 * m + 1) % 2 ≠ 0 by omega, ↓reduceIte] at hbr2; subst hj2; rw [hbr2.2] at hev2
      have hi2e : i2 = 2 * idx + b := by
        have hpar : i2 % 2 = (2 * idx + b) % 2 := by
          unfold mbtdCycleLen at hLe2
          simp only [show 2 * m + 2 ≠ 0 by omega, show (2 * m + 2) % 2 ≠ 1 by omega, ↓reduceIte] at hLe2
          split_ifs at hLe2 <;> omega
        rcases hbr2.1 with rfl | rfl <;> omega
      exact hi2e ▸ hev2
    exact ⟨sc, hsc_lt, by simp [mbtSlots, hsc_lt], hmid_raw, hch 0 (by omega), hch 1 (by omega)⟩)
    (fun p hp => by simpa [Nat.zero_add, Nat.mod_eq_of_lt hp] using hfeq0 p hp)
  have hmain : ∀ j < 2 * h + 1, ∀ idx < atLayerSize j, ∀ pos, (j, idx, 0, pos) ∈ mbtdVertList h 1 →
      φ (mbtdVertex h 1 j idx 0 pos) = mbtdVertex h s j idx (slotOf tr 0 j idx) pos := fun j hj idx hi pos hpm => by
    have htp := (mem_mbtdVertList_iff ..).mp hpm; have hq := htr j hj idx hi
    by_cases hev : j % 2 = 0 <;> simp [hev] at hq
    · dsimp only [inv] at hq; rw [show 2 * (j / 2) = j by omega] at hq; exact hq pos htp.2.2.2
    · dsimp only [mid] at hq; rw [show 2 * (j / 2) + 1 = j by omega] at hq; exact hq pos htp.2.2.2
  refine ⟨⟨tr, hmain⟩, fun u v huv => ?_⟩
  have hre : ∀ x : Fin (MATd h).numV, ∃ j idx pos, (j, idx, 0, pos) ∈ mbtdVertList h 1 ∧
      x = mbtdVertex h 1 j idx 0 pos := fun x => by
    obtain ⟨hx1, hx2, hx3, hx4⟩ := dec_mbtd x
    have hs0 : (mbtdDecode h 1 x).2.2.1 = 0 := by unfold mbtSlots at hx3; split_ifs at hx3 <;> omega
    have hm' := mbtd_mem (h := h) (s := 1) _ _ 0 _ hx1 hx2 (by unfold mbtSlots; split_ifs <;> omega) hx4
    exact ⟨_, _, _, hm', mbtd_dec_inj (by rw [mbtdDecode_mbtdVertex hm']; ext <;> first | rfl | exact hs0)⟩
  obtain ⟨ju, iu, pu, hmu, rfl⟩ := hre u; obtain ⟨jv, iv, pv, hmv, rfl⟩ := hre v
  rw [hmain ju ((mem_mbtdVertList_iff ..).mp hmu).1 iu ((mem_mbtdVertList_iff ..).mp hmu).2.1 pu hmu,
    hmain jv ((mem_mbtdVertList_iff ..).mp hmv).1 iv ((mem_mbtdVertList_iff ..).mp hmv).2.1 pv hmv] at huv
  have hmk : ∀ j idx pos, (j, idx, 0, pos) ∈ mbtdVertList h 1 →
      (j, idx, slotOf tr 0 j idx, pos) ∈ mbtdVertList h s := fun j idx pos hm => by
    have ht := (mem_mbtdVertList_iff ..).mp hm; refine mbtd_mem j idx (slotOf tr 0 j idx) pos ht.1 ht.2.1 ?_ ht.2.2.2
    unfold mbtSlots; split_ifs with h0
    · subst h0; have : slotOf tr 0 0 idx = 0 := by cases tr <;> rfl
      rw [this]; omega
    · exact lt_of_lt_of_le (slotOf_lt tr (by omega)) (by omega)
  have hdec := congrArg (mbtdDecode h s) huv
  rw [mbtdDecode_mbtdVertex (hmk ju iu pu hmu), mbtdDecode_mbtdVertex (hmk jv iv pv hmv)] at hdec
  injection hdec with h1 hd; injection hd with h2 hd; injection hd with _ h4; rw [h1, h2, h4]

/-! ## Section 3: Unified Tree-DP Circuits & `InVP` Membership (`Lemmas 15 & 23`, `[CLV18-E5]`) -/

private theorem slotOf_root {W r : Nat} (tr : SlotTree W r) (s_prev idx : Nat) : slotOf tr s_prev 0 idx = s_prev := by
  cases tr <;> rfl
private theorem slotOf_succ_two {W r : Nat} (tr : SlotTree W r) (s_prev m idx b : Nat)
    (hm : m < r) (hi : idx < atLayerSize (2 * m)) (hb : b < 2) :
    slotOf tr s_prev (2 * m + 2) (2 * idx + b) = slotOf tr s_prev (2 * m + 1) idx := by
  induction m generalizing r s_prev idx with
  | zero =>
      cases tr with | leaf => omega | node sl l rt =>
      obtain rfl : idx = 0 := by simp [atLayerSize] at hi; omega
      change (if 2 * 0 + b < 2 ^ ((2 * 0 + 2 - 2) / 2) then slotOf l sl.1 (2 * 0 + 2 - 2) (2 * 0 + b)
        else slotOf rt sl.1 (2 * 0 + 2 - 2) (2 * 0 + b - 2 ^ ((2 * 0 + 2 - 2) / 2))) = sl.1
      split_ifs <;> [exact slotOf_root l sl.1 _; exact slotOf_root rt sl.1 _]
  | succ m ih =>
      cases tr with | leaf => omega | node sl l rt =>
      simp only [atLayerSize, show (2 * (m + 1)) / 2 = m + 1 by omega, Nat.pow_succ] at hi
      have he1 : (2 * (m + 1) + 2 - 2) / 2 = m + 1 := by omega
      have he2 : (2 * (m + 1) + 1 - 2) / 2 = m := by omega
      have hpow : 2 ^ (m + 1) = 2 * 2 ^ m := by rw [Nat.pow_succ]; ring
      change (if 2 * idx + b < 2 ^ ((2 * (m + 1) + 2 - 2) / 2) then
          slotOf l sl.1 (2 * m + 2) (2 * idx + b)
        else slotOf rt sl.1 (2 * m + 2) (2 * idx + b - 2 ^ ((2 * (m + 1) + 2 - 2) / 2))) =
        (if idx < 2 ^ ((2 * (m + 1) + 1 - 2) / 2) then slotOf l sl.1 (2 * m + 1) idx
        else slotOf rt sl.1 (2 * m + 1) (idx - 2 ^ ((2 * (m + 1) + 1 - 2) / 2)))
      rw [he1, he2, hpow]
      split_ifs with h1 h2 h2
      · exact ih l sl.1 idx (by omega) (by simpa [atLayerSize, Nat.mul_div_right _ (by omega : 0 < 2)] using h2)
      · omega
      · omega
      · rw [show 2 * idx + b - 2 * 2 ^ m = 2 * (idx - 2 ^ m) + b by omega]
        exact ih rt sl.1 (idx - 2 ^ m) (by omega)
          (by simp only [atLayerSize, Nat.mul_div_right _ (by omega : 0 < 2)]; omega)
private theorem slotOf_lt_mbtSlots {s h : Nat} (tr : SlotTree (max 1 s) h) (j idx : Nat) :
    slotOf tr 0 j idx < mbtSlots s j := by
  unfold mbtSlots; split_ifs with hj0
  · subst hj0; rw [slotOf_root]; omega
  · exact slotOf_lt tr (by omega)
private def slotMapU (h s : Nat) (tr : SlotTree (max 1 s) h) (v : Fin (MAT h).numV) : Fin (MBT h s).numV :=
  let d := mbtDecode h 1 v; mbtVertex h s d.1 d.2.1 (slotOf tr 0 d.1 d.2.1) d.2.2.2
private def slotMapD (h s : Nat) (tr : SlotTree (max 1 s) h) (v : Fin (MATd h).numV) : Fin (MBTd h s).numV :=
  let d := mbtdDecode h 1 v; mbtdVertex h s d.1 d.2.1 (slotOf tr 0 d.1 d.2.1) d.2.2.2
private theorem slotMapU_mem {h s : Nat} (tr : SlotTree (max 1 s) h) (v : Fin (MAT h).numV) :
    let d := mbtDecode h 1 v; (d.1, d.2.1, slotOf tr 0 d.1 d.2.1, d.2.2.2) ∈ mbtVertList h s := by
  obtain ⟨h1, h2, _, h4⟩ := dec_mbt v
  exact (mem_mbtVertList_iff ..).mpr ⟨h1, h2, slotOf_lt_mbtSlots tr _ _, h4⟩
private theorem slotMapD_mem {h s : Nat} (tr : SlotTree (max 1 s) h) (v : Fin (MATd h).numV) :
    let d := mbtdDecode h 1 v; (d.1, d.2.1, slotOf tr 0 d.1 d.2.1, d.2.2.2) ∈ mbtdVertList h s := by
  obtain ⟨h1, h2, _, h4⟩ := dec_mbtd v
  exact (mem_mbtdVertList_iff ..).mpr ⟨h1, h2, slotOf_lt_mbtSlots tr _ _, h4⟩
private theorem slotMapU_hom {h s : Nat} (tr : SlotTree (max 1 s) h) :
    isInjUGraphHomB (MAT h) (MBT h s) (slotMapU h s tr) = true := by
  rw [isInjUGraphHomB, Bool.and_eq_true, isInjectiveFinB_eq_true_iff]; constructor
  · rw [isUGraphHomB, List.all_eq_true]; intro ⟨u, v⟩ he
    have hadj : (MAT h).adj u v = true := (UGraph.adj_eq_true_iff ..).mpr (Or.inl he)
    have hstep : ∀ a b : Fin (MAT h).numV, mbtAdjB (mbtDecode h 1 a) (mbtDecode h 1 b) = true →
        mbtAdjB (mbtDecode h s (slotMapU h s tr a)) (mbtDecode h s (slotMapU h s tr b)) = true := fun a b hab => by
      dsimp only [slotMapU]; rw [mbtDecode_mbtVertex (slotMapU_mem tr a), mbtDecode_mbtVertex (slotMapU_mem tr b)]
      have ha := (dec_mbt a).1; have hb := (dec_mbt b).1; have hai := (dec_mbt a).2.1
      rcases (mbtAdjB_iff _ _).mp hab with hc | hcyc
      · rw [mbtAdjB_iff]; left; obtain ⟨hp1, hp2, hj, hbr⟩ := (treeCoreAdjB_iff 1 _ _).mp hc
        rw [treeCoreAdjB_iff]; refine ⟨hp1, hp2, hj, ?_⟩
        rcases hbr with ⟨hev, hi⟩ | ⟨ho, hbi, _⟩
        · exact Or.inl ⟨hev, hi⟩
        · right; refine ⟨ho, hbi, ?_⟩; dsimp only
          set q := (mbtDecode h 1 a).1 / 2
          have hm : q < h := by omega
          have he1 : (mbtDecode h 1 a).1 = 2 * q + 1 := by omega
          have he2 : (mbtDecode h 1 b).1 = 2 * q + 2 := by omega
          have hhi : (mbtDecode h 1 a).2.1 < atLayerSize (2 * q) := by
            simpa [atLayerSize, show (2 * q + 1) / 2 = q by omega,
              show (2 * q) / 2 = q by omega, he1] using hai
          rcases hbi with hbi | hbi <;> rw [he2, he1, hbi]
          · exact slotOf_succ_two tr 0 q _ 0 hm hhi (by omega)
          · exact slotOf_succ_two tr 0 q _ 1 hm hhi (by omega)
      · rw [mbtAdjB_iff]; right; rcases hcyc with ⟨h1, h2, h3, _, h4⟩
        refine ⟨h1, h2, h3, by rw [h2, h3], h4⟩
    rcases (MBT_adj_iff h 1 u v).mp hadj with h1 | h2
    · exact (MBT_adj_iff h s _ _).mpr (Or.inl (hstep u v h1))
    · exact (MBT_adj_iff h s _ _).mpr (Or.inr (hstep v u h2))
  · intro u v huv
    have hd := congrArg (mbtDecode h s) huv
    dsimp only [slotMapU] at hd
    rw [mbtDecode_mbtVertex (slotMapU_mem tr u), mbtDecode_mbtVertex (slotMapU_mem tr v)] at hd
    have hsu : (mbtDecode h 1 u).2.2.1 = 0 := by
      have := (dec_mbt u).2.2.1; unfold mbtSlots at this; split_ifs at this <;> omega
    have hsv : (mbtDecode h 1 v).2.2.1 = 0 := by
      have := (dec_mbt v).2.2.1; unfold mbtSlots at this; split_ifs at this <;> omega
    injection hd with h1 h2; injection h2 with h2 h3; injection h3 with _ h4
    exact mbt_dec_inj (Prod.ext h1 (Prod.ext h2 (Prod.ext (hsu.trans hsv.symm) h4)))
private theorem slotMapD_hom {h s : Nat} (tr : SlotTree (max 1 s) h) :
    isDGraphHomB (MATd h) (MBTd h s) (slotMapD h s tr) = true := by
  rw [isDGraphHomB, List.all_eq_true]; intro ⟨u, v⟩ he
  have h1 := (MBTd_adj_iff h 1 u v).mp ((DGraph.adj_eq_true_iff ..).mpr he)
  change (MBTd h s).adj (slotMapD h s tr u) (slotMapD h s tr v) = true
  rw [MBTd_adj_iff]; dsimp only [slotMapD]
  rw [mbtdDecode_mbtdVertex (slotMapD_mem tr u), mbtdDecode_mbtdVertex (slotMapD_mem tr v)]
  have hb := (dec_mbtd v).1; have hai := (dec_mbtd u).2.1
  rcases (mbtdAdjB_iff _ _).mp h1 with hc | hcyc
  · rw [mbtdAdjB_iff]; left; obtain ⟨hp1, hp2, hj, hbr⟩ := (treeCoreAdjB_iff 0 _ _).mp hc
    rw [treeCoreAdjB_iff]; refine ⟨hp1, hp2, hj, ?_⟩
    rcases hbr with ⟨hev, hi⟩ | ⟨ho, hbi, _⟩
    · exact Or.inl ⟨hev, hi⟩
    · right; refine ⟨ho, hbi, ?_⟩; dsimp only
      set q := (mbtdDecode h 1 u).1 / 2
      have hm : q < h := by omega
      have he1 : (mbtdDecode h 1 u).1 = 2 * q + 1 := by omega
      have he2 : (mbtdDecode h 1 v).1 = 2 * q + 2 := by omega
      have hhi : (mbtdDecode h 1 u).2.1 < atLayerSize (2 * q) := by
        simpa [atLayerSize, show (2 * q + 1) / 2 = q by omega,
          show (2 * q) / 2 = q by omega, he1] using hai
      rcases hbi with hbi | hbi <;> rw [he2, he1, hbi]
      · exact slotOf_succ_two tr 0 q _ 0 hm hhi (by omega)
      · exact slotOf_succ_two tr 0 q _ 1 hm hhi (by omega)
  · rw [mbtdAdjB_iff]; right; rcases hcyc with ⟨h1, h2, _, h4⟩
    refine ⟨h1, h2, by rw [h1, h2], by rw [← h1, ← h2]; exact h4⟩
private theorem slotMapU_inj {h s : Nat} : Function.Injective (slotMapU h s) := fun t1 t2 heq =>
  slotOf_inj t1 t2 0 fun j hj idx hi => by
    have hm := mbt_mem_core (h := h) (s := 1) j idx 0 hj hi (by unfold mbtSlots; split_ifs <;> omega)
    have h1 := congrArg (fun φ => mbtDecode h s (φ (mbtVertex h 1 j idx 0 1))) heq
    dsimp only [slotMapU] at h1; rw [mbtDecode_mbtVertex hm] at h1
    have hms : ∀ t : SlotTree (max 1 s) h, (j, idx, slotOf t 0 j idx, 1) ∈ mbtVertList h s := fun t =>
      mbt_mem_core j idx (slotOf t 0 j idx) hj hi (slotOf_lt_mbtSlots t j idx)
    dsimp only at h1; rw [mbtDecode_mbtVertex (hms t1), mbtDecode_mbtVertex (hms t2)] at h1
    exact (Prod.ext_iff.mp (Prod.ext_iff.mp (Prod.ext_iff.mp h1).2).2).1
private theorem slotMapD_inj {h s : Nat} : Function.Injective (slotMapD h s) := fun t1 t2 heq =>
  slotOf_inj t1 t2 0 fun j hj idx hi => by
    have hm := mbtd_mem (h := h) (s := 1) j idx 0 0 hj hi
      (by unfold mbtSlots; split_ifs <;> omega) (mbtdCycleLen_pos _ _)
    have h1 := congrArg (fun φ => mbtdDecode h s (φ (mbtdVertex h 1 j idx 0 0))) heq
    dsimp only [slotMapD] at h1; rw [mbtdDecode_mbtdVertex hm] at h1
    have hms : ∀ t : SlotTree (max 1 s) h, (j, idx, slotOf t 0 j idx, 0) ∈ mbtdVertList h s := fun t =>
      mbtd_mem j idx (slotOf t 0 j idx) 0 hj hi (slotOf_lt_mbtSlots t j idx) (mbtdCycleLen_pos _ _)
    dsimp only at h1; rw [mbtdDecode_mbtdVertex (hms t1), mbtdDecode_mbtdVertex (hms t2)] at h1
    exact (Prod.ext_iff.mp (Prod.ext_iff.mp (Prod.ext_iff.mp h1).2).2).1
private theorem injHomList_perm_slotTrees {h s : Nat} (hh : 1 ≤ h) :
    (injHomList (MAT h) (MBT h s)).Perm ((allSlotTrees (max 1 s) h).map (slotMapU h s)) := by
  have hall := mem_and_nodup_allSlotTrees (max 1 s) h
  have hnd : (injHomList (MAT h) (MBT h s)).Nodup := (allFinFns_mem_and_nodup (MAT h).numV (MBT h s).numV).2.filter _
  refine (List.perm_ext_iff_of_nodup hnd (hall.2.map slotMapU_inj)).mpr fun φ => ?_
  rw [List.mem_map, (mem_injHomList_iff ..).1]; constructor
  · intro ⟨hg, hi⟩
    have hhom : isInjUGraphHomB (MAT h) (MBT h s) φ = true := by
      rw [isInjUGraphHomB, Bool.and_eq_true, isInjectiveFinB_eq_true_iff]; exact ⟨hg, hi⟩
    obtain ⟨tr, htr⟩ := clv18_lemma14_ih_rigidity hh φ hhom
    refine ⟨tr, hall.1 tr, funext fun v => ?_⟩
    obtain ⟨h1, h2, h3, h4⟩ := dec_mbt v
    have hs0 : (mbtDecode h 1 v).2.2.1 = 0 := by unfold mbtSlots at h3; split_ifs at h3 <;> omega
    have hm : ((mbtDecode h 1 v).1, (mbtDecode h 1 v).2.1, 0, (mbtDecode h 1 v).2.2.2) ∈ mbtVertList h 1 := by
      rw [← hs0]; exact mbtDecode_mem h 1 v
    have hv : v = mbtVertex h 1 (mbtDecode h 1 v).1 (mbtDecode h 1 v).2.1 0 (mbtDecode h 1 v).2.2.2 :=
      mbt_dec_inj (by rw [mbtDecode_mbtVertex hm]; ext <;> first | rfl | exact hs0)
    have heq := (htr _ h1 _ h2 _ hm).symm
    rw [hv]; dsimp only [slotMapU]; rw [mbtDecode_mbtVertex hm]; exact heq
  · rintro ⟨tr, _, rfl⟩
    have h := slotMapU_hom (s := s) tr; rw [isInjUGraphHomB, Bool.and_eq_true, isInjectiveFinB_eq_true_iff] at h
    exact h
private theorem dirHomList_perm_slotTrees {h s : Nat} (hh : 1 ≤ h) :
    (dirHomList (MATd h) (MBTd h s)).Perm ((allSlotTrees (max 1 s) h).map (slotMapD h s)) := by
  have hall := mem_and_nodup_allSlotTrees (max 1 s) h
  have hnd : (dirHomList (MATd h) (MBTd h s)).Nodup :=
    (allFinFns_mem_and_nodup (MATd h).numV (MBTd h s).numV).2.filter _
  refine (List.perm_ext_iff_of_nodup hnd (hall.2.map slotMapD_inj)).mpr fun φ => ?_
  rw [List.mem_map, (mem_dirHomList_iff ..).1]; constructor
  · intro hg; obtain ⟨⟨tr, htr⟩, _⟩ := clv18_lemma22_dh_rigidity hh φ hg
    refine ⟨tr, hall.1 tr, funext fun v => ?_⟩
    obtain ⟨h1, h2, h3, h4⟩ := dec_mbtd v
    have hs0 : (mbtdDecode h 1 v).2.2.1 = 0 := by unfold mbtSlots at h3; split_ifs at h3 <;> omega
    have hm : ((mbtdDecode h 1 v).1, (mbtdDecode h 1 v).2.1, 0, (mbtdDecode h 1 v).2.2.2) ∈ mbtdVertList h 1 := by
      rw [← hs0]; exact mbtdDecode_mem h 1 v
    have hv : v = mbtdVertex h 1 (mbtdDecode h 1 v).1 (mbtdDecode h 1 v).2.1 0 (mbtdDecode h 1 v).2.2.2 :=
      mbtd_dec_inj (by rw [mbtdDecode_mbtdVertex hm]; ext <;> first | rfl | exact hs0)
    have heq := (htr _ h1 _ h2 _ hm).symm
    rw [hv]; dsimp only [slotMapD]; rw [mbtdDecode_mbtdVertex hm]; exact heq
  · rintro ⟨tr, _, rfl⟩; exact slotMapD_hom tr
private structure TreeEdge (V : Type) where
  m : Nat
  idx : Nat
  varAt : Nat → Nat → V
private def inSubtreeB {V : Type} (r m idx : Nat) (te : TreeEdge V) : Bool :=
  decide (m ≤ te.m ∧ te.m ≤ m + r ∧ idx * 2 ^ (te.m - m) ≤ te.idx ∧ te.idx < (idx + 1) * 2 ^ (te.m - m))
private def nodeEdges {V : Type} (es : List (TreeEdge V)) (m idx : Nat) : List (TreeEdge V) :=
  es.filter fun te => te.m == m && te.idx == idx
private def subtreeEdges {V : Type} (es : List (TreeEdge V)) (r m idx : Nat) : List (TreeEdge V) :=
  es.filter (inSubtreeB r m idx)
private theorem list_prod_filter_split3 {α S : Type} [CommMonoid S] (xs : List α)
    (p q1 q2 q3 : α → Bool) (f : α → S)
    (hiff : ∀ x ∈ xs, (p x = true ↔ q1 x = true ∨ q2 x = true ∨ q3 x = true) ∧
      ¬ (q1 x = true ∧ q2 x = true) ∧ ¬ (q1 x = true ∧ q3 x = true) ∧ ¬ (q2 x = true ∧ q3 x = true)) :
    ((xs.filter p).map f).prod =
      ((xs.filter q1).map f).prod * ((xs.filter q2).map f).prod * ((xs.filter q3).map f).prod := by
  induction xs with | nil => simp | cons x xs ih =>
    obtain ⟨hp, h12, h13, h23⟩ := hiff x List.mem_cons_self
    have iht := ih fun y hy => hiff y (List.mem_cons_of_mem _ hy)
    cases hq1 : q1 x <;> cases hq2 : q2 x <;> cases hq3 : q3 x <;>
      try (exfalso; first | exact h12 ⟨hq1, hq2⟩ | exact h13 ⟨hq1, hq3⟩ | exact h23 ⟨hq2, hq3⟩)
    · have hp0 : p x = false := Bool.eq_false_iff.mpr fun h => by
        rcases hp.mp h with h' | h' | h' <;> simp_all
      simp only [List.filter_cons, hp0, hq1, hq2, hq3, Bool.false_eq_true, ↓reduceIte]; exact iht
    all_goals
      have hp1 : p x = true := hp.mpr (by simp [hq1, hq2, hq3])
      simp only [List.filter_cons, hp1, hq1, hq2, hq3, Bool.false_eq_true, ↓reduceIte, List.map_cons, List.prod_cons]
      rw [iht]; ac_rfl
private def dpVal {V S : Type} [CommRing S] (W : Nat) (es : List (TreeEdge V)) :
    Nat → Nat → Nat → Nat → (V → S) → S
  | 0, m, idx, sp, y => ((nodeEdges es m idx).map fun te => y (te.varAt sp 0)).prod
  | r + 1, m, idx, sp, y => ((List.finRange W).map fun sc =>
      ((nodeEdges es m idx).map fun te => y (te.varAt sp sc.1)).prod *
        dpVal W es r (m + 1) (2 * idx) sc.1 y * dpVal W es r (m + 1) (2 * idx + 1) sc.1 y).sum
private theorem slotOf_shift_even {W r : Nat} (tr : SlotTree W r) (sp k d : Nat) (hk : 1 ≤ k) :
    slotOf tr sp (2 * k) d = match tr with
      | .leaf => 0
      | .node sl l rt => if d < 2 ^ (k - 1) then slotOf l sl.1 (2 * (k - 1)) d
          else slotOf rt sl.1 (2 * (k - 1)) (d - 2 ^ (k - 1)) := by
  cases tr with
  | leaf => simp [slotOf, show k ≠ 0 by omega]
  | node sl l rt =>
    change (if 2 * k = 0 then _ else if 2 * k = 1 then _ else _) = _
    simp only [show 2 * k ≠ 0 by omega, show 2 * k ≠ 1 by omega, ↓reduceIte,
      show 2 * k - 2 = 2 * (k - 1) by omega, show (2 * (k - 1)) / 2 = k - 1 by omega]
private theorem slotOf_shift_odd {W r : Nat} (tr : SlotTree W r) (sp k d : Nat) (hk : 1 ≤ k) :
    slotOf tr sp (2 * k + 1) d = match tr with
      | .leaf => 0
      | .node sl l rt => if d < 2 ^ (k - 1) then slotOf l sl.1 (2 * (k - 1) + 1) d
          else slotOf rt sl.1 (2 * (k - 1) + 1) (d - 2 ^ (k - 1)) := by
  cases tr with
  | leaf => simp [slotOf, show k ≠ 0 by omega]
  | node sl l rt =>
    change (if 2 * k + 1 = 0 then _ else if 2 * k + 1 = 1 then _ else _) = _
    simp only [show 2 * k + 1 ≠ 0 by omega, show 2 * k + 1 ≠ 1 by omega, ↓reduceIte,
      show 2 * k + 1 - 2 = 2 * (k - 1) + 1 by omega, show (2 * (k - 1) + 1) / 2 = k - 1 by omega]
private theorem list_sum_flatMap_map {S α β : Type} [AddCommMonoid S] (xs : List α) (f : α → List β) (g : β → S) :
    ((xs.flatMap f).map g).sum = (xs.map fun a => ((f a).map g).sum).sum := by
  induction xs with | nil => simp | cons x xs ih => simp [List.flatMap_cons, List.map_append, List.sum_append, ih]
private theorem list_mul_sum' {S α : Type} [CommRing S] (c : S) (xs : List α) (g : α → S) :
    c * (xs.map g).sum = (xs.map fun a => c * g a).sum := by
  induction xs with | nil => simp | cons a as ih => simp [mul_add, ih]
private theorem list_sum_mul' {S α : Type} [CommRing S] (xs : List α) (g : α → S) (c : S) :
    (xs.map g).sum * c = (xs.map fun a => g a * c).sum := by
  induction xs with | nil => simp | cons a as ih => simp [add_mul, ih]
private theorem dpVal_eq_sum_slotTrees {V S : Type} [CommRing S] (W : Nat) (es : List (TreeEdge V))
    (y : V → S) : ∀ (r m idx sp : Nat),
    dpVal W es r m idx sp y = ((allSlotTrees W r).map fun tr =>
      ((subtreeEdges es r m idx).map fun te =>
        let sp' := slotOf tr sp (2 * (te.m - m)) (te.idx - idx * 2 ^ (te.m - m))
        let sc' := slotOf tr sp (2 * (te.m - m) + 1) (te.idx - idx * 2 ^ (te.m - m))
        y (te.varAt sp' sc')).prod).sum := by
  intro r; induction r with
  | zero =>
      intro m idx sp; simp only [dpVal, allSlotTrees, List.map_singleton, List.sum_singleton, nodeEdges, subtreeEdges]
      have hf : es.filter (inSubtreeB 0 m idx) = es.filter fun te => te.m == m && te.idx == idx :=
        List.filter_congr fun te _ => by
          apply Bool.eq_iff_iff.mpr
          simp only [inSubtreeB, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq]
          constructor
          · rintro ⟨h1, h2, h3, h4⟩; obtain rfl : te.m = m := by omega
            simp only [Nat.sub_self, Nat.pow_zero, Nat.mul_one] at h3 h4; exact ⟨rfl, by omega⟩
          · rintro ⟨rfl, rfl⟩; simp
      rw [hf]; congr 1; refine List.map_congr_left fun te hte => ?_
      have ht : te.m = m ∧ te.idx = idx := by simpa [Bool.and_eq_true, beq_iff_eq] using (List.mem_filter.mp hte).2
      rw [ht.1, ht.2, Nat.sub_self, Nat.pow_zero, Nat.mul_one, Nat.sub_self]
      simp [slotOf]
  | succ r ih =>
      intro m idx sp
      simp only [dpVal, allSlotTrees]
      rw [list_sum_flatMap_map]; refine congrArg List.sum (List.map_congr_left fun sl _ => ?_)
      rw [list_sum_flatMap_map]; simp only [List.map_map, Function.comp_def]
      have hl := ih (m + 1) (2 * idx) sl.1; have hr := ih (m + 1) (2 * idx + 1) sl.1
      have hfactor : ∀ {α β : Type} (c : S) (xs : List α) (g : α → S) (zs : List β) (k : β → S),
          c * (xs.map g).sum * (zs.map k).sum =
            (xs.map fun a => (zs.map fun b => c * g a * k b).sum).sum := fun c xs g zs k => by
        rw [list_mul_sum' c xs g, list_sum_mul']
        refine congrArg List.sum (List.map_congr_left fun a _ => ?_)
        rw [list_mul_sum']
      rw [hl, hr, hfactor]; refine congrArg List.sum (List.map_congr_left fun tL _ => ?_)
      refine congrArg List.sum (List.map_congr_left fun tR _ => ?_)
      dsimp only
      have hsub := list_prod_filter_split3 es (inSubtreeB (r + 1) m idx) (fun te => te.m == m && te.idx == idx)
        (inSubtreeB r (m + 1) (2 * idx)) (inSubtreeB r (m + 1) (2 * idx + 1))
        (fun te => y (te.varAt (slotOf (.node sl tL tR) sp (2 * (te.m - m)) (te.idx - idx * 2 ^ (te.m - m)))
          (slotOf (.node sl tL tR) sp (2 * (te.m - m) + 1) (te.idx - idx * 2 ^ (te.m - m))))) fun te _ => by
        simp only [inSubtreeB, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq]
        have heq_pow : ∀ k, 2 ^ (k + 1) = 2 * 2 ^ k := fun k => by rw [Nat.pow_succ]; ring
        refine ⟨⟨?_, ?_⟩, ?_, ?_, ?_⟩
        · rintro ⟨hm1, hm2, hi1, hi2⟩
          by_cases hm0 : te.m = m
          · left; subst hm0; simp only [Nat.sub_self, Nat.pow_zero, Nat.mul_one] at hi1 hi2; exact ⟨rfl, by omega⟩
          · right; have hk : te.m - m = (te.m - (m + 1)) + 1 := by omega
            rw [hk, heq_pow] at hi1 hi2
            by_cases hlt : te.idx < (2 * idx + 1) * 2 ^ (te.m - (m + 1))
            · left; exact ⟨by omega, by omega, by nlinarith, hlt⟩
            · right; exact ⟨by omega, by omega, by omega, by nlinarith⟩
        · rintro (⟨rfl, rfl⟩ | ⟨h1, h2, h3, h4⟩ | ⟨h1, h2, h3, h4⟩)
          · simp
          · have hk : te.m - m = (te.m - (m + 1)) + 1 := by omega
            refine ⟨by omega, by omega, ?_, ?_⟩ <;> rw [hk, heq_pow] <;> nlinarith
          · have hk : te.m - m = (te.m - (m + 1)) + 1 := by omega
            refine ⟨by omega, by omega, ?_, ?_⟩ <;> rw [hk, heq_pow] <;> nlinarith
        · rintro ⟨⟨rfl, _⟩, h⟩; omega
        · rintro ⟨⟨rfl, _⟩, h⟩; omega
        · rintro ⟨⟨_, _, _, h1⟩, ⟨_, _, h2, _⟩⟩; omega
      change _ = ((es.filter (inSubtreeB (r + 1) m idx)).map _).prod
      rw [hsub]; congr 1
      · congr 1
        · refine congrArg List.prod (List.map_congr_left fun te hte => ?_)
          have ht : te.m = m ∧ te.idx = idx := by simpa [nodeEdges, Bool.and_eq_true, beq_iff_eq] using
            (List.mem_filter.mp hte).2
          simp [ht.1, ht.2, slotOf]
        · refine congrArg List.prod (List.map_congr_left fun te hte => ?_)
          have ht := (of_decide_eq_true (List.mem_filter.mp hte).2)
          have hk : 1 ≤ te.m - m := by omega
          have hpow : 2 ^ (te.m - m) = 2 * 2 ^ (te.m - (m + 1)) := by
            rw [show te.m - m = te.m - (m + 1) + 1 by omega, Nat.pow_succ]; ring
          have heq_i : te.idx - idx * 2 ^ (te.m - m) = te.idx - 2 * idx * 2 ^ (te.m - (m + 1)) := by
            rw [hpow, ← Nat.mul_assoc, Nat.mul_comm idx 2]
          have hdiff : te.idx - 2 * idx * 2 ^ (te.m - (m + 1)) < 2 ^ (te.m - (m + 1)) := by
            have hlt' := ht.2.2.2; rw [Nat.add_mul, Nat.one_mul] at hlt'; omega
          rw [slotOf_shift_even _ sp _ _ hk, slotOf_shift_odd _ sp _ _ hk]
          simp only [show te.m - m - 1 = te.m - (m + 1) by omega, heq_i]
          simp only [hdiff, ↓reduceIte]
      · refine congrArg List.prod (List.map_congr_left fun te hte => ?_)
        have ht := (of_decide_eq_true (List.mem_filter.mp hte).2)
        have hk : 1 ≤ te.m - m := by omega
        have hpow : 2 ^ (te.m - m) = 2 * 2 ^ (te.m - (m + 1)) := by
          rw [show te.m - m = te.m - (m + 1) + 1 by omega, Nat.pow_succ]; ring
        have heq_sub : te.idx - idx * 2 ^ (te.m - m) = te.idx - 2 * idx * 2 ^ (te.m - (m + 1)) := by
          rw [hpow, ← Nat.mul_assoc, Nat.mul_comm idx 2]
        have hnlt : ¬ (te.idx - 2 * idx * 2 ^ (te.m - (m + 1)) < 2 ^ (te.m - (m + 1))) := by
          have hge' := ht.2.2.1; rw [Nat.add_mul, Nat.one_mul] at hge'; omega
        have heq_i : te.idx - 2 * idx * 2 ^ (te.m - (m + 1)) - 2 ^ (te.m - (m + 1)) =
            te.idx - (2 * idx + 1) * 2 ^ (te.m - (m + 1)) := by
          rw [Nat.add_mul, Nat.one_mul, Nat.sub_sub]
        rw [slotOf_shift_even _ sp _ _ hk, slotOf_shift_odd _ sp _ _ hk]
        simp only [show te.m - m - 1 = te.m - (m + 1) by omega, heq_sub]
        simp only [hnlt, ↓reduceIte, heq_i]
private def localSlot (m sp sc j : Nat) : Nat := if j = 2 * m then sp else sc
private def mkTreeEdgesU (h s : Nat) : List (TreeEdge (Fin ((MBT h s).numV * (MBT h s).numV))) :=
  (MAT h).edges.map fun e =>
    let d1 := mbtDecode h 1 e.1; let d2 := mbtDecode h 1 e.2; let m := d1.1 / 2
    ⟨m, d1.2.1, fun sp sc => uEdgeVar (MBT h s).numV (mbtVertex h s d1.1 d1.2.1 (localSlot m sp sc d1.1) d1.2.2.2)
      (mbtVertex h s d2.1 d2.2.1 (localSlot m sp sc d2.1) d2.2.2.2)⟩
private def mkTreeEdgesD (h s : Nat) : List (TreeEdge (Fin ((MBTd h s).numV * (MBTd h s).numV))) :=
  (MATd h).edges.map fun e =>
    let d1 := mbtdDecode h 1 e.1; let d2 := mbtdDecode h 1 e.2; let m := d1.1 / 2
    ⟨m, d1.2.1, fun sp sc => dEdgeVar (MBTd h s).numV (mbtdVertex h s d1.1 d1.2.1 (localSlot m sp sc d1.1) d1.2.2.2)
      (mbtdVertex h s d2.1 d2.2.1 (localSlot m sp sc d2.1) d2.2.2.2)⟩
private theorem mbt_edge_adjB {h : Nat} {e : Fin (MAT h).numV × Fin (MAT h).numV} (he : e ∈ (MAT h).edges) :
    mbtAdjB (mbtDecode h 1 e.1) (mbtDecode h 1 e.2) = true := by
  let e' : Fin (mbtVertList h 1).length × Fin (mbtVertList h 1).length := e
  let es0 := ((mbtVertList h 1).attach.flatMap fun u => (mbtVertList h 1).attach.filterMap fun v =>
      if mbtAdjB u.1 v.1 then some (u, v) else none).map fun p => (mbtEnum h 1 p.1, mbtEnum h 1 p.2)
  have he' : e' ∈ es0 := he
  dsimp only [es0] at he'; rw [List.mem_map] at he'; obtain ⟨⟨u, w⟩, hmw, hp⟩ := he'
  simp only [List.mem_flatMap, List.mem_filterMap] at hmw; obtain ⟨u', _, w', _, hif⟩ := hmw
  by_cases hadj : mbtAdjB u'.1 w'.1 = true
  · simp only [hadj, ↓reduceIte, Option.some.injEq] at hif
    have h1 : e.1 = mbtEnum h 1 u := (Prod.ext_iff.mp hp).1.symm
    have h2 : e.2 = mbtEnum h 1 w := (Prod.ext_iff.mp hp).2.symm
    have hu : u = u' := (Prod.ext_iff.mp hif).1.symm
    have hw : w = w' := (Prod.ext_iff.mp hif).2.symm
    dsimp only [mbtDecode]; rw [h1, h2, hu, hw, (mbtEnum h 1).symm_apply_apply, (mbtEnum h 1).symm_apply_apply]
    exact hadj
  · simp [hadj] at hif
private theorem mbtd_edge_adjB {h : Nat} {e : Fin (MATd h).numV × Fin (MATd h).numV} (he : e ∈ (MATd h).edges) :
    mbtdAdjB (mbtdDecode h 1 e.1) (mbtdDecode h 1 e.2) = true := by
  let e' : Fin (mbtdVertList h 1).length × Fin (mbtdVertList h 1).length := e
  let es0 := ((mbtdVertList h 1).attach.flatMap fun u => (mbtdVertList h 1).attach.filterMap fun v =>
      if mbtdAdjB u.1 v.1 then some (u, v) else none).map fun p => (mbtdEnum h 1 p.1, mbtdEnum h 1 p.2)
  have he' : e' ∈ es0 := he
  dsimp only [es0] at he'; rw [List.mem_map] at he'; obtain ⟨⟨u, w⟩, hmw, hp⟩ := he'
  simp only [List.mem_flatMap, List.mem_filterMap] at hmw; obtain ⟨u', _, w', _, hif⟩ := hmw
  by_cases hadj : mbtdAdjB u'.1 w'.1 = true
  · simp only [hadj, ↓reduceIte, Option.some.injEq] at hif
    have h1 : e.1 = mbtdEnum h 1 u := (Prod.ext_iff.mp hp).1.symm
    have h2 : e.2 = mbtdEnum h 1 w := (Prod.ext_iff.mp hp).2.symm
    have hu : u = u' := (Prod.ext_iff.mp hif).1.symm
    have hw : w = w' := (Prod.ext_iff.mp hif).2.symm
    dsimp only [mbtdDecode]; rw [h1, h2, hu, hw, (mbtdEnum h 1).symm_apply_apply, (mbtdEnum h 1).symm_apply_apply]
    exact hadj
  · simp [hadj] at hif
private theorem ite_true' {α : Type} {c : Prop} [Decidable c] {a b : α} (h : c) :
    (if c then a else b) = a := ite_eq_left_of_eq_true a b (eq_true h)

private theorem ite_false' {α : Type} {c : Prop} [Decidable c] {a b : α} (h : ¬c) :
    (if c then a else b) = b := ite_eq_right_of_eq_false a b (eq_false h)

private theorem localSlot_eq_slotOf {W r : Nat} (tr : SlotTree W r) (h : Nat) (hr : h = r)
    (j1 i1 j2 i2 : Nat) (hj1 : j1 < 2 * h + 1) (hj2 : j2 < 2 * h + 1)
    (hi1 : i1 < atLayerSize j1)
    (hstep : (j2 = j1 + 1 ∧ (j1 % 2 = 0 ∧ i2 = i1 ∨ j1 % 2 = 1 ∧ (i2 = 2 * i1 ∨ i2 = 2 * i1 + 1))) ∨
      (j2 = j1 ∧ i2 = i1)) :
    let m := j1 / 2; let sp := slotOf tr 0 (2 * m) i1; let sc := slotOf tr 0 (2 * m + 1) i1
    localSlot m sp sc j1 = slotOf tr 0 j1 i1 ∧ localSlot m sp sc j2 = slotOf tr 0 j2 i2 := by
  subst hr; dsimp only; simp only [localSlot]
  rcases Nat.mod_two_eq_zero_or_one j1 with hev | hod
  · have h2m : 2 * (j1 / 2) = j1 := by omega
    refine ⟨by rw [ite_true' h2m.symm, h2m], ?_⟩
    rcases hstep with ⟨rfl, ⟨_, rfl⟩ | ⟨_, _⟩⟩ | ⟨rfl, rfl⟩
    · rw [ite_false' (by omega), h2m]
    · omega
    · rw [ite_true' h2m.symm, h2m]
  · set q := j1 / 2
    have hm : q < h := by omega
    have h2m : 2 * q + 1 = j1 := by omega
    have hhi : i1 < atLayerSize (2 * q) := by simpa [atLayerSize, show (2 * q) / 2 = q by omega] using hi1
    refine ⟨by split_ifs <;> first | (exfalso; omega) | rw [h2m], ?_⟩
    rcases hstep with ⟨rfl, ⟨_, _⟩ | ⟨_, hch⟩⟩ | ⟨rfl, rfl⟩
    · omega
    · split_ifs with hc
      · exfalso; omega
      · rcases hch with rfl | rfl <;> rw [show j1 + 1 = 2 * q + 2 by omega] <;>
          [exact (slotOf_succ_two tr 0 q i1 0 hm hhi (by omega)).symm;
           exact (slotOf_succ_two tr 0 q i1 1 hm hhi (by omega)).symm]
    · split_ifs <;> first | (exfalso; omega) | rw [h2m]
private theorem uHomMonomial_slotMapU_eq {h s : Nat} (tr : SlotTree (max 1 s) h)
    {S : Type} [CommRing S] (y : Fin ((MBT h s).numV * (MBT h s).numV) → S) :
    ((subtreeEdges (mkTreeEdgesU h s) h 0 0).map fun te =>
        y (te.varAt (slotOf tr 0 (2 * te.m) te.idx) (slotOf tr 0 (2 * te.m + 1) te.idx))).prod =
      uHomMonomial (MAT h) (slotMapU h s tr) y := by
  have hall : (mkTreeEdgesU h s).filter (inSubtreeB h 0 0) = mkTreeEdgesU h s :=
    List.filter_eq_self.mpr fun te hte => by
      obtain ⟨e, he, rfl⟩ := List.mem_map.mp hte
      have hd1 := dec_mbt e.1
      have hi : (mbtDecode h 1 e.1).2.1 < 2 ^ ((mbtDecode h 1 e.1).1 / 2) := by simpa [atLayerSize] using hd1.2.1
      simp only [inSubtreeB, Nat.sub_zero, Nat.zero_mul, Nat.one_mul, Nat.zero_add, Nat.zero_le,
        true_and, decide_eq_true_eq]
      exact ⟨by omega, hi⟩
  unfold subtreeEdges; rw [hall, mkTreeEdgesU, List.map_map]; unfold uHomMonomial
  refine congrArg List.prod (List.map_congr_left fun e he => ?_)
  dsimp only [Function.comp_def, slotMapU]
  have hd1 := dec_mbt e.1; have hd2 := dec_mbt e.2
  have hadj := mbt_edge_adjB he
  have hst : ((mbtDecode h 1 e.2).1 = (mbtDecode h 1 e.1).1 + 1 ∧
      ((mbtDecode h 1 e.1).1 % 2 = 0 ∧ (mbtDecode h 1 e.2).2.1 = (mbtDecode h 1 e.1).2.1 ∨
       (mbtDecode h 1 e.1).1 % 2 = 1 ∧ ((mbtDecode h 1 e.2).2.1 = 2 * (mbtDecode h 1 e.1).2.1 ∨
         (mbtDecode h 1 e.2).2.1 = 2 * (mbtDecode h 1 e.1).2.1 + 1))) ∨
      ((mbtDecode h 1 e.2).1 = (mbtDecode h 1 e.1).1 ∧ (mbtDecode h 1 e.2).2.1 = (mbtDecode h 1 e.1).2.1) := by
    rcases (mbtAdjB_iff _ _).mp hadj with hc | hcyc
    · obtain ⟨_, _, hj, hbr⟩ := (treeCoreAdjB_iff 1 _ _).mp hc
      left; exact ⟨hj, hbr.elim Or.inl fun ⟨ho, hb, _⟩ => Or.inr ⟨ho, hb⟩⟩
    · right; exact ⟨hcyc.2.1.symm, hcyc.2.2.1.symm⟩
  have hl := localSlot_eq_slotOf tr h rfl _ _ _ _ hd1.1 hd2.1 hd1.2.1 hst
  dsimp only at hl; rw [hl.1, hl.2]
private theorem dHomMonomial_slotMapD_eq {h s : Nat} (tr : SlotTree (max 1 s) h)
    {S : Type} [CommRing S] (y : Fin ((MBTd h s).numV * (MBTd h s).numV) → S) :
    ((subtreeEdges (mkTreeEdgesD h s) h 0 0).map fun te =>
        y (te.varAt (slotOf tr 0 (2 * te.m) te.idx) (slotOf tr 0 (2 * te.m + 1) te.idx))).prod =
      dHomMonomial (MATd h) (slotMapD h s tr) y := by
  have hall : (mkTreeEdgesD h s).filter (inSubtreeB h 0 0) = mkTreeEdgesD h s :=
    List.filter_eq_self.mpr fun te hte => by
      obtain ⟨e, he, rfl⟩ := List.mem_map.mp hte
      have hd1 := dec_mbtd e.1
      have hi : (mbtdDecode h 1 e.1).2.1 < 2 ^ ((mbtdDecode h 1 e.1).1 / 2) := by simpa [atLayerSize] using hd1.2.1
      simp only [inSubtreeB, Nat.sub_zero, Nat.zero_mul, Nat.one_mul, Nat.zero_add, Nat.zero_le,
        true_and, decide_eq_true_eq]
      exact ⟨by omega, hi⟩
  unfold subtreeEdges; rw [hall, mkTreeEdgesD, List.map_map]; unfold dHomMonomial
  refine congrArg List.prod (List.map_congr_left fun e he => ?_)
  dsimp only [Function.comp_def, slotMapD]
  have hd1 := dec_mbtd e.1; have hd2 := dec_mbtd e.2
  have hadj := mbtd_edge_adjB he
  have hst : ((mbtdDecode h 1 e.2).1 = (mbtdDecode h 1 e.1).1 + 1 ∧
      ((mbtdDecode h 1 e.1).1 % 2 = 0 ∧ (mbtdDecode h 1 e.2).2.1 = (mbtdDecode h 1 e.1).2.1 ∨
       (mbtdDecode h 1 e.1).1 % 2 = 1 ∧ ((mbtdDecode h 1 e.2).2.1 = 2 * (mbtdDecode h 1 e.1).2.1 ∨
         (mbtdDecode h 1 e.2).2.1 = 2 * (mbtdDecode h 1 e.1).2.1 + 1))) ∨
      ((mbtdDecode h 1 e.2).1 = (mbtdDecode h 1 e.1).1 ∧ (mbtdDecode h 1 e.2).2.1 = (mbtdDecode h 1 e.1).2.1) := by
    rcases (mbtdAdjB_iff _ _).mp hadj with hc | hcyc
    · obtain ⟨_, _, hj, hbr⟩ := (treeCoreAdjB_iff 0 _ _).mp hc
      left; exact ⟨hj, hbr.elim Or.inl fun ⟨ho, hb, _⟩ => Or.inr ⟨ho, hb⟩⟩
    · right; exact ⟨hcyc.1.symm, hcyc.2.1.symm⟩
  have hl := localSlot_eq_slotOf tr h rfl _ _ _ _ hd1.1 hd2.1 hd1.2.1 hst
  dsimp only at hl; rw [hl.1, hl.2]
private def emitEdgeProd {R : Type} {V : Nat} (b : AlgBuilder R V) : List (Fin V) → AlgBuilder R V × Nat
  | [] => (b, 1)
  | v :: vs => let s1 := b.emitVar v; let s2 := emitEdgeProd s1.1 vs; s2.1.emitMul s1.2 s2.2
private theorem emitEdgeProd_spec {R S : Type} [CommRing R] [CommRing S] {V : Nat} :
    ∀ (vs : List (Fin V)) {b : AlgBuilder R V}, b.Seeded → ∀ (ι : R →+* S) (x : Fin V → S),
      b.IsPrefix (emitEdgeProd b vs).1 ∧
      (emitEdgeProd b vs).1.gates.length = b.gates.length + 2 * vs.length ∧
      (emitEdgeProd b vs).2 < (emitEdgeProd b vs).1.gates.length ∧
      (emitEdgeProd b vs).1.evalWire ι x (emitEdgeProd b vs).2 = (vs.map x).prod ∧
      (emitEdgeProd b vs).1.wireDeg (emitEdgeProd b vs).2 = vs.length
  | [], b, hs, ι, x => by
      have hb := hs.base_wires ι x; dsimp only [emitEdgeProd]
      exact ⟨AlgBuilder.IsPrefix.refl b, by simp, hb.1.trans' (by omega), by simp [hb.2.2.1],
        by simp [hb.2.2.2.2.2.1]⟩
  | v :: vs, b, hs, ι, x => by
      dsimp only [emitEdgeProd]; have hv := b.emitVar_spec v ι x
      have hs1 := hs.mono hv.1; have hih := emitEdgeProd_spec vs hs1 ι x
      let s1 := b.emitVar v; let s2 := emitEdgeProd s1.1 vs
      have hm := s2.1.emitMul_spec s1.2 s2.2 ι x
      refine ⟨hv.1.trans (hih.1.trans hm.1), by rw [hm.2.1, hih.2.1, hv.2.1, List.length_cons]; omega, hm.2.2.1, ?_, ?_⟩
      · rw [hm.2.2.2.1, hih.1.evalWire_eq hv.2.2.1, hv.2.2.2.1, hih.2.2.2.1]; simp
      · rw [hm.2.2.2.2, hih.1.wireDeg_eq hv.2.2.1, hv.2.2.2.2, hih.2.2.2.2]; simp; omega
private def foldMapList {R : Type} {V : Nat} {α : Type}
    (b : AlgBuilder R V) (f : AlgBuilder R V → α → AlgBuilder R V × Nat) : List α → AlgBuilder R V × List Nat
  | [] => (b, [])
  | a :: as => let s1 := f b a; let s2 := foldMapList s1.1 f as; (s2.1, s1.2 :: s2.2)
private theorem foldMapList_spec {R S : Type} [CommRing R] [CommRing S] {V : Nat} {α : Type}
    (f : AlgBuilder R V → α → AlgBuilder R V × Nat) (val : α → S) (G D : Nat) (ι : R →+* S) (x : Fin V → S) :
    ∀ (xs : List α) {b : AlgBuilder R V}, b.Seeded →
      (∀ b0 a, b.IsPrefix b0 → a ∈ xs → b0.IsPrefix (f b0 a).1 ∧
        (f b0 a).1.gates.length ≤ b0.gates.length + G ∧ (f b0 a).2 < (f b0 a).1.gates.length ∧
        (f b0 a).1.evalWire ι x (f b0 a).2 = val a ∧ (f b0 a).1.wireDeg (f b0 a).2 ≤ D) →
      b.IsPrefix (foldMapList b f xs).1 ∧
      (foldMapList b f xs).1.gates.length ≤ b.gates.length + xs.length * G ∧
      (foldMapList b f xs).2.length = xs.length ∧
      (∀ w ∈ (foldMapList b f xs).2, w < (foldMapList b f xs).1.gates.length ∧
        (foldMapList b f xs).1.wireDeg w ≤ D) ∧
      ((foldMapList b f xs).2.map ((foldMapList b f xs).1.evalWire ι x)) = xs.map val
  | [], b, _, _ => by refine ⟨AlgBuilder.IsPrefix.refl b, by simp [foldMapList], rfl, (fun _ hw => by cases hw), rfl⟩
  | a :: as, b, hs, hf => by
      dsimp only [foldMapList]
      have ha := hf b a (AlgBuilder.IsPrefix.refl b) List.mem_cons_self
      have hih := foldMapList_spec f val G D ι x as (hs.mono ha.1) fun b0 u hb0 hu =>
        hf b0 u (ha.1.trans hb0) (List.mem_cons_of_mem _ hu)
      refine ⟨ha.1.trans hih.1, ?_, by simp [hih.2.2.1], ?_, ?_⟩
      · have h1 := hih.2.1; have h2 := ha.2.1; simp only [List.length_cons, Nat.succ_mul]; omega
      · intro w hw; rcases List.mem_cons.mp hw with rfl | hw
        · exact ⟨lt_of_lt_of_le ha.2.2.1 hih.1.length_le, by rw [hih.1.wireDeg_eq ha.2.2.1]; exact ha.2.2.2.2⟩
        · exact hih.2.2.2.1 w hw
      · simp only [List.map_cons, hih.1.evalWire_eq ha.2.2.1, ha.2.2.2.1, hih.2.2.2.2]
private def buildDP {R : Type} {V : Nat} (W : Nat) (es : List (TreeEdge (Fin V)))
    (b : AlgBuilder R V) : Nat → Nat → Nat → AlgBuilder R V × (Fin W → Nat)
  | 0, m, idx =>
      let res := foldMapList b (fun b0 (sp : Fin W) =>
        emitEdgeProd b0 ((nodeEdges es m idx).map fun te => te.varAt sp.1 0)) (List.finRange W)
      (res.1, fun sp => res.2.getD sp.1 0)
  | r + 1, m, idx =>
      let lRes := buildDP W es b r (m + 1) (2 * idx)
      let rRes := buildDP W es lRes.1 r (m + 1) (2 * idx + 1)
      let res := foldMapList rRes.1 (fun b0 (sp : Fin W) =>
        let inner := foldMapList b0 (fun b1 (sc : Fin W) =>
          let p := emitEdgeProd b1 ((nodeEdges es m idx).map fun te => te.varAt sp.1 sc.1)
          let c := p.1.emitMul (lRes.2 sc) (rRes.2 sc)
          c.1.emitMul p.2 c.2) (List.finRange W)
        inner.1.emitSum inner.2) (List.finRange W)
      (res.1, fun sp => res.2.getD sp.1 0)
private theorem buildDP_spec {R : Type} [CommRing R] {V : Nat} (W : Nat) (es : List (TreeEdge (Fin V))) :
    ∀ (r m idx : Nat) (b : AlgBuilder R V), b.Seeded →
      b.IsPrefix (buildDP W es b r m idx).1 ∧
      (buildDP W es b r m idx).1.gates.length ≤ b.gates.length + (2 ^ (r + 1) - 1) * (W ^ 2 * (2 * es.length + 3) + W) ∧
      (∀ sp : Fin W, (buildDP W es b r m idx).2 sp < (buildDP W es b r m idx).1.gates.length ∧
        (buildDP W es b r m idx).1.wireDeg ((buildDP W es b r m idx).2 sp) ≤ (2 ^ (r + 1) - 1) * es.length ∧
        ∀ {S : Type} [CommRing S] (ι : R →+* S) (y : Fin V → S),
          (buildDP W es b r m idx).1.evalWire ι y ((buildDP W es b r m idx).2 sp) = dpVal W es r m idx sp.1 y) := by
  intro r; induction r with
  | zero =>
      intro m idx b hs
      have hfl : ∀ {S : Type} [CommRing S] (ι : R →+* S) (y : Fin V → S),
          b.IsPrefix (buildDP W es b 0 m idx).1 ∧
          (buildDP W es b 0 m idx).1.gates.length ≤ b.gates.length + W * (2 * es.length) ∧
          ∀ sp : Fin W, (buildDP W es b 0 m idx).2 sp < (buildDP W es b 0 m idx).1.gates.length ∧
            (buildDP W es b 0 m idx).1.wireDeg ((buildDP W es b 0 m idx).2 sp) ≤ es.length ∧
            (buildDP W es b 0 m idx).1.evalWire ι y ((buildDP W es b 0 m idx).2 sp) = dpVal W es 0 m idx sp.1 y := by
        intro S _ ι y; dsimp only [buildDP]
        let f0 : AlgBuilder R V → Fin W → AlgBuilder R V × Nat := fun b0 sp =>
          emitEdgeProd b0 ((nodeEdges es m idx).map fun te => te.varAt sp.1 0)
        have hfm := foldMapList_spec f0
          (fun sp : Fin W => dpVal W es 0 m idx sp.1 y) (2 * es.length) es.length ι y (List.finRange W) hs
          fun b0 sp hb0 _ => by
            have he := emitEdgeProd_spec ((nodeEdges es m idx).map fun te => te.varAt sp.1 0) (hs.mono hb0) ι y
            have hle : (nodeEdges es m idx).length ≤ es.length := List.length_filter_le ..
            refine ⟨he.1, by rw [he.2.1, List.length_map]; omega, he.2.2.1,
              by rw [he.2.2.2.1, List.map_map]; rfl, by rw [he.2.2.2.2, List.length_map]; exact hle⟩
        refine ⟨hfm.1, by simpa [List.length_finRange] using hfm.2.1, fun sp => ?_⟩
        have hget : ∀ (xs : List Nat) (i : Nat), i < xs.length → xs.getD i 0 ∈ xs := fun xs i hi => by
          rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]; exact List.getElem_mem hi
        have hi2 : sp.1 < (foldMapList b f0 (List.finRange W)).2.length := by
          rw [hfm.2.2.1, List.length_finRange]; exact sp.isLt
        have hin := hfm.2.2.2.1 _ (hget _ sp.1 hi2)
        refine ⟨hin.1, hin.2, ?_⟩
        have hev := congrArg (fun l : List S => l.getD sp.1 0) hfm.2.2.2.2
        rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem hi2] at hev
        rw [List.getD_eq_getElem?_getD, List.getElem?_map,
          List.getElem?_eq_getElem (by rw [List.length_finRange]; exact sp.isLt), List.getElem_finRange] at hev
        simpa [f0, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi2] using hev
      have h0 := hfl (RingHom.id R) (fun _ => 0)
      refine ⟨h0.1, h0.2.1.trans (Nat.add_le_add_left (by
        have hW : W ≤ W ^ 2 := by nlinarith
        simp only [Nat.zero_add, pow_one]; nlinarith) _),
        fun sp => ⟨(h0.2.2 sp).1, (h0.2.2 sp).2.1.trans (by simp), fun {S} _ ι y => ((hfl ι y).2.2 sp).2.2⟩⟩
  | succ r ih =>
      intro m idx b hs
      let lRes := buildDP W es b r (m + 1) (2 * idx)
      let rRes := buildDP W es lRes.1 r (m + 1) (2 * idx + 1)
      have hl := ih (m + 1) (2 * idx) b hs
      have hr := ih (m + 1) (2 * idx + 1) lRes.1 (hs.mono hl.1)
      have hfl : ∀ {S : Type} [CommRing S] (ι : R →+* S) (y : Fin V → S),
          (buildDP W es b (r + 1) m idx).1.gates.length ≤ b.gates.length +
            (2 ^ (r + 2) - 1) * (W ^ 2 * (2 * es.length + 3) + W) ∧
          rRes.1.IsPrefix (buildDP W es b (r + 1) m idx).1 ∧
          ∀ sp : Fin W, (buildDP W es b (r + 1) m idx).2 sp < (buildDP W es b (r + 1) m idx).1.gates.length ∧
            (buildDP W es b (r + 1) m idx).1.wireDeg ((buildDP W es b (r + 1) m idx).2 sp) ≤
              (2 ^ (r + 2) - 1) * es.length ∧
            (buildDP W es b (r + 1) m idx).1.evalWire ι y ((buildDP W es b (r + 1) m idx).2 sp) =
              dpVal W es (r + 1) m idx sp.1 y := by
        intro S _ ι y; dsimp only [buildDP]
        have hD_eq : 2 ^ (r + 2) - 1 = 2 * (2 ^ (r + 1) - 1) + 1 := by
          have : 1 ≤ 2 ^ (r + 1) := Nat.one_le_two_pow; rw [Nat.pow_succ]; omega
        let gStep : AlgBuilder R V → Fin W → AlgBuilder R V × Nat := fun b0 sp =>
          let inner := foldMapList b0 (fun b1 (sc : Fin W) =>
            let p := emitEdgeProd b1 ((nodeEdges es m idx).map fun te => te.varAt sp.1 sc.1)
            let c := p.1.emitMul (lRes.2 sc) (rRes.2 sc)
            c.1.emitMul p.2 c.2) (List.finRange W)
          inner.1.emitSum inner.2
        have hfm := foldMapList_spec gStep
          (fun sp : Fin W => dpVal W es (r + 1) m idx sp.1 y) (W * (2 * es.length + 2) + W)
          ((2 ^ (r + 2) - 1) * es.length) ι y (List.finRange W) (hs.mono (hl.1.trans hr.1))
          fun b0 sp hb0 _ => by
            have hin := foldMapList_spec (fun b1 (sc : Fin W) =>
                let p := emitEdgeProd b1 ((nodeEdges es m idx).map fun te => te.varAt sp.1 sc.1)
                let c := p.1.emitMul (lRes.2 sc) (rRes.2 sc)
                c.1.emitMul p.2 c.2)
              (fun sc : Fin W => ((nodeEdges es m idx).map fun te => y (te.varAt sp.1 sc.1)).prod *
                dpVal W es r (m + 1) (2 * idx) sc.1 y * dpVal W es r (m + 1) (2 * idx + 1) sc.1 y)
              (2 * es.length + 2) ((2 ^ (r + 2) - 1) * es.length) ι y (List.finRange W)
              (hs.mono (hl.1.trans (hr.1.trans hb0)))
              fun b1 sc hb1 _ => by
                have hExt : rRes.1.IsPrefix b1 := hb0.trans hb1
                let vs := (nodeEdges es m idx).map fun te => te.varAt sp.1 sc.1
                let p := emitEdgeProd b1 vs
                let c := p.1.emitMul (lRes.2 sc) (rRes.2 sc)
                let f := c.1.emitMul p.2 c.2
                have he := emitEdgeProd_spec vs (hs.mono (hl.1.trans (hr.1.trans hExt))) ι y
                have hm1 := p.1.emitMul_spec (lRes.2 sc) (rRes.2 sc) ι y
                have hm2 := c.1.emitMul_spec p.2 c.2 ι y
                have hLlt : lRes.2 sc < lRes.1.gates.length := (hl.2.2 sc).1
                have hRlt : rRes.2 sc < rRes.1.gates.length := (hr.2.2 sc).1
                have hLext : lRes.1.IsPrefix p.1 := hr.1.trans (hExt.trans he.1)
                have hRext : rRes.1.IsPrefix p.1 := hExt.trans he.1
                have hlen_e : (nodeEdges es m idx).length ≤ es.length := List.length_filter_le ..
                change b1.IsPrefix f.1 ∧ f.1.gates.length ≤ b1.gates.length + (2 * es.length + 2) ∧
                  f.2 < f.1.gates.length ∧ f.1.evalWire ι y f.2 = _ ∧ f.1.wireDeg f.2 ≤ _
                refine ⟨he.1.trans (hm1.1.trans hm2.1), ?_, hm2.2.2.1, ?_, ?_⟩
                · rw [hm2.2.1, hm1.2.1, he.2.1]; dsimp only [vs]; rw [List.length_map]; omega
                · rw [hm2.2.2.2.1, hm1.1.evalWire_eq he.2.2.1, he.2.2.2.1, hm1.2.2.2.1,
                    hLext.evalWire_eq hLlt, hRext.evalWire_eq hRlt, (hl.2.2 sc).2.2 ι y, (hr.2.2 sc).2.2 ι y]
                  dsimp only [vs]; simp only [List.map_map, Function.comp_def]; ring
                · rw [hm2.2.2.2.2, hm1.1.wireDeg_eq he.2.2.1, he.2.2.2.2, hm1.2.2.2.2,
                    hLext.wireDeg_eq hLlt, hRext.wireDeg_eq hRlt, hD_eq, Nat.add_mul, Nat.one_mul]
                  dsimp only [vs]; rw [List.length_map]
                  have hdl : lRes.1.wireDeg (lRes.2 sc) ≤ (2 ^ (r + 1) - 1) * es.length := (hl.2.2 sc).2.1
                  have hdr : rRes.1.wireDeg (rRes.2 sc) ≤ (2 ^ (r + 1) - 1) * es.length := (hr.2.2 sc).2.1
                  rw [Nat.mul_assoc]; omega
            have hsum := AlgBuilder.emitSum_spec _ (hs.mono (hl.1.trans (hr.1.trans (hb0.trans hin.1))))
              (fun w hw => (hin.2.2.2.1 w hw).1) ι y
            refine ⟨hin.1.trans hsum.1, ?_, hsum.2.2.1, ?_,
              hsum.2.2.2.2 _ fun w hw => (hin.2.2.2.1 w hw).2⟩
            · rw [hsum.2.1, hin.2.2.1, List.length_finRange]; have := hin.2.1; rw [List.length_finRange] at this; omega
            · rw [hsum.2.2.2.1, hin.2.2.2.2]; rfl
        refine ⟨?_, hfm.1, fun sp => ?_⟩
        · have h1 := hl.2.1; have h2 := hr.2.1; have h3 := hfm.2.1
          rw [List.length_finRange] at h3; rw [hD_eq]; nlinarith
        have hget : ∀ (xs : List Nat) (i : Nat), i < xs.length → xs.getD i 0 ∈ xs := fun xs i hi => by
          rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]; exact List.getElem_mem hi
        have hin := hfm.2.2.2.1 _ (hget _ sp.1 (by rw [hfm.2.2.1, List.length_finRange]; exact sp.isLt))
        refine ⟨hin.1, hin.2, ?_⟩
        have hev := congrArg (fun l : List S => l.getD sp.1 0) hfm.2.2.2.2
        have hi2 : sp.1 < (foldMapList rRes.1 gStep (List.finRange W)).2.length := by
          rw [hfm.2.2.1, List.length_finRange]; exact sp.isLt
        rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem hi2] at hev
        rw [List.getD_eq_getElem?_getD, List.getElem?_map,
          List.getElem?_eq_getElem (by rw [List.length_finRange]; exact sp.isLt), List.getElem_finRange] at hev
        simpa [gStep, lRes, rRes, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi2] using hev
      have h0 := hfl (RingHom.id R) (fun _ => 0)
      exact ⟨hl.1.trans (hr.1.trans h0.2.1), h0.1, fun sp =>
        ⟨(h0.2.2 sp).1, (h0.2.2 sp).2.1, fun {S} _ ι y => ((hfl ι y).2.2 sp).2.2⟩⟩
private theorem injHomPoly_eq_dpVal (R S : Type) [CommRing R] [CommRing S] (h s : Nat) (hh : 1 ≤ h) (hs : 1 ≤ s)
    (y : Fin ((MBT h s).numV * (MBT h s).numV) → S) :
    injHomPoly S (MAT h) (MBT h s) y = dpVal s (mkTreeEdgesU h s) h 0 0 0 y := by
  have hmax : max 1 s = s := Nat.max_eq_right hs
  have hperm := (injHomList_perm_slotTrees (h := h) (s := s) hh).map (fun φ => uHomMonomial (MAT h) φ y)
  unfold injHomPoly; rw [hperm.sum_eq, List.map_map]
  rw [show dpVal s (mkTreeEdgesU h s) h 0 0 0 y = dpVal (max 1 s) (mkTreeEdgesU h s) h 0 0 0 y from by rw [hmax]]
  rw [dpVal_eq_sum_slotTrees]; dsimp only [Function.comp_def]
  refine congrArg List.sum (List.map_congr_left fun tr _ => by
    simpa only [Nat.sub_zero, Nat.zero_mul] using (uHomMonomial_slotMapU_eq tr y).symm)
/-- **Bottom-Up Tree DP Circuit for Undirected `IH` (`CLV18 Lemma 15`, `[CLV18-E5]`):**
Over every `[CommRing R]`, `injHomPoly S (MAT h) (MBT h s)` is computed by an explicit
polynomial-size bounded-degree `AlgCircuit` of size `O(2^h · s^2 · |E(MAT_h)|)` (`0` Baur–Strassen). -/
theorem clv18_lemma15_ih_treeDP (R : Type) [CommRing R] (h s : Nat) (hh : 1 ≤ h) (hs : 1 ≤ s) :
    let V := (MBT h s).numV * (MBT h s).numV
    ∃ C : AlgCircuit R V,
      C.size ≤ 3 + (2 ^ (h + 1) - 1) * (s ^ 2 * (2 * (MAT h).edges.length + 3) + s) + 1 ∧
      C.formalDegree ≤ (2 ^ (h + 1) - 1) * (MAT h).edges.length ∧
      ∀ {S : Type} [CommRing S] (ι : R →+* S) (y : Fin V → S),
        C.evalHom ι y = injHomPoly S (MAT h) (MBT h s) y := by
  let res := buildDP s (mkTreeEdgesU h s) (AlgBuilder.init R _) h 0 0
  let C := res.1.toCircuit (res.2 ⟨0, hs⟩)
  have hsp := buildDP_spec s (mkTreeEdgesU h s) h 0 0 (AlgBuilder.init R _) (AlgBuilder.init_seeded R _).1
  refine ⟨C, ?_, ?_, fun {S} _ ι y => ?_⟩
  · have hlen : (mkTreeEdgesU h s).length = (MAT h).edges.length := List.length_map _
    have hs1 := hsp.2.1; change res.1.gates.length ≤ _ at hs1
    rw [hlen, (AlgBuilder.init_seeded R _).2] at hs1; change res.1.gates.length + 1 ≤ _; omega
  · have hd := (hsp.2.2 ⟨0, hs⟩).2.1
    change res.1.wireDeg (res.2 ⟨0, hs⟩) ≤ (2 ^ (h + 1) - 1) * (mkTreeEdgesU h s).length at hd
    unfold mkTreeEdgesU at hd; rw [List.length_map] at hd; exact hd
  · rw [AlgBuilder.evalHom_toCircuit, (hsp.2.2 ⟨0, hs⟩).2.2 ι y, ← injHomPoly_eq_dpVal R S h s hh hs y]
/-- Height parameter `Nat.log 2 (n + 2) + 1` for `VP`-complete homomorphism families (`1 ≤ vpH n`). -/
def vpH (n : Nat) : Nat := Nat.log 2 (n + 2) + 1
/-- Slot width parameter `n + 1` for `VP`-complete homomorphism families (`1 ≤ vpS n`). -/
def vpS (n : Nat) : Nat := n + 1
private theorem vpH_bounds (n : Nat) : 1 ≤ vpH n ∧ vpH n ≤ n / 2 + 2 ∧ 2 ^ vpH n ≤ 2 * (n + 2) :=
  ⟨Nat.succ_pos _, log_add_two_succ_le n, by
    rw [vpH, Nat.pow_succ']; exact Nat.mul_le_mul_left 2 (Nat.pow_log_le_self 2 (by omega))⟩
private theorem filterMap_len_le {α β : Type} (xs : List α) (f : α → Option β) :
    (xs.filterMap f).length ≤ xs.length := by
  induction xs with | nil => simp | cons x xs ih => dsimp [List.filterMap]; cases f x <;> simp <;> omega
private theorem length_flatMap_le' {α β : Type} (xs : List α) (f : α → List β) (B : Nat)
    (hf : ∀ x ∈ xs, (f x).length ≤ B) : (xs.flatMap f).length ≤ xs.length * B := by
  induction xs with | nil => simp | cons x xs ih =>
    simp only [List.flatMap_cons, List.length_append, List.length_cons, Nat.succ_mul]; rw [Nat.add_comm]
    exact Nat.add_le_add (ih fun y hy => hf y (List.mem_cons_of_mem _ hy)) (hf x (List.mem_cons_self ..))
private theorem mat_edges_len_le (h : Nat) :
    (MAT h).edges.length ≤ (mbtVertList h 1).length * (mbtVertList h 1).length := by
  dsimp only [MAT, MBT, mkUGraphFromAdj, mkUGraph]; rw [List.length_map]
  exact (length_flatMap_le' _ _ _ fun _ _ => filterMap_len_le _ _).trans (by rw [List.length_attach])
private theorem matd_edges_len_le (h : Nat) :
    (MATd h).edges.length ≤ (mbtdVertList h 1).length * (mbtdVertList h 1).length := by
  dsimp only [MATd, MBTd, mkDGraphFromAdj, mkDGraph]; rw [List.length_map]
  exact (length_flatMap_le' _ _ _ fun _ _ => filterMap_len_le _ _).trans (by rw [List.length_attach])
/-- **`VP`-Complete Undirected `IH` Family (`f_{MAT, MBT, IH}`):** `injHomPolyFamily R`
instantiated at `h = Nat.log 2 (n + 2) + 1` and `s = n + 1`. -/
def clv18VPIHFamily (R : Type) [CommRing R] : PolyFamily R :=
  injHomPolyFamily R (fun n => MAT (vpH n)) (fun n => MBT (vpH n) (vpS n))
/-- **Membership `clv18VPIHFamily R ∈ VP` (`InVP R`):** proved constructively via `clv18_lemma15_ih_treeDP`. -/
theorem clv18VPIHFamily_inVP (R : Type) [CommRing R] : InVP R (clv18VPIHFamily R) := by
  have h1 : IsPolyBounded (fun n => 2 ^ vpH n) := ⟨2, 1, fun n => by simpa using (vpH_bounds n).2.2⟩
  have hH : IsPolyBounded vpH := ⟨1, 1, fun n => by have := (vpH_bounds n).2.1; simp; omega⟩
  have hS : IsPolyBounded vpS := ⟨1, 1, fun n => by simp [vpS]⟩
  have hVbd : ∀ (fS : Nat → Nat), IsPolyBounded fS → IsPolyBounded (fun n => (mbtVertList (vpH n) (fS n)).length) :=
    fun fS hfS => isPolyBounded_of_le (fun n => mbtVertList_length_le (vpH n) (fS n))
      (isPolyBounded_mul (isPolyBounded_mul (isPolyBounded_mul
        (isPolyBounded_add (isPolyBounded_mul (isPolyBounded_const 2) hH) (isPolyBounded_const 1)) h1)
        (isPolyBounded_of_le (fun n => show max 1 (fS n) ≤ 1 + fS n by simp only [Nat.max_def]; split_ifs <;> omega)
          (isPolyBounded_add (isPolyBounded_const 1) hfS)))
        (isPolyBounded_add (isPolyBounded_mul (isPolyBounded_const 4) hH) (isPolyBounded_const 4)))
  have hNumV := hVbd vpS hS
  have hVars : IsPolyBounded (clv18VPIHFamily R).numVars := isPolyBounded_mul hNumV hNumV
  have hEdges : IsPolyBounded (fun n => (MAT (vpH n)).edges.length) :=
    isPolyBounded_of_le (fun n => mat_edges_len_le (vpH n))
      (isPolyBounded_mul (hVbd (fun _ => 1) (isPolyBounded_const 1))
        (hVbd (fun _ => 1) (isPolyBounded_const 1)))
  have hPow2 : IsPolyBounded (fun n => 2 ^ (vpH n + 1) - 1) :=
    isPolyBounded_of_le (fun n => Nat.sub_le _ 1)
      (isPolyBounded_of_le (fun n => by rw [Nat.pow_succ]) (isPolyBounded_mul h1 (isPolyBounded_const 2)))
  have hDeg : IsPolyBounded (fun n => (2 ^ (vpH n + 1) - 1) * (MAT (vpH n)).edges.length) :=
    isPolyBounded_mul hPow2 hEdges
  have hSz : IsPolyBounded (fun n =>
      3 + (2 ^ (vpH n + 1) - 1) * ((vpS n) ^ 2 * (2 * (MAT (vpH n)).edges.length + 3) + vpS n) + 1) :=
    isPolyBounded_add (isPolyBounded_add (isPolyBounded_const 3)
      (isPolyBounded_mul hPow2 (isPolyBounded_add (isPolyBounded_mul
        (isPolyBounded_of_le (fun n => by rw [sq]) (isPolyBounded_mul hS hS))
        (isPolyBounded_add (isPolyBounded_mul (isPolyBounded_const 2) hEdges) (isPolyBounded_const 3))) hS)))
      (isPolyBounded_const 1)
  choose C hC using fun n => clv18_lemma15_ih_treeDP R (vpH n) (vpS n) (vpH_bounds n).1 (by simp [vpS])
  obtain ⟨cs, ks, hcs⟩ := hSz; obtain ⟨cd, kd, hcd⟩ := hDeg
  exact ⟨hVars, C, cs, ks, cd, kd, fun n => (hC n).1.trans (hcs n), fun n => (hC n).2.1.trans (hcd n),
    fun n {S} _ ι y => (hC n).2.2 ι y⟩
private theorem dirHomPoly_eq_dpVal (R S : Type) [CommRing R] [CommRing S] (h s : Nat) (hh : 1 ≤ h) (hs : 1 ≤ s)
    (y : Fin ((MBTd h s).numV * (MBTd h s).numV) → S) :
    dirHomPoly S (MATd h) (MBTd h s) y = dpVal s (mkTreeEdgesD h s) h 0 0 0 y := by
  have hmax : max 1 s = s := Nat.max_eq_right hs
  have hperm := (dirHomList_perm_slotTrees (h := h) (s := s) hh).map (fun φ => dHomMonomial (MATd h) φ y)
  unfold dirHomPoly; rw [hperm.sum_eq, List.map_map]
  rw [show dpVal s (mkTreeEdgesD h s) h 0 0 0 y = dpVal (max 1 s) (mkTreeEdgesD h s) h 0 0 0 y from by rw [hmax]]
  rw [dpVal_eq_sum_slotTrees]; dsimp only [Function.comp_def]
  exact congrArg List.sum (List.map_congr_left fun tr _ => by
    simpa only [Nat.sub_zero, Nat.zero_mul] using (dHomMonomial_slotMapD_eq tr y).symm)
/-- **Bottom-Up Tree DP Circuit for Directed `DH` (`CLV18 Lemma 23`, `[CLV18-E5]`):**
Over every `[CommRing R]`, `dirHomPoly S (MATd h) (MBTd h s)` is computed by an explicit
polynomial-size bounded-degree `AlgCircuit` of size `O(2^h · s^2 · |E(MAT^d_h)|)` (`0` Baur–Strassen). -/
theorem clv18_lemma23_dh_treeDP (R : Type) [CommRing R] (h s : Nat) (hh : 1 ≤ h) (hs : 1 ≤ s) :
    let V := (MBTd h s).numV * (MBTd h s).numV
    ∃ C : AlgCircuit R V,
      C.size ≤ 3 + (2 ^ (h + 1) - 1) * (s ^ 2 * (2 * (MATd h).edges.length + 3) + s) + 1 ∧
      C.formalDegree ≤ (2 ^ (h + 1) - 1) * (MATd h).edges.length ∧
      ∀ {S : Type} [CommRing S] (ι : R →+* S) (y : Fin V → S),
        C.evalHom ι y = dirHomPoly S (MATd h) (MBTd h s) y := by
  let res := buildDP s (mkTreeEdgesD h s) (AlgBuilder.init R _) h 0 0
  let C := res.1.toCircuit (res.2 ⟨0, hs⟩)
  have hsp := buildDP_spec s (mkTreeEdgesD h s) h 0 0 (AlgBuilder.init R _) (AlgBuilder.init_seeded R _).1
  refine ⟨C, ?_, ?_, fun {S} _ ι y => ?_⟩
  · have hlen : (mkTreeEdgesD h s).length = (MATd h).edges.length := List.length_map _
    have hs1 := hsp.2.1; change res.1.gates.length ≤ _ at hs1
    rw [hlen, (AlgBuilder.init_seeded R _).2] at hs1; change res.1.gates.length + 1 ≤ _; omega
  · have hd := (hsp.2.2 ⟨0, hs⟩).2.1
    change res.1.wireDeg (res.2 ⟨0, hs⟩) ≤ (2 ^ (h + 1) - 1) * (mkTreeEdgesD h s).length at hd
    unfold mkTreeEdgesD at hd; rw [List.length_map] at hd; exact hd
  · rw [AlgBuilder.evalHom_toCircuit, (hsp.2.2 ⟨0, hs⟩).2.2 ι y, ← dirHomPoly_eq_dpVal R S h s hh hs y]
/-- **`VP`-Complete Directed `DH` Family (`f_{MAT^d, MBT^d, DH}`):** `dirHomPolyFamily R` at `(vpH n, vpS n)`. -/
def clv18VPDHFamily (R : Type) [CommRing R] : PolyFamily R :=
  dirHomPolyFamily R (fun n => MATd (vpH n)) (fun n => MBTd (vpH n) (vpS n))
/-- **`VP`-Complete Directed Injective `IDH` Family (`f_{MAT^d, MBT^d, IDH}`):** `injDirHomPolyFamily R`. -/
def clv18VPIDHFamily (R : Type) [CommRing R] : PolyFamily R :=
  injDirHomPolyFamily R (fun n => MATd (vpH n)) (fun n => MBTd (vpH n) (vpS n))
/-- **Directed Rigidity Collapse (`DH = IDH`):** `clv18VPDHFamily R` and `clv18VPIDHFamily R` evaluate
identically on every algebra `(S, ι)` and input `y` (`[CLV18-E7]`). -/
theorem clv18_vpdh_eq_vpidh (R : Type) [CommRing R] : clv18VPDHFamily R = clv18VPIDHFamily R := by
  have hev : (fun {S : Type} [CommRing S] (_ : R →+* S) (n : Nat)
        (y : Fin ((MBTd (vpH n) (vpS n)).numV * (MBTd (vpH n) (vpS n)).numV) → S) =>
        dirHomPoly S (MATd (vpH n)) (MBTd (vpH n) (vpS n)) y) =
      (fun {S : Type} [CommRing S] (_ : R →+* S) (n : Nat)
        (y : Fin ((MBTd (vpH n) (vpS n)).numV * (MBTd (vpH n) (vpS n)).numV) → S) =>
        injDirHomPoly S (MATd (vpH n)) (MBTd (vpH n) (vpS n)) y) := by
    funext S _ ι n y
    exact dirHomPoly_eq_injDirHomPoly S (MATd (vpH n)) (MBTd (vpH n) (vpS n))
      (fun φ hh => (clv18_lemma22_dh_rigidity (vpH_bounds n).1 φ hh).2) y
  dsimp only [clv18VPDHFamily, clv18VPIDHFamily, dirHomPolyFamily, injDirHomPolyFamily]
  congr 1
/-- **Membership `clv18VPDHFamily R ∈ VP` (`InVP R`):** proved constructively via `clv18_lemma23_dh_treeDP`. -/
theorem clv18VPDHFamily_inVP (R : Type) [CommRing R] : InVP R (clv18VPDHFamily R) := by
  have h1 : IsPolyBounded (fun n => 2 ^ vpH n) := ⟨2, 1, fun n => by simpa using (vpH_bounds n).2.2⟩
  have hH : IsPolyBounded vpH := ⟨1, 1, fun n => by have := (vpH_bounds n).2.1; simp; omega⟩
  have hS : IsPolyBounded vpS := ⟨1, 1, fun n => by simp [vpS]⟩
  have hVbd : ∀ (fS : Nat → Nat), IsPolyBounded fS → IsPolyBounded (fun n => (mbtdVertList (vpH n) (fS n)).length) :=
    fun fS hfS => isPolyBounded_of_le (fun n => mbtdVertList_length_le (vpH n) (fS n))
      (isPolyBounded_mul (isPolyBounded_mul (isPolyBounded_mul
        (isPolyBounded_add (isPolyBounded_mul (isPolyBounded_const 2) hH) (isPolyBounded_const 1)) h1)
        (isPolyBounded_of_le (fun n => show max 1 (fS n) ≤ 1 + fS n by simp only [Nat.max_def]; split_ifs <;> omega)
          (isPolyBounded_add (isPolyBounded_const 1) hfS)))
        (isPolyBounded_const 13))
  have hNumV := hVbd vpS hS
  have hVars : IsPolyBounded (clv18VPDHFamily R).numVars := isPolyBounded_mul hNumV hNumV
  have hEdges : IsPolyBounded (fun n => (MATd (vpH n)).edges.length) :=
    isPolyBounded_of_le (fun n => matd_edges_len_le (vpH n))
      (isPolyBounded_mul (hVbd (fun _ => 1) (isPolyBounded_const 1))
        (hVbd (fun _ => 1) (isPolyBounded_const 1)))
  have hPow2 : IsPolyBounded (fun n => 2 ^ (vpH n + 1) - 1) :=
    isPolyBounded_of_le (fun n => Nat.sub_le _ 1)
      (isPolyBounded_of_le (fun n => by rw [Nat.pow_succ]) (isPolyBounded_mul h1 (isPolyBounded_const 2)))
  have hDeg : IsPolyBounded (fun n => (2 ^ (vpH n + 1) - 1) * (MATd (vpH n)).edges.length) :=
    isPolyBounded_mul hPow2 hEdges
  have hSz : IsPolyBounded (fun n =>
      3 + (2 ^ (vpH n + 1) - 1) * ((vpS n) ^ 2 * (2 * (MATd (vpH n)).edges.length + 3) + vpS n) + 1) :=
    isPolyBounded_add (isPolyBounded_add (isPolyBounded_const 3)
      (isPolyBounded_mul hPow2 (isPolyBounded_add (isPolyBounded_mul
        (isPolyBounded_of_le (fun n => by rw [sq]) (isPolyBounded_mul hS hS))
        (isPolyBounded_add (isPolyBounded_mul (isPolyBounded_const 2) hEdges) (isPolyBounded_const 3))) hS)))
      (isPolyBounded_const 1)
  choose C hC using fun n => clv18_lemma23_dh_treeDP R (vpH n) (vpS n) (vpH_bounds n).1 (by simp [vpS])
  obtain ⟨cs, ks, hcs⟩ := hSz; obtain ⟨cd, kd, hcd⟩ := hDeg
  exact ⟨hVars, C, cs, ks, cd, kd, fun n => (hC n).1.trans (hcs n), fun n => (hC n).2.1.trans (hcd n),
    fun n {S} _ ι y => (hC n).2.2 ι y⟩

/-! ## Section 4: Width-Preserving Layered Alternating Embedding (`Lemma 12`, `[CLV18-E4]`) -/

/-- Layered alternating-circuit specification (`stepWeight m idx sp sc`, `leafWeight idx sp`) of
height `h` and block width `W` over `N` variables, avoiding exponential `W ^ h` expansion. -/
structure CLV18AltCirc (R : Type) (N W h : Nat) where
  stepWeight : Nat → Nat → Nat → Nat → PProjAtom R N
  leafWeight : Nat → Nat → PProjAtom R N

/-- Inductive algebraic value of `A : CLV18AltCirc R N W h` at subtree `(r, m, idx)` with incoming
even-layer slot `sp` (`m + r = h`). -/
def CLV18AltCirc.evalSub {R S : Type} [CommRing R] [CommRing S] {N W h : Nat}
    (A : CLV18AltCirc R N W h) (ι : R →+* S) (x : Fin N → S) : Nat → Nat → Nat → Nat → S
  | 0, _, idx, sp => (A.leafWeight idx sp).eval ι x
  | r + 1, m, idx, sp => ((List.finRange W).map fun sc =>
      (A.stepWeight m idx sp sc.1).eval ι x *
        A.evalSub ι x r (m + 1) (2 * idx) sc.1 *
        A.evalSub ι x r (m + 1) (2 * idx + 1) sc.1).sum

/-- Total polynomial computed by `A : CLV18AltCirc R N W h` at root `(h, 0, 0, 0)`. -/
def CLV18AltCirc.eval {R S : Type} [CommRing R] [CommRing S] {N W h : Nat}
    (A : CLV18AltCirc R N W h) (ι : R →+* S) (x : Fin N → S) : S :=
  A.evalSub ι x h 0 0 0

private def divModFin (N : Nat) (v : Fin (N * N)) : Fin N × Fin N :=
  have hN : 0 < N := Nat.pos_of_ne_zero fun h => by subst h; exact Nat.not_lt_zero _ v.isLt
  (⟨v.1 / N, Nat.div_lt_of_lt_mul v.isLt⟩, ⟨v.1 % N, Nat.mod_lt _ hN⟩)
private theorem divModFin_uEdgeVar (N : Nat) (a b : Fin N) :
    divModFin N (uEdgeVar N a b) = (a, b) ∨ divModFin N (uEdgeVar N a b) = (b, a) := by
  have hN : 0 < N := Nat.pos_of_ne_zero fun h => by subst h; exact a.elim0
  have hdiv : (min a.1 b.1 * N + max a.1 b.1) / N = min a.1 b.1 := by
    rw [Nat.mul_comm, Nat.mul_add_div hN, Nat.div_eq_of_lt (max_lt a.isLt b.isLt), Nat.add_zero]
  have hmod : (min a.1 b.1 * N + max a.1 b.1) % N = max a.1 b.1 := by
    rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt (max_lt a.isLt b.isLt)]
  dsimp only [divModFin, uEdgeVar]
  rcases Nat.le_total a.1 b.1 with h | h
  · left; ext <;> [simpa [Nat.min_eq_left h] using hdiv; simpa [Nat.max_eq_right h] using hmod]
  · right; ext <;> [simpa [Nat.min_eq_right h] using hdiv; simpa [Nat.max_eq_left h] using hmod]
private theorem divModFin_dEdgeVar (N : Nat) (a b : Fin N) : divModFin N (dEdgeVar N a b) = (a, b) := by
  have hN : 0 < N := Nat.pos_of_ne_zero fun h => by subst h; exact a.elim0
  ext <;> dsimp only [divModFin, dEdgeVar]
  · rw [Nat.mul_comm, Nat.mul_add_div hN, Nat.div_eq_of_lt b.isLt, Nat.add_zero]
  · rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt b.isLt]
private def uStepB (dA dB : Nat × Nat × Nat × Nat) : Bool :=
  dA.1 % 2 == 0 && dB.1 == dA.1 + 1 && dB.2.1 == dA.2.1 && dA.2.2.2 == 1 && dB.2.2.2 == 1
private def uLeafB (h : Nat) (dA dB : Nat × Nat × Nat × Nat) : Bool :=
  dA.1 == 2 * h && dB.1 == 2 * h && dB.2.1 == dA.2.1 && dB.2.2.1 == dA.2.2.1 &&
    dA.2.2.2 == 0 && dB.2.2.2 == mbtUCycleLen (2 * h) dA.2.1
private def uPickAtom {R : Type} [CommRing R] {N W h : Nat} (A : CLV18AltCirc R N W h)
    (dA dB : Nat × Nat × Nat × Nat) : PProjAtom R N :=
  if uStepB dA dB then A.stepWeight (dA.1 / 2) dA.2.1 dA.2.2.1 dB.2.2.1
  else if uLeafB h dA dB then A.leafWeight dA.2.1 dA.2.2.1 else .const 1
private theorem uPick_step {R : Type} [CommRing R] {N W h : Nat} (A : CLV18AltCirc R N W h)
    (dA dB : Nat × Nat × Nat × Nat) (hs : uStepB dA dB = true) :
    uPickAtom A dA dB = A.stepWeight (dA.1 / 2) dA.2.1 dA.2.2.1 dB.2.2.1 := by
  simp [uPickAtom, hs]
private theorem uPick_leaf {R : Type} [CommRing R] {N W h : Nat} (A : CLV18AltCirc R N W h)
    (dA dB : Nat × Nat × Nat × Nat) (hs : uStepB dA dB = false) (hl : uLeafB h dA dB = true) :
    uPickAtom A dA dB = A.leafWeight dA.2.1 dA.2.2.1 := by
  simp [uPickAtom, hs, hl]
/-- Explicit `p`-projection variable substitution compiling `A : CLV18AltCirc R N W h` onto the
undirected edge variables of `MBT h W` (`[CLV18-E4]`). -/
def uProjAtom {R : Type} [CommRing R] {N W h : Nat} (A : CLV18AltCirc R N W h)
    (v : Fin ((MBT h W).numV * (MBT h W).numV)) : PProjAtom R N :=
  let (u1, u2) := divModFin (MBT h W).numV v; let d1 := mbtDecode h W u1; let d2 := mbtDecode h W u2
  if uStepB d1 d2 || uLeafB h d1 d2 then uPickAtom A d1 d2 else uPickAtom A d2 d1
private def dStepB (dA dB : Nat × Nat × Nat × Nat) : Bool :=
  dA.1 % 2 == 0 && dB.1 == dA.1 + 1 && dB.2.1 == dA.2.1 && dA.2.2.2 == 0 && dB.2.2.2 == 0
private def dLeafB (h : Nat) (dA dB : Nat × Nat × Nat × Nat) : Bool :=
  dA.1 == 2 * h && dB.1 == 2 * h && dB.2.1 == dA.2.1 && dB.2.2.1 == dA.2.2.1 &&
    dA.2.2.2 == 0 && dB.2.2.2 == 1
/-- Explicit `p`-projection variable substitution compiling `A : CLV18AltCirc R N W h` onto the
directed edge variables of `MBTd h W` (`[CLV18-E4]`). -/
def dProjAtom {R : Type} [CommRing R] {N W h : Nat} (A : CLV18AltCirc R N W h)
    (v : Fin ((MBTd h W).numV * (MBTd h W).numV)) : PProjAtom R N :=
  let (u1, u2) := divModFin (MBTd h W).numV v; let d1 := mbtdDecode h W u1; let d2 := mbtdDecode h W u2
  if dStepB d1 d2 then A.stepWeight (d1.1 / 2) d1.2.1 d1.2.2.1 d2.2.2.1
  else if dLeafB h d1 d2 then A.leafWeight d1.2.1 d1.2.2.1 else .const 1
private theorem uProjAtom_uEdgeVar {R : Type} [CommRing R] {N W h : Nat} (A : CLV18AltCirc R N W h)
    (a b : Fin (MBT h W).numV) :
    let dA := mbtDecode h W a; let dB := mbtDecode h W b
    uStepB dA dB = true ∨ uLeafB h dA dB = true →
    uProjAtom A (uEdgeVar (MBT h W).numV a b) = uPickAtom A dA dB := by
  intro dA dB hor; dsimp only [uProjAtom]
  have hasym : ¬ (uStepB dB dA = true ∨ uLeafB h dB dA = true) := by
    rcases hor with hs | hl
    · simp only [uStepB, Bool.and_eq_true, beq_iff_eq] at hs
      rintro (hc | hc) <;> simp only [uStepB, uLeafB, Bool.and_eq_true, beq_iff_eq] at hc <;> omega
    · simp only [uLeafB, Bool.and_eq_true, beq_iff_eq] at hl
      have hL := (mbt_ucyc_odd (j := 2 * h) (idx := dA.2.1) (by omega)).1
      rintro (hc | hc) <;> simp only [uStepB, uLeafB, Bool.and_eq_true, beq_iff_eq] at hc <;> omega
  rcases divModFin_uEdgeVar (MBT h W).numV a b with hp | hp <;> rw [hp]
  · dsimp only [dA, dB] at hor ⊢; simp [hor]
  · dsimp only [dA, dB] at hasym ⊢; simp [hasym]
private theorem uProjAtom_const1 {R : Type} [CommRing R] {N W h : Nat} (A : CLV18AltCirc R N W h)
    (a b : Fin (MBT h W).numV) (h1 : uStepB (mbtDecode h W a) (mbtDecode h W b) = false)
    (h2 : uLeafB h (mbtDecode h W a) (mbtDecode h W b) = false)
    (h3 : uStepB (mbtDecode h W b) (mbtDecode h W a) = false)
    (h4 : uLeafB h (mbtDecode h W b) (mbtDecode h W a) = false) :
    uProjAtom A (uEdgeVar (MBT h W).numV a b) = .const 1 := by
  dsimp only [uProjAtom]
  rcases divModFin_uEdgeVar (MBT h W).numV a b with hp | hp <;> rw [hp] <;>
    simp [uPickAtom, h1, h2, h3, h4]
private theorem filterMap_pair_nodup {α : Type} (u : α) (ys : List α) (hnd : ys.Nodup) (adj : α → α → Bool) :
    (ys.filterMap fun v => if adj u v then some (u, v) else none).Nodup := by
  induction ys with | nil => simp | cons y ys ih =>
    have hc := List.nodup_cons.mp hnd; dsimp only [List.filterMap]; split_ifs
    · refine List.nodup_cons.mpr ⟨fun hm => hc.1 ?_, ih hc.2⟩
      simp only [List.mem_filterMap] at hm
      obtain ⟨z, hz, hp⟩ := hm; split_ifs at hp; simp only [Option.some.injEq, Prod.mk.injEq] at hp; exact hp.2 ▸ hz
    · exact ih hc.2
private theorem mkEdgesFromAdj_nodup {α β : Type} (xs : List α) (hnd : xs.Nodup)
    (adj : α → α → Bool) (f : α × α → β) (hf : Function.Injective f) :
    ((xs.flatMap fun u => xs.filterMap fun v => if adj u v then some (u, v) else none).map f).Nodup := by
  refine (List.nodup_flatMap.mpr ⟨fun u _ => filterMap_pair_nodup u xs hnd adj,
    hnd.pairwise_of_forall_ne fun u1 u2 _ _ hne => List.disjoint_left.mpr fun p h1 h2 => ?_⟩).map hf
  simp only [List.mem_filterMap] at h1 h2
  obtain ⟨_, _, hp1⟩ := h1; obtain ⟨_, _, hp2⟩ := h2
  split_ifs at hp1; split_ifs at hp2; simp only [Option.some.injEq] at hp1 hp2
  exact hne (congrArg Prod.fst (hp1.trans hp2.symm))
private theorem mat_edges_nodup (h : Nat) : (MAT h).edges.Nodup := by
  dsimp only [MAT, MBT, mkUGraphFromAdj, mkUGraph]
  exact mkEdgesFromAdj_nodup (mbtVertList h 1).attach (List.nodup_attach.mpr (mbtVertList_nodup h 1)) _
    (fun p => (mbtEnum h 1 p.1, mbtEnum h 1 p.2)) fun p q hp => by
      dsimp at hp; rw [Prod.ext_iff] at hp ⊢
      exact ⟨(mbtEnum h 1).injective hp.1, (mbtEnum h 1).injective hp.2⟩
private theorem matd_edges_nodup (h : Nat) : (MATd h).edges.Nodup := by
  dsimp only [MATd, MBTd, mkDGraphFromAdj, mkDGraph]
  exact mkEdgesFromAdj_nodup (mbtdVertList h 1).attach (List.nodup_attach.mpr (mbtdVertList_nodup h 1)) _
    (fun p => (mbtdEnum h 1 p.1, mbtdEnum h 1 p.2)) fun p q hp => by
      dsimp at hp; rw [Prod.ext_iff] at hp ⊢
      exact ⟨(mbtdEnum h 1).injective hp.1, (mbtdEnum h 1).injective hp.2⟩
private theorem mem_mat_edges_iff {h : Nat} (e : Fin (MAT h).numV × Fin (MAT h).numV) :
    e ∈ (MAT h).edges ↔ mbtAdjB (mbtDecode h 1 e.1) (mbtDecode h 1 e.2) = true := by
  constructor
  · exact mbt_edge_adjB
  · intro hadj
    let e' : Fin (mbtVertList h 1).length × Fin (mbtVertList h 1).length := e
    let es0 := ((mbtVertList h 1).attach.flatMap fun u => (mbtVertList h 1).attach.filterMap fun v =>
      if mbtAdjB u.1 v.1 then some (u, v) else none).map fun p => (mbtEnum h 1 p.1, mbtEnum h 1 p.2)
    change e' ∈ es0; dsimp only [es0]; rw [List.mem_map]
    refine ⟨((mbtEnum h 1).symm e.1, (mbtEnum h 1).symm e.2), ?_, ?_⟩
    · simp only [List.mem_flatMap, List.mem_filterMap]
      exact ⟨(mbtEnum h 1).symm e.1, List.mem_attach _ _, (mbtEnum h 1).symm e.2, List.mem_attach _ _,
        by simp [show mbtAdjB ((mbtEnum h 1).symm e.1).1 ((mbtEnum h 1).symm e.2).1 = true from hadj]⟩
    · exact Prod.ext ((mbtEnum h 1).apply_symm_apply e.1) ((mbtEnum h 1).apply_symm_apply e.2)
private theorem mem_matd_edges_iff {h : Nat} (e : Fin (MATd h).numV × Fin (MATd h).numV) :
    e ∈ (MATd h).edges ↔ mbtdAdjB (mbtdDecode h 1 e.1) (mbtdDecode h 1 e.2) = true := by
  constructor
  · exact mbtd_edge_adjB
  · intro hadj
    let e' : Fin (mbtdVertList h 1).length × Fin (mbtdVertList h 1).length := e
    let es0 := ((mbtdVertList h 1).attach.flatMap fun u => (mbtdVertList h 1).attach.filterMap fun v =>
      if mbtdAdjB u.1 v.1 then some (u, v) else none).map fun p => (mbtdEnum h 1 p.1, mbtdEnum h 1 p.2)
    change e' ∈ es0; dsimp only [es0]; rw [List.mem_map]
    refine ⟨((mbtdEnum h 1).symm e.1, (mbtdEnum h 1).symm e.2), ?_, ?_⟩
    · simp only [List.mem_flatMap, List.mem_filterMap]
      exact ⟨(mbtdEnum h 1).symm e.1, List.mem_attach _ _, (mbtdEnum h 1).symm e.2, List.mem_attach _ _,
        by simp [show mbtdAdjB ((mbtdEnum h 1).symm e.1).1 ((mbtdEnum h 1).symm e.2).1 = true from hadj]⟩
    · exact Prod.ext ((mbtdEnum h 1).apply_symm_apply e.1) ((mbtdEnum h 1).apply_symm_apply e.2)
private theorem list_prod_map_eq_single {α S : Type} [CommMonoid S] {xs : List α} (hnd : xs.Nodup)
    (f : α → S) (x₀ : α) (hx₀ : x₀ ∈ xs) (h1 : ∀ x ∈ xs, x ≠ x₀ → f x = 1) : (xs.map f).prod = f x₀ := by
  induction xs with | nil => cases hx₀ | cons y ys ih =>
    simp only [List.map_cons, List.prod_cons]
    rcases List.mem_cons.mp hx₀ with rfl | hmem
    · have ho : (ys.map f).prod = 1 := List.prod_eq_one fun z hz => by
        obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hz
        exact h1 x (List.mem_cons_of_mem _ hx) fun heq => (List.nodup_cons.mp hnd).1 (heq ▸ hx)
      rw [ho, mul_one]
    · rw [h1 y List.mem_cons_self (fun heq => (List.nodup_cons.mp hnd).1 (heq ▸ hmem)),
        one_mul, ih (List.nodup_cons.mp hnd).2 hmem fun x hx hne => h1 x (List.mem_cons_of_mem _ hx) hne]
private theorem nodeEdges_u_step {R S : Type} [CommRing R] [CommRing S] {N W h : Nat}
    (A : CLV18AltCirc R N W h) (ι : R →+* S) (x : Fin N → S) (m idx sp sc : Nat)
    (hm : m < h) (hi : idx < atLayerSize (2 * m)) (hsp : sp < mbtSlots W (2 * m)) (hsc : sc < mbtSlots W (2 * m + 1)) :
    ((nodeEdges (mkTreeEdgesU h W) m idx).map fun te => (uProjAtom A (te.varAt sp sc)).eval ι x).prod =
      (A.stepWeight m idx sp sc).eval ι x := by
  let pFilt : Fin (MAT h).numV × Fin (MAT h).numV → Bool :=
    fun e => (mbtDecode h 1 e.1).1 / 2 == m && (mbtDecode h 1 e.1).2.1 == idx
  have heq : nodeEdges (mkTreeEdgesU h W) m idx = ((MAT h).edges.filter pFilt).map (fun e =>
      let d1 := mbtDecode h 1 e.1; let d2 := mbtDecode h 1 e.2; let m0 := d1.1 / 2
      ⟨m0, d1.2.1, fun a b => uEdgeVar (MBT h W).numV (mbtVertex h W d1.1 d1.2.1 (localSlot m0 a b d1.1) d1.2.2.2)
        (mbtVertex h W d2.1 d2.2.1 (localSlot m0 a b d2.1) d2.2.2.2)⟩) := by
    unfold nodeEdges mkTreeEdgesU; rw [List.filter_map]; rfl
  rw [heq, List.map_map]; dsimp only [Function.comp_def]
  let u₀ : Fin (MAT h).numV := mbtVertex h 1 (2 * m) idx 0 1
  let v₀ : Fin (MAT h).numV := mbtVertex h 1 (2 * m + 1) idx 0 1
  have hu₀_mem : (2 * m, idx, 0, 1) ∈ mbtVertList h 1 :=
    mbt_mem_core (2 * m) idx 0 (by omega) hi (by simp [mbtSlots])
  have hv₀_mem : (2 * m + 1, idx, 0, 1) ∈ mbtVertList h 1 :=
    mbt_mem_core (2 * m + 1) idx 0 (by omega)
      (by simpa [atLayerSize, show (2 * m + 1) / 2 = m by omega] using hi) (by simp [mbtSlots])
  have he₀_mem : (u₀, v₀) ∈ (MAT h).edges.filter pFilt := List.mem_filter.mpr ⟨(mem_mat_edges_iff _).mpr (by
    rw [mbtDecode_mbtVertex hu₀_mem, mbtDecode_mbtVertex hv₀_mem, mbtAdjB_iff, treeCoreAdjB_iff]
    exact Or.inl ⟨rfl, rfl, rfl, Or.inl ⟨by omega, rfl⟩⟩),
    by simp [pFilt, u₀, mbtDecode_mbtVertex hu₀_mem, Nat.mul_div_right _ (by omega : 0 < 2)]⟩
  have h1 : ∀ e ∈ (MAT h).edges.filter pFilt, e ≠ (u₀, v₀) →
      (uProjAtom A (uEdgeVar (MBT h W).numV
        (mbtVertex h W (mbtDecode h 1 e.1).1 (mbtDecode h 1 e.1).2.1
          (localSlot ((mbtDecode h 1 e.1).1 / 2) sp sc (mbtDecode h 1 e.1).1) (mbtDecode h 1 e.1).2.2.2)
        (mbtVertex h W (mbtDecode h 1 e.2).1 (mbtDecode h 1 e.2).2.1
          (localSlot ((mbtDecode h 1 e.1).1 / 2) sp sc (mbtDecode h 1 e.2).1)
          (mbtDecode h 1 e.2).2.2.2))).eval ι x = 1 := fun e he hne => by
    rw [List.mem_filter, mem_mat_edges_iff] at he; obtain ⟨hadj, hf⟩ := he
    simp only [pFilt, Bool.and_eq_true, beq_iff_eq] at hf; obtain ⟨hdm, hdi⟩ := hf
    obtain ⟨hj1, hi1, hs1, hp1⟩ := dec_mbt e.1; obtain ⟨hj2, hi2, hs2, hp2⟩ := dec_mbt e.2
    have hms1 : ((mbtDecode h 1 e.1).1, (mbtDecode h 1 e.1).2.1,
        localSlot m sp sc (mbtDecode h 1 e.1).1, (mbtDecode h 1 e.1).2.2.2) ∈ mbtVertList h W := by
      refine (mem_mbtVertList_iff ..).mpr ⟨hj1, hi1, ?_, hp1⟩
      dsimp only [localSlot]; split_ifs with h0
      · simpa [h0] using hsp
      · rcases (mbtAdjB_iff _ _).mp hadj with hc | hcyc
        · obtain ⟨_, _, hj', _⟩ := (treeCoreAdjB_iff 1 _ _).mp hc
          have hd1o : (mbtDecode h 1 e.1).1 = 2 * m + 1 := by omega
          simpa [hd1o] using hsc
        · have hce := hcyc.1; omega
    have hms2 : ((mbtDecode h 1 e.2).1, (mbtDecode h 1 e.2).2.1,
        localSlot m sp sc (mbtDecode h 1 e.2).1, (mbtDecode h 1 e.2).2.2.2) ∈ mbtVertList h W := by
      refine (mem_mbtVertList_iff ..).mpr ⟨hj2, hi2, ?_, hp2⟩
      dsimp only [localSlot]; split_ifs with h0
      · simpa [h0] using hsp
      · rcases (mbtAdjB_iff _ _).mp hadj with hc | hcyc
        · obtain ⟨_, _, hj', hbr⟩ := (treeCoreAdjB_iff 1 _ _).mp hc
          rcases hbr with ⟨hev, _⟩ | ⟨hod, _⟩
          · have : (mbtDecode h 1 e.2).1 = 2 * m + 1 := by omega
            simpa [this] using hsc
          · have : (mbtDecode h 1 e.2).1 = 2 * m + 2 := by omega
            rw [this]; unfold mbtSlots at hsc ⊢; split_ifs at hsc ⊢ <;> omega
        · have hce1 := hcyc.1; have hce2 := hcyc.2.1; omega
    rw [hdm, uProjAtom_const1 A _ _ ?_ ?_ ?_ ?_]; simp [PProjAtom.eval]
    all_goals
      rw [mbtDecode_mbtVertex hms1, mbtDecode_mbtVertex hms2]
      apply Bool.eq_false_iff.mpr; intro hc
      simp only [uStepB, uLeafB, Bool.and_eq_true, beq_iff_eq] at hc
    · have hc1 : (mbtDecode h 1 e.1).1 % 2 = 0 := hc.1.1.1.1
      have hc2 : (mbtDecode h 1 e.2).1 = (mbtDecode h 1 e.1).1 + 1 := hc.1.1.1.2
      have hci : (mbtDecode h 1 e.2).2.1 = (mbtDecode h 1 e.1).2.1 := hc.1.1.2
      have hcp1 : (mbtDecode h 1 e.1).2.2.2 = 1 := hc.1.2; have hcp2 : (mbtDecode h 1 e.2).2.2.2 = 1 := hc.2
      have hs01 : (mbtDecode h 1 e.1).2.2.1 = 0 := by unfold mbtSlots at hs1; split_ifs at hs1 <;> omega
      have hs02 : (mbtDecode h 1 e.2).2.2.1 = 0 := by unfold mbtSlots at hs2; split_ifs at hs2 <;> omega
      have he1 : e.1 = u₀ := mbt_dec_inj (by rw [mbtDecode_mbtVertex hu₀_mem]; ext <;> dsimp only <;> omega)
      have he2 : e.2 = v₀ := mbt_dec_inj (by rw [mbtDecode_mbtVertex hv₀_mem]; ext <;> dsimp only <;> omega)
      exact hne (Prod.ext he1 he2)
    · omega
    · rcases (mbtAdjB_iff _ _).mp hadj with hc' | hcyc <;>
        [have := ((treeCoreAdjB_iff 1 _ _).mp hc').2.2.1; have := hcyc.2.1] <;> omega
    · omega
  rw [list_prod_map_eq_single ((mat_edges_nodup h).filter _) _ _ he₀_mem h1]; dsimp only
  have hu_s : (2 * m, idx, sp, 1) ∈ mbtVertList h W := mbt_mem_core (2 * m) idx sp (by omega) hi hsp
  have hv_s : (2 * m + 1, idx, sc, 1) ∈ mbtVertList h W :=
    mbt_mem_core (2 * m + 1) idx sc (by omega) (by simpa [atLayerSize, show (2 * m + 1) / 2 = m by omega] using hi) hsc
  rw [mbtDecode_mbtVertex hu₀_mem, mbtDecode_mbtVertex hv₀_mem, Nat.mul_div_right _ (by omega : 0 < 2)]
  simp only [localSlot, ↓reduceIte, show 2 * m + 1 ≠ 2 * m by omega]
  rw [uProjAtom_uEdgeVar A _ _ (Or.inl (by rw [mbtDecode_mbtVertex hu_s, mbtDecode_mbtVertex hv_s]; simp [uStepB])),
    uPick_step A _ _ (by rw [mbtDecode_mbtVertex hu_s, mbtDecode_mbtVertex hv_s]; simp [uStepB]),
    mbtDecode_mbtVertex hu_s, mbtDecode_mbtVertex hv_s, Nat.mul_div_right _ (by omega : 0 < 2)]
private theorem nodeEdges_u_leaf {R S : Type} [CommRing R] [CommRing S] {N W h : Nat}
    (A : CLV18AltCirc R N W h) (ι : R →+* S) (x : Fin N → S) (idx sp : Nat)
    (hi : idx < atLayerSize (2 * h)) (hsp : sp < mbtSlots W (2 * h)) :
    ((nodeEdges (mkTreeEdgesU h W) h idx).map fun te => (uProjAtom A (te.varAt sp 0)).eval ι x).prod =
      (A.leafWeight idx sp).eval ι x := by
  let pFilt : Fin (MAT h).numV × Fin (MAT h).numV → Bool :=
    fun e => (mbtDecode h 1 e.1).1 / 2 == h && (mbtDecode h 1 e.1).2.1 == idx
  have heq : nodeEdges (mkTreeEdgesU h W) h idx = ((MAT h).edges.filter pFilt).map (fun e =>
      let d1 := mbtDecode h 1 e.1; let d2 := mbtDecode h 1 e.2; let m0 := d1.1 / 2
      ⟨m0, d1.2.1, fun a b => uEdgeVar (MBT h W).numV (mbtVertex h W d1.1 d1.2.1 (localSlot m0 a b d1.1) d1.2.2.2)
        (mbtVertex h W d2.1 d2.2.1 (localSlot m0 a b d2.1) d2.2.2.2)⟩) := by
    unfold nodeEdges mkTreeEdgesU; rw [List.filter_map]; rfl
  rw [heq, List.map_map]; dsimp only [Function.comp_def]
  let L := mbtUCycleLen (2 * h) idx; have hL := (mbt_ucyc_odd (j := 2 * h) (idx := idx) (by omega)).1
  let u₀ : Fin (MAT h).numV := mbtVertex h 1 (2 * h) idx 0 0
  let v₀ : Fin (MAT h).numV := mbtVertex h 1 (2 * h) idx 0 L
  have hu₀_mem : (2 * h, idx, 0, 0) ∈ mbtVertList h 1 :=
    mbt_mem_even (2 * h) idx 0 0 (by omega) (by omega) hi (by simp [mbtSlots]) (by omega)
  have hv₀_mem : (2 * h, idx, 0, L) ∈ mbtVertList h 1 :=
    mbt_mem_even (2 * h) idx 0 L (by omega) (by omega) hi (by simp [mbtSlots]) (by omega)
  have he₀_mem : (u₀, v₀) ∈ (MAT h).edges.filter pFilt := List.mem_filter.mpr ⟨(mem_mat_edges_iff _).mpr (by
    rw [mbtDecode_mbtVertex hu₀_mem, mbtDecode_mbtVertex hv₀_mem, mbtAdjB_iff]; right; simp [L]),
    by simp [pFilt, u₀, mbtDecode_mbtVertex hu₀_mem, Nat.mul_div_right _ (by omega : 0 < 2)]⟩
  have h1 : ∀ e ∈ (MAT h).edges.filter pFilt, e ≠ (u₀, v₀) →
      (uProjAtom A (uEdgeVar (MBT h W).numV
        (mbtVertex h W (mbtDecode h 1 e.1).1 (mbtDecode h 1 e.1).2.1
          (localSlot ((mbtDecode h 1 e.1).1 / 2) sp 0 (mbtDecode h 1 e.1).1) (mbtDecode h 1 e.1).2.2.2)
        (mbtVertex h W (mbtDecode h 1 e.2).1 (mbtDecode h 1 e.2).2.1
          (localSlot ((mbtDecode h 1 e.1).1 / 2) sp 0 (mbtDecode h 1 e.2).1)
          (mbtDecode h 1 e.2).2.2.2))).eval ι x = 1 := fun e he hne => by
    rw [List.mem_filter, mem_mat_edges_iff] at he; obtain ⟨hadj, hf⟩ := he
    simp only [pFilt, Bool.and_eq_true, beq_iff_eq] at hf; obtain ⟨hdm, hdi⟩ := hf
    obtain ⟨hj1, hi1, hs1, hp1⟩ := dec_mbt e.1; obtain ⟨hj2, hi2, hs2, hp2⟩ := dec_mbt e.2
    have hd1 : (mbtDecode h 1 e.1).1 = 2 * h := by omega
    have hcyc : (mbtDecode h 1 e.1).1 = (mbtDecode h 1 e.2).1 ∧ (mbtDecode h 1 e.1).2.1 = (mbtDecode h 1 e.2).2.1 ∧
        (mbtDecode h 1 e.1).2.2.1 = (mbtDecode h 1 e.2).2.2.1 ∧
        (((mbtDecode h 1 e.1).2.2.2 = 0 ∧ (mbtDecode h 1 e.2).2.2.2 = mbtUCycleLen (2 * h) idx) ∨
         ((mbtDecode h 1 e.1).2.2.2 < mbtUCycleLen (2 * h) idx ∧
           (mbtDecode h 1 e.2).2.2.2 = ((mbtDecode h 1 e.1).2.2.2 + 1) % mbtUCycleLen (2 * h) idx)) := by
      rcases (mbtAdjB_iff _ _).mp hadj with hc' | hcyc'
      · have := ((treeCoreAdjB_iff 1 _ _).mp hc').2.2.1; omega
      · obtain ⟨_, h1', h2', h3', h4'⟩ := hcyc'; rw [hd1, hdi] at h4'; exact ⟨h1', h2', h3', h4'⟩
    have hd2 : (mbtDecode h 1 e.2).1 = 2 * h := by omega
    have hms1 : ((mbtDecode h 1 e.1).1, (mbtDecode h 1 e.1).2.1,
        localSlot h sp 0 (mbtDecode h 1 e.1).1, (mbtDecode h 1 e.1).2.2.2) ∈ mbtVertList h W :=
      (mem_mbtVertList_iff ..).mpr ⟨hj1, hi1, by simpa [localSlot, hd1] using hsp, hp1⟩
    have hms2 : ((mbtDecode h 1 e.2).1, (mbtDecode h 1 e.2).2.1,
        localSlot h sp 0 (mbtDecode h 1 e.2).1, (mbtDecode h 1 e.2).2.2.2) ∈ mbtVertList h W :=
      (mem_mbtVertList_iff ..).mpr ⟨hj2, hi2, by simpa [localSlot, hd2] using hsp, hp2⟩
    rw [hdm, uProjAtom_const1 A _ _ ?_ ?_ ?_ ?_]; simp [PProjAtom.eval]
    all_goals
      rw [mbtDecode_mbtVertex hms1, mbtDecode_mbtVertex hms2]
      apply Bool.eq_false_iff.mpr; intro hc
      simp only [uStepB, uLeafB, Bool.and_eq_true, beq_iff_eq] at hc
    · omega
    · have hs01 : (mbtDecode h 1 e.1).2.2.1 = 0 := by unfold mbtSlots at hs1; split_ifs at hs1 <;> omega
      have hs02 : (mbtDecode h 1 e.2).2.2.1 = 0 := by unfold mbtSlots at hs2; split_ifs at hs2 <;> omega
      have hcp1 : (mbtDecode h 1 e.1).2.2.2 = 0 := hc.1.2
      have hcp2 : (mbtDecode h 1 e.2).2.2.2 = L := by simpa [hdi, L] using hc.2
      have hci2 : (mbtDecode h 1 e.2).2.1 = idx := hcyc.2.1.symm.trans hdi
      have he1 : e.1 = u₀ := mbt_dec_inj (by
        rw [mbtDecode_mbtVertex hu₀_mem]; ext <;> first | exact hd1 | exact hdi | exact hs01 | exact hcp1)
      have he2 : e.2 = v₀ := mbt_dec_inj (by
        rw [mbtDecode_mbtVertex hv₀_mem]; ext <;> first | exact hd2 | exact hci2 | exact hs02 | exact hcp2)
      exact hne (Prod.ext he1 he2)
    · omega
    · have hpl : (mbtDecode h 1 e.1).2.2.2 = mbtUCycleLen (2 * h) idx := by rw [← hcyc.2.1, hdi] at hc; exact hc.2
      rcases hcyc.2.2.2 with ⟨h0, _⟩ | ⟨hlt, _⟩ <;> omega
  rw [list_prod_map_eq_single ((mat_edges_nodup h).filter _) _ _ he₀_mem h1]; dsimp only
  have hu_s : (2 * h, idx, sp, 0) ∈ mbtVertList h W :=
    mbt_mem_even (2 * h) idx sp 0 (by omega) (by omega) hi hsp (by omega)
  have hv_s : (2 * h, idx, sp, L) ∈ mbtVertList h W :=
    mbt_mem_even (2 * h) idx sp L (by omega) (by omega) hi hsp (by omega)
  rw [mbtDecode_mbtVertex hu₀_mem, mbtDecode_mbtVertex hv₀_mem, Nat.mul_div_right _ (by omega : 0 < 2)]
  simp only [localSlot, ↓reduceIte]
  rw [uProjAtom_uEdgeVar A _ _ (Or.inr (by rw [mbtDecode_mbtVertex hu_s, mbtDecode_mbtVertex hv_s]; simp [uLeafB, L])),
    uPick_leaf A _ _ (by rw [mbtDecode_mbtVertex hu_s, mbtDecode_mbtVertex hv_s]; simp [uStepB])
      (by rw [mbtDecode_mbtVertex hu_s, mbtDecode_mbtVertex hv_s]; simp [uLeafB, L]),
    mbtDecode_mbtVertex hu_s]
private theorem nodeEdges_d_step {R S : Type} [CommRing R] [CommRing S] {N W h : Nat}
    (A : CLV18AltCirc R N W h) (ι : R →+* S) (x : Fin N → S) (m idx sp sc : Nat)
    (hm : m < h) (hi : idx < atLayerSize (2 * m)) (hsp : sp < mbtSlots W (2 * m)) (hsc : sc < mbtSlots W (2 * m + 1)) :
    ((nodeEdges (mkTreeEdgesD h W) m idx).map fun te => (dProjAtom A (te.varAt sp sc)).eval ι x).prod =
      (A.stepWeight m idx sp sc).eval ι x := by
  let pFilt : Fin (MATd h).numV × Fin (MATd h).numV → Bool :=
    fun e => (mbtdDecode h 1 e.1).1 / 2 == m && (mbtdDecode h 1 e.1).2.1 == idx
  have heq : nodeEdges (mkTreeEdgesD h W) m idx = ((MATd h).edges.filter pFilt).map (fun e =>
      let d1 := mbtdDecode h 1 e.1; let d2 := mbtdDecode h 1 e.2; let m0 := d1.1 / 2
      ⟨m0, d1.2.1, fun a b => dEdgeVar (MBTd h W).numV (mbtdVertex h W d1.1 d1.2.1 (localSlot m0 a b d1.1) d1.2.2.2)
        (mbtdVertex h W d2.1 d2.2.1 (localSlot m0 a b d2.1) d2.2.2.2)⟩) := by
    unfold nodeEdges mkTreeEdgesD; rw [List.filter_map]; rfl
  rw [heq, List.map_map]; dsimp only [Function.comp_def]
  let u₀ : Fin (MATd h).numV := mbtdVertex h 1 (2 * m) idx 0 0
  let v₀ : Fin (MATd h).numV := mbtdVertex h 1 (2 * m + 1) idx 0 0
  have hu₀_mem : (2 * m, idx, 0, 0) ∈ mbtdVertList h 1 :=
    mbtd_mem (2 * m) idx 0 0 (by omega) hi (by simp [mbtSlots]) (mbtdCycleLen_pos _ _)
  have hv₀_mem : (2 * m + 1, idx, 0, 0) ∈ mbtdVertList h 1 :=
    mbtd_mem (2 * m + 1) idx 0 0 (by omega)
      (by simpa [atLayerSize, show (2 * m + 1) / 2 = m by omega] using hi) (by simp [mbtSlots]) (mbtdCycleLen_pos _ _)
  have he₀_mem : (u₀, v₀) ∈ (MATd h).edges.filter pFilt := List.mem_filter.mpr ⟨(mem_matd_edges_iff _).mpr (by
    rw [mbtdDecode_mbtdVertex hu₀_mem, mbtdDecode_mbtdVertex hv₀_mem, mbtdAdjB_iff, treeCoreAdjB_iff]
    exact Or.inl ⟨rfl, rfl, rfl, Or.inl ⟨by omega, rfl⟩⟩),
    by simp [pFilt, u₀, mbtdDecode_mbtdVertex hu₀_mem, Nat.mul_div_right _ (by omega : 0 < 2)]⟩
  have h1 : ∀ e ∈ (MATd h).edges.filter pFilt, e ≠ (u₀, v₀) →
      (dProjAtom A (dEdgeVar (MBTd h W).numV
        (mbtdVertex h W (mbtdDecode h 1 e.1).1 (mbtdDecode h 1 e.1).2.1
          (localSlot ((mbtdDecode h 1 e.1).1 / 2) sp sc (mbtdDecode h 1 e.1).1) (mbtdDecode h 1 e.1).2.2.2)
        (mbtdVertex h W (mbtdDecode h 1 e.2).1 (mbtdDecode h 1 e.2).2.1
          (localSlot ((mbtdDecode h 1 e.1).1 / 2) sp sc (mbtdDecode h 1 e.2).1)
          (mbtdDecode h 1 e.2).2.2.2))).eval ι x = 1 := fun e he hne => by
    rw [List.mem_filter, mem_matd_edges_iff] at he; obtain ⟨hadj, hf⟩ := he
    simp only [pFilt, Bool.and_eq_true, beq_iff_eq] at hf; obtain ⟨hdm, hdi⟩ := hf
    obtain ⟨hj1, hi1, hs1, hp1⟩ := dec_mbtd e.1; obtain ⟨hj2, hi2, hs2, hp2⟩ := dec_mbtd e.2
    have hms1 : ((mbtdDecode h 1 e.1).1, (mbtdDecode h 1 e.1).2.1,
        localSlot m sp sc (mbtdDecode h 1 e.1).1, (mbtdDecode h 1 e.1).2.2.2) ∈ mbtdVertList h W := by
      refine (mem_mbtdVertList_iff ..).mpr ⟨hj1, hi1, ?_, hp1⟩
      dsimp only [localSlot]; split_ifs with h0
      · simpa [h0] using hsp
      · have hd1o : (mbtdDecode h 1 e.1).1 = 2 * m + 1 := by omega
        simpa [hd1o] using hsc
    have hms2 : ((mbtdDecode h 1 e.2).1, (mbtdDecode h 1 e.2).2.1,
        localSlot m sp sc (mbtdDecode h 1 e.2).1, (mbtdDecode h 1 e.2).2.2.2) ∈ mbtdVertList h W := by
      refine (mem_mbtdVertList_iff ..).mpr ⟨hj2, hi2, ?_, hp2⟩
      dsimp only [localSlot]; split_ifs with h0
      · simpa [h0] using hsp
      · rcases (mbtdAdjB_iff _ _).mp hadj with hc | hcyc
        · obtain ⟨_, _, _, hbr⟩ := (treeCoreAdjB_iff 0 _ _).mp hc
          rcases hbr with ⟨hev, _⟩ | ⟨hod, _⟩
          · have : (mbtdDecode h 1 e.2).1 = 2 * m + 1 := by omega
            simpa [this] using hsc
          · have : (mbtdDecode h 1 e.2).1 = 2 * m + 2 := by omega
            rw [this]; unfold mbtSlots at hsc ⊢; split_ifs at hsc ⊢ <;> omega
        · have hd1e : (mbtdDecode h 1 e.1).1 = (mbtdDecode h 1 e.2).1 := hcyc.1
          rcases Nat.mod_two_eq_zero_or_one (mbtdDecode h 1 e.1).1 with h0' | h0'
          · exfalso; exact h0 (by omega)
          · have : (mbtdDecode h 1 e.2).1 = 2 * m + 1 := by omega
            simpa [this] using hsc
    rw [hdm]; dsimp only [dProjAtom]
    rw [divModFin_dEdgeVar, mbtdDecode_mbtdVertex hms1, mbtdDecode_mbtdVertex hms2]
    have hsf : dStepB ((mbtdDecode h 1 e.1).1, (mbtdDecode h 1 e.1).2.1,
        localSlot m sp sc (mbtdDecode h 1 e.1).1, (mbtdDecode h 1 e.1).2.2.2)
        ((mbtdDecode h 1 e.2).1, (mbtdDecode h 1 e.2).2.1,
        localSlot m sp sc (mbtdDecode h 1 e.2).1, (mbtdDecode h 1 e.2).2.2.2) = false := by
      apply Bool.eq_false_iff.mpr; intro hc; simp only [dStepB, Bool.and_eq_true, beq_iff_eq] at hc
      have hs01 : (mbtdDecode h 1 e.1).2.2.1 = 0 := by unfold mbtSlots at hs1; split_ifs at hs1 <;> omega
      have hs02 : (mbtdDecode h 1 e.2).2.2.1 = 0 := by unfold mbtSlots at hs2; split_ifs at hs2 <;> omega
      have hdi2 : (mbtdDecode h 1 e.2).2.1 = idx := hc.1.1.2.trans hdi
      have he1 : e.1 = u₀ := mbtd_dec_inj (by
        rw [mbtdDecode_mbtdVertex hu₀_mem]; ext <;> first | omega | exact hdi | exact hs01 | exact hc.1.2)
      have he2 : e.2 = v₀ := mbtd_dec_inj (by
        rw [mbtdDecode_mbtdVertex hv₀_mem]; ext <;> first | omega | exact hdi2 | exact hs02 | exact hc.2)
      exact hne (Prod.ext he1 he2)
    have hlf : dLeafB h ((mbtdDecode h 1 e.1).1, (mbtdDecode h 1 e.1).2.1,
        localSlot m sp sc (mbtdDecode h 1 e.1).1, (mbtdDecode h 1 e.1).2.2.2)
        ((mbtdDecode h 1 e.2).1, (mbtdDecode h 1 e.2).2.1,
        localSlot m sp sc (mbtdDecode h 1 e.2).1, (mbtdDecode h 1 e.2).2.2.2) = false := by
      apply Bool.eq_false_iff.mpr; intro hc; simp only [dLeafB, Bool.and_eq_true, beq_iff_eq] at hc; omega
    simp [hsf, hlf, PProjAtom.eval]
  rw [list_prod_map_eq_single ((matd_edges_nodup h).filter _) _ _ he₀_mem h1]; dsimp only
  have hu_s : (2 * m, idx, sp, 0) ∈ mbtdVertList h W :=
    mbtd_mem (2 * m) idx sp 0 (by omega) hi hsp (mbtdCycleLen_pos _ _)
  have hv_s : (2 * m + 1, idx, sc, 0) ∈ mbtdVertList h W :=
    mbtd_mem (2 * m + 1) idx sc 0 (by omega)
      (by simpa [atLayerSize, show (2 * m + 1) / 2 = m by omega] using hi) hsc (mbtdCycleLen_pos _ _)
  rw [mbtdDecode_mbtdVertex hu₀_mem, mbtdDecode_mbtdVertex hv₀_mem, Nat.mul_div_right _ (by omega : 0 < 2)]
  simp only [localSlot, ↓reduceIte, show 2 * m + 1 ≠ 2 * m by omega, dProjAtom, divModFin_dEdgeVar,
    mbtdDecode_mbtdVertex hu_s, mbtdDecode_mbtdVertex hv_s]
  simp [dStepB, Nat.mul_div_right _ (by omega : 0 < 2)]
private theorem nodeEdges_d_leaf {R S : Type} [CommRing R] [CommRing S] {N W h : Nat}
    (A : CLV18AltCirc R N W h) (ι : R →+* S) (x : Fin N → S) (idx sp : Nat)
    (hi : idx < atLayerSize (2 * h)) (hsp : sp < mbtSlots W (2 * h)) :
    ((nodeEdges (mkTreeEdgesD h W) h idx).map fun te => (dProjAtom A (te.varAt sp 0)).eval ι x).prod =
      (A.leafWeight idx sp).eval ι x := by
  let pFilt : Fin (MATd h).numV × Fin (MATd h).numV → Bool :=
    fun e => (mbtdDecode h 1 e.1).1 / 2 == h && (mbtdDecode h 1 e.1).2.1 == idx
  have heq : nodeEdges (mkTreeEdgesD h W) h idx = ((MATd h).edges.filter pFilt).map (fun e =>
      let d1 := mbtdDecode h 1 e.1; let d2 := mbtdDecode h 1 e.2; let m0 := d1.1 / 2
      ⟨m0, d1.2.1, fun a b => dEdgeVar (MBTd h W).numV (mbtdVertex h W d1.1 d1.2.1 (localSlot m0 a b d1.1) d1.2.2.2)
        (mbtdVertex h W d2.1 d2.2.1 (localSlot m0 a b d2.1) d2.2.2.2)⟩) := by
    unfold nodeEdges mkTreeEdgesD; rw [List.filter_map]; rfl
  rw [heq, List.map_map]; dsimp only [Function.comp_def]
  have hL : 1 < mbtdCycleLen (2 * h) idx := by unfold mbtdCycleLen; split_ifs <;> omega
  let u₀ : Fin (MATd h).numV := mbtdVertex h 1 (2 * h) idx 0 0
  let v₀ : Fin (MATd h).numV := mbtdVertex h 1 (2 * h) idx 0 1
  have hu₀_mem : (2 * h, idx, 0, 0) ∈ mbtdVertList h 1 :=
    mbtd_mem (2 * h) idx 0 0 (by omega) hi (by simp [mbtSlots]) (mbtdCycleLen_pos _ _)
  have hv₀_mem : (2 * h, idx, 0, 1) ∈ mbtdVertList h 1 :=
    mbtd_mem (2 * h) idx 0 1 (by omega) hi (by simp [mbtSlots]) hL
  have he₀_mem : (u₀, v₀) ∈ (MATd h).edges.filter pFilt := List.mem_filter.mpr ⟨(mem_matd_edges_iff _).mpr (by
    rw [mbtdDecode_mbtdVertex hu₀_mem, mbtdDecode_mbtdVertex hv₀_mem, mbtdAdjB_iff]; right
    simp [Nat.mod_eq_of_lt hL]),
    by simp [pFilt, u₀, mbtdDecode_mbtdVertex hu₀_mem, Nat.mul_div_right _ (by omega : 0 < 2)]⟩
  have h1 : ∀ e ∈ (MATd h).edges.filter pFilt, e ≠ (u₀, v₀) →
      (dProjAtom A (dEdgeVar (MBTd h W).numV
        (mbtdVertex h W (mbtdDecode h 1 e.1).1 (mbtdDecode h 1 e.1).2.1
          (localSlot ((mbtdDecode h 1 e.1).1 / 2) sp 0 (mbtdDecode h 1 e.1).1) (mbtdDecode h 1 e.1).2.2.2)
        (mbtdVertex h W (mbtdDecode h 1 e.2).1 (mbtdDecode h 1 e.2).2.1
          (localSlot ((mbtdDecode h 1 e.1).1 / 2) sp 0 (mbtdDecode h 1 e.2).1)
          (mbtdDecode h 1 e.2).2.2.2))).eval ι x = 1 := fun e he hne => by
    rw [List.mem_filter, mem_matd_edges_iff] at he; obtain ⟨hadj, hf⟩ := he
    simp only [pFilt, Bool.and_eq_true, beq_iff_eq] at hf; obtain ⟨hdm, hdi⟩ := hf
    obtain ⟨hj1, hi1, hs1, hp1⟩ := dec_mbtd e.1; obtain ⟨hj2, hi2, hs2, hp2⟩ := dec_mbtd e.2
    have hd1 : (mbtdDecode h 1 e.1).1 = 2 * h := by omega
    have hcyc : (mbtdDecode h 1 e.1).1 = (mbtdDecode h 1 e.2).1 := by
      rcases (mbtdAdjB_iff _ _).mp hadj with hc' | hcyc'
      · have := ((treeCoreAdjB_iff 0 _ _).mp hc').2.2.1; omega
      · exact hcyc'.1
    have hd2 : (mbtdDecode h 1 e.2).1 = 2 * h := by omega
    have hms1 : ((mbtdDecode h 1 e.1).1, (mbtdDecode h 1 e.1).2.1,
        localSlot h sp 0 (mbtdDecode h 1 e.1).1, (mbtdDecode h 1 e.1).2.2.2) ∈ mbtdVertList h W :=
      (mem_mbtdVertList_iff ..).mpr ⟨hj1, hi1, by simpa [localSlot, hd1] using hsp, hp1⟩
    have hms2 : ((mbtdDecode h 1 e.2).1, (mbtdDecode h 1 e.2).2.1,
        localSlot h sp 0 (mbtdDecode h 1 e.2).1, (mbtdDecode h 1 e.2).2.2.2) ∈ mbtdVertList h W :=
      (mem_mbtdVertList_iff ..).mpr ⟨hj2, hi2, by simpa [localSlot, hd2] using hsp, hp2⟩
    rw [hdm]; dsimp only [dProjAtom]
    rw [divModFin_dEdgeVar, mbtdDecode_mbtdVertex hms1, mbtdDecode_mbtdVertex hms2]
    have hsf : dStepB ((mbtdDecode h 1 e.1).1, (mbtdDecode h 1 e.1).2.1,
        localSlot h sp 0 (mbtdDecode h 1 e.1).1, (mbtdDecode h 1 e.1).2.2.2)
        ((mbtdDecode h 1 e.2).1, (mbtdDecode h 1 e.2).2.1,
        localSlot h sp 0 (mbtdDecode h 1 e.2).1, (mbtdDecode h 1 e.2).2.2.2) = false := by
      apply Bool.eq_false_iff.mpr; intro hc; simp only [dStepB, Bool.and_eq_true, beq_iff_eq] at hc; omega
    have hlf : dLeafB h ((mbtdDecode h 1 e.1).1, (mbtdDecode h 1 e.1).2.1,
        localSlot h sp 0 (mbtdDecode h 1 e.1).1, (mbtdDecode h 1 e.1).2.2.2)
        ((mbtdDecode h 1 e.2).1, (mbtdDecode h 1 e.2).2.1,
        localSlot h sp 0 (mbtdDecode h 1 e.2).1, (mbtdDecode h 1 e.2).2.2.2) = false := by
      apply Bool.eq_false_iff.mpr; intro hc; simp only [dLeafB, Bool.and_eq_true, beq_iff_eq] at hc
      have hs01 : (mbtdDecode h 1 e.1).2.2.1 = 0 := by unfold mbtSlots at hs1; split_ifs at hs1 <;> omega
      have hs02 : (mbtdDecode h 1 e.2).2.2.1 = 0 := by unfold mbtSlots at hs2; split_ifs at hs2 <;> omega
      have hdi2 : (mbtdDecode h 1 e.2).2.1 = idx := hc.1.1.1.2.trans hdi
      have he1 : e.1 = u₀ := mbtd_dec_inj (by
        rw [mbtdDecode_mbtdVertex hu₀_mem]; ext <;> first | exact hd1 | exact hdi | exact hs01 | exact hc.1.2)
      have he2 : e.2 = v₀ := mbtd_dec_inj (by
        rw [mbtdDecode_mbtdVertex hv₀_mem]; ext <;> first | exact hd2 | exact hdi2 | exact hs02 | exact hc.2)
      exact hne (Prod.ext he1 he2)
    simp [hsf, hlf, PProjAtom.eval]
  rw [list_prod_map_eq_single ((matd_edges_nodup h).filter _) _ _ he₀_mem h1]; dsimp only
  have hu_s : (2 * h, idx, sp, 0) ∈ mbtdVertList h W :=
    mbtd_mem (2 * h) idx sp 0 (by omega) hi hsp (mbtdCycleLen_pos _ _)
  have hv_s : (2 * h, idx, sp, 1) ∈ mbtdVertList h W := mbtd_mem (2 * h) idx sp 1 (by omega) hi hsp hL
  rw [mbtdDecode_mbtdVertex hu₀_mem, mbtdDecode_mbtdVertex hv₀_mem, Nat.mul_div_right _ (by omega : 0 < 2)]
  simp only [localSlot, ↓reduceIte, dProjAtom, divModFin_dEdgeVar,
    mbtdDecode_mbtdVertex hu_s, mbtdDecode_mbtdVertex hv_s]
  simp [dStepB, dLeafB]
private theorem dpVal_eq_altCirc {R S : Type} [CommRing R] [CommRing S] {N W h : Nat}
    (_hW : 1 ≤ W) (A : CLV18AltCirc R N W h) (ι : R →+* S) (x : Fin N → S)
    {V : Type} (es : List (TreeEdge V)) (y : V → S)
    (hstep : ∀ m idx sp sc, m < h → idx < atLayerSize (2 * m) → sp < mbtSlots W (2 * m) → sc < mbtSlots W (2 * m + 1) →
      ((nodeEdges es m idx).map fun te => y (te.varAt sp sc)).prod = (A.stepWeight m idx sp sc).eval ι x)
    (hleaf : ∀ idx sp, idx < atLayerSize (2 * h) → sp < mbtSlots W (2 * h) →
      ((nodeEdges es h idx).map fun te => y (te.varAt sp 0)).prod = (A.leafWeight idx sp).eval ι x) :
    ∀ r m idx sp, m + r = h → idx < atLayerSize (2 * m) → sp < mbtSlots W (2 * m) →
      dpVal W es r m idx sp y = A.evalSub ι x r m idx sp := by
  intro r; induction r with
  | zero => intro m idx sp hm hi hsp; obtain rfl : m = h := by omega
            exact hleaf idx sp hi hsp
  | succ r ih =>
      intro m idx sp hm hi hsp; simp only [dpVal, CLV18AltCirc.evalSub]; congr 1
      refine List.map_congr_left fun sc _ => ?_
      have hsc_m : sc.1 < mbtSlots W (2 * m + 1) := by
        unfold mbtSlots; simp only [show 2 * m + 1 ≠ 0 by omega, ↓reduceIte]
        exact lt_of_lt_of_le sc.isLt (Nat.le_max_right 1 W)
      have hsc_e : sc.1 < mbtSlots W (2 * (m + 1)) := by
        unfold mbtSlots; simp only [show 2 * (m + 1) ≠ 0 by omega, ↓reduceIte]
        exact lt_of_lt_of_le sc.isLt (Nat.le_max_right 1 W)
      rw [hstep m idx sp sc.1 (by omega) hi hsp hsc_m,
        ih (m + 1) (2 * idx) sc.1 (by omega) (atLayerSize_even_succ hi (by omega : 0 < 2)) hsc_e,
        ih (m + 1) (2 * idx + 1) sc.1 (by omega) (atLayerSize_even_succ hi (by omega : 1 < 2)) hsc_e]
/-- **Width-Preserving Alternating Embedding (`CLV18 Lemma 12`, `[CLV18-E4]`):**
Every `CLV18AltCirc R N W h` (`1 ≤ h`, `1 ≤ W`) embeds by explicit `p`-projection `uProjAtom A`
into `injHomPoly S (MAT h) (MBT h W)` over every `[CommRing R]`. -/
theorem clv18_lemma12_altCirc_uproj {R S : Type} [CommRing R] [CommRing S] {N W h : Nat}
    (hh : 1 ≤ h) (hW : 1 ≤ W) (A : CLV18AltCirc R N W h) (ι : R →+* S) (x : Fin N → S) :
    injHomPoly S (MAT h) (MBT h W) (fun v => (uProjAtom A v).eval ι x) = A.eval ι x := by
  rw [injHomPoly_eq_dpVal R S h W hh hW]
  exact dpVal_eq_altCirc hW A ι x (mkTreeEdgesU h W) _
    (nodeEdges_u_step A ι x) (nodeEdges_u_leaf A ι x) h 0 0 0 (Nat.zero_add h)
    (by simp [atLayerSize]) (by simp [mbtSlots])
/-- **Directed Alternating Embedding (`CLV18 Lemma 12` Directed Form, `[CLV18-E4]`):**
Every `CLV18AltCirc R N W h` (`1 ≤ h`, `1 ≤ W`) embeds by explicit `p`-projection `dProjAtom A`
into `dirHomPoly S (MATd h) (MBTd h W)` over every `[CommRing R]`. -/
theorem clv18_lemma12_altCirc_dproj {R S : Type} [CommRing R] [CommRing S] {N W h : Nat}
    (hh : 1 ≤ h) (hW : 1 ≤ W) (A : CLV18AltCirc R N W h) (ι : R →+* S) (x : Fin N → S) :
    dirHomPoly S (MATd h) (MBTd h W) (fun v => (dProjAtom A v).eval ι x) = A.eval ι x := by
  rw [dirHomPoly_eq_dpVal R S h W hh hW]
  exact dpVal_eq_altCirc hW A ι x (mkTreeEdgesD h W) _
    (nodeEdges_d_step A ι x) (nodeEdges_d_leaf A ι x) h 0 0 0 (Nat.zero_add h)
    (by simp [atLayerSize]) (by simp [mbtSlots])
/-- Height- and width-padding transform lifting `CLV18AltCirc R N W0 h0` (`h0 ≤ h1, W0 ≤ W1`)
onto `CLV18AltCirc R N W1 h1` without changing the computed polynomial. -/
def liftAltCirc {R : Type} [CommRing R] {N W0 h0 : Nat} (A : CLV18AltCirc R N W0 h0) (W1 h1 : Nat) :
    CLV18AltCirc R N W1 h1 where
  stepWeight m idx sp sc :=
    let Δ := h1 - h0
    if m < Δ then (if sc = 0 then .const 1 else .const 0)
    else if idx < 2 ^ (m - Δ) then (if sc < W0 then A.stepWeight (m - Δ) idx sp sc else .const 0)
    else (if sc = 0 then .const 1 else .const 0)
  leafWeight idx sp := if idx < 2 ^ h0 then A.leafWeight idx sp else .const 1
private theorem list_sum_map_eq_single {α S : Type} [AddCommMonoid S] {xs : List α} (hnd : xs.Nodup)
    (f : α → S) (x₀ : α) (hx₀ : x₀ ∈ xs) (hz : ∀ x ∈ xs, x ≠ x₀ → f x = 0) : (xs.map f).sum = f x₀ := by
  induction xs with | nil => cases hx₀ | cons y ys ih =>
    simp only [List.map_cons, List.sum_cons]
    rcases List.mem_cons.mp hx₀ with rfl | hmem
    · have ho : (ys.map f).sum = 0 := List.sum_eq_zero fun z hz' => by
        obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hz'
        exact hz x (List.mem_cons_of_mem _ hx) fun heq => (List.nodup_cons.mp hnd).1 (heq ▸ hx)
      rw [ho, add_zero]
    · rw [hz y List.mem_cons_self (fun heq => (List.nodup_cons.mp hnd).1 (heq ▸ hmem)),
        zero_add, ih (List.nodup_cons.mp hnd).2 hmem fun x hx hne => hz x (List.mem_cons_of_mem _ hx) hne]
private theorem list_sum_finRange_cast {S : Type} [AddCommMonoid S] {W0 W1 : Nat} (hW : W0 ≤ W1)
    (f : Fin W1 → S) (hz : ∀ sc : Fin W1, ¬ (sc.1 < W0) → f sc = 0) :
    ((List.finRange W1).map f).sum = ((List.finRange W0).map fun sc => f ⟨sc.1, lt_of_lt_of_le sc.isLt hW⟩).sum := by
  have haux : ∀ (xs : List (Fin W1)), (∀ sc ∈ xs, decide (sc.1 < W0) = false → f sc = 0) →
      (xs.map f).sum = ((xs.filter fun sc => decide (sc.1 < W0)).map f).sum := fun xs h => by
    induction xs with | nil => rfl | cons x xs ih =>
      cases hb : decide (x.1 < W0) <;> simp only [List.filter_cons, hb, Bool.false_eq_true, ↓reduceIte,
        List.map_cons, List.sum_cons]
      · rw [h x List.mem_cons_self hb, zero_add]; exact ih fun y hy => h y (List.mem_cons_of_mem _ hy)
      · rw [ih fun y hy => h y (List.mem_cons_of_mem _ hy)]
  have hfl : ((List.finRange W1).map f).sum =
      ((List.finRange W1 |>.filter fun sc => decide (sc.1 < W0)).map f).sum :=
    haux (List.finRange W1) fun sc _ hb => hz sc (by simpa using hb)
  have hnd0 : ((List.finRange W0).map fun sc : Fin W0 => (⟨sc.1, lt_of_lt_of_le sc.isLt hW⟩ : Fin W1)).Nodup :=
    (List.nodup_finRange W0).map fun a b h => Fin.ext (by simpa using congrArg Fin.val h)
  have hperm : ((List.finRange W1).filter fun sc => decide (sc.1 < W0)).Perm
      ((List.finRange W0).map fun sc : Fin W0 => (⟨sc.1, lt_of_lt_of_le sc.isLt hW⟩ : Fin W1)) :=
    (List.perm_ext_iff_of_nodup (List.Nodup.filter (fun sc : Fin W1 => decide (sc.1 < W0)) (List.nodup_finRange W1))
      hnd0).mpr fun sc => by
      simp only [List.mem_filter, List.mem_finRange, true_and, decide_eq_true_eq, List.mem_map]
      exact ⟨fun h => ⟨⟨sc.1, h⟩, Fin.ext rfl⟩, fun ⟨a, heq⟩ => heq ▸ a.isLt⟩
  rw [hfl, (hperm.map f).sum_eq, List.map_map]; rfl
/-- Exact evaluation preservation of `liftAltCirc` whenever `1 ≤ W0`, `W0 ≤ W1`, and `h0 ≤ h1`. -/
theorem liftAltCirc_eval {R S : Type} [CommRing R] [CommRing S] {N W0 W1 h0 h1 : Nat}
    (hW0 : 1 ≤ W0) (hW : W0 ≤ W1) (hh : h0 ≤ h1) (A : CLV18AltCirc R N W0 h0) (ι : R →+* S) (x : Fin N → S) :
    (liftAltCirc A W1 h1).eval ι x = A.eval ι x := by
  have hW1 : 0 < W1 := by omega
  have hpad1 : ∀ r ≤ h1, ∀ idx sp, (r ≤ h0 → 2 ^ (h0 - r) ≤ idx) → (h0 < r → 1 ≤ idx) →
      (liftAltCirc A W1 h1).evalSub ι x r (h1 - r) idx sp = 1 := by
    intro r; induction r with
    | zero =>
        intro _ idx sp hr0 _
        have hge : 2 ^ h0 ≤ idx := by simpa using hr0 (Nat.zero_le h0)
        simp [CLV18AltCirc.evalSub, liftAltCirc, show ¬ (idx < 2 ^ h0) by omega, PProjAtom.eval]
    | succ r ih =>
        intro hr idx sp hr0 hgt; dsimp only [CLV18AltCirc.evalSub]
        have heq_m : h1 - (r + 1) + 1 = h1 - r := by omega
        by_cases hm_lt : h1 - (r + 1) < h1 - h0
        · have hidx1 : 1 ≤ idx := hgt (by omega)
          have hpow1 : 2 ^ (h0 - r) ≤ 1 := by rw [show h0 - r = 0 by omega, Nat.pow_zero]
          rw [list_sum_map_eq_single (List.nodup_finRange W1) _ ⟨0, hW1⟩ (List.mem_finRange _)]
          · rw [heq_m, ih (by omega) (2 * idx) 0 (fun _ => by omega) (fun _ => by omega),
              ih (by omega) (2 * idx + 1) 0 (fun _ => by omega) (fun _ => by omega)]
            simp [liftAltCirc, hm_lt, PProjAtom.eval]
          · intro sc _ hne; have hsc0 : sc.1 ≠ 0 := fun h => hne (Fin.ext h)
            simp [liftAltCirc, hm_lt, hsc0, PProjAtom.eval]
        · have hle0 : r + 1 ≤ h0 := by omega
          have hidx_ge : ¬ (idx < 2 ^ (h1 - (r + 1) - (h1 - h0))) := by
            rw [show h1 - (r + 1) - (h1 - h0) = h0 - (r + 1) by omega]; exact Nat.not_lt_of_ge (hr0 hle0)
          rw [list_sum_map_eq_single (List.nodup_finRange W1) _ ⟨0, hW1⟩ (List.mem_finRange _)]
          · have hpow : 2 ^ (h0 - r) = 2 * 2 ^ (h0 - (r + 1)) := by
              rw [show h0 - r = h0 - (r + 1) + 1 by omega, Nat.pow_succ]; ring
            have hge0 := hr0 hle0
            rw [heq_m, ih (by omega) (2 * idx) 0 (fun _ => by rw [hpow]; omega) (fun _ => by omega),
              ih (by omega) (2 * idx + 1) 0 (fun _ => by rw [hpow]; omega) (fun _ => by omega)]
            simp [liftAltCirc, hm_lt, hidx_ge, PProjAtom.eval]
          · intro sc _ hne; have hsc0 : sc.1 ≠ 0 := fun h => hne (Fin.ext h)
            simp [liftAltCirc, hm_lt, hidx_ge, hsc0, PProjAtom.eval]
  have hmain : ∀ r ≤ h0, ∀ idx < 2 ^ (h0 - r), ∀ sp,
      (liftAltCirc A W1 h1).evalSub ι x r (h1 - r) idx sp = A.evalSub ι x r (h0 - r) idx sp := by
    intro r; induction r with
    | zero => intro _ idx hi sp; simp [CLV18AltCirc.evalSub, liftAltCirc, show idx < 2 ^ h0 by simpa using hi]
    | succ r ih =>
        intro hr idx hi sp; dsimp only [CLV18AltCirc.evalSub]
        have hm_ge : ¬ (h1 - (r + 1) < h1 - h0) := by omega
        have hm_eq : h1 - (r + 1) - (h1 - h0) = h0 - (r + 1) := by omega
        have heq_m : h1 - (r + 1) + 1 = h1 - r := by omega
        have heq_m0 : h0 - (r + 1) + 1 = h0 - r := by omega
        have hpow : 2 ^ (h0 - r) = 2 * 2 ^ (h0 - (r + 1)) := by
          rw [show h0 - r = h0 - (r + 1) + 1 by omega, Nat.pow_succ]; ring
        have hi0 : 2 * idx < 2 ^ (h0 - r) := by rw [hpow]; omega
        have hi1 : 2 * idx + 1 < 2 ^ (h0 - r) := by rw [hpow]; omega
        rw [list_sum_finRange_cast hW]
        · refine congrArg List.sum (List.map_congr_left fun sc _ => ?_)
          dsimp only; rw [heq_m, heq_m0, ih (by omega) (2 * idx) hi0 sc.1, ih (by omega) (2 * idx + 1) hi1 sc.1]
          simp [liftAltCirc, hm_ge, hm_eq, hi, sc.isLt]
        · intro sc hno; simp [liftAltCirc, hm_ge, hm_eq, hi, hno, PProjAtom.eval]
  have htop : ∀ r, h0 ≤ r → r ≤ h1 →
      (liftAltCirc A W1 h1).evalSub ι x r (h1 - r) 0 0 = A.eval ι x := by
    intro r hr0 hr1; induction r with
    | zero =>
        have hz : h0 = 0 := by omega
        subst hz
        simpa [CLV18AltCirc.eval] using hmain 0 le_rfl 0 (by simp) 0
    | succ r ih =>
        by_cases h0eq : r + 1 = h0
        · subst h0eq; simpa [CLV18AltCirc.eval] using hmain (r + 1) le_rfl 0 (by simp) 0
        · dsimp only [CLV18AltCirc.evalSub]
          have hm_lt : h1 - (r + 1) < h1 - h0 := by omega
          rw [list_sum_map_eq_single (List.nodup_finRange W1) _ ⟨0, hW1⟩ (List.mem_finRange _)]
          · have heq_m : h1 - (r + 1) + 1 = h1 - r := by omega
            have h1' := hpad1 r (by omega) 1 0
              (fun _ => by have hr' : h0 = r := by { omega }; simp [hr']) (fun _ => le_rfl)
            rw [heq_m, ih (by omega) (by omega), h1']
            simp [liftAltCirc, hm_lt, PProjAtom.eval]
          · intro sc _ hne; have hsc0 : sc.1 ≠ 0 := fun h => hne (Fin.ext h)
            simp [liftAltCirc, hm_lt, hsc0, PProjAtom.eval]
  simpa [CLV18AltCirc.eval, Nat.sub_self] using htop h1 hh le_rfl

/-! ## Section 5: `0`-BB `VSBR` Compiler, `VP`-Completeness (`Theorems 11 & 21`), & Refutations -/

private def balNodeEvalStep {R S : Type} [CommRing R] [CommRing S] {N : Nat}
    (ι : R →+* S) (x : Fin N → S) (vals : List S) : BalNode R N → S
  | .const c => ι c
  | .linear terms => (terms.map fun (c, i) => ι c * x i).sum
  | .sumProds _ terms =>
      (terms.map fun (c, cs) => ι c * (cs.map fun w => vals.getD w 0).prod).sum

private def evalBalNodesFrom {R S : Type} [CommRing R] [CommRing S] {N : Nat}
    (ι : R →+* S) (x : Fin N → S) (vals : List S) (ns : List (BalNode R N)) : List S :=
  ns.foldl (fun vs g => vs ++ [balNodeEvalStep ι x vs g]) vals

private def evalBalNodes {R S : Type} [CommRing R] [CommRing S] {N : Nat}
    (ι : R →+* S) (x : Fin N → S) (ns : List (BalNode R N)) : List S :=
  evalBalNodesFrom ι x [] ns

private theorem getD_map_hom {α β : Type} [Zero α] [Zero β] (f : α → β) (hf : f 0 = 0) :
    ∀ (xs : List α) (w : Nat), f (xs.getD w 0) = (xs.map f).getD w 0
  | [], _ => by simp [hf]
  | _ :: _, 0 => rfl
  | _ :: xs, w + 1 => getD_map_hom f hf xs w

private theorem evalBalNodesFrom_polyWiresFrom {R S : Type} [CommRing R] [CommRing S] {N : Nat}
    (ι : R →+* S) (x : Fin N → S) : ∀ (ns : List (BalNode R N)) (vals : List (MvPolynomial (Fin N) R)),
      (BalancedHomogDAG.polyWiresFrom vals ns).map (MvPolynomial.eval₂Hom ι x) =
        evalBalNodesFrom ι x (vals.map (MvPolynomial.eval₂Hom ι x)) ns
  | [], _ => rfl
  | g :: gs, vals => by
      have ih := evalBalNodesFrom_polyWiresFrom ι x gs (vals ++ [g.evalPolyStep vals])
      dsimp only [BalancedHomogDAG.polyWiresFrom, evalBalNodesFrom, List.foldl_cons] at ih ⊢
      rw [ih]
      refine congrArg (List.foldl (fun vs g => vs ++ [balNodeEvalStep ι x vs g]) · gs) ?_
      rw [List.map_append, List.map_singleton]
      refine congrArg (vals.map (MvPolynomial.eval₂Hom ι x) ++ [·]) ?_
      let ψ := MvPolynomial.eval₂Hom ι x
      have hψc : ∀ c : R, ψ (MvPolynomial.C c) = ι c := fun c => MvPolynomial.eval₂_C _ _ _
      cases g with
      | const c => simp [BalNode.evalPolyStep, balNodeEvalStep]
      | linear terms =>
          simp only [BalNode.evalPolyStep, balNodeEvalStep, map_list_sum, List.map_map, Function.comp_def]
          exact congrArg List.sum (List.map_congr_left fun (c, i) _ => by simp)
      | sumProds _ terms =>
          simp only [BalNode.evalPolyStep, balNodeEvalStep, map_list_sum, List.map_map, Function.comp_def]
          refine congrArg List.sum (List.map_congr_left fun (c, cs) _ => ?_)
          rw [map_mul, hψc, map_list_prod, List.map_map]
          congr 1; refine congrArg List.prod (List.map_congr_left fun w _ => ?_)
          exact getD_map_hom ψ (map_zero ψ) vals w

private theorem evalBalNodes_wirePoly {R S : Type} [CommRing R] [CommRing S] {N : Nat}
    (B : BalancedHomogDAG R N) (ι : R →+* S) (x : Fin N → S) (u : Nat) :
    (evalBalNodes ι x B.nodes).getD u 0 = (MvPolynomial.eval₂Hom ι x) (B.wirePoly u) := by
  dsimp only [BalancedHomogDAG.wirePoly, BalancedHomogDAG.polyWires]
  rw [getD_map_hom (MvPolynomial.eval₂Hom ι x) (map_zero _), evalBalNodesFrom_polyWiresFrom]
  rfl

private theorem foldl_snoc_len' {α β : Type} (step : List β → α → β) :
    ∀ (xs : List α) (acc : List β),
      (xs.foldl (fun ds x => ds ++ [step ds x]) acc).length = acc.length + xs.length
  | [], _ => by simp
  | x :: xs, acc => by
      simp only [List.foldl_cons]
      rw [foldl_snoc_len' step xs _]; simp; omega

private theorem foldl_snoc_prefix' {α β : Type} (step : List β → α → β) :
    ∀ (xs : List α) (acc : List β),
      ∃ ext : List β, xs.foldl (fun ds x => ds ++ [step ds x]) acc = acc ++ ext
  | [], _ => ⟨[], by simp⟩
  | x :: xs, acc => by
      obtain ⟨ext, hext⟩ := foldl_snoc_prefix' step xs (acc ++ [step acc x])
      exact ⟨step acc x :: ext, by simpa [List.foldl_cons, List.append_assoc] using hext⟩

private theorem bal_take_step {α β : Type} (d : β) (step : List β → α → β)
    (ns : List α) {u : Nat} (hu : u < ns.length) :
    (ns.foldl (fun ds x => ds ++ [step ds x]) []).getD u d =
      step ((ns.take u).foldl (fun ds x => ds ++ [step ds x]) []) ns[u] := by
  have hsp : ns = (ns.take (u + 1)) ++ ns.drop (u + 1) := (List.take_append_drop (u + 1) ns).symm
  conv_lhs => rw [hsp, List.foldl_append]
  obtain ⟨ext, hext⟩ := foldl_snoc_prefix' step (ns.drop (u + 1))
    ((ns.take (u + 1)).foldl (fun ds x => ds ++ [step ds x]) [])
  have htk1 : ns.take (u + 1) = ns.take u ++ [ns[u]] := by
    have h1 : ns.take (u + 1) = ns.take u ++ (ns.drop u).take 1 := by
      rw [← List.take_append_drop u (ns.take (u + 1)), List.take_take, Nat.min_eq_left (by omega)]
      congr 1; rw [List.drop_take]; congr 1; omega
    rw [h1, List.drop_eq_getElem_cons hu]; rfl
  have hlen : ((ns.take u).foldl (fun ds x => ds ++ [step ds x]) []).length = u := by
    rw [foldl_snoc_len', List.length_nil, Nat.zero_add, List.length_take]; omega
  have hlt1 : ((ns.take (u + 1)).foldl (fun ds x => ds ++ [step ds x]) []).length = u + 1 := by
    rw [foldl_snoc_len', List.length_nil, Nat.zero_add, List.length_take]; omega
  rw [hext, List.getD_eq_getElem?_getD, List.getElem?_append_left (by omega)]
  rw [htk1, List.foldl_append, List.foldl_cons, List.foldl_nil]
  rw [List.getElem?_append_right (by omega), hlen, Nat.sub_self]; rfl

private theorem bal_getD_take_eq {α β : Type} (d : β) (step : List β → α → β)
    (ns : List α) {u w : Nat} (hw : w < u) (hu : u ≤ ns.length) :
    ((ns.take u).foldl (fun ds x => ds ++ [step ds x]) []).getD w d =
      (ns.foldl (fun ds x => ds ++ [step ds x]) []).getD w d := by
  have hsp : ns = ns.take u ++ ns.drop u := (List.take_append_drop u ns).symm
  conv_rhs => rw [hsp, List.foldl_append]
  obtain ⟨ext, hext⟩ := foldl_snoc_prefix' step (ns.drop u)
    ((ns.take u).foldl (fun ds x => ds ++ [step ds x]) [])
  have hlen : ((ns.take u).foldl (fun ds x => ds ++ [step ds x]) []).length = u := by
    rw [foldl_snoc_len', List.length_nil, Nat.zero_add, List.length_take]; omega
  rw [hext, List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_append_left (by omega)]

private theorem le_foldr_max (a : Nat) : ∀ xs : List Nat, a ∈ xs → a ≤ xs.foldr max 0
  | [], h => by cases h
  | x :: xs, h => by
      simp only [List.foldr_cons]
      rcases List.mem_cons.mp h with rfl | hmem
      · exact le_max_left ..
      · exact le_trans (le_foldr_max a xs hmem) (le_max_right ..)

private theorem le_foldr_max1 (a : Nat) : ∀ xs : List Nat, a ∈ xs → a ≤ xs.foldr max 1
  | [], h => by cases h
  | x :: xs, h => by
      simp only [List.foldr_cons]
      rcases List.mem_cons.mp h with rfl | hmem
      · exact le_max_left ..
      · exact le_trans (le_foldr_max1 a xs hmem) (le_max_right ..)

private theorem le_faninBound {R : Type} {N : Nat} (B : BalancedHomogDAG R N) {u : Nat} (hu : u < B.nodes.length) :
    B.nodes[u].fanin ≤ B.faninBound := by
  dsimp only [BalancedHomogDAG.faninBound]
  exact le_foldr_max _ _ (List.mem_map.mpr ⟨B.nodes[u], List.getElem_mem hu, rfl⟩)

private theorem bal_node_valid_at {R : Type} {N : Nat} (B : BalancedHomogDAG R N)
    (hval : BalancedHomogDAG.nodesValidFrom [] B.nodes = true) {u : Nat} (hu : u < B.nodes.length) :
    B.nodes[u].valid (BalancedHomogDAG.degWires (B.nodes.take u)) = true ∧
    (BalancedHomogDAG.multDepthWires B.nodes).getD u 0 =
      B.nodes[u].multDepthStep (BalancedHomogDAG.multDepthWires (B.nodes.take u)) := by
  have hsp : B.nodes = B.nodes.take u ++ B.nodes[u] :: B.nodes.drop (u + 1) := by
    rw [← List.drop_eq_getElem_cons hu]; exact (List.take_append_drop u B.nodes).symm
  have hv := hval
  rw [hsp, BalancedHomogDAG.nodesValidFrom_append, Bool.and_eq_true] at hv
  have hv2 := hv.2
  simp only [BalancedHomogDAG.nodesValidFrom, Bool.and_eq_true] at hv2
  refine ⟨hv2.1, bal_take_step 0 BalNode.multDepthStep B.nodes hu⟩

private theorem bal_node_eval_at {R S : Type} [CommRing R] [CommRing S] {N : Nat}
    (B : BalancedHomogDAG R N) (hval : BalancedHomogDAG.nodesValidFrom [] B.nodes = true)
    (ι : R →+* S) (x : Fin N → S) {u : Nat} (hu : u < B.nodes.length) :
    (evalBalNodes ι x B.nodes).getD u 0 =
      balNodeEvalStep ι x (evalBalNodes ι x B.nodes) B.nodes[u] := by
  have htk := bal_take_step (0 : S) (balNodeEvalStep ι x) B.nodes hu
  dsimp only [evalBalNodes, evalBalNodesFrom] at htk ⊢
  rw [htk]
  cases hg : B.nodes[u] with
  | const c => rfl
  | linear terms => rfl
  | sumProds d terms =>
      have hv := (bal_node_valid_at B hval hu).1
      rw [hg] at hv
      simp only [BalNode.valid, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at hv
      simp only [balNodeEvalStep]
      refine congrArg List.sum (List.map_congr_left fun t ht => ?_)
      congr 1; refine congrArg List.prod (List.map_congr_left fun w hw => ?_)
      have hwlt := ((hv.2 t ht).1.2 w hw).1
      rw [BalancedHomogDAG.degWires_length, List.length_take] at hwlt
      exact bal_getD_take_eq (0 : S) (balNodeEvalStep ι x) B.nodes (by omega) (le_of_lt hu)

private theorem bal_sumProds_child_spec {R : Type} {N : Nat} (B : BalancedHomogDAG R N)
    (hval : BalancedHomogDAG.nodesValidFrom [] B.nodes = true) {u d : Nat} (hu : u < B.nodes.length)
    {terms : List (R × List Nat)} (hg : B.nodes[u] = .sumProds d terms)
    {t : R × List Nat} (ht : t ∈ terms) {w : Nat} (hw : w ∈ t.2) :
    t.2.length ≤ 7 ∧ w < B.nodes.length ∧
      (BalancedHomogDAG.multDepthWires B.nodes).getD w 0 + 1 ≤
        (BalancedHomogDAG.multDepthWires B.nodes).getD u 0 := by
  have ⟨hvd, hmd⟩ := bal_node_valid_at B hval hu
  rw [hg] at hvd hmd
  simp only [BalNode.valid, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at hvd
  have hwt := (hvd.2 t ht).1
  have hwlt : w < u := by
    have := (hwt.2 w hw).1
    rw [BalancedHomogDAG.degWires_length, List.length_take] at this; omega
  have hw_dep : (BalancedHomogDAG.multDepthWires B.nodes).getD w 0 =
      (BalancedHomogDAG.multDepthWires (B.nodes.take u)).getD w 0 :=
    (bal_getD_take_eq 0 BalNode.multDepthStep B.nodes hwlt (le_of_lt hu)).symm
  have hle_inner : (BalancedHomogDAG.multDepthWires (B.nodes.take u)).getD w 0 ≤
      (t.2.map fun c => (BalancedHomogDAG.multDepthWires (B.nodes.take u)).getD c 0).foldr max 0 :=
    le_foldr_max _ _ (List.mem_map.mpr ⟨w, hw, rfl⟩)
  have hle_outer :
      (t.2.map fun c => (BalancedHomogDAG.multDepthWires (B.nodes.take u)).getD c 0).foldr max 0 ≤
        (terms.map fun t' => (t'.2.map fun c =>
          (BalancedHomogDAG.multDepthWires (B.nodes.take u)).getD c 0).foldr max 0).foldr max 0 :=
    le_foldr_max _ _ (List.mem_map.mpr ⟨t, ht, rfl⟩)
  rw [hmd]; dsimp only [BalNode.multDepthStep]; rw [hw_dep]
  exact ⟨hwt.1, by omega, by omega⟩

private theorem list_sum_finRange_embed {S : Type} [AddCommMonoid S] {L W : Nat}
    (f : Fin W → S) (e : Fin L → Fin W) (he : Function.Injective e)
    (hz : ∀ sc : Fin W, (∀ j : Fin L, e j ≠ sc) → f sc = 0) :
    ((List.finRange W).map f).sum = ((List.finRange L).map fun j => f (e j)).sum := by
  have hfl : ((List.finRange W).map f).sum =
      (((List.finRange W).filter fun sc => (List.finRange L).any fun j => decide (e j = sc)).map f).sum := by
    have haux : ∀ xs : List (Fin W),
        (∀ sc ∈ xs, ((List.finRange L).any fun j => decide (e j = sc)) = false → f sc = 0) →
        (xs.map f).sum = ((xs.filter fun sc => (List.finRange L).any fun j => decide (e j = sc)).map f).sum :=
      fun xs h => by
      induction xs with
      | nil => rfl
      | cons x xs ih =>
          cases hb : (List.finRange L).any fun j => decide (e j = x) <;>
            simp only [List.filter_cons, hb, Bool.false_eq_true, ↓reduceIte, List.map_cons, List.sum_cons]
          · rw [h x List.mem_cons_self hb, zero_add]
            exact ih fun sc hsc hno => h sc (List.mem_cons_of_mem _ hsc) hno
          · exact congrArg (f x + ·) (ih fun sc hsc hno => h sc (List.mem_cons_of_mem _ hsc) hno)
    exact haux (List.finRange W) fun sc _ hno => hz sc fun j hj => by
      rw [List.any_eq_false] at hno
      exact absurd (decide_eq_true hj) (hno j (List.mem_finRange j))
  have hnd : ((List.finRange L).map e).Nodup := (List.nodup_finRange L).map he
  have hperm : ((List.finRange W).filter fun sc => (List.finRange L).any fun j => decide (e j = sc)).Perm
      ((List.finRange L).map e) :=
    (List.perm_ext_iff_of_nodup (List.Nodup.filter _ (List.nodup_finRange W)) hnd).mpr fun sc => by
      simp only [List.mem_filter, List.mem_finRange, true_and, List.any_eq_true, decide_eq_true_eq, List.mem_map]
  rw [hfl, (hperm.map f).sum_eq, List.map_map]; rfl

private theorem list_sum_finRange_single {S : Type} [AddCommMonoid S] {W : Nat}
    (f : Fin W → S) (s0 : Fin W) (hz : ∀ sc : Fin W, sc ≠ s0 → f sc = 0) :
    ((List.finRange W).map f).sum = f s0 := by
  have h := list_sum_finRange_embed (L := 1) f (fun _ => s0) (fun a b _ => Subsingleton.elim a b)
    fun sc hno => hz sc fun h => hno ⟨0, Nat.one_pos⟩ h.symm
  simpa [List.finRange_succ, List.finRange_zero] using h

private theorem prod_take8_eq {S : Type} [CommMonoid S] (cs : List Nat) (hcs : cs.length ≤ 7)
    (g : Nat → S) (g0 : Nat → S) (h1 : ∀ q, cs.length ≤ q → g0 q = 1)
    (h0 : ∀ (q : Nat) (hq : q < cs.length), g0 q = g cs[q]) :
    ((g0 0 * g0 1) * (g0 2 * g0 3)) * ((g0 4 * g0 5) * (g0 6 * g0 7)) = (cs.map g).prod := by
  rcases cs with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | ⟨d, _ | ⟨e, _ | ⟨f, _ | ⟨h', _ | tl⟩⟩⟩⟩⟩⟩⟩
  · simp [h1]
  · simp [h0 0 (by simp), h1]
  · simp [h0 0 (by simp), h0 1 (by simp), h1]
  · simp [h0 0 (by simp), h0 1 (by simp), h0 2 (by simp), h1, mul_assoc]
  · simp [h0 0 (by simp), h0 1 (by simp), h0 2 (by simp), h0 3 (by simp), h1, mul_assoc]
  · simp [h0 0 (by simp), h0 1 (by simp), h0 2 (by simp), h0 3 (by simp), h0 4 (by simp), h1, mul_assoc]
  · simp [h0 0 (by simp), h0 1 (by simp), h0 2 (by simp), h0 3 (by simp), h0 4 (by simp), h0 5 (by simp),
      h1, mul_assoc]
  · simp [h0 0 (by simp), h0 1 (by simp), h0 2 (by simp), h0 3 (by simp), h0 4 (by simp), h0 5 (by simp),
      h0 6 (by simp), h1, mul_assoc]
  · simp only [List.length_cons] at hcs; omega

private def vsbrW {R : Type} {N : Nat} (Bs : List (BalancedHomogDAG R N)) : Nat :=
  let K := Bs.length
  let Smax := (Bs.map BalancedHomogDAG.size).foldr max 1
  let Fmax := (Bs.map BalancedHomogDAG.faninBound).foldr max 1
  1 + K + K * Smax * Fmax

private def vsbrEncRoot (k : Nat) : Nat := 1 + k
private def vsbrEncTerm {R : Type} {N : Nat} (Bs : List (BalancedHomogDAG R N)) (k u j : Nat) : Nat :=
  let K := Bs.length
  let Smax := (Bs.map BalancedHomogDAG.size).foldr max 1
  let Fmax := (Bs.map BalancedHomogDAG.faninBound).foldr max 1
  1 + K + ((k * Smax + u) * Fmax + j)

private def vsbrIsRoot (K s : Nat) : Bool := decide (1 ≤ s ∧ s < 1 + K)
private def vsbrDecRoot (s : Nat) : Nat := s - 1
private def vsbrIsTerm (K Smax Fmax s : Nat) : Bool := decide (1 + K ≤ s ∧ s < 1 + K + K * Smax * Fmax)
private def vsbrDecTerm (K Smax Fmax s : Nat) : Nat × Nat × Nat :=
  let q := s - (1 + K)
  (q / (Smax * Fmax), (q % (Smax * Fmax)) / Fmax, q % Fmax)

private theorem vsbr_enc_spec {R : Type} {N : Nat} (Bs : List (BalancedHomogDAG R N)) :
    let K := Bs.length
    let Smax := (Bs.map BalancedHomogDAG.size).foldr max 1
    let Fmax := (Bs.map BalancedHomogDAG.faninBound).foldr max 1
    (vsbrIsRoot K 0 = false ∧ vsbrIsTerm K Smax Fmax 0 = false) ∧
    (∀ k < K, vsbrEncRoot k < vsbrW Bs ∧ vsbrIsRoot K (vsbrEncRoot k) = true ∧
      vsbrIsTerm K Smax Fmax (vsbrEncRoot k) = false ∧ vsbrDecRoot (vsbrEncRoot k) = k) ∧
    (∀ k u j, k < K → u < Smax → j < Fmax →
      vsbrEncTerm Bs k u j < vsbrW Bs ∧ vsbrIsRoot K (vsbrEncTerm Bs k u j) = false ∧
      vsbrIsTerm K Smax Fmax (vsbrEncTerm Bs k u j) = true ∧
      vsbrDecTerm K Smax Fmax (vsbrEncTerm Bs k u j) = (k, u, j)) ∧
    Function.Injective vsbrEncRoot ∧
    (∀ {k₁ k₂ u₁ u₂ j₁ j₂}, u₁ < Smax → u₂ < Smax → j₁ < Fmax → j₂ < Fmax →
      vsbrEncTerm Bs k₁ u₁ j₁ = vsbrEncTerm Bs k₂ u₂ j₂ → k₁ = k₂ ∧ u₁ = u₂ ∧ j₁ = j₂) := by
  dsimp only
  set K := Bs.length
  set Smax := (Bs.map BalancedHomogDAG.size).foldr max 1
  set Fmax := (Bs.map BalancedHomogDAG.faninBound).foldr max 1
  have hS1 : 1 ≤ Smax := Nat.le_of_not_lt fun h => by
    have hge : 1 ≤ (Bs.map BalancedHomogDAG.size).foldr max 1 := by
      induction (Bs.map BalancedHomogDAG.size) with
      | nil => simp
      | cons a as ih => simp only [List.foldr_cons]; omega
    omega
  have hF1 : 1 ≤ Fmax := Nat.le_of_not_lt fun h => by
    have hge : 1 ≤ (Bs.map BalancedHomogDAG.faninBound).foldr max 1 := by
      induction (Bs.map BalancedHomogDAG.faninBound) with
      | nil => simp
      | cons a as ih => simp only [List.foldr_cons]; omega
    omega
  have divmod : ∀ a b M : Nat, 0 < M → b < M → (a * M + b) / M = a ∧ (a * M + b) % M = b :=
    fun a b M hM hb =>
      ⟨by rw [Nat.mul_comm, Nat.mul_add_div hM, Nat.div_eq_of_lt hb, Nat.add_zero],
       by rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hb]⟩
  have hterm_lt : ∀ k u j, k < K → u < Smax → j < Fmax → (k * Smax + u) * Fmax + j < K * Smax * Fmax :=
    fun k u j hk hu hj => by
      have h1 : k * Smax + u < K * Smax := calc
        k * Smax + u < k * Smax + Smax := Nat.add_lt_add_left hu _
        _ = (k + 1) * Smax := by ring
        _ ≤ K * Smax := Nat.mul_le_mul_right Smax hk
      calc (k * Smax + u) * Fmax + j < (k * Smax + u) * Fmax + Fmax := Nat.add_lt_add_left hj _
        _ = (k * Smax + u + 1) * Fmax := by ring
        _ ≤ K * Smax * Fmax := Nat.mul_le_mul_right Fmax h1
  refine ⟨by simp [vsbrIsRoot, vsbrIsTerm], fun k hk => ?_, fun k u j hk hu hj => ?_,
    fun a b h => by dsimp only [vsbrEncRoot] at h; omega, ?_⟩
  · refine ⟨?_, ?_, ?_, by simp [vsbrDecRoot, vsbrEncRoot]⟩
    · dsimp only [vsbrW, vsbrEncRoot]
      change 1 + k < 1 + K + K * Smax * Fmax; omega
    · rw [vsbrIsRoot, vsbrEncRoot, decide_eq_true_eq]
      exact ⟨by omega, show 1 + k < 1 + K by omega⟩
    · rw [vsbrIsTerm, vsbrEncRoot, decide_eq_false_iff_not]
      intro h; have h1 : 1 + K ≤ 1 + k := h.1; omega
  · have hlt : (k * Smax + u) * Fmax + j < K * Smax * Fmax := hterm_lt k u j hk hu hj
    have hs : vsbrEncTerm Bs k u j = 1 + K + ((k * Smax + u) * Fmax + j) := rfl
    have hrem : u * Fmax + j < Smax * Fmax := by
      calc u * Fmax + j < u * Fmax + Fmax := Nat.add_lt_add_left hj _
        _ = (u + 1) * Fmax := by ring
        _ ≤ Smax * Fmax := Nat.mul_le_mul_right Fmax hu
    have hdec : vsbrDecTerm K Smax Fmax (vsbrEncTerm Bs k u j) = (k, u, j) := by
      dsimp only [vsbrDecTerm, vsbrEncTerm]
      rw [Nat.add_sub_cancel_left]
      have hq : (k * Smax + u) * Fmax + j = k * (Smax * Fmax) + (u * Fmax + j) := by ring
      have p1 := divmod k (u * Fmax + j) (Smax * Fmax) (Nat.mul_pos hS1 hF1) hrem
      have p2 := divmod u j Fmax hF1 hj
      have p3 := divmod (k * Smax + u) j Fmax hF1 hj
      rw [hq, p1.1, p1.2, p2.1, ← hq, p3.2]
    refine ⟨?_, ?_, ?_, hdec⟩
    · dsimp only [vsbrW, vsbrEncTerm]
      change 1 + K + ((k * Smax + u) * Fmax + j) < 1 + K + K * Smax * Fmax; omega
    · simp only [vsbrIsRoot, decide_eq_false_iff_not, hs]; omega
    · simp only [vsbrIsTerm, decide_eq_true_eq, hs]; omega
  · intro k₁ k₂ u₁ u₂ j₁ j₂ hu1 hu2 hj1 hj2 heq
    dsimp only [vsbrEncTerm] at heq
    change 1 + K + ((k₁ * Smax + u₁) * Fmax + j₁) = 1 + K + ((k₂ * Smax + u₂) * Fmax + j₂) at heq
    have hsub : (k₁ * Smax + u₁) * Fmax + j₁ = (k₂ * Smax + u₂) * Fmax + j₂ := by omega
    have h1 := divmod (k₁ * Smax + u₁) j₁ Fmax hF1 hj1
    have h2 := divmod (k₂ * Smax + u₂) j₂ Fmax hF1 hj2
    have heq_j : j₁ = j₂ := h1.2.symm.trans ((congrArg (· % Fmax) hsub).trans h2.2)
    have heq_ku : k₁ * Smax + u₁ = k₂ * Smax + u₂ := h1.1.symm.trans ((congrArg (· / Fmax) hsub).trans h2.1)
    have g1 := divmod k₁ u₁ Smax hS1 hu1
    have g2 := divmod k₂ u₂ Smax hS1 hu2
    exact ⟨g1.1.symm.trans ((congrArg (· / Smax) heq_ku).trans g2.1),
      g1.2.symm.trans ((congrArg (· % Smax) heq_ku).trans g2.2), heq_j⟩

private def vsbrDummyDAG {R : Type} (N : Nat) : BalancedHomogDAG R N := ⟨[], 0⟩

private def vsbrTarget? {R : Type} [Zero R] {N : Nat} (Bs : List (BalancedHomogDAG R N))
    (t idx sp : Nat) : Option (Nat × Nat) :=
  let K := Bs.length
  let Smax := (Bs.map BalancedHomogDAG.size).foldr max 1
  let Fmax := (Bs.map BalancedHomogDAG.faninBound).foldr max 1
  if t = 0 then
    if idx = 0 ∧ vsbrIsRoot K sp = true then
      let k := vsbrDecRoot sp
      some (k, (Bs.getD k (vsbrDummyDAG N)).output)
    else none
  else
    if vsbrIsTerm K Smax Fmax sp = true then
      let p := vsbrDecTerm K Smax Fmax sp
      match (Bs.getD p.1 (vsbrDummyDAG N)).nodes.getD p.2.1 (.const 0) with
      | .sumProds _ terms =>
          match terms[p.2.2]? with
          | some (_, cs) =>
              match cs[idx % 8]? with
              | some w => some (p.1, w)
              | none => none
          | none => none
      | _ => none
    else none

private def vsbrToAltCirc {R : Type} [CommRing R] {N : Nat}
    (Bs : List (BalancedHomogDAG R N)) (M : Nat) :
    CLV18AltCirc R N (vsbrW Bs) (3 * M + 4) where
  stepWeight m idx sp sc :=
    let K := Bs.length
    let Smax := (Bs.map BalancedHomogDAG.size).foldr max 1
    let Fmax := (Bs.map BalancedHomogDAG.faninBound).foldr max 1
    if m = 0 then
      if idx = 0 ∧ sp = 0 ∧ vsbrIsRoot K sc = true then .const 1 else .const 0
    else
      let m1 := m - 1
      let t := m1 / 3
      let phase := m1 % 3
      if phase = 0 then
        match vsbrTarget? Bs t idx sp with
        | none => if sc = 0 then .const 1 else .const 0
        | some (k, u) =>
            match (Bs.getD k (vsbrDummyDAG N)).nodes.getD u (.const 0) with
            | .const c => if sc = 0 then .const c else .const 0
            | .linear terms =>
                if vsbrIsTerm K Smax Fmax sc = true then
                  let p := vsbrDecTerm K Smax Fmax sc
                  if p.1 = k ∧ p.2.1 = u then
                    match terms[p.2.2]? with | some (c, _) => .const c | none => .const 0
                  else .const 0
                else .const 0
            | .sumProds _ terms =>
                if vsbrIsTerm K Smax Fmax sc = true then
                  let p := vsbrDecTerm K Smax Fmax sc
                  if p.1 = k ∧ p.2.1 = u then
                    match terms[p.2.2]? with | some (c, _) => .const c | none => .const 0
                  else .const 0
                else .const 0
      else if phase = 1 then
        if vsbrIsTerm K Smax Fmax sp = true then
          let p := vsbrDecTerm K Smax Fmax sp
          match (Bs.getD p.1 (vsbrDummyDAG N)).nodes.getD p.2.1 (.const 0) with
          | .linear terms =>
              if sc = 0 then
                if idx % 2 = 0 then
                  match terms[p.2.2]? with | some (_, xi) => .var xi | none => .const 0
                else .const 1
              else .const 0
          | .sumProds _ _ => if sc = sp then .const 1 else .const 0
          | .const _ => if sc = 0 then .const 1 else .const 0
        else if sp = 0 ∧ sc = 0 then .const 1 else .const 0
      else
        if vsbrIsTerm K Smax Fmax sp = true then
          let p := vsbrDecTerm K Smax Fmax sp
          match (Bs.getD p.1 (vsbrDummyDAG N)).nodes.getD p.2.1 (.const 0) with
          | .sumProds _ _ => if sc = sp then .const 1 else .const 0
          | _ => if sc = 0 then .const 1 else .const 0
        else if sp = 0 ∧ sc = 0 then .const 1 else .const 0
  leafWeight _ _ := .const 1

private theorem vsbrW_pos {R : Type} {N : Nat} (Bs : List (BalancedHomogDAG R N)) :
    0 < vsbrW Bs := by dsimp only [vsbrW]; omega

private theorem altCirc_evalSub_succ {R S : Type} [CommRing R] [CommRing S] {N W h : Nat}
    (A : CLV18AltCirc R N W h) (ι : R →+* S) (x : Fin N → S) (r m idx sp : Nat) :
    A.evalSub ι x (r + 1) m idx sp = ((List.finRange W).map fun sc =>
      (A.stepWeight m idx sp sc.1).eval ι x *
        A.evalSub ι x r (m + 1) (2 * idx) sc.1 *
        A.evalSub ι x r (m + 1) (2 * idx + 1) sc.1).sum := rfl

private theorem vsbrToAltCirc_one {R S : Type} [CommRing R] [CommRing S] {N : Nat}
    (Bs : List (BalancedHomogDAG R N)) (M : Nat) (ι : R →+* S) (x : Fin N → S) :
    ∀ r m, r + m = 3 * M + 4 → 1 ≤ m → ∀ idx,
      (vsbrToAltCirc Bs M).evalSub ι x r m idx 0 = 1 := by
  intro r; induction r with
  | zero =>
      intro m _ _ idx
      dsimp only [CLV18AltCirc.evalSub, vsbrToAltCirc, PProjAtom.eval]
      exact map_one ι
  | succ r ih =>
      intro m hrm hm1 idx
      rw [altCirc_evalSub_succ]
      have hz := (vsbr_enc_spec Bs).1
      have hw0 : 0 < vsbrW Bs := vsbrW_pos Bs
      have htg0 : vsbrTarget? Bs ((m - 1) / 3) idx 0 = none := by
        dsimp only [vsbrTarget?]
        by_cases hdiv : (m - 1) / 3 = 0
        · simp only [hdiv, ↓reduceIte, hz.1, Bool.false_eq_true, and_false]
        · simp only [hdiv, ↓reduceIte, hz.2, Bool.false_eq_true]
      have hs0 : ∀ sc : Fin (vsbrW Bs), sc ≠ ⟨0, hw0⟩ →
          ((vsbrToAltCirc Bs M).stepWeight m idx 0 sc.1).eval ι x *
            (vsbrToAltCirc Bs M).evalSub ι x r (m + 1) (2 * idx) sc.1 *
            (vsbrToAltCirc Bs M).evalSub ι x r (m + 1) (2 * idx + 1) sc.1 = 0 := fun sc hne => by
        have hsc0 : sc.1 ≠ 0 := fun h => hne (Fin.ext h)
        have hm0 : m ≠ 0 := by omega
        have hsw : ((vsbrToAltCirc Bs M).stepWeight m idx 0 sc.1).eval ι x = 0 := by
          dsimp only [vsbrToAltCirc]
          rw [ite_false' hm0]
          by_cases hp0 : (m - 1) % 3 = 0
          · rw [ite_true' hp0, htg0]
            dsimp only
            rw [ite_false' hsc0]
            simp only [PProjAtom.eval, map_zero]
          · rw [ite_false' hp0]
            by_cases hp1 : (m - 1) % 3 = 1
            · rw [ite_true' hp1, ite_false' (by rw [hz.2]; simp), ite_false' (fun h => hsc0 h.2)]
              simp only [PProjAtom.eval, map_zero]
            · rw [ite_false' hp1, ite_false' (by rw [hz.2]; simp), ite_false' (fun h => hsc0 h.2)]
              simp only [PProjAtom.eval, map_zero]
        rw [hsw, zero_mul, zero_mul]
      rw [list_sum_finRange_single _ ⟨0, hw0⟩ hs0]
      dsimp only
      have hst : ((vsbrToAltCirc Bs M).stepWeight m idx 0 0).eval ι x = 1 := by
        dsimp only [vsbrToAltCirc]
        have hm0 : m ≠ 0 := by omega
        rw [ite_false' hm0]
        by_cases hp0 : (m - 1) % 3 = 0
        · rw [ite_true' hp0, htg0]; dsimp only; rw [ite_true' (rfl : (0 : Nat) = 0)]
          simp only [PProjAtom.eval, map_one]
        · rw [ite_false' hp0]
          by_cases hp1 : (m - 1) % 3 = 1
          · rw [ite_true' hp1, ite_false' (by rw [hz.2]; simp), ite_true' ⟨(rfl : (0 : Nat) = 0), rfl⟩]
            simp only [PProjAtom.eval, map_one]
          · rw [ite_false' hp1, ite_false' (by rw [hz.2]; simp), ite_true' ⟨(rfl : (0 : Nat) = 0), rfl⟩]
            simp only [PProjAtom.eval, map_one]
      rw [hst, ih (m + 1) (by omega) (by omega), ih (m + 1) (by omega) (by omega)]
      ring

private theorem vsbrToAltCirc_evalSub_node {R S : Type} [CommRing R] [CommRing S] {N : Nat}
    (Bs : List (BalancedHomogDAG R N)) (M : Nat)
    (hB_wf : ∀ k < Bs.length, (Bs.getD k (vsbrDummyDAG N)).WellFormed = true)
    (ι : R →+* S) (x : Fin N → S) :
    ∀ rem t, t ≤ M → rem = M - t → ∀ k, k < Bs.length → ∀ u,
      let B := Bs.getD k (vsbrDummyDAG N)
      u < B.nodes.length → (BalancedHomogDAG.multDepthWires B.nodes).getD u 0 ≤ rem →
      ∀ idx sp, vsbrTarget? Bs t idx sp = some (k, u) →
        (vsbrToAltCirc Bs M).evalSub ι x (3 * rem + 3) (3 * t + 1) idx sp =
          (evalBalNodes ι x B.nodes).getD u 0 := by
  intro rem
  induction rem using Nat.strongRecOn with
  | ind rem ih =>
      intro t ht hrem k hk u B hu hdep idx sp htg
      have hw0 : 0 < vsbrW Bs := vsbrW_pos Bs
      have hwf := hB_wf k hk
      simp only [BalancedHomogDAG.WellFormed, Bool.and_eq_true, decide_eq_true_eq] at hwf
      have hval := hwf.1
      rw [bal_node_eval_at B hval ι x hu]
      have hB_mem : B ∈ Bs := by
        dsimp only [B]; rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk]
        exact List.getElem_mem hk
      have hSmax : B.nodes.length ≤ (Bs.map BalancedHomogDAG.size).foldr max 1 :=
        le_foldr_max1 _ _ (List.mem_map.mpr ⟨B, hB_mem, rfl⟩)
      have hFmax : B.faninBound ≤ (Bs.map BalancedHomogDAG.faninBound).foldr max 1 :=
        le_foldr_max1 _ _ (List.mem_map.mpr ⟨B, hB_mem, rfl⟩)
      have hu_lt_S : u < (Bs.map BalancedHomogDAG.size).foldr max 1 := lt_of_lt_of_le hu hSmax
      have henc := vsbr_enc_spec Bs
      have hm1 : (3 * t + 1) ≠ 0 := by omega
      have hph0 : (3 * t + 1 - 1) % 3 = 0 := by omega
      have hdiv0 : (3 * t + 1 - 1) / 3 = t := by omega
      have hB_get : (Bs.getD k (vsbrDummyDAG N)).nodes.getD u (.const 0) = B.nodes[u] := by
        dsimp only [B]; rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hu]; rfl
      cases hg : B.nodes[u] with
      | const c =>
          simp only [balNodeEvalStep]
          have hs0 : ∀ sc : Fin (vsbrW Bs), sc ≠ ⟨0, hw0⟩ →
              ((vsbrToAltCirc Bs M).stepWeight (3 * t + 1) idx sp sc.1).eval ι x *
                (vsbrToAltCirc Bs M).evalSub ι x (3 * rem + 2) (3 * t + 2) (2 * idx) sc.1 *
                (vsbrToAltCirc Bs M).evalSub ι x (3 * rem + 2) (3 * t + 2) (2 * idx + 1) sc.1 = 0 :=
            fun sc hne => by
            have hsc0 : sc.1 ≠ 0 := fun h => hne (Fin.ext h)
            have hsw : ((vsbrToAltCirc Bs M).stepWeight (3 * t + 1) idx sp sc.1).eval ι x = 0 := by
              dsimp only [vsbrToAltCirc]
              rw [ite_false' hm1, ite_true' hph0, hdiv0, htg]
              dsimp only
              rw [hB_get, hg]
              dsimp only
              rw [ite_false' hsc0]
              simp only [PProjAtom.eval, map_zero]
            rw [hsw, zero_mul, zero_mul]
          rw [altCirc_evalSub_succ]
          rw [list_sum_finRange_single _ ⟨0, hw0⟩ hs0]
          dsimp only
          have hst : ((vsbrToAltCirc Bs M).stepWeight (3 * t + 1) idx sp 0).eval ι x = ι c := by
            dsimp only [vsbrToAltCirc]
            rw [ite_false' hm1, ite_true' hph0, hdiv0, htg]
            dsimp only
            rw [hB_get, hg]
            dsimp only
            rw [ite_true' (rfl : (0 : Nat) = 0)]
            rfl
          rw [hst, vsbrToAltCirc_one Bs M ι x (3 * rem + 2) (3 * t + 2) (by omega) (by omega),
            vsbrToAltCirc_one Bs M ι x (3 * rem + 2) (3 * t + 2) (by omega) (by omega)]
          ring
      | linear terms =>
          simp only [balNodeEvalStep]
          have hfan : terms.length ≤ B.faninBound := by
            have := le_faninBound B hu; rw [hg] at this; exact this
          have hlen_F : terms.length ≤ (Bs.map BalancedHomogDAG.faninBound).foldr max 1 :=
            le_trans hfan hFmax
          let emb : Fin terms.length → Fin (vsbrW Bs) := fun j =>
            ⟨vsbrEncTerm Bs k u j.1, (henc.2.2.1 k u j.1 hk hu_lt_S (lt_of_lt_of_le j.isLt hlen_F)).1⟩
          have hemb_inj : Function.Injective emb := fun j1 j2 h => Fin.ext (by
            have h' := congrArg Fin.val h
            exact (henc.2.2.2.2 hu_lt_S hu_lt_S (lt_of_lt_of_le j1.isLt hlen_F)
              (lt_of_lt_of_le j2.isLt hlen_F) h').2.2)
          have hz : ∀ sc : Fin (vsbrW Bs), (∀ j : Fin terms.length, emb j ≠ sc) →
              ((vsbrToAltCirc Bs M).stepWeight (3 * t + 1) idx sp sc.1).eval ι x *
                (vsbrToAltCirc Bs M).evalSub ι x (3 * rem + 2) (3 * t + 2) (2 * idx) sc.1 *
                (vsbrToAltCirc Bs M).evalSub ι x (3 * rem + 2) (3 * t + 2) (2 * idx + 1) sc.1 = 0 :=
            fun sc hno => by
            have hsw : ((vsbrToAltCirc Bs M).stepWeight (3 * t + 1) idx sp sc.1).eval ι x = 0 := by
              dsimp only [vsbrToAltCirc]
              rw [ite_false' hm1, ite_true' hph0, hdiv0, htg]
              dsimp only
              rw [hB_get, hg]
              dsimp only
              by_cases hit : vsbrIsTerm Bs.length ((Bs.map BalancedHomogDAG.size).foldr max 1)
                  ((Bs.map BalancedHomogDAG.faninBound).foldr max 1) sc.1 = true
              · rw [ite_true' hit]
                set q := vsbrDecTerm Bs.length ((Bs.map BalancedHomogDAG.size).foldr max 1)
                  ((Bs.map BalancedHomogDAG.faninBound).foldr max 1) sc.1
                by_cases hku : q.1 = k ∧ q.2.1 = u
                · rw [ite_true' hku]
                  cases hget : terms[q.2.2]? with
                  | none => simp only [PProjAtom.eval, map_zero]
                  | some pair =>
                      exfalso
                      have hqlt : q.2.2 < terms.length := by
                        by_contra hge; rw [List.getElem?_eq_none (Nat.le_of_not_lt hge)] at hget; cases hget
                      have hsc_eq : sc.1 = vsbrEncTerm Bs k u q.2.2 := by
                        dsimp only [vsbrIsTerm, vsbrDecTerm, decide_eq_true_eq] at hit q
                        set K := Bs.length
                        set Smax := (Bs.map BalancedHomogDAG.size).foldr max 1
                        set Fmax := (Bs.map BalancedHomogDAG.faninBound).foldr max 1
                        have hdvd : Fmax ∣ Smax * Fmax := Nat.dvd_mul_left Fmax Smax
                        have hsub : sc.1 - (1 + K) = (Smax * Fmax) * q.1 +
                            ((sc.1 - (1 + K)) % (Smax * Fmax)) := by
                          dsimp only [q, vsbrDecTerm]
                          exact (Nat.div_add_mod (sc.1 - (1 + K)) (Smax * Fmax)).symm
                        have hsub2 : (sc.1 - (1 + K)) % (Smax * Fmax) = Fmax * q.2.1 + q.2.2 := by
                          dsimp only [q, vsbrDecTerm]
                          change (sc.1 - (1 + K)) % (Smax * Fmax) =
                            Fmax * (((sc.1 - (1 + K)) % (Smax * Fmax)) / Fmax) +
                            ((sc.1 - (1 + K)) % Fmax)
                          rw [← Nat.mod_mod_of_dvd (sc.1 - (1 + K)) hdvd]
                          exact (Nat.div_add_mod ((sc.1 - (1 + K)) % (Smax * Fmax)) Fmax).symm
                        have hsum : sc.1 - (1 + K) = (k * Smax + u) * Fmax + q.2.2 := by
                          rw [hsub, hsub2, hku.1, hku.2]; ring
                        change sc.1 = 1 + K + ((k * Smax + u) * Fmax + q.2.2)
                        exact (Nat.add_sub_of_le (decide_eq_true_eq.mp hit).1).symm.trans
                          (congrArg (1 + K + ·) hsum)
                      exact hno ⟨q.2.2, hqlt⟩ (Fin.ext hsc_eq.symm)
                · rw [ite_false' hku]; simp only [PProjAtom.eval, map_zero]
              · rw [ite_false' hit]; simp only [PProjAtom.eval, map_zero]
            rw [hsw, zero_mul, zero_mul]
          rw [altCirc_evalSub_succ]
          rw [list_sum_finRange_embed _ emb hemb_inj hz]
          have hfin_map : ((List.finRange terms.length).map fun j : Fin terms.length =>
              ((vsbrToAltCirc Bs M).stepWeight (3 * t + 1) idx sp (emb j).1).eval ι x *
                (vsbrToAltCirc Bs M).evalSub ι x (3 * rem + 2) (3 * t + 2) (2 * idx) (emb j).1 *
                (vsbrToAltCirc Bs M).evalSub ι x (3 * rem + 2) (3 * t + 2) (2 * idx + 1) (emb j).1) =
              terms.map fun (c, i) => ι c * x i := by
            refine List.ext_getElem (by simp) fun j hj1 hj2 => ?_
            simp only [List.getElem_map, List.getElem_finRange, Fin.cast_mk]
            have hjlt : j < terms.length := by simpa using hj1
            have hspec := henc.2.2.1 k u j hk hu_lt_S (lt_of_lt_of_le hjlt hlen_F)
            have hm2 : (3 * t + 2) ≠ 0 := by omega
            have hph1 : (3 * t + 2 - 1) % 3 = 1 := by omega
            have hph02 : (3 * t + 2 - 1) % 3 ≠ 0 := by omega
            have hs0 : ((vsbrToAltCirc Bs M).stepWeight (3 * t + 1) idx sp (emb ⟨j, hjlt⟩).1).eval ι x =
                ι terms[j].1 := by
              dsimp only [vsbrToAltCirc, emb]
              rw [ite_false' hm1, ite_true' hph0, hdiv0, htg]
              dsimp only
              rw [hB_get, hg]
              dsimp only
              rw [ite_true' hspec.2.2.1, hspec.2.2.2]
              dsimp only
              rw [ite_true' ⟨(rfl : k = k), rfl⟩, List.getElem?_eq_getElem hjlt]
              rfl
            have hs_LR : ∀ i0 : Nat, (vsbrToAltCirc Bs M).evalSub ι x (3 * rem + 2) (3 * t + 2)
                  i0 (emb ⟨j, hjlt⟩).1 =
                if i0 % 2 = 0 then x terms[j].2 else 1 := fun i0 => by
              rw [altCirc_evalSub_succ]
              have hz' : ∀ sc' : Fin (vsbrW Bs), sc' ≠ ⟨0, hw0⟩ →
                  ((vsbrToAltCirc Bs M).stepWeight (3 * t + 2) i0 (emb ⟨j, hjlt⟩).1 sc'.1).eval ι x *
                    (vsbrToAltCirc Bs M).evalSub ι x (3 * rem + 1) (3 * t + 3) (2 * i0) sc'.1 *
                    (vsbrToAltCirc Bs M).evalSub ι x (3 * rem + 1) (3 * t + 3) (2 * i0 + 1) sc'.1 = 0 :=
                fun sc' hne => by
                have hsc0 : sc'.1 ≠ 0 := fun h => hne (Fin.ext h)
                have hsw' : ((vsbrToAltCirc Bs M).stepWeight (3 * t + 2) i0
                    (emb ⟨j, hjlt⟩).1 sc'.1).eval ι x = 0 := by
                  dsimp only [vsbrToAltCirc, emb]
                  rw [ite_false' hm2, ite_false' hph02, ite_true' hph1]
                  rw [ite_true' hspec.2.2.1]
                  rw [hspec.2.2.2]
                  dsimp only
                  rw [hB_get, hg]
                  dsimp only
                  rw [ite_false' hsc0]
                  simp only [PProjAtom.eval, map_zero]
                rw [hsw', zero_mul, zero_mul]
              rw [list_sum_finRange_single _ ⟨0, hw0⟩ hz']
              dsimp only
              rw [vsbrToAltCirc_one Bs M ι x (3 * rem + 1) (3 * t + 3) (by omega) (by omega),
                vsbrToAltCirc_one Bs M ι x (3 * rem + 1) (3 * t + 3) (by omega) (by omega)]
              dsimp only [vsbrToAltCirc, emb]
              rw [ite_false' hm2, ite_false' hph02, ite_true' hph1]
              rw [ite_true' hspec.2.2.1]
              rw [hspec.2.2.2]
              dsimp only
              rw [hB_get, hg]
              dsimp only
              rw [ite_true' (rfl : (0 : Nat) = 0), List.getElem?_eq_getElem hjlt]
              by_cases hev : i0 % 2 = 0 <;> simp [hev, PProjAtom.eval]
            rw [hs0, hs_LR (2 * idx), hs_LR (2 * idx + 1)]
            simp [Nat.mul_mod_right, show (2 * idx + 1) % 2 = 1 by omega]
          rw [hfin_map]
      | sumProds d terms =>
          have ⟨_, hmd⟩ := bal_node_valid_at B hval hu
          rw [hg] at hmd
          have hrem_pos : 1 ≤ rem := by rw [hmd] at hdep; dsimp only [BalNode.multDepthStep] at hdep; omega
          obtain ⟨rem', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : rem ≠ 0)
          have hfan : terms.length ≤ B.faninBound := by
            have := le_faninBound B hu; rw [hg] at this; exact this
          have hlen_F : terms.length ≤ (Bs.map BalancedHomogDAG.faninBound).foldr max 1 :=
            le_trans hfan hFmax
          let emb : Fin terms.length → Fin (vsbrW Bs) := fun j =>
            ⟨vsbrEncTerm Bs k u j.1, (henc.2.2.1 k u j.1 hk hu_lt_S (lt_of_lt_of_le j.isLt hlen_F)).1⟩
          have hemb_inj : Function.Injective emb := fun j1 j2 h => Fin.ext (by
            have h' := congrArg Fin.val h
            exact (henc.2.2.2.2 hu_lt_S hu_lt_S (lt_of_lt_of_le j1.isLt hlen_F)
              (lt_of_lt_of_le j2.isLt hlen_F) h').2.2)
          have hz : ∀ sc : Fin (vsbrW Bs), (∀ j : Fin terms.length, emb j ≠ sc) →
              ((vsbrToAltCirc Bs M).stepWeight (3 * t + 1) idx sp sc.1).eval ι x *
                (vsbrToAltCirc Bs M).evalSub ι x (3 * (rem' + 1) + 2) (3 * t + 2) (2 * idx) sc.1 *
                (vsbrToAltCirc Bs M).evalSub ι x (3 * (rem' + 1) + 2) (3 * t + 2) (2 * idx + 1) sc.1 = 0 :=
            fun sc hno => by
            have hsw : ((vsbrToAltCirc Bs M).stepWeight (3 * t + 1) idx sp sc.1).eval ι x = 0 := by
              dsimp only [vsbrToAltCirc]
              rw [ite_false' hm1, ite_true' hph0, hdiv0, htg]
              dsimp only
              rw [hB_get, hg]
              dsimp only
              by_cases hit : vsbrIsTerm Bs.length ((Bs.map BalancedHomogDAG.size).foldr max 1)
                  ((Bs.map BalancedHomogDAG.faninBound).foldr max 1) sc.1 = true
              · rw [ite_true' hit]
                set q := vsbrDecTerm Bs.length ((Bs.map BalancedHomogDAG.size).foldr max 1)
                  ((Bs.map BalancedHomogDAG.faninBound).foldr max 1) sc.1
                by_cases hku : q.1 = k ∧ q.2.1 = u
                · rw [ite_true' hku]
                  cases hget : terms[q.2.2]? with
                  | none => simp only [PProjAtom.eval, map_zero]
                  | some pair =>
                      exfalso
                      have hqlt : q.2.2 < terms.length := by
                        by_contra hge; rw [List.getElem?_eq_none (Nat.le_of_not_lt hge)] at hget; cases hget
                      have hsc_eq : sc.1 = vsbrEncTerm Bs k u q.2.2 := by
                        dsimp only [vsbrIsTerm, vsbrDecTerm, decide_eq_true_eq] at hit q
                        set K := Bs.length
                        set Smax := (Bs.map BalancedHomogDAG.size).foldr max 1
                        set Fmax := (Bs.map BalancedHomogDAG.faninBound).foldr max 1
                        have hdvd : Fmax ∣ Smax * Fmax := Nat.dvd_mul_left Fmax Smax
                        have hsub : sc.1 - (1 + K) = (Smax * Fmax) * q.1 +
                            ((sc.1 - (1 + K)) % (Smax * Fmax)) := by
                          dsimp only [q, vsbrDecTerm]
                          exact (Nat.div_add_mod (sc.1 - (1 + K)) (Smax * Fmax)).symm
                        have hsub2 : (sc.1 - (1 + K)) % (Smax * Fmax) = Fmax * q.2.1 + q.2.2 := by
                          dsimp only [q, vsbrDecTerm]
                          change (sc.1 - (1 + K)) % (Smax * Fmax) =
                            Fmax * (((sc.1 - (1 + K)) % (Smax * Fmax)) / Fmax) +
                            ((sc.1 - (1 + K)) % Fmax)
                          rw [← Nat.mod_mod_of_dvd (sc.1 - (1 + K)) hdvd]
                          exact (Nat.div_add_mod ((sc.1 - (1 + K)) % (Smax * Fmax)) Fmax).symm
                        have hsum : sc.1 - (1 + K) = (k * Smax + u) * Fmax + q.2.2 := by
                          rw [hsub, hsub2, hku.1, hku.2]; ring
                        change sc.1 = 1 + K + ((k * Smax + u) * Fmax + q.2.2)
                        exact (Nat.add_sub_of_le (decide_eq_true_eq.mp hit).1).symm.trans
                          (congrArg (1 + K + ·) hsum)
                      exact hno ⟨q.2.2, hqlt⟩ (Fin.ext hsc_eq.symm)
                · rw [ite_false' hku]; simp only [PProjAtom.eval, map_zero]
              · rw [ite_false' hit]; simp only [PProjAtom.eval, map_zero]
            rw [hsw, zero_mul, zero_mul]
          simp only [balNodeEvalStep]
          rw [altCirc_evalSub_succ]
          rw [list_sum_finRange_embed _ emb hemb_inj hz]
          have hfin_map : ((List.finRange terms.length).map fun j : Fin terms.length =>
              ((vsbrToAltCirc Bs M).stepWeight (3 * t + 1) idx sp (emb j).1).eval ι x *
                (vsbrToAltCirc Bs M).evalSub ι x (3 * (rem' + 1) + 2) (3 * t + 2) (2 * idx) (emb j).1 *
                (vsbrToAltCirc Bs M).evalSub ι x (3 * (rem' + 1) + 2) (3 * t + 2) (2 * idx + 1) (emb j).1) =
              terms.map fun (c, cs) =>
                ι c * (cs.map fun w => (evalBalNodes ι x B.nodes).getD w 0).prod := by
            refine List.ext_getElem (by simp) fun j hj1 hj2 => ?_
            simp only [List.getElem_map, List.getElem_finRange, Fin.cast_mk]
            have hjlt : j < terms.length := by simpa using hj1
            have hspec := henc.2.2.1 k u j hk hu_lt_S (lt_of_lt_of_le hjlt hlen_F)
            have hs0 : ((vsbrToAltCirc Bs M).stepWeight (3 * t + 1) idx sp (emb ⟨j, hjlt⟩).1).eval ι x =
                ι terms[j].1 := by
              dsimp only [vsbrToAltCirc, emb]
              rw [ite_false' hm1, ite_true' hph0, hdiv0, htg]
              dsimp only
              rw [hB_get, hg]
              dsimp only
              rw [ite_true' hspec.2.2.1, hspec.2.2.2]
              dsimp only
              rw [ite_true' ⟨(rfl : k = k), rfl⟩, List.getElem?_eq_getElem hjlt]
              rfl
            have hhold : ∀ r0 m0 i0, (m0 - 1) % 3 = 1 ∨ (m0 - 1) % 3 = 2 → 1 ≤ m0 →
                (vsbrToAltCirc Bs M).evalSub ι x (r0 + 1) m0 i0 (emb ⟨j, hjlt⟩).1 =
                  (vsbrToAltCirc Bs M).evalSub ι x r0 (m0 + 1) (2 * i0) (emb ⟨j, hjlt⟩).1 *
                  (vsbrToAltCirc Bs M).evalSub ι x r0 (m0 + 1) (2 * i0 + 1) (emb ⟨j, hjlt⟩).1 :=
              fun r0 m0 i0 hph hm0 => by
              rw [altCirc_evalSub_succ]
              have hz' : ∀ sc' : Fin (vsbrW Bs), sc' ≠ emb ⟨j, hjlt⟩ →
                  ((vsbrToAltCirc Bs M).stepWeight m0 i0 (emb ⟨j, hjlt⟩).1 sc'.1).eval ι x *
                    (vsbrToAltCirc Bs M).evalSub ι x r0 (m0 + 1) (2 * i0) sc'.1 *
                    (vsbrToAltCirc Bs M).evalSub ι x r0 (m0 + 1) (2 * i0 + 1) sc'.1 = 0 :=
                fun sc' hne => by
                have hne' : sc'.1 ≠ (emb ⟨j, hjlt⟩).1 := fun h => hne (Fin.ext h)
                have hm0' : m0 ≠ 0 := by omega
                have hph0' : (m0 - 1) % 3 ≠ 0 := by rcases hph with h | h <;> omega
                have hsw' : ((vsbrToAltCirc Bs M).stepWeight m0 i0 (emb ⟨j, hjlt⟩).1 sc'.1).eval ι x = 0 := by
                  dsimp only [vsbrToAltCirc, emb]
                  rw [ite_false' hm0', ite_false' hph0']
                  rcases hph with h | h
                  · rw [ite_true' h, ite_true' hspec.2.2.1, hspec.2.2.2]
                    dsimp only; rw [hB_get, hg]; dsimp only
                    rw [ite_false' hne']; simp only [PProjAtom.eval, map_zero]
                  · have hne1 : (m0 - 1) % 3 ≠ 1 := by omega
                    rw [ite_false' hne1, ite_true' hspec.2.2.1, hspec.2.2.2]
                    dsimp only; rw [hB_get, hg]; dsimp only
                    rw [ite_false' hne']; simp only [PProjAtom.eval, map_zero]
                rw [hsw', zero_mul, zero_mul]
              rw [list_sum_finRange_single _ (emb ⟨j, hjlt⟩) hz']
              have hst1 : ((vsbrToAltCirc Bs M).stepWeight m0 i0 (emb ⟨j, hjlt⟩).1
                    (emb ⟨j, hjlt⟩).1).eval ι x = 1 := by
                have hm0' : m0 ≠ 0 := by omega
                have hph0' : (m0 - 1) % 3 ≠ 0 := by rcases hph with h | h <;> omega
                dsimp only [vsbrToAltCirc, emb]
                rw [ite_false' hm0', ite_false' hph0']
                rcases hph with h | h
                · rw [ite_true' h, ite_true' hspec.2.2.1, hspec.2.2.2]
                  dsimp only; rw [hB_get, hg]; dsimp only
                  rw [ite_true' rfl]; simp only [PProjAtom.eval, map_one]
                · have hne1 : (m0 - 1) % 3 ≠ 1 := by omega
                  rw [ite_false' hne1, ite_true' hspec.2.2.1, hspec.2.2.2]
                  dsimp only; rw [hB_get, hg]; dsimp only
                  rw [ite_true' rfl]; simp only [PProjAtom.eval, map_one]
              rw [hst1, one_mul]
            have hL1 := hhold (3 * (rem' + 1) + 1) (3 * t + 2) (2 * idx) (Or.inl (by omega)) (by omega)
            have hR1 := hhold (3 * (rem' + 1) + 1) (3 * t + 2) (2 * idx + 1) (Or.inl (by omega)) (by omega)
            have h2_eq : ∀ q0, q0 < 4 →
                (vsbrToAltCirc Bs M).evalSub ι x (3 * (rem' + 1) + 1) (3 * t + 3) (4 * idx + q0)
                    (emb ⟨j, hjlt⟩).1 =
                  ((vsbrToAltCirc Bs M).evalSub ι x (3 * rem' + 3) (3 * (t + 1) + 1)
                      (8 * idx + 2 * q0) (emb ⟨j, hjlt⟩).1) *
                  ((vsbrToAltCirc Bs M).evalSub ι x (3 * rem' + 3) (3 * (t + 1) + 1)
                      (8 * idx + (2 * q0 + 1)) (emb ⟨j, hjlt⟩).1) := fun q0 _ => by
              have h := hhold (3 * rem' + 3) (3 * t + 3) (4 * idx + q0) (Or.inr (by omega)) (by omega)
              rw [show (3 * rem' + 3) + 1 = 3 * (rem' + 1) + 1 by ring,
                show (3 * t + 3) + 1 = 3 * (t + 1) + 1 by ring,
                show 2 * (4 * idx + q0) + 1 = 8 * idx + (2 * q0 + 1) by ring,
                show 2 * (4 * idx + q0) = 8 * idx + 2 * q0 by ring] at h
              exact h
            have hleaf_q : ∀ q, q < 8 →
                (vsbrToAltCirc Bs M).evalSub ι x (3 * rem' + 3) (3 * (t + 1) + 1) (8 * idx + q)
                    (emb ⟨j, hjlt⟩).1 =
                  match terms[j].2[q]? with
                  | some w => (evalBalNodes ι x B.nodes).getD w 0
                  | none => 1 := fun q hq => by
              have hmodq : (8 * idx + q) % 8 = q := by omega
              have htg_sub : vsbrTarget? Bs (t + 1) (8 * idx + q) (emb ⟨j, hjlt⟩).1 =
                  match terms[j].2[q]? with
                  | some w => some (k, w)
                  | none => none := by
                dsimp only [vsbrTarget?, emb]
                rw [ite_false' (by omega : t + 1 ≠ 0), ite_true' hspec.2.2.1, hspec.2.2.2]
                dsimp only
                rw [hB_get, hg]
                dsimp only
                rw [List.getElem?_eq_getElem hjlt, hmodq]
              cases hcw : terms[j].2[q]? with
              | none =>
                  rw [altCirc_evalSub_succ]
                  have hz_sub : ∀ sc' : Fin (vsbrW Bs), sc' ≠ ⟨0, hw0⟩ →
                      ((vsbrToAltCirc Bs M).stepWeight (3 * (t + 1) + 1) (8 * idx + q)
                          (emb ⟨j, hjlt⟩).1 sc'.1).eval ι x *
                        (vsbrToAltCirc Bs M).evalSub ι x (3 * rem' + 2) (3 * (t + 1) + 2)
                          (2 * (8 * idx + q)) sc'.1 *
                        (vsbrToAltCirc Bs M).evalSub ι x (3 * rem' + 2) (3 * (t + 1) + 2)
                          (2 * (8 * idx + q) + 1) sc'.1 = 0 := fun sc' hne => by
                    have hsc0 : sc'.1 ≠ 0 := fun h => hne (Fin.ext h)
                    have hsw_sub : ((vsbrToAltCirc Bs M).stepWeight (3 * (t + 1) + 1) (8 * idx + q)
                        (emb ⟨j, hjlt⟩).1 sc'.1).eval ι x = 0 := by
                      dsimp only [vsbrToAltCirc]
                      rw [ite_false' (by omega : 3 * (t + 1) + 1 ≠ 0),
                        ite_true' (by omega : (3 * (t + 1) + 1 - 1) % 3 = 0),
                        show (3 * (t + 1) + 1 - 1) / 3 = t + 1 by omega, htg_sub, hcw]
                      dsimp only; rw [ite_false' hsc0]
                      simp only [PProjAtom.eval, map_zero]
                    rw [hsw_sub, zero_mul, zero_mul]
                  rw [list_sum_finRange_single _ ⟨0, hw0⟩ hz_sub]
                  dsimp only
                  have hst_sub : ((vsbrToAltCirc Bs M).stepWeight (3 * (t + 1) + 1) (8 * idx + q)
                      (emb ⟨j, hjlt⟩).1 0).eval ι x = 1 := by
                    dsimp only [vsbrToAltCirc]
                    rw [ite_false' (by omega : 3 * (t + 1) + 1 ≠ 0),
                      ite_true' (by omega : (3 * (t + 1) + 1 - 1) % 3 = 0),
                      show (3 * (t + 1) + 1 - 1) / 3 = t + 1 by omega, htg_sub, hcw]
                    dsimp only; rw [ite_true' (rfl : (0 : Nat) = 0)]
                    simp only [PProjAtom.eval, map_one]
                  rw [hst_sub,
                    vsbrToAltCirc_one Bs M ι x (3 * rem' + 2) (3 * (t + 1) + 2) (by omega) (by omega),
                    vsbrToAltCirc_one Bs M ι x (3 * rem' + 2) (3 * (t + 1) + 2) (by omega) (by omega)]
                  ring
              | some w =>
                  rw [hcw] at htg_sub
                  have hw_mem : w ∈ terms[j].2 := List.mem_of_getElem? hcw
                  have hcs_sp := bal_sumProds_child_spec B hval hu hg (List.getElem_mem hjlt) hw_mem
                  have hdep_w : (BalancedHomogDAG.multDepthWires B.nodes).getD w 0 ≤ rem' := by omega
                  exact ih rem' (Nat.lt_succ_self rem') (t + 1) (by omega) (by omega) k hk w
                    hcs_sp.2.1 hdep_w (8 * idx + q) (emb ⟨j, hjlt⟩).1 htg_sub
            have hcs_len : terms[j].2.length ≤ 7 := by
              have ⟨hvd, _⟩ := bal_node_valid_at B hval hu
              rw [hg] at hvd
              simp only [BalNode.valid, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at hvd
              exact (hvd.2 _ (List.getElem_mem hjlt)).1.1
            have hpair_prod :
                ((vsbrToAltCirc Bs M).evalSub ι x (3 * (rem' + 1) + 2) (3 * t + 2) (2 * idx)
                    (emb ⟨j, hjlt⟩).1 *
                 (vsbrToAltCirc Bs M).evalSub ι x (3 * (rem' + 1) + 2) (3 * t + 2) (2 * idx + 1)
                    (emb ⟨j, hjlt⟩).1) =
                (terms[j].2.map fun w => (evalBalNodes ι x B.nodes).getD w 0).prod := by
              rw [hL1, hR1, show 3 * t + 2 + 1 = 3 * t + 3 by ring,
                show 2 * (2 * idx) + 1 = 4 * idx + 1 by ring,
                show 2 * (2 * idx) = 4 * idx + 0 by ring,
                show 2 * (2 * idx + 1) + 1 = 4 * idx + 3 by ring,
                show 2 * (2 * idx + 1) = 4 * idx + 2 by ring]
              rw [h2_eq 0 (by omega), h2_eq 1 (by omega), h2_eq 2 (by omega), h2_eq 3 (by omega)]
              simp only [hleaf_q 0 (by omega), hleaf_q 1 (by omega), hleaf_q 2 (by omega),
                hleaf_q 3 (by omega), hleaf_q 4 (by omega), hleaf_q 5 (by omega), hleaf_q 6 (by omega),
                hleaf_q 7 (by omega)]
              refine prod_take8_eq terms[j].2 hcs_len (fun w => (evalBalNodes ι x B.nodes).getD w 0)
                (fun q => match terms[j].2[q]? with | some w => (evalBalNodes ι x B.nodes).getD w 0 | none => 1)
                (fun q hq => by rw [List.getElem?_eq_none hq])
                (fun q hq => by rw [List.getElem?_eq_getElem hq])
            rw [hs0, mul_assoc, hpair_prod]
          rw [hfin_map]

private theorem vsbrToAltCirc_eval {R S : Type} [CommRing R] [CommRing S] {N : Nat}
    (Bs : List (BalancedHomogDAG R N)) (M : Nat)
    (hB_wf : ∀ k < Bs.length, (Bs.getD k (vsbrDummyDAG N)).WellFormed = true)
    (hB_md : ∀ k < Bs.length,
      let B := Bs.getD k (vsbrDummyDAG N)
      (BalancedHomogDAG.multDepthWires B.nodes).getD B.output 0 ≤ M)
    (ι : R →+* S) (x : Fin N → S) :
    (vsbrToAltCirc Bs M).eval ι x =
      (Bs.map fun B => (evalBalNodes ι x B.nodes).getD B.output 0).sum := by
  dsimp only [CLV18AltCirc.eval]
  rw [altCirc_evalSub_succ]
  have henc := vsbr_enc_spec Bs
  let emb : Fin Bs.length → Fin (vsbrW Bs) := fun k =>
    ⟨vsbrEncRoot k.1, (henc.2.1 k.1 k.isLt).1⟩
  have hemb_inj : Function.Injective emb := fun k1 k2 h => Fin.ext (henc.2.2.2.1 (congrArg Fin.val h))
  have hz : ∀ sc : Fin (vsbrW Bs), (∀ k : Fin Bs.length, emb k ≠ sc) →
      ((vsbrToAltCirc Bs M).stepWeight 0 0 0 sc.1).eval ι x *
        (vsbrToAltCirc Bs M).evalSub ι x (3 * M + 3) 1 0 sc.1 *
        (vsbrToAltCirc Bs M).evalSub ι x (3 * M + 3) 1 1 sc.1 = 0 := fun sc hno => by
    by_cases hrt : vsbrIsRoot Bs.length sc.1 = true
    · exfalso
      have hsc_lt : sc.1 < 1 + Bs.length := (of_decide_eq_true hrt).2
      have hsc_ge : 1 ≤ sc.1 := (of_decide_eq_true hrt).1
      exact hno ⟨sc.1 - 1, by omega⟩ (Fin.ext (by dsimp only [emb, vsbrEncRoot]; omega))
    · have hsw : ((vsbrToAltCirc Bs M).stepWeight 0 0 0 sc.1).eval ι x = 0 := by
        dsimp only [vsbrToAltCirc]
        rw [ite_true' (rfl : (0 : Nat) = 0), ite_false' (fun h => hrt h.2.2)]
        simp only [PProjAtom.eval, map_zero]
      rw [hsw, zero_mul, zero_mul]
  rw [list_sum_finRange_embed _ emb hemb_inj hz]
  refine congrArg List.sum (List.ext_getElem (by simp) fun k hk1 hk2 => ?_)
  simp only [List.getElem_map, List.getElem_finRange, Fin.cast_mk]
  have hklt : k < Bs.length := by simpa using hk1
  have hspec := henc.2.1 k hklt
  have hs0 : ((vsbrToAltCirc Bs M).stepWeight 0 0 0 (emb ⟨k, hklt⟩).1).eval ι x = 1 := by
    dsimp only [vsbrToAltCirc, emb]
    rw [ite_true' (rfl : (0 : Nat) = 0), ite_true' ⟨(rfl : (0 : Nat) = 0), rfl, hspec.2.1⟩]
    simp only [PProjAtom.eval, map_one]
  have hL : (vsbrToAltCirc Bs M).evalSub ι x (3 * M + 3) 1 0 (emb ⟨k, hklt⟩).1 =
      (evalBalNodes ι x Bs[k].nodes).getD Bs[k].output 0 := by
    have hwf := hB_wf k hklt
    simp only [BalancedHomogDAG.WellFormed, Bool.and_eq_true, decide_eq_true_eq] at hwf
    have htg : vsbrTarget? Bs 0 0 (emb ⟨k, hklt⟩).1 = some (k, (Bs.getD k (vsbrDummyDAG N)).output) := by
      dsimp only [vsbrTarget?, emb]
      rw [ite_true' (rfl : (0 : Nat) = 0), ite_true' ⟨(rfl : (0 : Nat) = 0), hspec.2.1⟩, hspec.2.2.2]
    have hev := vsbrToAltCirc_evalSub_node Bs M hB_wf ι x M 0 (Nat.zero_le M) (Nat.sub_zero M).symm
      k hklt (Bs.getD k (vsbrDummyDAG N)).output hwf.2 (hB_md k hklt) 0 (emb ⟨k, hklt⟩).1 htg
    simpa [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hklt] using hev
  have hR : (vsbrToAltCirc Bs M).evalSub ι x (3 * M + 3) 1 1 (emb ⟨k, hklt⟩).1 = 1 := by
    rw [altCirc_evalSub_succ]
    have hw0 : 0 < vsbrW Bs := vsbrW_pos Bs
    have htg1 : vsbrTarget? Bs 0 1 (emb ⟨k, hklt⟩).1 = none := by
      dsimp only [vsbrTarget?]; simp
    have hzR : ∀ sc' : Fin (vsbrW Bs), sc' ≠ ⟨0, hw0⟩ →
        ((vsbrToAltCirc Bs M).stepWeight 1 1 (emb ⟨k, hklt⟩).1 sc'.1).eval ι x *
          (vsbrToAltCirc Bs M).evalSub ι x (3 * M + 2) 2 2 sc'.1 *
          (vsbrToAltCirc Bs M).evalSub ι x (3 * M + 2) 2 3 sc'.1 = 0 := fun sc' hne => by
      have hsc0 : sc'.1 ≠ 0 := fun h => hne (Fin.ext h)
      have hswR : ((vsbrToAltCirc Bs M).stepWeight 1 1 (emb ⟨k, hklt⟩).1 sc'.1).eval ι x = 0 := by
        dsimp only [vsbrToAltCirc]
        rw [ite_false' Nat.one_ne_zero, ite_true' (by decide : (1 - 1) % 3 = 0),
          show (1 - 1) / 3 = 0 by decide, htg1]
        dsimp only
        rw [ite_false' hsc0]
        simp only [PProjAtom.eval, map_zero]
      rw [hswR, zero_mul, zero_mul]
    rw [list_sum_finRange_single _ ⟨0, hw0⟩ hzR]
    dsimp only
    have hstR : ((vsbrToAltCirc Bs M).stepWeight 1 1 (emb ⟨k, hklt⟩).1 0).eval ι x = 1 := by
      dsimp only [vsbrToAltCirc]
      rw [ite_false' Nat.one_ne_zero, ite_true' (by decide : (1 - 1) % 3 = 0),
        show (1 - 1) / 3 = 0 by decide, htg1]
      dsimp only
      rw [ite_true' (rfl : (0 : Nat) = 0)]
      simp only [PProjAtom.eval, map_one]
    rw [hstR, vsbrToAltCirc_one Bs M ι x (3 * M + 2) 2 (by omega) (by omega),
      vsbrToAltCirc_one Bs M ι x (3 * M + 2) 2 (by omega) (by omega)]
    ring
  rw [hs0, one_mul, hL, hR, mul_one]

private theorem list_map_range_sum_finset' {M : Type} [AddCommMonoid M] (f : Nat → M) :
    ∀ m : Nat, ((List.range m).map f).sum = ∑ i ∈ Finset.range m, f i
  | 0 => by simp
  | m + 1 => by
      rw [List.range_succ, List.map_append, List.map_singleton, List.sum_append,
        List.sum_singleton, Finset.sum_range_succ, list_map_range_sum_finset' f m]

private theorem vsbr_compile_altCirc {R : Type} [CommRing R] {P : PolyFamily R} (hP : InVP R P) :
    ∃ (m : Nat → Nat) (A : (n : Nat) → CLV18AltCirc R (P.numVars n) (vpS (m n)) (vpH (m n))),
      IsPolyBounded m ∧
      ∀ {S : Type} [CommRing S] (ι : R →+* S) (n : Nat) (x : Fin (P.numVars n) → S),
        (A n).eval ι x = P.evalHom ι n x := by
  obtain ⟨_, M_dag, cs, ks, hmd, hsz, hev⟩ := inVP_subset_inVPmd hP
  let Ddeg : Nat → Nat := fun n => cs * (n + 2) ^ ks
  let Bs : (n : Nat) → List (BalancedHomogDAG R (P.numVars n)) := fun n =>
    (List.range (Ddeg n + 1)).map fun k => vsbrCompile (strassenHomogenizeAt (M_dag n) (Ddeg n) k)
  let M : Nat → Nat := fun n => ceilLog2 (Ddeg n)
  let m : Nat → Nat := fun n => 64 * (Ddeg n + 1) ^ 3 + vsbrW (Bs n)
  have hDdeg_bd : IsPolyBounded Ddeg := ⟨cs, ks, fun _ => le_rfl⟩
  have hM_wf : ∀ n, (M_dag n).WellFormed := fun n =>
    ((PNP.WeaklySkewAndABPEquivCore.isMultDisjoint_iff (M_dag n)).mp (hmd n)).1
  have hM_deg : ∀ n, (M_dag n).degree ≤ Ddeg n := fun n =>
    (PNP.WeaklySkewAndABPEquivCore.dagDegree_le_size_of_isMultDisjoint (M_dag n) (hmd n)).trans (hsz n)
  have hW_bd : IsPolyBounded (fun n => vsbrW (Bs n)) := by
    let Hbd : Nat → Nat := fun n => ((cs + 1) ^ 3 + 1) * (n + 2) ^ (3 * ks)
    have hHbd : IsPolyBounded Hbd := ⟨(cs + 1) ^ 3 + 1, 3 * ks, fun _ => le_rfl⟩
    have hPart_bd : ∀ n k, k < Ddeg n + 1 →
        let H := strassenHomogenizeAt (M_dag n) (Ddeg n) k
        let B := vsbrCompile H
        H.size ≤ Hbd n ∧ B.size ≤ Hbd n + (Hbd n) ^ 2 ∧
          B.faninBound ≤ (Hbd n) ^ 4 + (Hbd n) ^ 2 + Hbd n + 1 := fun n k hk => by
      have hstr := (strassen_homogenization (M_dag n) (hM_wf n) (Ddeg n)).1 k (Nat.lt_succ_iff.mp hk)
      have hvs := vsbrCompile_spec (strassenHomogenizeAt (M_dag n) (Ddeg n) k) hstr.1
      have h1p : 1 ≤ (n + 2) ^ (3 * ks) := Nat.one_le_pow _ _ (by omega)
      have hpow_ks : 1 ≤ (n + 2) ^ ks := Nat.one_le_pow _ _ (by omega)
      have hsz_n := hsz n
      have hAsz_p : (M_dag n).size ≤ (cs + 1) * (n + 2) ^ ks := by
        rw [Nat.add_mul, Nat.one_mul]; omega
      have hD1 : Ddeg n + 1 ≤ (cs + 1) * (n + 2) ^ ks := by
        dsimp only [Ddeg]; rw [Nat.add_mul, Nat.one_mul]; omega
      have hH_le : (strassenHomogenizeAt (M_dag n) (Ddeg n) k).size ≤ Hbd n := calc
        (strassenHomogenizeAt (M_dag n) (Ddeg n) k).size
            ≤ (M_dag n).size * (Ddeg n + 1) ^ 2 + 1 := hstr.2.1
        _ ≤ ((cs + 1) * (n + 2) ^ ks) * ((cs + 1) * (n + 2) ^ ks) ^ 2 + (n + 2) ^ (3 * ks) :=
          Nat.add_le_add (Nat.mul_le_mul hAsz_p (Nat.pow_le_pow_left hD1 2)) h1p
        _ = Hbd n := by
          dsimp only [Hbd]
          rw [mul_pow, ← pow_mul, show 3 * ks = ks + 2 * ks by omega, pow_add]; ring
      refine ⟨hH_le, hvs.2.1.trans (Nat.add_le_add hH_le (Nat.pow_le_pow_left hH_le 2)),
        hvs.2.2.1.trans ?_⟩
      gcongr
    have hfold_le : ∀ {α : Type} (xs : List α) (f : α → Nat) (M0 : Nat), 1 ≤ M0 →
        (∀ a ∈ xs, f a ≤ M0) → (xs.map f).foldr max 1 ≤ M0 := fun xs f M0 h1 hf => by
      induction xs with | nil => simpa | cons x xs ih =>
        simp only [List.map_cons, List.foldr_cons]
        exact max_le (hf x List.mem_cons_self) (ih fun a ha => hf a (List.mem_cons_of_mem _ ha))
    have hHbd_pos : ∀ n, 1 ≤ Hbd n := fun n =>
      Nat.mul_pos (by omega) (Nat.one_le_pow _ _ (by omega))
    have hSmax_le : ∀ n, ((Bs n).map BalancedHomogDAG.size).foldr max 1 ≤ Hbd n + (Hbd n) ^ 2 := fun n =>
      hfold_le _ _ _ (by have := hHbd_pos n; omega) fun B hB => by
        obtain ⟨k, hk, rfl⟩ := List.mem_map.mp hB
        exact (hPart_bd n k (List.mem_range.mp hk)).2.1
    have hFmax_le : ∀ n, ((Bs n).map BalancedHomogDAG.faninBound).foldr max 1 ≤
        (Hbd n) ^ 4 + (Hbd n) ^ 2 + Hbd n + 1 := fun n =>
      hfold_le _ _ _ (by omega) fun B hB => by
        obtain ⟨k, hk, rfl⟩ := List.mem_map.mp hB
        exact (hPart_bd n k (List.mem_range.mp hk)).2.2
    let g : Nat → Nat := fun n =>
      1 + (Ddeg n + 1) + (Ddeg n + 1) * (Hbd n + (Hbd n) ^ 2) * ((Hbd n) ^ 4 + (Hbd n) ^ 2 + Hbd n + 1)
    have hg_bd : IsPolyBounded g := by
      have hK_bd : IsPolyBounded (fun n => Ddeg n + 1) := isPolyBounded_add hDdeg_bd (isPolyBounded_const 1)
      have hH2_bd : IsPolyBounded (fun n => (Hbd n) ^ 2) :=
        isPolyBounded_of_le (fun _ => le_of_eq (by ring)) (isPolyBounded_mul hHbd hHbd)
      have hH4_bd : IsPolyBounded (fun n => (Hbd n) ^ 4) :=
        isPolyBounded_of_le (fun _ => le_of_eq (by ring)) (isPolyBounded_mul hH2_bd hH2_bd)
      have hS_bd : IsPolyBounded (fun n => Hbd n + (Hbd n) ^ 2) := isPolyBounded_add hHbd hH2_bd
      have hF_bd : IsPolyBounded (fun n => (Hbd n) ^ 4 + (Hbd n) ^ 2 + Hbd n + 1) :=
        isPolyBounded_add (isPolyBounded_add (isPolyBounded_add hH4_bd hH2_bd) hHbd) (isPolyBounded_const 1)
      exact isPolyBounded_add (isPolyBounded_add (isPolyBounded_const 1) hK_bd)
        (isPolyBounded_mul (isPolyBounded_mul hK_bd hS_bd) hF_bd)
    have hle : ∀ n, vsbrW (Bs n) ≤ g n := fun n => by
      dsimp only [vsbrW, g, Bs]
      rw [List.length_map, List.length_range]
      exact Nat.add_le_add_left (Nat.mul_le_mul (Nat.mul_le_mul_left _ (hSmax_le n)) (hFmax_le n)) _
    exact isPolyBounded_of_le hle hg_bd
  have hm_bd : IsPolyBounded m := by
    refine isPolyBounded_add (isPolyBounded_mul (isPolyBounded_const 64) ?_) hW_bd
    have hD1 := isPolyBounded_add hDdeg_bd (isPolyBounded_const 1)
    exact isPolyBounded_of_le (fun _ => le_of_eq (by ring))
      (isPolyBounded_mul hD1 (isPolyBounded_mul hD1 hD1))
  refine ⟨m, fun n => liftAltCirc (vsbrToAltCirc (Bs n) (M n)) (vpS (m n)) (vpH (m n)), hm_bd, ?_⟩
  intro S _ ι n x
  have hW_le : vsbrW (Bs n) ≤ vpS (m n) := by dsimp only [m, vpS]; omega
  have hW_pos : 1 ≤ vsbrW (Bs n) := vsbrW_pos (Bs n)
  have hH_le : 3 * M n + 4 ≤ vpH (m n) := by
    have hpow2 : 2 ^ M n ≤ 2 * (Ddeg n + 1) := pow_ceilLog2_le (Ddeg n)
    have hpow3 : 2 ^ (3 * M n + 3) ≤ m n + 2 := calc
      2 ^ (3 * M n + 3) = 8 * (2 ^ M n) ^ 3 := by
        rw [Nat.pow_add, Nat.mul_comm 3 (M n), Nat.pow_mul, show 2 ^ 3 = 8 from rfl, mul_comm]
      _ ≤ 8 * (2 * (Ddeg n + 1)) ^ 3 := Nat.mul_le_mul_left 8 (Nat.pow_le_pow_left hpow2 3)
      _ = 64 * (Ddeg n + 1) ^ 3 := by ring
      _ ≤ m n + 2 := by dsimp only [m]; omega
    have hlog := Nat.le_log_of_pow_le (by omega : 1 < 2) hpow3
    dsimp only [vpH]; omega
  rw [liftAltCirc_eval hW_pos hW_le hH_le]
  have hA_wf : (M_dag n).WellFormed := hM_wf n
  have hA_deg : (M_dag n).degree ≤ Ddeg n := hM_deg n
  have hA_mv : (M_dag n).toMvPoly = P.evalHom MvPolynomial.C n MvPolynomial.X :=
    hev MvPolynomial.C n MvPolynomial.X
  have htot : (M_dag n).toMvPoly.totalDegree ≤ Ddeg n := (M_dag n).totalDegree_toMvPoly_le.trans hA_deg
  have hstr := (strassen_homogenization (M_dag n) hA_wf (Ddeg n)).1
  have hB_wf : ∀ k < (Bs n).length, ((Bs n).getD k (vsbrDummyDAG (P.numVars n))).WellFormed = true := by
    intro k hk; dsimp only [Bs] at hk ⊢; rw [List.length_map, List.length_range] at hk
    rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hk]
    exact (vsbrCompile_spec _ (hstr k (Nat.lt_succ_iff.mp hk)).1).1
  have hB_md : ∀ k < (Bs n).length,
      let B := (Bs n).getD k (vsbrDummyDAG (P.numVars n))
      (BalancedHomogDAG.multDepthWires B.nodes).getD B.output 0 ≤ M n := by
    intro k hk; dsimp only [Bs] at hk; rw [List.length_map, List.length_range] at hk
    have hk_eq : (Bs n).getD k (vsbrDummyDAG (P.numVars n)) =
        vsbrCompile (strassenHomogenizeAt (M_dag n) (Ddeg n) k) := by
      dsimp only [Bs]; rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hk]; rfl
    dsimp only; rw [hk_eq]
    set B := vsbrCompile (strassenHomogenizeAt (M_dag n) (Ddeg n) k)
    have hst_k := hstr k (Nat.lt_succ_iff.mp hk)
    have hvs_k := vsbrCompile_spec _ hst_k.1
    have hwf_k := hvs_k.1
    simp only [BalancedHomogDAG.WellFormed, Bool.and_eq_true, decide_eq_true_eq] at hwf_k
    have hm_le := BalancedHomogDAG.balWire_multDepth_le_ceilLog2 B hwf_k.1 B.output hwf_k.2
    have hdeg_eq : B.nodeDeg B.output = k := by
      change B.degree = k; exact hvs_k.2.2.2.1.trans hst_k.2.2.1
    rw [hdeg_eq] at hm_le
    exact hm_le.trans (ceilLog2_mono (Nat.lt_succ_iff.mp hk))
  rw [vsbrToAltCirc_eval (Bs n) (M n) hB_wf hB_md ι x]
  dsimp only [Bs]
  rw [List.map_map]
  dsimp only [Function.comp_def]
  have hcongr : (List.range (Ddeg n + 1)).map (fun x_1 =>
      (evalBalNodes ι x (vsbrCompile (strassenHomogenizeAt (M_dag n) (Ddeg n) x_1)).nodes).getD
        (vsbrCompile (strassenHomogenizeAt (M_dag n) (Ddeg n) x_1)).output 0) =
      (List.range (Ddeg n + 1)).map (fun k =>
        (MvPolynomial.eval₂Hom ι x) (MvPolynomial.homogeneousComponent k (M_dag n).toMvPoly)) := by
    refine List.map_congr_left fun k hk => ?_
    have hk_le : k ≤ Ddeg n := Nat.lt_succ_iff.mp (List.mem_range.mp hk)
    have hst_k := hstr k hk_le
    have hvs_k := vsbrCompile_spec _ hst_k.1
    rw [evalBalNodes_wirePoly _ ι x _]
    change (MvPolynomial.eval₂Hom ι x)
      (vsbrCompile (strassenHomogenizeAt (M_dag n) (Ddeg n) k)).toMvPoly = _
    rw [hvs_k.2.2.2.2, hst_k.2.2.2]
  rw [hcongr, list_map_range_sum_finset' (fun k =>
      (MvPolynomial.eval₂Hom ι x) (MvPolynomial.homogeneousComponent k (M_dag n).toMvPoly)),
    ← map_sum (MvPolynomial.eval₂Hom ι x)]
  have hsub : Finset.range ((M_dag n).toMvPoly.totalDegree + 1) ⊆ Finset.range (Ddeg n + 1) :=
    fun y hy => Finset.mem_range.mpr (Nat.lt_of_lt_of_le (Finset.mem_range.mp hy) (Nat.succ_le_succ htot))
  have hcomp_sum : ∑ i ∈ Finset.range (Ddeg n + 1), MvPolynomial.homogeneousComponent i (M_dag n).toMvPoly =
      (M_dag n).toMvPoly :=
    (Finset.sum_subset hsub fun i _ hni => MvPolynomial.homogeneousComponent_eq_zero i (M_dag n).toMvPoly
      (by by_contra hc; exact hni (Finset.mem_range.mpr (by omega)))).symm.trans
        (MvPolynomial.sum_homogeneousComponent (M_dag n).toMvPoly)
  rw [hcomp_sum, hA_mv]
  have hm := P.map_evalHom MvPolynomial.C (MvPolynomial.eval₂Hom ι x) n MvPolynomial.X
  have hc : (MvPolynomial.eval₂Hom ι x).comp MvPolynomial.C = ι := by
    ext r; simp only [RingHom.coe_comp, Function.comp_def, MvPolynomial.coe_eval₂Hom, MvPolynomial.eval₂_C]
  have hx : (fun v => (MvPolynomial.eval₂Hom ι x) (MvPolynomial.X v)) = x := by
    funext v; simp only [MvPolynomial.coe_eval₂Hom, MvPolynomial.eval₂_X]
  rw [hm, hc, hx]

/-- **Theorem 11 (`CLV18`, `VP`-Completeness of Undirected `IH`, `[CLV18-E2, E4, E5]`):**
Over every commutative ring `[CommRing R]`, `clv18VPIHFamily R` (`f_{MAT, MBT, IH}`) is
`VP`-complete under Valiant `p`-projections (`0` Baur–Strassen, `0` black boxes). -/
theorem clv18_theorem11_vp_complete_ih (R : Type) [CommRing R] :
    IsVPComplete R (clv18VPIHFamily R) := by
  refine ⟨clv18VPIHFamily_inVP R, fun P hP => ?_⟩
  obtain ⟨m, A, hm_bd, hA⟩ := vsbr_compile_altCirc hP
  refine ⟨m, fun n v => uProjAtom (A n) v, hm_bd, fun {S} _ ι n x => ?_⟩
  dsimp only [clv18VPIHFamily, injHomPolyFamily]
  rw [clv18_lemma12_altCirc_uproj (vpH_bounds (m n)).1 (by simp [vpS]) (A n) ι x, hA ι n x]

/-- **Theorem 21 (`CLV18`, `VP`-Completeness & Rigidity Collapse `DH = IDH`, `[CLV18-E2, E4, E5, E7]`):**
Over every commutative ring `[CommRing R]`, `clv18VPDHFamily R = clv18VPIDHFamily R` (`DH = IDH`), and
both directed homomorphism polynomial families are `VP`-complete under Valiant `p`-projections. -/
theorem clv18_theorem21_vp_complete_dh_idh (R : Type) [CommRing R] :
    clv18VPDHFamily R = clv18VPIDHFamily R ∧
    IsVPComplete R (clv18VPDHFamily R) ∧
    IsVPComplete R (clv18VPIDHFamily R) := by
  have heq : clv18VPDHFamily R = clv18VPIDHFamily R := clv18_vpdh_eq_vpidh R
  have hdh : IsVPComplete R (clv18VPDHFamily R) := by
    refine ⟨clv18VPDHFamily_inVP R, fun P hP => ?_⟩
    obtain ⟨m, A, hm_bd, hA⟩ := vsbr_compile_altCirc hP
    refine ⟨m, fun n v => dProjAtom (A n) v, hm_bd, fun {S} _ ι n x => ?_⟩
    dsimp only [clv18VPDHFamily, dirHomPolyFamily]
    rw [clv18_lemma12_altCirc_dproj (vpH_bounds (m n)).1 (by simp [vpS]) (A n) ι x, hA ι n x]
  exact ⟨heq, hdh, heq ▸ hdh⟩

/-- Naive un-offset odd-cycle length formula `(k₁, j·k₂, j·k₃)` from `CLV18 §3.1`. -/
def naiveCLV18CycleLen (k2 k3 j : Nat) (isRight : Bool) : Nat :=
  if j = 0 then 3 else if isRight then j * k3 else j * k2

/-- **Refutation of Printed `CLV18 §3.1` Odd-Cycle Formula (`[CLV18-E1]`):**
For legal `(k₁, k₂, k₃) = (3, 9, 15)` (`k₃ > k₂ + 2`), adjacent odd layers `j = 3` (right) and
`j = 5` (left) collide at length `45`; even coprime `(3, 5, 9)` collides at `j = 5` (right) vs `j = 9`
(left); and `repairedCycleLen` is globally injective across all even `0`-based layers. -/
theorem clv18_e1_odd_cycle_3_9_15_collision :
    (naiveCLV18CycleLen 9 15 3 true = 45 ∧ naiveCLV18CycleLen 9 15 5 false = 45) ∧
    (naiveCLV18CycleLen 5 9 5 true = 45 ∧ naiveCLV18CycleLen 5 9 9 false = 45) ∧
    (∀ {j₁ j₂ : Nat}, j₁ % 2 = 0 → j₂ % 2 = 0 → ∀ {r₁ r₂ : Bool},
      (j₁ = 0 → r₁ = false) → (j₂ = 0 → r₂ = false) →
      repairedCycleLen j₁ r₁ = repairedCycleLen j₂ r₂ → j₁ = j₂ ∧ r₁ = r₂) :=
  ⟨by decide, by decide, fun {j₁ j₂} hj₁ hj₂ {r₁ r₂} h1 h2 heq => repairedCycleLen_inj hj₁ hj₂ heq h1 h2⟩

/-- **Refutation of Degenerate `m = 1` (`h = 0`) Directed Root-Cycle Rigidity (`[CLV18-E7]`):**
At height `h = 0` (`m = 1` layer only, `MATd 0 → MBTd 0 1`), no layer-`2` outgoing tree edges exist
to pin the root vertex, so all `5` cyclic rotations of `C_5` survive in both `DH` and `IDH`,
yielding at least `5` distinct injective directed homomorphisms (`(injDirHomList (MATd 0) (MBTd 0 1)).length ≥ 5`
and `(dirHomList (MATd 0) (MBTd 0 1)).length ≥ 5`, refuting `= 1`). -/
theorem clv18_e7_m1_directed_rotation_refutation :
    5 ≤ (injDirHomList (MATd 0) (MBTd 0 1)).length ∧
    5 ≤ (dirHomList (MATd 0) (MBTd 0 1)).length := by
  change 5 ≤ (injDirHomList (MBTd 0 1) (MBTd 0 1)).length ∧
    5 ≤ (dirHomList (MBTd 0 1) (MBTd 0 1)).length
  let rot : Fin 5 → Fin (MBTd 0 1).numV → Fin (MBTd 0 1).numV := fun d v =>
    mbtdVertex 0 1 0 0 0 (((mbtdDecode 0 1 v).2.2.2 + d.1) % 5)
  have hmem_v : ∀ d : Fin 5, ∀ v : Fin (MBTd 0 1).numV,
      (0, 0, 0, ((mbtdDecode 0 1 v).2.2.2 + d.1) % 5) ∈ mbtdVertList 0 1 := fun d v =>
    mbtd_mem 0 0 0 _ (by omega) (by simp [atLayerSize]) (by simp [mbtSlots]) (Nat.mod_lt _ (by omega))
  have hhom : ∀ d : Fin 5, isDGraphHomB (MBTd 0 1) (MBTd 0 1) (rot d) = true := fun d => by
    rw [isDGraphHomB, List.all_eq_true]; intro ⟨a, b⟩ he
    have h1 := (MBTd_adj_iff 0 1 a b).mp ((DGraph.adj_eq_true_iff (MBTd 0 1) a b).mpr he)
    have ha := dec_mbtd a; have hb := dec_mbtd b
    have ha0 : (mbtdDecode 0 1 a).1 = 0 := by omega
    have hb0 : (mbtdDecode 0 1 b).1 = 0 := by omega
    have hadj : (mbtdDecode 0 1 b).2.2.2 = ((mbtdDecode 0 1 a).2.2.2 + 1) % 5 := by
      rcases (mbtdAdjB_iff _ _).mp h1 with hc | hcyc
      · have := ((treeCoreAdjB_iff 0 _ _).mp hc).2.2.1; omega
      · simpa [mbtdCycleLen, ha0] using hcyc.2.2.2
    change (MBTd 0 1).adj (rot d a) (rot d b) = true
    rw [MBTd_adj_iff, mbtdDecode_mbtdVertex (hmem_v d a), mbtdDecode_mbtdVertex (hmem_v d b), mbtdAdjB_iff]
    right; refine ⟨rfl, rfl, rfl, ?_⟩
    simp only [mbtdCycleLen, ↓reduceIte]
    rw [hadj]; omega
  have hinj : ∀ d : Fin 5, Function.Injective (rot d) := fun d u v huv => by
    have du := dec_mbtd u; have dv := dec_mbtd v
    have hdec := congrArg (mbtdDecode 0 1) huv
    dsimp only [rot] at hdec
    rw [mbtdDecode_mbtdVertex (hmem_v d u), mbtdDecode_mbtdVertex (hmem_v d v)] at hdec
    have hmod : ((mbtdDecode 0 1 u).2.2.2 + d.1) % 5 = ((mbtdDecode 0 1 v).2.2.2 + d.1) % 5 :=
      (Prod.ext_iff.mp (Prod.ext_iff.mp (Prod.ext_iff.mp hdec).2).2).2
    have hu0 : (mbtdDecode 0 1 u).1 = 0 := by have := du.1; omega
    have hv0 : (mbtdDecode 0 1 v).1 = 0 := by have := dv.1; omega
    have hm_u : (mbtdDecode 0 1 u).2.2.2 < 5 := by simpa [mbtdCycleLen, hu0] using du.2.2.2
    have hm_v : (mbtdDecode 0 1 v).2.2.2 < 5 := by simpa [mbtdCycleLen, hv0] using dv.2.2.2
    have heq4 : (mbtdDecode 0 1 u).2.2.2 = (mbtdDecode 0 1 v).2.2.2 := by omega
    have hu_ai : (mbtdDecode 0 1 u).2.1 = 0 := by
      have := du.2.1; rw [hu0] at this; simp only [atLayerSize] at this; omega
    have hv_ai : (mbtdDecode 0 1 v).2.1 = 0 := by
      have := dv.2.1; rw [hv0] at this; simp only [atLayerSize] at this; omega
    have hu_sl : (mbtdDecode 0 1 u).2.2.1 = 0 := by
      have := du.2.2.1; rw [hu0] at this; simp only [mbtSlots, ↓reduceIte] at this; omega
    have hv_sl : (mbtdDecode 0 1 v).2.2.1 = 0 := by
      have := dv.2.2.1; rw [hv0] at this; simp only [mbtSlots, ↓reduceIte] at this; omega
    exact mbtd_dec_inj (Prod.ext (hu0.trans hv0.symm) (Prod.ext (hu_ai.trans hv_ai.symm)
      (Prod.ext (hu_sl.trans hv_sl.symm) heq4)))
  let v0 : Fin (MBTd 0 1).numV := mbtdVertex 0 1 0 0 0 0
  have hv0_mem : (0, 0, 0, 0) ∈ mbtdVertList 0 1 :=
    mbtd_mem 0 0 0 0 (by omega) (by simp [atLayerSize]) (by simp [mbtSlots]) (by simp [mbtdCycleLen])
  have hrot_inj : Function.Injective rot := fun d1 d2 heq => Fin.ext (by
    have hv := congrArg (fun f => mbtdDecode 0 1 (f v0)) heq
    dsimp only [rot] at hv
    rw [mbtdDecode_mbtdVertex (hmem_v d1 v0), mbtdDecode_mbtdVertex (hmem_v d2 v0),
      mbtdDecode_mbtdVertex hv0_mem] at hv
    have h4 : (0 + d1.1) % 5 = (0 + d2.1) % 5 :=
      (Prod.ext_iff.mp (Prod.ext_iff.mp (Prod.ext_iff.mp hv).2).2).2
    omega)
  have hnd : ((List.finRange 5).map rot).Nodup := (List.nodup_finRange 5).map hrot_inj
  have hmem_inj : ∀ φ ∈ (List.finRange 5).map rot, φ ∈ injDirHomList (MBTd 0 1) (MBTd 0 1) := by
    intro φ hφ; obtain ⟨d, _, rfl⟩ := List.mem_map.mp hφ
    exact (mem_injDirHomList_iff ..).1.mpr ⟨hhom d, hinj d⟩
  have hmem_dir : ∀ φ ∈ (List.finRange 5).map rot, φ ∈ dirHomList (MBTd 0 1) (MBTd 0 1) := by
    intro φ hφ; obtain ⟨d, _, rfl⟩ := List.mem_map.mp hφ
    exact (mem_dirHomList_iff ..).1.mpr (hhom d)
  have hle_len : ∀ {α : Type} (xs ys : List α), [DecidableEq α] → xs.Nodup → (∀ x ∈ xs, x ∈ ys) →
      xs.length ≤ ys.length := by
    intro α xs ys _ hnd' hmem'
    induction xs generalizing ys with
    | nil => simp
    | cons x xs ih =>
        have hcons := List.nodup_cons.mp hnd'
        have hx : x ∈ ys := hmem' x List.mem_cons_self
        have hlen := ih (ys.erase x) hcons.2 fun y hy =>
          (List.mem_erase_of_ne (fun h : y = x => hcons.1 (h ▸ hy))).mpr
            (hmem' y (List.mem_cons_of_mem _ hy))
        have hlen_er := List.length_erase_of_mem hx
        have hpos : 0 < ys.length := List.length_pos_of_mem hx
        rw [hlen_er] at hlen; simp only [List.length_cons]; omega
  classical
  have h5_inj := hle_len ((List.finRange 5).map rot) (injDirHomList (MBTd 0 1) (MBTd 0 1)) hnd hmem_inj
  have h5_dir := hle_len ((List.finRange 5).map rot) (dirHomList (MBTd 0 1) (MBTd 0 1)) hnd hmem_dir
  rw [List.length_map, List.length_finRange] at h5_inj h5_dir
  exact ⟨h5_inj, h5_dir⟩

end PNP.CLV18VPCompleteHomomTheorem
