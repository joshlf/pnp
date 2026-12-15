/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.GHM19BoundaryStaircasesCore

/-!
# Staircase Decomposition, Boundary Margins, & Cone Width Dichotomy for $G_{p,q}$

This module develops the boundary-cut, cone-disjointness, and double-staircase geometry for
Krystal Guo, Tony Huynh, and Marco Macchia, *The Biclique Covering Number of Grids*,
*Electron. J. Combin.* 26(4):P4.27 (2019), `doi:10.37236/8316`, `arXiv:1811.03396v3`:

1. **Four-Side Boundary Cut (`Section 2`):**
   - Linear `true`-run and internal-gap decomposition across `Bot`, `Right`, `Top`, and `Left`
     boundary slices, proving `sum_side_trueRuns_eq`.
2. **Boundary Gaps & Disjoint Cones (`Section 3`):**
   - Link-edge active/extra multiplicity bounds, gap interval accounting
     (`list_length_eq_margins_gaps_trues`), witness injection bounds, and gap cone width bounds
     (`botGap_width_bound`, `topGap_width_bound`).
3. **Claim 10 & Double-Staircase Width Dichotomy (`Section 4`):**
   - Proves `claim10_staircase_decomposition`, unique left-side even `C_4` (`leftSideBits_single_even`),
     margin duality (`leftMargin_bot_eq`, `margins_sum_eq`), and `doubleStaircase_width_dichotomy`.
-/

set_option autoImplicit false

namespace PNP.GHM19GridBicliqueTheorem

open PNP.FMP82FullBasisFormulaCore
open PNP.GHM19GridBicliqueCore
open PNP.GHM19BoundaryStaircasesCore

/-! ## Section 2: Four-Side Boundary Cut and `true`-Run Accounting -/

/-- Number of `false → true` transitions in a Boolean list. -/
def countFT : List Bool → Nat
  | [] => 0
  | [_] => 0
  | a :: b :: t => (if !a && b then 1 else 0) + countFT (b :: t)

/-- Number of maximal contiguous `true`-runs in a non-circular Boolean list. -/
def trueRunCount : List Bool → Nat
  | [] => 0
  | a :: t => (if a then 1 else 0) + countFT (a :: t)

/-- `trueRunCount` does not change when prepending `false`. -/
theorem trueRunCount_cons_false (bs : List Bool) :
    trueRunCount (false :: bs) = trueRunCount bs := by
  cases bs with
  | nil => rfl
  | cons a t => cases a <;> simp [trueRunCount, countFT]

/-- `countFT` splits additively at an internal pivot element `y`. -/
theorem countFT_append_cons (xs : List Bool) (y : Bool) (zs : List Bool) :
    countFT (xs ++ y :: zs) = countFT (xs ++ [y]) + countFT (y :: zs) := by
  induction xs with
  | nil => simp [countFT]
  | cons a xs ih =>
    cases xs with
    | nil => simp [countFT]
    | cons b xs' =>
      have ih' := ih; simp only [List.cons_append] at ih' ⊢; simp only [countFT, ih']; omega

/-- A Boolean list with at least one `true` entry has positive `trueRunCount`. -/
theorem trueRunCount_pos_of_mem_true {bs : List Bool} (h : true ∈ bs) :
    1 ≤ trueRunCount bs := by
  induction bs with
  | nil => simp at h
  | cons a t ih =>
    cases a
    · rw [trueRunCount_cons_false]
      exact ih ((List.mem_cons.mp h).resolve_left (by decide))
    · simp only [trueRunCount, ↓reduceIte]; omega

/-- Canonical closed boundary slice of length `len` starting at ring index `start`. -/
def bdySlice (p q : Nat) (C : List MaxBiclique) (start len : Nat) : List Bool :=
  (List.range len).map fun i => bdyBit p q C ((start + i) % bdyRingLen p q)

/-- Closed Bottom boundary side `0 .. q - 2` (`q - 1` squares, both endpoints corners). -/
def botSideBits (p q : Nat) (C : List MaxBiclique) : List Bool :=
  bdySlice p q C 0 (q - 1)

/-- Closed Right boundary side `q - 2 .. q + p - 4` (`p - 1` squares, both endpoints corners). -/
def rightSideBits (p q : Nat) (C : List MaxBiclique) : List Bool :=
  bdySlice p q C (q - 2) (p - 1)

/-- Closed Top boundary side `q + p - 4 .. 2q + p - 6` (`q - 1` squares, both endpoints corners). -/
def topSideBits (p q : Nat) (C : List MaxBiclique) : List Bool :=
  bdySlice p q C (q + p - 4) (q - 1)

/-- Closed Left boundary side `2q + p - 6 .. N` wrapping to `0` (`p - 1` squares). -/
def leftSideBits (p q : Nat) (C : List MaxBiclique) : List Bool :=
  bdySlice p q C (p + 2 * q - 6) (p - 1)

private theorem countFT_map_range (f : Nat → Bool) (start len : Nat) :
    countFT ((List.range (len + 1)).map (fun i => f (start + i))) =
      listSum (List.range len) (fun i => if !f (start + i) && f (start + i + 1) then 1 else 0) := by
  induction len generalizing start with
  | zero => simp [countFT, listSum]
  | succ len ih =>
    have hcons : ∀ n s, (List.range (n + 1)).map (fun i => f (s + i)) =
        f s :: (List.range n).map (fun x => f (s + 1 + x)) := fun n s => by
      rw [List.range_succ_eq_map, List.map_cons, List.map_map]
      exact congrArg (f s :: ·) (List.map_congr_left fun x _ => by
        simp [Function.comp_apply, Nat.add_assoc, Nat.add_comm x 1])
    have hrhs : listSum (List.range (len + 1)) (fun i => if !f (start + i) && f (start + i + 1) then 1 else 0) =
        (if !f start && f (start + 1) then 1 else 0) +
        listSum (List.range len) (fun i => if !f (start + 1 + i) && f (start + 1 + i + 1) then 1 else 0) := by
      rw [List.range_succ_eq_map, listSum_cons, listSum_map]; simp only [Nat.add_zero]
      exact congrArg (_ + ·) (listSum_congr fun x _ => by rw [show start + x.succ = start + 1 + x by omega])
    rw [hcons (len + 1) start, hcons len (start + 1), countFT, hrhs, ← hcons len (start + 1), ih (start + 1)]

private theorem splitRuns_length_eq (bs : List Bool) (acc : Nat) :
    (splitRuns acc bs).length = if acc = 0 then trueRunCount bs else trueRunCount (true :: bs) := by
  induction bs generalizing acc with
  | nil => cases acc <;> simp [splitRuns, trueRunCount, countFT]
  | cons b t ih =>
    cases b
    · cases acc with
      | zero => simpa [splitRuns, trueRunCount_cons_false] using ih 0
      | succ a =>
        have hne : a + 1 ≠ 0 := by omega
        rw [show splitRuns (a + 1) (false :: t) = (a + 1) :: splitRuns 0 t from rfl, List.length_cons, ih 0]
        simp only [hne, ↓reduceIte, trueRunCount, countFT, Bool.not_true, Bool.false_and]
        cases t with | nil => simp [countFT] | cons x _ => cases x <;> simp [countFT] <;> omega
    · have hne1 : acc + 1 ≠ 0 := by omega
      rw [show splitRuns acc (true :: t) = splitRuns (acc + 1) t from rfl, ih (acc + 1)]; simp only [hne1, ↓reduceIte]
      cases acc with
      | zero => rfl
      | succ a =>
        have hne : a + 1 ≠ 0 := by omega
        simp only [hne, ↓reduceIte, trueRunCount, countFT, Bool.not_true, Bool.false_and,
          Bool.false_eq_true, Nat.zero_add]

private theorem bdySq_top {p q k : Nat} (h1 : ¬(k < q - 2)) (h2 : ¬(k < p + q - 4))
    (h3 : k < p + 2 * q - 6) : bdySquareCoord p q k = (q - 2 - (k - (p + q - 4)), p - 2) := by
  simp only [bdySquareCoord, h1, h2, h3, ↓reduceIte]

private theorem bdyRing_rot_get (n k₀ : Nat) (hk : k₀ < n) :
    let rot := (List.range n).drop (k₀ + 1) ++ (List.range n).take (k₀ + 1)
    rot.length = n ∧ ∀ i (hi : i < n),
      rot[i]'(by simp [rot, List.length_append, List.length_drop]; omega) = (k₀ + 1 + i) % n := by
  intro rot
  have hrl : rot.length = n := by simp [rot, List.length_append, List.length_drop]; omega
  refine ⟨hrl, fun i hi => ?_⟩
  have hd : (List.range n).drop (k₀ + 1) = (List.range (n - (k₀ + 1))).map (· + (k₀ + 1)) :=
    List.ext_getElem (by simp) (fun m _ _ => by simp; omega)
  have ht : (List.range n).take (k₀ + 1) = List.range (k₀ + 1) := by rw [List.take_range]; congr 1; omega
  by_cases hlt : i < n - (k₀ + 1)
  · rw [List.getElem_append_left (by simp [hd]; omega)]
    simp only [hd, List.getElem_map, List.getElem_range]; rw [Nat.mod_eq_of_lt (by omega)]; omega
  · rw [List.getElem_append_right (by simp [hd]; omega)]
    simp only [hd, ht, List.length_map, List.length_range, List.getElem_range]
    rw [show k₀ + 1 + i = n + (i - (n - (k₀ + 1))) by omega, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]

/-- Four-side `true`-run sum equals `corner4CycleCount + (fenceLengths p q C).length`. -/
theorem sum_side_trueRuns_eq {p q : Nat} (hp : 4 ≤ p) (hq : p ≤ q) (hpe : p % 2 = 0)
    {C : List MaxBiclique} (hC : IsProperMaxCover p q C) (hlen : C.length = p * q / 2 - 1) :
    trueRunCount (botSideBits p q C) + trueRunCount (rightSideBits p q C) +
      trueRunCount (topSideBits p q C) + trueRunCount (leftSideBits p q C) =
      corner4CycleCount p q C + (fenceLengths p q C).length := by
  have hN : bdyRingLen p q = 2 * p + 2 * q - 8 := rfl
  have hNpos : 0 < bdyRingLen p q := by omega
  let f : Nat → Bool := fun i => bdyBit p q C (i % bdyRingLen p q)
  let g : Nat → Nat := fun i => if !f i && f (i + 1) then 1 else 0
  have hf_per : ∀ i, f (i + bdyRingLen p q) = f i := fun i => by simp only [f, Nat.add_mod_right]
  have hslice_tr : ∀ s n, 1 ≤ n →
      trueRunCount (bdySlice p q C s n) = (if f s then 1 else 0) + countFT (bdySlice p q C s n) := fun s n hn => by
    have hc : bdySlice p q C s n = f s :: (List.range (n - 1)).map (fun i => f (s + 1 + i)) := by
      rw [bdySlice, show n = (n - 1) + 1 by omega, List.range_succ_eq_map, List.map_cons, List.map_map]
      exact congrArg (f s :: ·) (List.map_congr_left fun x _ => by
        simp [f, Nat.add_assoc, Nat.add_comm x 1])
    conv => lhs; rw [hc]
    simp only [trueRunCount]; rw [← hc]
  have hslice_ft : ∀ s n, 1 ≤ n →
      countFT (bdySlice p q C s n) = listSum (List.range (n - 1)) (fun i => g (s + i)) := fun s n hn => by
    rw [bdySlice, show n = (n - 1) + 1 by omega]
    simpa only [f, g, Nat.add_sub_cancel] using countFT_map_range f s (n - 1)
  have hsplit : ∀ a b, listSum (List.range (a + b)) g =
      listSum (List.range a) g + listSum (List.range b) (fun i => g (a + i)) := fun a b => by
    induction b with
    | zero => simp [listSum]
    | succ b ih => rw [← Nat.add_assoc, listSum_range_succ, listSum_range_succ, ih]; omega
  have hft_sum : countFT (botSideBits p q C) + countFT (rightSideBits p q C) +
      countFT (topSideBits p q C) + countFT (leftSideBits p q C) = listSum (List.range (bdyRingLen p q)) g := by
    rw [botSideBits, rightSideBits, topSideBits, leftSideBits,
      hslice_ft 0 (q - 1) (by omega), hslice_ft (q - 2) (p - 1) (by omega),
      hslice_ft (q + p - 4) (q - 1) (by omega), hslice_ft (p + 2 * q - 6) (p - 1) (by omega),
      show bdyRingLen p q = ((q - 2 + (p - 2)) + (q - 2)) + (p - 2) by omega, hsplit, hsplit, hsplit,
      show q - 1 - 1 = q - 2 by omega, show p - 1 - 1 = p - 2 by omega]
    rw [listSum_congr (fun i _ => by simp : ∀ i ∈ List.range (q - 2), g (0 + i) = g i),
      listSum_congr (fun i _ => by rw [show q - 2 + (p - 2) + i = q + p - 4 + i by omega] :
        ∀ i ∈ List.range (q - 2), g (q - 2 + (p - 2) + i) = g (q + p - 4 + i)),
      listSum_congr (fun i _ => by rw [show q - 2 + (p - 2) + (q - 2) + i = p + 2 * q - 6 + i by omega] :
        ∀ i ∈ List.range (p - 2), g (q - 2 + (p - 2) + (q - 2) + i) = g (p + 2 * q - 6 + i))]
  have hheads : (if f 0 then 1 else 0) + (if f (q - 2) then 1 else 0) +
      (if f (q + p - 4) then 1 else 0) + (if f (p + 2 * q - 6) then 1 else 0) = corner4CycleCount p q C := by
    have hf_eq : ∀ k (hk : k < bdyRingLen p q) x y (hxy : bdySquareCoord p q k = (x, y)),
        f k = decide (MaxBiclique.c4 x y ∈ C) := fun k hk x y hxy => by
      simp [f, Nat.mod_eq_of_lt hk, bdyBit, hk, hxy]
    rw [hf_eq 0 hNpos 0 0 (by simp [bdySquareCoord, show 0 < q - 2 by omega]),
      hf_eq (q - 2) (by omega) (q - 2) 0 (by simp [bdySquareCoord, show q - 2 < p + q - 4 by omega]),
      hf_eq (q + p - 4) (by rw [hN]; omega) (q - 2) (p - 2)
        (by rw [bdySq_top (by omega) (by omega) (by omega)]; exact Prod.ext (by omega) rfl),
      hf_eq (p + 2 * q - 6) (by rw [hN]; omega) 0 (p - 2) (by
        simp only [bdySquareCoord, show ¬(p + 2 * q - 6 < q - 2) by omega,
          show ¬(p + 2 * q - 6 < p + q - 4) by omega, show ¬(p + 2 * q - 6 < p + 2 * q - 6) by omega, ↓reduceIte]
        exact Prod.ext rfl (by omega))]
    let corners : List MaxBiclique := [.c4 0 0, .c4 (q - 2) 0, .c4 (q - 2) (p - 2), .c4 0 (p - 2)]
    have hcnod : corners.Nodup := by simp [corners, MaxBiclique.c4.injEq]; refine ⟨?_, ?_, ?_⟩ <;> omega
    have hc_iff : ∀ b, isCorner4Cycle p q b = true ↔ b ∈ corners := fun b => by
      cases b with
      | star _ _ => simp [isCorner4Cycle, corners]
      | c4 cx cy =>
        simp only [isCorner4Cycle, corners, List.mem_cons, List.not_mem_nil, or_false,
          MaxBiclique.c4.injEq, decide_eq_true_eq]
        constructor
        · rintro ⟨_, _, hx | hx, hy | hy⟩
          · exact .inl ⟨hx, hy⟩
          · exact .inr (.inr (.inr ⟨hx, hy⟩))
          · exact .inr (.inl ⟨hx, hy⟩)
          · exact .inr (.inr (.inl ⟨hx, hy⟩))
        · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;> refine ⟨by omega, by omega, ?_, ?_⟩ <;> simp
    have hlen_c : corner4CycleCount p q C = (corners.filter (fun b => decide (b ∈ C))).length :=
      Nat.le_antisymm
        (filter_length_le_of_subset_nodup hC.1 fun b hb hc => List.mem_filter.mpr ⟨(hc_iff b).mp hc, by simp [hb]⟩)
        (filter_length_le_of_subset_nodup hcnod fun b hm hb =>
          List.mem_filter.mpr ⟨of_decide_eq_true hb, (hc_iff b).mpr hm⟩)
    rw [hlen_c]; simp only [corners, List.filter_cons, List.filter_nil]
    cases decide (.c4 0 0 ∈ C) <;> cases decide (.c4 (q - 2) 0 ∈ C) <;>
      cases decide (.c4 (q - 2) (p - 2) ∈ C) <;> cases decide (.c4 0 (p - 2) ∈ C) <;> simp <;> omega
  have hnotall := claim8_not_all_bdy4Cycles hp hq hpe hC hlen
  have hfences : (fenceLengths p q C).length = listSum (List.range (bdyRingLen p q)) g := by
    simp only [fenceLengths]
    cases hfind : List.find? (fun k => !bdyBit p q C k) (List.range (bdyRingLen p q)) with
    | none => exfalso; obtain ⟨k0, hk0_lt, hk0_f⟩ := hnotall
              have hnone := List.find?_eq_none.mp hfind k0 (List.mem_range.mpr hk0_lt); simp [hk0_f] at hnone
    | some k0 =>
      have hk0_lt : k0 < bdyRingLen p q := List.mem_range.mp (List.mem_of_find?_eq_some hfind)
      have hk0_f : bdyBit p q C k0 = false := by
        have := List.find?_some hfind; cases hb : bdyBit p q C k0 <;> simp_all
      dsimp only; rw [splitRuns_length_eq _ 0]; simp only [↓reduceIte]
      obtain ⟨hrot_len, hrot_get⟩ := bdyRing_rot_get (bdyRingLen p q) k0 hk0_lt
      let rot := List.drop (k0 + 1) (List.range (bdyRingLen p q)) ++ List.take (k0 + 1) (List.range (bdyRingLen p q))
      have hrot_eq : rot.map (bdyBit p q C) = (List.range (bdyRingLen p q)).map (fun i => f (k0 + 1 + i)) := by
        apply List.ext_getElem (by rw [List.length_map, List.length_map, List.length_range]; exact hrot_len)
        intro i hi1 hi2; rw [List.getElem_map, List.getElem_map, List.getElem_range]
        congr 1; exact hrot_get i (by simpa using hi2)
      have hcons : (List.range (bdyRingLen p q + 1)).map (fun i => f (k0 + i)) =
          false :: (List.range (bdyRingLen p q)).map (fun i => f (k0 + 1 + i)) := by
        rw [List.range_succ_eq_map, List.map_cons, List.map_map, Nat.add_zero,
          (by simpa [f, Nat.mod_eq_of_lt hk0_lt] using hk0_f : f k0 = false)]
        exact congrArg (false :: ·) (List.map_congr_left fun x _ => by
          simp [Function.comp_apply, Nat.add_assoc, Nat.add_comm x 1])
      have htr : trueRunCount ((List.range (bdyRingLen p q)).map (fun i => f (k0 + 1 + i))) =
          countFT ((List.range (bdyRingLen p q + 1)).map (fun i => f (k0 + i))) := by
        rw [hcons]; cases (List.range (bdyRingLen p q)).map (fun i => f (k0 + 1 + i)) with
        | nil => rfl | cons b _ => cases b <;> simp [trueRunCount, countFT]
      rw [hrot_eq, htr, countFT_map_range]
      have hg_per : ∀ i, g (i + bdyRingLen p q) = g i := fun i => by
        simp only [g, show i + bdyRingLen p q + 1 = i + 1 + bdyRingLen p q by omega, hf_per i, hf_per (i + 1)]
      have hshift : ∀ k, listSum (List.range (bdyRingLen p q)) (fun i => g (k + i)) =
          listSum (List.range (bdyRingLen p q)) g := fun k => by
        induction k with
        | zero => simp
        | succ k ih =>
          rw [← ih]; have hN1 : bdyRingLen p q = (bdyRingLen p q - 1) + 1 := by omega
          have hL : listSum (List.range (bdyRingLen p q)) (fun i => g (k + 1 + i)) =
              listSum (List.range (bdyRingLen p q - 1)) (fun i => g (k + 1 + i)) + g (k + bdyRingLen p q) := by
            conv => lhs; rw [hN1, listSum_range_succ]
            simp [show k + 1 + (bdyRingLen p q - 1) = k + bdyRingLen p q by omega]
          have hR : listSum (List.range (bdyRingLen p q)) (fun i => g (k + i)) =
              g k + listSum (List.range (bdyRingLen p q - 1)) (fun i => g (k + 1 + i)) := by
            conv => lhs; rw [hN1, List.range_succ_eq_map, listSum_cons, listSum_map]
            simp only [Nat.add_zero]
            exact congrArg (g k + ·) (listSum_congr fun i _ => by simp [Nat.add_assoc, Nat.add_comm i 1])
          rw [hL, hR, hg_per k]; omega
      exact hshift k0
  rw [botSideBits, rightSideBits, topSideBits, leftSideBits,
    hslice_tr 0 (q - 1) (by omega), hslice_tr (q - 2) (p - 1) (by omega),
    hslice_tr (q + p - 4) (q - 1) (by omega), hslice_tr (p + 2 * q - 6) (p - 1) (by omega),
    ← botSideBits, ← rightSideBits, ← topSideBits, ← leftSideBits]; omega

/-! ## Section 3: Boundary Gaps, Disjoint Cones, Staircase Dichotomy, and `w_B + w_T ≤ 2p` -/

/-- `botSideBits` of the `180°`-rotated cover equals `topSideBits` of the original cover. -/
theorem botSideBits_flip {p q : Nat} (hp : 4 ≤ p) (hq : p ≤ q)
    {C : List MaxBiclique} (hIn : ∀ b ∈ C, b.inGrid p q = true) :
    botSideBits p q (C.map (flipMaxB p q)) = topSideBits p q C := by
  have hring : bdyRingLen p q = 2 * p + 2 * q - 8 := rfl; simp only [botSideBits, topSideBits, bdySlice]
  apply List.map_congr_left; intro i hi; rw [List.mem_range] at hi
  have h0 : i < bdyRingLen p q := by rw [hring]; omega
  rw [Nat.zero_add, Nat.mod_eq_of_lt h0]
  have hj : (q + p - 4 + i) % bdyRingLen p q < bdyRingLen p q := Nat.mod_lt _ (by rw [hring]; omega)
  have hturn := bdyBit_halfTurn hp hq hIn ((q + p - 4 + i) % bdyRingLen p q) hj
  have hmod : (((q + p - 4 + i) % bdyRingLen p q) + (p + q - 4)) % bdyRingLen p q = i := by
    rw [Nat.mod_add_mod, show q + p - 4 + i + (p + q - 4) = i + bdyRingLen p q by rw [hring]; omega,
      Nat.add_mod_right, Nat.mod_eq_of_lt h0]
  rw [hmod] at hturn; exact hturn

/-- `leftSideBits` of the `180°`-rotated cover equals `rightSideBits` of the original cover. -/
theorem leftSideBits_flip {p q : Nat} (hp : 4 ≤ p) (hq : p ≤ q)
    {C : List MaxBiclique} (hIn : ∀ b ∈ C, b.inGrid p q = true) :
    leftSideBits p q (C.map (flipMaxB p q)) = rightSideBits p q C := by
  have hring : bdyRingLen p q = 2 * p + 2 * q - 8 := rfl; simp only [leftSideBits, rightSideBits, bdySlice]
  apply List.map_congr_left; intro i hi; rw [List.mem_range] at hi
  have hlt : q - 2 + i < bdyRingLen p q := by rw [hring]; omega
  have hstep : (p + 2 * q - 6 + i) % bdyRingLen p q =
      ((q - 2 + i) + (p + q - 4)) % bdyRingLen p q := by
    congr 1; omega
  rw [hstep, bdyBit_halfTurn hp hq hIn (q - 2 + i) hlt, Nat.mod_eq_of_lt hlt]

private theorem c4_covers_horiz_iff (p q cx cy x y : Nat)
    (he : (GridEdge.horiz x y).inGrid p q = true) (hb : (MaxBiclique.c4 cx cy).inGrid p q = true) :
    (MaxBiclique.c4 cx cy).coversEdge p q (.horiz x y) = true ↔ cx = x ∧ (y = cy ∨ y = cy + 1) := by
  simp only [MaxBiclique.coversEdge, he, hb, Bool.true_and, decide_eq_true_eq]
  exact ⟨fun ⟨h1, h2⟩ => ⟨h1.symm, h2⟩, fun ⟨h1, h2⟩ => ⟨h1.symm, h2⟩⟩

private theorem c4_covers_vert_iff (p q cx cy x y : Nat)
    (he : (GridEdge.vert x y).inGrid p q = true) (hb : (MaxBiclique.c4 cx cy).inGrid p q = true) :
    (MaxBiclique.c4 cx cy).coversEdge p q (.vert x y) = true ↔ cy = y ∧ (x = cx ∨ x = cx + 1) := by
  simp only [MaxBiclique.coversEdge, he, hb, Bool.true_and, decide_eq_true_eq]
  exact ⟨fun ⟨h1, h2⟩ => ⟨h1.symm, h2⟩, fun ⟨h1, h2⟩ => ⟨h1.symm, h2⟩⟩

private theorem star_covers_horiz_iff (p q sx sy x y : Nat)
    (he : (GridEdge.horiz x y).inGrid p q = true) (hb : (MaxBiclique.star sx sy).inGrid p q = true) :
    (MaxBiclique.star sx sy).coversEdge p q (.horiz x y) = true ↔
      (sx = x ∧ sy = y) ∨ (sx = x + 1 ∧ sy = y) := by
  simp only [MaxBiclique.coversEdge, he, hb, Bool.true_and, GridEdge.incident,
    GridEdge.endpoints, Bool.or_eq_true, beq_iff_eq, Prod.mk.injEq]
  exact ⟨by rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;> simp, by rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;> simp⟩

private theorem star_covers_vert_iff (p q sx sy x y : Nat)
    (he : (GridEdge.vert x y).inGrid p q = true) (hb : (MaxBiclique.star sx sy).inGrid p q = true) :
    (MaxBiclique.star sx sy).coversEdge p q (.vert x y) = true ↔
      (sx = x ∧ sy = y) ∨ (sx = x ∧ sy = y + 1) := by
  simp only [MaxBiclique.coversEdge, he, hb, Bool.true_and, GridEdge.incident,
    GridEdge.endpoints, Bool.or_eq_true, beq_iff_eq, Prod.mk.injEq]
  exact ⟨by rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;> simp, by rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;> simp⟩

/-- Any proper cover member covering `.horiz x y` is one of the 4 incident bicliques. -/
theorem mem_C_of_covers_horiz {p q x y : Nat} {C : List MaxBiclique}
    (hC : IsProperMaxCover p q C) (he : (GridEdge.horiz x y).inGrid p q = true)
    {b : MaxBiclique} (hb : b ∈ C) (hc : b.coversEdge p q (.horiz x y) = true) :
    (b = .star x y ∧ isCornerVert p q (x, y) = false) ∨
    (b = .star (x + 1) y ∧ isCornerVert p q (x + 1, y) = false) ∨
    (b = .c4 x y ∧ y + 1 < p) ∨
    (b = .c4 x (y - 1) ∧ 1 ≤ y) := by
  have hpr := hC.2.1 b hb
  have hbin : b.inGrid p q = true := by
    cases b <;> simp [MaxBiclique.isProper, MaxBiclique.inGrid] at hpr ⊢
    · exact hpr
    · exact hpr.1
  cases b with
  | star sx sy =>
    rw [star_covers_horiz_iff p q sx sy x y he hbin] at hc
    simp only [MaxBiclique.isProper, Bool.and_eq_true, Bool.not_eq_true'] at hpr
    rcases hc with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact Or.inl ⟨rfl, hpr.2⟩
    · exact Or.inr (Or.inl ⟨rfl, hpr.2⟩)
  | c4 cx cy =>
    rw [c4_covers_horiz_iff p q cx cy x y he hbin] at hc; simp only [MaxBiclique.inGrid, decide_eq_true_eq] at hbin
    rcases hc with ⟨rfl, h | h⟩
    · subst h; exact Or.inr (Or.inr (Or.inl ⟨rfl, hbin.2⟩))
    · have hy : 1 ≤ y := by omega
      have hcy : cy = y - 1 := by omega
      subst hcy; exact Or.inr (Or.inr (Or.inr ⟨rfl, hy⟩))

/-- Any proper cover member covering `.vert x y` is one of the 4 incident bicliques. -/
theorem mem_C_of_covers_vert {p q x y : Nat} {C : List MaxBiclique}
    (hC : IsProperMaxCover p q C) (he : (GridEdge.vert x y).inGrid p q = true)
    {b : MaxBiclique} (hb : b ∈ C) (hc : b.coversEdge p q (.vert x y) = true) :
    (b = .star x y ∧ isCornerVert p q (x, y) = false) ∨
    (b = .star x (y + 1) ∧ isCornerVert p q (x, y + 1) = false) ∨
    (b = .c4 x y ∧ x + 1 < q) ∨
    (b = .c4 (x - 1) y ∧ 1 ≤ x) := by
  have hpr := hC.2.1 b hb
  have hbin : b.inGrid p q = true := by
    cases b <;> simp [MaxBiclique.isProper, MaxBiclique.inGrid] at hpr ⊢
    · exact hpr
    · exact hpr.1
  cases b with
  | star sx sy =>
    rw [star_covers_vert_iff p q sx sy x y he hbin] at hc
    simp only [MaxBiclique.isProper, Bool.and_eq_true, Bool.not_eq_true'] at hpr
    rcases hc with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact Or.inl ⟨rfl, hpr.2⟩
    · exact Or.inr (Or.inl ⟨rfl, hpr.2⟩)
  | c4 cx cy =>
    rw [c4_covers_vert_iff p q cx cy x y he hbin] at hc; simp only [MaxBiclique.inGrid, decide_eq_true_eq] at hbin
    rcases hc with ⟨rfl, h | h⟩
    · subst h; exact Or.inr (Or.inr (Or.inl ⟨rfl, hbin.1⟩))
    · have hx : 1 ≤ x := by omega
      have hcx : cx = x - 1 := by omega
      subst hcx; exact Or.inr (Or.inr (Or.inr ⟨rfl, hx⟩))

/-- Horizontal edges bounded away from the top/bottom margins by at least `y`'s layer belong
to `specialEdges p q`. -/
theorem horiz_mem_specialEdges {p q x y : Nat} (_hp : 4 ≤ p) (_hq : p ≤ q)
    (_hy1 : 1 ≤ y) (_hy2 : y ≤ p - 2)
    (hx1 : min y (p - 1 - y) ≤ x) (hx2 : x + 1 ≤ q - 1 - min y (p - 1 - y)) :
    GridEdge.horiz x y ∈ specialEdges p q := by
  rw [mem_specialEdges_iff]; simp [inSpecialEdges, GridEdge.inGrid, GridEdge.endpoints, GridEdge.isHoriz, layerOf]
  refine ⟨⟨by omega, by omega⟩, ?_⟩
  rw [show min x (min (q - 1 - x) (min y (p - 1 - y))) = min y (p - 1 - y) by omega,
    show min (x + 1) (min (q - 1 - (x + 1)) (min y (p - 1 - y))) = min y (p - 1 - y) by omega]

/-- Any vertical edge strictly inside the bottom/top pyramid envelope (`y + 1 ≤ x`,
`x + y + 1 < q`, `y ≤ p - 2`) belongs to `nonSpecialEdges p q`. -/
theorem vert_mem_nonSpecialEdges {p q x y : Nat} (_hp : 4 ≤ p) (_hq : p ≤ q)
    (_hy : y ≤ p - 2) (hx1 : y + 1 ≤ x) (hx2 : x + y + 1 < q) :
    GridEdge.vert x y ∈ nonSpecialEdges p q := by
  rw [mem_nonSpecialEdges_iff]
  have hein : (GridEdge.vert x y).inGrid p q = true := by simp only [GridEdge.inGrid, decide_eq_true_eq]; omega
  refine ⟨hein, ?_⟩; simp [inSpecialEdges, hein, GridEdge.endpoints, GridEdge.isHoriz, layerOf]; intro heq
  by_cases h1 : 2 * y + 2 < p
  · rw [show min x (min (q - 1 - x) (min y (p - 1 - y))) = y by omega,
      show min x (min (q - 1 - x) (min (y + 1) (p - 1 - (y + 1)))) = y + 1 by omega] at heq; omega
  · by_cases h2 : 2 * y + 2 = p
    · have ha : min x (min (q - 1 - x) (min y (p - 1 - y))) = y := by omega
      rw [ha]; omega
    · rw [show min x (min (q - 1 - x) (min y (p - 1 - y))) = p - 1 - y by omega,
        show min x (min (q - 1 - x) (min (y + 1) (p - 1 - (y + 1)))) = p - 2 - y by omega] at heq; omega

/-- Any horizontal edge strictly inside a left-cone (`x + 1 ≤ y`, `y + x + 1 < p`, `x + 2 ≤ q`,
`2 * x + 2 < p`) belongs to `nonSpecialEdges p q`. -/
theorem horiz_mem_nonSpecialEdges {p q x y : Nat} (_hp : 4 ≤ p) (_hq : p ≤ q)
    (hx : 2 * x + 2 < p) (hy1 : x + 1 ≤ y) (hy2 : y + x + 1 < p) :
    GridEdge.horiz x y ∈ nonSpecialEdges p q := by
  rw [mem_nonSpecialEdges_iff]
  have hein : (GridEdge.horiz x y).inGrid p q = true := by simp only [GridEdge.inGrid, decide_eq_true_eq]; omega
  refine ⟨hein, ?_⟩; simp [inSpecialEdges, hein, GridEdge.endpoints, GridEdge.isHoriz, layerOf]
  rw [show min x (min (q - 1 - x) (min y (p - 1 - y))) = x by omega,
    show min (x + 1) (min (q - 1 - (x + 1)) (min y (p - 1 - y))) = x + 1 by omega]; omega

/-- Necessary conditions for `isActiveLinkEdge p q C (.vert x y) = true`. -/
private theorem activeLinkEdge_pair {p q : Nat} (hp : 4 ≤ p) (hq : p ≤ q)
    {C : List MaxBiclique} {e : GridEdge} (hact : isActiveLinkEdge p q C e = true) :
    ∃ k < bdyRingLen p q,
      MaxBiclique.c4 (bdySquareCoord p q k).1 (bdySquareCoord p q k).2 ∈ C ∧
      MaxBiclique.c4 (bdySquareCoord p q ((k + 1) % bdyRingLen p q)).1
        (bdySquareCoord p q ((k + 1) % bdyRingLen p q)).2 ∈ C ∧
      linkSharedEdgeCoord p q k = e := by
  simp only [isActiveLinkEdge, decide_eq_true_eq, List.mem_range] at hact; obtain ⟨k, hk, hlat, hlink⟩ := hact
  simp only [linkAt, Bool.and_eq_true, bdyBit, decide_eq_true_eq] at hlat
  have hk1 : (k + 1) % bdyRingLen p q < bdyRingLen p q := Nat.mod_lt _ (by simp [bdyRingLen]; omega)
  have h2 := hlat.2; simp only [hk1, true_and] at h2; exact ⟨k, hk, hlat.1.2, h2, hlink⟩

/-- Necessary conditions for `isActiveLinkEdge p q C (.vert x y) = true`. -/
theorem isActiveLinkEdge_vert_imp {p q : Nat} (hp : 4 ≤ p) (hq : p ≤ q)
    {C : List MaxBiclique} {x y : Nat}
    (hact : isActiveLinkEdge p q C (.vert x y) = true) :
    (y = 0 ∨ y = p - 2) ∧ 1 ≤ x ∧ x ≤ q - 2 ∧
      MaxBiclique.c4 (x - 1) y ∈ C ∧ MaxBiclique.c4 x y ∈ C := by
  obtain ⟨k, hk, hc1, hc2, hlink⟩ := activeLinkEdge_pair hp hq hact
  have hring : bdyRingLen p q = 2 * p + 2 * q - 8 := rfl; simp only [linkSharedEdgeCoord] at hlink
  by_cases h1 : k < q - 2
  · simp only [h1, ↓reduceIte, GridEdge.vert.injEq] at hlink
    rcases hlink with ⟨rfl, rfl⟩
    have hsq1 : bdySquareCoord p q k = (k, 0) := by simp [bdySquareCoord, h1]
    have hk1 : (k + 1) % bdyRingLen p q = k + 1 := Nat.mod_eq_of_lt (by omega)
    have hsq2 : bdySquareCoord p q ((k + 1) % bdyRingLen p q) = (k + 1, 0) := by
      rw [hk1]; by_cases hlt : k + 1 < q - 2
      · simp [bdySquareCoord, hlt]
      · simp only [bdySquareCoord, hlt, show k + 1 < p + q - 4 by omega, ↓reduceIte, Prod.mk.injEq]
        exact ⟨by omega, by omega⟩
    rw [hsq1] at hc1; rw [hsq2] at hc2
    exact ⟨Or.inl rfl, by omega, by omega, hc1, hc2⟩
  · simp only [h1, ↓reduceIte] at hlink
    by_cases h2 : k < p + q - 4
    · simp only [h2, ↓reduceIte] at hlink; cases hlink
    · simp only [h2, ↓reduceIte] at hlink
      by_cases h3 : k < p + 2 * q - 6
      · simp only [h3, ↓reduceIte, GridEdge.vert.injEq] at hlink
        rcases hlink with ⟨hx, rfl⟩
        have hsq1 : bdySquareCoord p q k = (q - 2 - (k - (p + q - 4)), p - 2) := by simp [bdySquareCoord, h1, h2, h3]
        have hk1 : (k + 1) % bdyRingLen p q = k + 1 := Nat.mod_eq_of_lt (by omega)
        have hsq2 : bdySquareCoord p q ((k + 1) % bdyRingLen p q) =
            (q - 2 - (k + 1 - (p + q - 4)), p - 2) := by
          rw [hk1]; by_cases hlt3 : k + 1 < p + 2 * q - 6
          · simp [bdySquareCoord, show ¬(k + 1 < q - 2) by omega,
              show ¬(k + 1 < p + q - 4) by omega, hlt3]
          · simp only [bdySquareCoord, show ¬(k + 1 < q - 2) by omega,
              show ¬(k + 1 < p + q - 4) by omega, hlt3, ↓reduceIte, Prod.mk.injEq]
            exact ⟨by omega, by omega⟩
        rw [hsq1] at hc1; rw [hsq2] at hc2; rw [← hx]
        refine ⟨Or.inr rfl, by omega, by omega, ?_, hc1⟩
        rwa [show q - 2 - (k + 1 - (p + q - 4)) = q - 2 - (k - (p + q - 4)) - 1 by omega] at hc2
      · simp only [h3, ↓reduceIte] at hlink; cases hlink

/-- Necessary conditions for `isActiveLinkEdge p q C (.horiz x y) = true`. -/
theorem isActiveLinkEdge_horiz_imp {p q : Nat} (hp : 4 ≤ p) (hq : p ≤ q)
    {C : List MaxBiclique} {x y : Nat}
    (hact : isActiveLinkEdge p q C (.horiz x y) = true) :
    (x = 0 ∨ x = q - 2) ∧ 1 ≤ y ∧ y ≤ p - 2 ∧
      MaxBiclique.c4 x (y - 1) ∈ C ∧ MaxBiclique.c4 x y ∈ C := by
  obtain ⟨k, hk, hc1, hc2, hlink⟩ := activeLinkEdge_pair hp hq hact
  have hring : bdyRingLen p q = 2 * p + 2 * q - 8 := rfl; simp only [linkSharedEdgeCoord] at hlink
  by_cases h1 : k < q - 2
  · simp [h1] at hlink
  · simp only [h1, ↓reduceIte] at hlink
    by_cases h2 : k < p + q - 4
    · simp only [h2, ↓reduceIte, GridEdge.horiz.injEq] at hlink
      rcases hlink with ⟨rfl, rfl⟩
      have hsq1 : bdySquareCoord p q k = (q - 2, k - (q - 2)) := by simp [bdySquareCoord, h1, h2]
      have hk1 : (k + 1) % bdyRingLen p q = k + 1 := Nat.mod_eq_of_lt (by omega)
      have hsq2 : bdySquareCoord p q ((k + 1) % bdyRingLen p q) = (q - 2, k + 1 - (q - 2)) := by
        rw [hk1]; by_cases hlt2 : k + 1 < p + q - 4
        · simp [bdySquareCoord, show ¬(k + 1 < q - 2) by omega, hlt2]
        · simp only [bdySquareCoord, show ¬(k + 1 < q - 2) by omega, hlt2, ↓reduceIte,
            show k + 1 < p + 2 * q - 6 by omega, Prod.mk.injEq]
          exact ⟨by omega, by omega⟩
      rw [hsq1] at hc1; rw [hsq2] at hc2
      refine ⟨Or.inr rfl, by omega, by omega, ?_, ?_⟩
      · rwa [show k - (q - 2) + 1 - 1 = k - (q - 2) by omega]
      · rwa [show k - (q - 2) + 1 = k + 1 - (q - 2) by omega]
    · simp only [h2, ↓reduceIte] at hlink
      by_cases h3 : k < p + 2 * q - 6
      · simp [h3] at hlink
      · simp only [h3, ↓reduceIte, GridEdge.horiz.injEq] at hlink
        rcases hlink with ⟨rfl, hy⟩
        have hsq1 : bdySquareCoord p q k = (0, p - 2 - (k - (p + 2 * q - 6))) := by simp [bdySquareCoord, h1, h2, h3]
        have hsq2 : bdySquareCoord p q ((k + 1) % bdyRingLen p q) =
            (0, p - 2 - (k - (p + 2 * q - 6)) - 1) := by
          by_cases hk1 : k + 1 < bdyRingLen p q
          · rw [Nat.mod_eq_of_lt hk1]
            rw [hring] at hk1; dsimp only [bdySquareCoord]
            split
            · exfalso; omega
            · split
              · exfalso; omega
              · split
                · exfalso; omega
                · exact Prod.ext rfl (by omega)
          · rw [hring] at hk hk1
            rw [show k + 1 = 2 * p + 2 * q - 8 by omega, hring, Nat.mod_self]
            dsimp only [bdySquareCoord]
            split
            · exact Prod.ext rfl (by omega)
            · exfalso; omega
        rw [hsq1] at hc1; rw [hsq2] at hc2; rw [← hy]
        exact ⟨Or.inl rfl, by omega, by omega, hc2, hc1⟩

private theorem nodup_le_length_of_subset {α : Type} {A B : List α}
    (hA : A.Nodup) (hsub : ∀ x ∈ A, x ∈ B) : A.length ≤ B.length := by
  induction A generalizing B with
  | nil => simp
  | cons a t ih =>
    have hnd := List.nodup_cons.mp hA; have haB : a ∈ B := hsub a List.mem_cons_self
    obtain ⟨B₁, B₂, rfl⟩ := List.append_of_mem haB
    have hsub' : ∀ x ∈ t, x ∈ B₁ ++ B₂ := by
      intro x hx; have hxB := hsub x (List.mem_cons_of_mem a hx); rw [List.mem_append] at hxB ⊢
      rcases hxB with h1 | h2
      · exact Or.inl h1
      · rcases List.mem_cons.mp h2 with rfl | h2'
        · exact False.elim (hnd.1 hx)
        · exact Or.inr h2'
    have hle := ih hnd.2 hsub'; simp only [List.length_cons, List.length_append] at hle ⊢; omega

/-- Two distinct covering bicliques on a non-link edge imply `1 ≤ extraMult`. -/
theorem one_le_extraMult_of_two {p q : Nat} {C : List MaxBiclique}
    (_hnd : C.Nodup) {e : GridEdge} (hact : isActiveLinkEdge p q C e = false)
    {b₁ b₂ : MaxBiclique} (hb1 : b₁ ∈ C) (hb2 : b₂ ∈ C) (hne : b₁ ≠ b₂)
    (hc1 : b₁.coversEdge p q e = true) (hc2 : b₂.coversEdge p q e = true) :
    1 ≤ extraMult p q C e := by
  have hm : 2 ≤ edgeMult p q C e := by
    simp only [edgeMult]
    have hsub : [b₁, b₂].Nodup := by simp [hne]
    apply Nat.le_trans (by simp : ([b₁, b₂] : List MaxBiclique).length ≤ _)
      (nodup_le_length_of_subset hsub _)
    intro x hx; rw [List.mem_filter]; rcases List.mem_cons.mp hx with rfl | hx
    · exact ⟨hb1, hc1⟩
    · rw [List.mem_singleton.mp hx]; exact ⟨hb2, hc2⟩
  simp only [extraMult, hact, Bool.false_eq_true, ↓reduceIte]; omega

/-- Three pairwise distinct covering bicliques imply `1 ≤ extraMult` even on a link edge. -/
theorem one_le_extraMult_of_three {p q : Nat} {C : List MaxBiclique}
    (_hnd : C.Nodup) {e : GridEdge}
    {b₁ b₂ b₃ : MaxBiclique} (hb1 : b₁ ∈ C) (hb2 : b₂ ∈ C) (hb3 : b₃ ∈ C)
    (h12 : b₁ ≠ b₂) (h13 : b₁ ≠ b₃) (h23 : b₂ ≠ b₃)
    (hc1 : b₁.coversEdge p q e = true) (hc2 : b₂.coversEdge p q e = true)
    (hc3 : b₃.coversEdge p q e = true) :
    1 ≤ extraMult p q C e := by
  have hm : 3 ≤ edgeMult p q C e := by
    simp only [edgeMult]
    have hsub : [b₁, b₂, b₃].Nodup := by simp [h12, h13, h23]
    apply Nat.le_trans (by simp : ([b₁, b₂, b₃] : List MaxBiclique).length ≤ _)
      (nodup_le_length_of_subset hsub _)
    intro x hx; rw [List.mem_filter]; rcases List.mem_cons.mp hx with rfl | hx
    · exact ⟨hb1, hc1⟩
    · rcases List.mem_cons.mp hx with rfl | hx
      · exact ⟨hb2, hc2⟩
      · rw [List.mem_singleton.mp hx]; exact ⟨hb3, hc3⟩
  simp only [extraMult]; split <;> omega

/-! ### Section 3.2: Internal Gaps & Boundary List Accounting -/

/-- Count of leading `false` entries before the first `true`. -/
def leadingFalse : List Bool → Nat
  | [] => 0
  | false :: t => leadingFalse t + 1
  | true :: _ => 0

/-- Count of trailing `false` entries after the last `true` (`0` if all `false`). -/
def trailingFalse (bs : List Bool) : Nat :=
  if true ∈ bs then leadingFalse bs.reverse else bs.length

/-- Number of `true` entries in a Boolean list. -/
def countTrue : List Bool → Nat
  | [] => 0
  | false :: t => countTrue t
  | true :: t => countTrue t + 1

private theorem leadingFalse_lt_length (bs : List Bool) (h : true ∈ bs) :
    leadingFalse bs < bs.length := by
  induction bs with
  | nil => simp at h
  | cons b t ih =>
    cases b
    · simp only [List.mem_cons] at h
      have ht : true ∈ t := by rcases h with h' | h'; cases h'; exact h'
      simp only [leadingFalse, List.length_cons]; have := ih ht; omega
    · simp [leadingFalse]

private theorem leadingFalse_eq_find_spec (bs : List Bool) (h : true ∈ bs) :
    leadingFalse bs < bs.length ∧
      bs[leadingFalse bs]'(leadingFalse_lt_length bs h) = true ∧
      ∀ i, i < leadingFalse bs → ∃ hi : i < bs.length, bs[i] = false := by
  induction bs with
  | nil => simp at h
  | cons b t ih =>
    cases b
    · simp only [List.mem_cons] at h
      have ht : true ∈ t := by rcases h with h' | h'; cases h'; exact h'
      obtain ⟨hlt, ht, hprev⟩ := ih ht; refine ⟨by simp [leadingFalse]; omega, ?_, ?_⟩
      · simp only [leadingFalse, List.getElem_cons_succ]; exact ht
      · intro i hi; simp only [leadingFalse] at hi
        cases i with
        | zero => exact ⟨by simp, rfl⟩
        | succ j =>
          obtain ⟨hj, hbf⟩ := hprev j (by omega)
          exact ⟨by simp; omega, by simp [hbf]⟩
    · refine ⟨by simp [leadingFalse], by simp [leadingFalse], fun i hi => by simp [leadingFalse] at hi⟩

private theorem trailingFalse_eq_spec (bs : List Bool) (h : true ∈ bs) :
    trailingFalse bs < bs.length ∧
      (∃ hidx : bs.length - 1 - trailingFalse bs < bs.length,
        bs[bs.length - 1 - trailingFalse bs]'hidx = true) ∧
      ∀ i, bs.length - trailingFalse bs ≤ i → i < bs.length →
        ∃ hi : i < bs.length, bs[i] = false := by
  have hr : true ∈ bs.reverse := by simpa using h
  obtain ⟨hlt, hget, hprev⟩ := leadingFalse_eq_find_spec bs.reverse hr
  have hlt' : leadingFalse bs.reverse < bs.length := by simpa [List.length_reverse] using hlt
  have htr : trailingFalse bs = leadingFalse bs.reverse := by simp [trailingFalse, h]
  have hrev := List.getElem_reverse (l := bs) (i := leadingFalse bs.reverse) hlt; rw [hrev] at hget
  refine ⟨by rw [htr]; exact hlt', ⟨by omega, ?_⟩, ?_⟩
  · simpa [htr] using hget
  · intro i hi1 hi2
    have hj : bs.length - 1 - i < leadingFalse bs.reverse := by rw [← htr]; omega
    obtain ⟨hjlt, hbf⟩ := hprev (bs.length - 1 - i) hj
    have hrev2 := List.getElem_reverse (l := bs) (i := bs.length - 1 - i) hjlt
    have heq : bs.length - 1 - (bs.length - 1 - i) = i := by omega
    refine ⟨hi2, ?_⟩; rw [hrev2] at hbf; simpa [heq] using hbf

private def internalGapsRun : Nat → Option (Nat × Bool) → List Bool → List (Nat × Nat)
  | _, _, [] => []
  | idx, none, false :: t => internalGapsRun (idx + 1) none t
  | idx, none, true :: t => internalGapsRun (idx + 1) (some (idx, false)) t
  | idx, some (l, _), false :: t => internalGapsRun (idx + 1) (some (l, true)) t
  | idx, some (l, true), true :: t => (l, idx) :: internalGapsRun (idx + 1) (some (idx, false)) t
  | idx, some (_, false), true :: t => internalGapsRun (idx + 1) (some (idx, false)) t

/-- Strictly internal maximal `false`-runs bounded on both sides by `true` in a `List Bool`. -/
def internalGaps (bs : List Bool) : List (Nat × Nat) :=
  internalGapsRun 0 none bs

private theorem internalGapsRun_length_pair (t : List Bool) :
    (∀ idx l, (internalGapsRun idx (some (l, false)) t).length = trueRunCount (true :: t) - 1) ∧
    (∀ idx l, (internalGapsRun idx (some (l, true)) t).length = trueRunCount (false :: t)) := by
  induction t with
  | nil => simp [internalGapsRun, trueRunCount, countFT]
  | cons b ts ih =>
    constructor
    · intro idx l; cases b
      · simpa [internalGapsRun, trueRunCount, countFT] using ih.2 (idx + 1) l
      · have h1 := ih.1 (idx + 1) idx
        simp only [internalGapsRun]; rw [h1]; cases ts <;> simp [trueRunCount, countFT] <;> omega
    · intro idx l; cases b
      · simpa [internalGapsRun, trueRunCount_cons_false] using ih.2 (idx + 1) l
      · have h1 := ih.1 (idx + 1) idx
        simp only [internalGapsRun, List.length_cons]; rw [h1]; cases ts <;> simp [trueRunCount, countFT] <;> omega

/-- Number of strictly internal gaps equals `trueRunCount bs - 1`. -/
theorem internalGaps_length (bs : List Bool) :
    (internalGaps bs).length = trueRunCount bs - 1 := by
  have hgen : ∀ idx, (internalGapsRun idx none bs).length = trueRunCount bs - 1 := by
    induction bs with
    | nil => intro _; simp [internalGapsRun, trueRunCount]
    | cons b t ih =>
      intro idx; cases b
      · simpa [internalGapsRun, trueRunCount_cons_false] using ih (idx + 1)
      · exact (internalGapsRun_length_pair t).1 (idx + 1) idx
  exact hgen 0

private def gapStateOK (L pfx : List Bool) : Option (Nat × Bool) → Prop
  | none => True
  | some (l, false) => ∃ _ : l < L.length, l + 1 = pfx.length ∧ L[l] = true
  | some (l, true) => ∃ _ : l < L.length, l + 1 < pfx.length ∧ L[l] = true ∧
      ∀ i, l < i → i < pfx.length → ∃ _ : i < L.length, L[i] = false

private theorem internalGapsRun_spec_aux (L t pfx : List Bool) (st : Option (Nat × Bool))
    (hL : pfx ++ t = L) (hst : gapStateOK L pfx st) :
    (∀ g ∈ internalGapsRun pfx.length st t,
      g.1 + 1 < g.2 ∧ g.2 < L.length ∧
      (∃ h1 : g.1 < L.length, L[g.1] = true) ∧
      (∃ h2 : g.2 < L.length, L[g.2] = true) ∧
      (∀ i, g.1 < i → i < g.2 → ∃ hi : i < L.length, L[i] = false)) ∧
    (internalGapsRun pfx.length st t).Pairwise (fun g₁ g₂ => g₁.2 ≤ g₂.1) ∧
    (∀ l f, st = some (l, f) → ∀ g ∈ internalGapsRun pfx.length st t, l ≤ g.1) := by
  induction t generalizing pfx st with
  | nil =>
    cases st <;> simp [internalGapsRun]
  | cons b ts ih =>
    have hL' : (pfx ++ [b]) ++ ts = L := by simpa [List.append_assoc] using hL
    have hget_idx : ∃ hi : pfx.length < L.length, L[pfx.length] = b := by
      have hlen : pfx.length < L.length := by rw [← hL, List.length_append, List.length_cons]; omega
      refine ⟨hlen, ?_⟩
      have heq : (pfx ++ b :: ts)[pfx.length]'(by simp) = b := by simp [List.getElem_append_right]
      simpa [hL] using heq
    obtain ⟨hidx_lt, hget_b⟩ := hget_idx; cases st with
    | none =>
      cases b
      · have hst' : gapStateOK L (pfx ++ [false]) none := trivial
        have hrec := ih (pfx ++ [false]) none hL' hst'
        simp only [internalGapsRun, List.length_append, List.length_singleton] at hrec ⊢
        refine ⟨hrec.1, hrec.2.1, fun _ _ h => by cases h⟩
      · have hst' : gapStateOK L (pfx ++ [true]) (some (pfx.length, false)) :=
          ⟨hidx_lt, by simp, hget_b⟩
        have hrec := ih (pfx ++ [true]) (some (pfx.length, false)) hL' hst'
        simp only [internalGapsRun, List.length_append, List.length_singleton] at hrec ⊢
        refine ⟨hrec.1, hrec.2.1, fun _ _ h => by cases h⟩
    | some p =>
      rcases p with ⟨l, f⟩; cases b
      · have hst' : gapStateOK L (pfx ++ [false]) (some (l, true)) := by
          cases f
          · obtain ⟨hl, h1, hL1⟩ := hst
            refine ⟨hl, by simp; omega, hL1, fun i hi1 hi2 => ?_⟩
            simp only [List.length_append, List.length_singleton] at hi2
            have hieq : i = pfx.length := by omega
            subst hieq; exact ⟨hidx_lt, hget_b⟩
          · obtain ⟨hl, h1, hL1, hprev⟩ := hst
            refine ⟨hl, by simp; omega, hL1, fun i hi1 hi2 => ?_⟩
            simp only [List.length_append, List.length_singleton] at hi2
            by_cases hlt : i < pfx.length
            · exact hprev i hi1 hlt
            · have hieq : i = pfx.length := by omega
              subst hieq; exact ⟨hidx_lt, hget_b⟩
        have hrec := ih (pfx ++ [false]) (some (l, true)) hL' hst'
        simp only [internalGapsRun, List.length_append, List.length_singleton] at hrec ⊢
        refine ⟨hrec.1, hrec.2.1, ?_⟩; intro l' f' heq g hg; cases heq; exact hrec.2.2 l true rfl g hg
      · cases f
        · have hst' : gapStateOK L (pfx ++ [true]) (some (pfx.length, false)) :=
            ⟨hidx_lt, by simp, hget_b⟩
          have hrec := ih (pfx ++ [true]) (some (pfx.length, false)) hL' hst'
          simp only [internalGapsRun, List.length_append, List.length_singleton] at hrec ⊢
          refine ⟨hrec.1, hrec.2.1, ?_⟩; intro l' f' heq g hg; cases heq; obtain ⟨_, h1, _⟩ := hst
          have hge := hrec.2.2 pfx.length false rfl g hg; omega
        · have hst' : gapStateOK L (pfx ++ [true]) (some (pfx.length, false)) :=
            ⟨hidx_lt, by simp, hget_b⟩
          have hrec := ih (pfx ++ [true]) (some (pfx.length, false)) hL' hst'
          simp only [internalGapsRun, List.length_append, List.length_singleton] at hrec ⊢
          obtain ⟨hl_lt, hl1, hLl, hprev⟩ := hst
          have hnew : l + 1 < pfx.length ∧ pfx.length < L.length ∧
              (∃ h1 : l < L.length, L[l] = true) ∧
              (∃ h2 : pfx.length < L.length, L[pfx.length] = true) ∧
              (∀ i, l < i → i < pfx.length → ∃ hi : i < L.length, L[i] = false) :=
            ⟨hl1, hidx_lt, ⟨hl_lt, hLl⟩, ⟨hidx_lt, hget_b⟩, hprev⟩
          refine ⟨?_, ?_, ?_⟩
          · intro g hg
            rcases List.mem_cons.mp hg with rfl | hg'
            · exact hnew
            · exact hrec.1 g hg'
          · rw [List.pairwise_cons]
            exact ⟨fun g hg' => hrec.2.2 pfx.length false rfl g hg', hrec.2.1⟩
          · intro l' f' heq g hg; cases heq
            rcases List.mem_cons.mp hg with rfl | hg'
            · exact Nat.le_refl _
            · exact Nat.le_trans (by omega) (hrec.2.2 pfx.length false rfl g hg')

/-- Structural specification of every internal gap `(l, r) ∈ internalGaps bs`. -/
theorem internalGaps_spec {bs : List Bool} {g : Nat × Nat} (hg : g ∈ internalGaps bs) :
    g.1 + 1 < g.2 ∧ g.2 < bs.length ∧
      (∃ h1 : g.1 < bs.length, bs[g.1] = true) ∧
      (∃ h2 : g.2 < bs.length, bs[g.2] = true) ∧
      (∀ i, g.1 < i → i < g.2 → ∃ hi : i < bs.length, bs[i] = false) :=
  (internalGapsRun_spec_aux bs bs [] none rfl trivial).1 g hg

/-- Internal gaps returned by `internalGaps bs` are pairwise non-overlapping (`g₁.2 ≤ g₂.1`). -/
theorem internalGaps_pairwise (bs : List Bool) :
    (internalGaps bs).Pairwise (fun g₁ g₂ => g₁.2 ≤ g₂.1) :=
  (internalGapsRun_spec_aux bs bs [] none rfl trivial).2.1

/-- Total count of `false` entries strictly inside internal gaps of `bs`. -/
def gapWidthSum (gs : List (Nat × Nat)) : Nat :=
  listSum gs (fun g => g.2 - g.1 - 1)

private theorem gapWidthSum_cons (g : Nat × Nat) (gs : List (Nat × Nat)) :
    gapWidthSum (g :: gs) = (g.2 - g.1 - 1) + gapWidthSum gs :=
  listSum_cons g gs (fun g => g.2 - g.1 - 1)

private theorem leadingFalse_append_of_mem {xs ys : List Bool} (h : true ∈ xs) :
    leadingFalse (xs ++ ys) = leadingFalse xs := by
  induction xs with
  | nil => simp at h
  | cons a t ih =>
    cases a
    · simp only [List.mem_cons] at h
      have ht : true ∈ t := by rcases h with h' | h'; cases h'; exact h'
      simp [leadingFalse, ih ht]
    · simp [leadingFalse]

private theorem trailingFalse_cons_true_false (ts : List Bool) (hts : true ∈ ts) :
    trailingFalse (true :: false :: ts) = trailingFalse ts := by
  simp only [trailingFalse, List.mem_cons, hts, ↓reduceIte, or_true, List.reverse_cons]; rw [List.append_assoc]
  exact leadingFalse_append_of_mem (by simpa using hts)

private theorem trailingFalse_cons_of_mem (b : Bool) (ts : List Bool) (hts : true ∈ ts) :
    trailingFalse (b :: ts) = trailingFalse ts := by
  simp only [trailingFalse, List.mem_cons, hts, or_true, ↓reduceIte, List.reverse_cons]
  exact leadingFalse_append_of_mem (by simpa using hts)

private theorem gapWidth_tail_pair (t : List Bool) :
    (∀ idx l, l + 1 = idx →
      gapWidthSum (internalGapsRun idx (some (l, false)) t) + countTrue t +
      trailingFalse (true :: t) = t.length) ∧
    (∀ idx l, l + 1 ≤ idx → true ∈ t →
      gapWidthSum (internalGapsRun idx (some (l, true)) t) + countTrue t +
        trailingFalse t = (idx - l - 1) + t.length) := by
  induction t with
  | nil =>
    constructor
    · intro idx l _; simp [internalGapsRun, gapWidthSum, listSum, countTrue, trailingFalse, leadingFalse]
    · intro _ _ _ h; simp at h
  | cons b ts ih =>
    constructor
    · intro idx l hl
      cases b
      · by_cases hts : true ∈ ts
        · have hrec := ih.2 (idx + 1) l (by omega) hts
          have htf := trailingFalse_cons_true_false ts hts
          simp only [internalGapsRun, countTrue, List.length_cons] at hrec ⊢; rw [htf]; omega
        · have hallf : ∀ idx' l', internalGapsRun idx' (some (l', true)) ts = [] ∧
              countTrue ts = 0 := by
            clear ih; intro idx' l'
            induction ts generalizing idx' l' with
            | nil => simp [internalGapsRun, countTrue]
            | cons a as iha =>
              cases a
              · exact iha (by simpa using hts) (idx' + 1) l'
              · simp at hts
          obtain ⟨hem, hct⟩ := hallf (idx + 1) l
          have htf : trailingFalse (true :: false :: ts) = 1 + ts.length := by
            simp only [trailingFalse, List.mem_cons, true_or, ↓reduceIte, List.reverse_cons]
            have hall : ∀ xs : List Bool, ¬(true ∈ xs) →
                leadingFalse (xs ++ [false, true]) = xs.length + 1 := by
              intro xs hxs
              induction xs with
              | nil => simp [leadingFalse]
              | cons a as iha =>
                cases a
                · simp only [List.mem_cons] at hxs
                  simp [leadingFalse, List.cons_append, iha (fun hx => hxs (Or.inr hx))]
                · exact False.elim (hxs List.mem_cons_self)
            simpa [List.length_reverse, Nat.add_comm] using hall ts.reverse (by simpa using hts)
          have hcf : gapWidthSum ([] : List (Nat × Nat)) = 0 := rfl
          simp only [internalGapsRun, hem, hcf, countTrue, hct, List.length_cons, htf]; omega
      · have hrec := ih.1 (idx + 1) idx (by omega)
        have htf := trailingFalse_cons_of_mem true (true :: ts) (by simp)
        simp only [internalGapsRun, countTrue, List.length_cons, htf] at hrec ⊢; omega
    · intro idx l hl ht
      cases b
      · have hts : true ∈ ts := by
          simp only [List.mem_cons] at ht; rcases ht with h' | h'; cases h'; exact h'
        have hrec := ih.2 (idx + 1) l (by omega) hts; have htf := trailingFalse_cons_of_mem false ts hts
        simp only [internalGapsRun, countTrue, List.length_cons, htf] at hrec ⊢; omega
      · have hrec := ih.1 (idx + 1) idx (by omega)
        simp only [internalGapsRun, gapWidthSum_cons, countTrue, List.length_cons] at hrec ⊢; omega

/-- For any Boolean list containing `true`, its length decomposes into leading `false`s,
trailing `false`s, internal gap widths, and `countTrue`. -/
theorem list_length_eq_margins_gaps_trues (bs : List Bool) (h : true ∈ bs) :
    bs.length = leadingFalse bs + trailingFalse bs + gapWidthSum (internalGaps bs) + countTrue bs := by
  have hgen : ∀ (bs' : List Bool), true ∈ bs' → ∀ idx,
      bs'.length = leadingFalse bs' + trailingFalse bs' +
        gapWidthSum (internalGapsRun idx none bs') + countTrue bs' := by
    intro bs'
    induction bs' with
    | nil => intro ht _; simp at ht
    | cons b t ih =>
      intro ht idx; cases b
      · simp only [List.mem_cons] at ht
        have hts : true ∈ t := by rcases ht with h' | h'; cases h'; exact h'
        have hrec := ih hts (idx + 1); have htf := trailingFalse_cons_of_mem false t hts
        simp only [leadingFalse, internalGapsRun, countTrue, List.length_cons, htf] at hrec ⊢; omega
      · have hpair := (gapWidth_tail_pair t).1 (idx + 1) idx (by omega)
        simp only [internalGapsRun, leadingFalse, countTrue, List.length_cons]; omega
  exact hgen bs h 0

/-! ### Section 3.3: Cones, Disjointness, and Witness Injection Accounting -/

private theorem listSum_le_of_nodup_subset {α : Type} [DecidableEq α]
    (A B : List α) (f : α → Nat) (hA : A.Nodup) (hsub : ∀ a ∈ A, a ∈ B) :
    listSum A f ≤ listSum B f := by
  induction A generalizing B with
  | nil => simp [listSum]
  | cons a t ih =>
    have hnd := List.nodup_cons.mp hA; have haB : a ∈ B := hsub a List.mem_cons_self
    obtain ⟨B₁, B₂, rfl⟩ := List.append_of_mem haB
    have hsub' : ∀ x ∈ t, x ∈ B₁ ++ B₂ := by
      intro x hx; have hxB := hsub x (List.mem_cons_of_mem a hx); rw [List.mem_append] at hxB ⊢
      rcases hxB with h1 | h2
      · exact Or.inl h1
      · rcases List.mem_cons.mp h2 with rfl | h2'
        · exact False.elim (hnd.1 hx)
        · exact Or.inr h2'
    have hrec := ih (B₁ ++ B₂) hnd.2 hsub'
    have hsumB : listSum (B₁ ++ a :: B₂) f = listSum (B₁ ++ B₂) f + f a := by
      rw [listSum_append, listSum_cons, listSum_append]; omega
    rw [listSum_cons, hsumB]; omega

/-- Counting bound: if a list `Ws` maps injectively into `L` with `1 ≤ f (w x)`, then
`Ws.length ≤ listSum L f`. -/
theorem length_le_listSum_of_witness {α β : Type} [DecidableEq α]
    (L : List α) (f : α → Nat) (Ws : List β) (hnd : Ws.Nodup) (w : β → α)
    (hw : ∀ x ∈ Ws, w x ∈ L ∧ 1 ≤ f (w x))
    (hinj : ∀ x₁ ∈ Ws, ∀ x₂ ∈ Ws, w x₁ = w x₂ → x₁ = x₂) :
    Ws.length ≤ listSum L f := by
  have hmap_nd : (Ws.map w).Nodup := nodup_map_of_injOn Ws w hnd hinj
  have h1 : Ws.length ≤ listSum (Ws.map w) f := by
    rw [← List.length_map (f := w)]; clear hnd hinj hmap_nd
    induction Ws with
    | nil => simp [listSum]
    | cons x t ih =>
      rw [List.map_cons, List.length_cons, listSum_cons]; have hx := (hw x List.mem_cons_self).2
      have iht := ih (fun y hy => hw y (List.mem_cons_of_mem x hy))
      omega
  have h2 : listSum (Ws.map w) f ≤ listSum L f := by
    apply listSum_le_of_nodup_subset (Ws.map w) L f hmap_nd; intro a ha; rw [List.mem_map] at ha
    obtain ⟨x, hx, rfl⟩ := ha; exact (hw x hx).1
  exact Nat.le_trans h1 h2

/-- Bottom gap cone of `(x₀, x₁)`: vertical edges reachable inside the triangle above `[x₀, x₁]`. -/
def inBotGapCone (x₀ x₁ : Nat) (e : GridEdge) : Bool :=
  match e with
  | .vert x y => decide (x₀ + y + 1 ≤ x ∧ x + y ≤ x₁)
  | .horiz _ _ => false

/-- Top gap cone of `(u₀, u₁)` defined as the `180°` half-turn image of `inBotGapCone`. -/
def inTopGapCone (p q u₀ u₁ : Nat) (e : GridEdge) : Bool :=
  inBotGapCone u₀ u₁ (flipEdge p q e)

/-- Left gap cone of `(y₀, y₁)`: horizontal edges reachable inside the triangle right of `[y₀, y₁]`. -/
def inLeftGapCone (y₀ y₁ : Nat) (e : GridEdge) : Bool :=
  match e with
  | .horiz x y => decide (y₀ + x + 1 ≤ y ∧ y + x ≤ y₁)
  | .vert _ _ => false

/-- Right gap cone of `(y₀, y₁)` defined as the `180°` half-turn image of `inLeftGapCone`. -/
def inRightGapCone (p q y₀ y₁ : Nat) (e : GridEdge) : Bool :=
  inLeftGapCone y₀ y₁ (flipEdge p q e)

/-- Disjoint `Bot` gap intervals (`x₁ ≤ x₀'`) have disjoint cones. -/
theorem botGapCone_disjoint {x₀ x₁ x₀' x₁' : Nat} (hsep : x₁ ≤ x₀') {e : GridEdge} :
    !(inBotGapCone x₀ x₁ e && inBotGapCone x₀' x₁' e) = true := by
  cases e with
  | horiz _ _ => simp [inBotGapCone]
  | vert x y => simp [inBotGapCone]; omega

/-- Disjoint `Left` gap intervals (`y₁ ≤ y₀'`) have disjoint cones. -/
theorem leftGapCone_disjoint {y₀ y₁ y₀' y₁' : Nat} (hsep : y₁ ≤ y₀') {e : GridEdge} :
    !(inLeftGapCone y₀ y₁ e && inLeftGapCone y₀' y₁' e) = true := by
  cases e with
  | vert _ _ => simp [inLeftGapCone]
  | horiz x y => simp [inLeftGapCone]; omega

/-- `Left` cones (`y₁ ≤ p - 2`) and `Right` cones (`y₁' ≤ p - 2`) are disjoint for `4 ≤ p ≤ q`. -/
theorem left_right_cone_disjoint {p q y₀ y₁ y₀' y₁' : Nat}
    (_hp : 4 ≤ p) (hq : p ≤ q) (hy1 : y₁ ≤ p - 2) (hy1' : y₁' ≤ p - 2) {e : GridEdge} :
    !(inLeftGapCone y₀ y₁ e && inRightGapCone p q y₀' y₁' e) = true := by
  have _ := hy1; have _ := hy1'; cases e with
  | vert _ _ => simp [inLeftGapCone]
  | horiz x y => simp [inLeftGapCone, inRightGapCone, flipEdge]; omega

/-- Every edge in `inBotGapCone x₀ x₁` (`x₁ ≤ q - 2`, `y ≤ p - 2` when in-grid) is non-special. -/
theorem botGapCone_mem_nonSpecial {p q x₀ x₁ : Nat} (hp : 4 ≤ p) (hq : p ≤ q)
    (hx1 : x₁ ≤ q - 2) {e : GridEdge} (hein : e.inGrid p q = true)
    (hcone : inBotGapCone x₀ x₁ e = true) : e ∈ nonSpecialEdges p q := by
  cases e with
  | horiz _ _ => simp [inBotGapCone] at hcone
  | vert x y =>
    simp only [inBotGapCone, decide_eq_true_eq] at hcone; simp only [GridEdge.inGrid, decide_eq_true_eq] at hein
    exact vert_mem_nonSpecialEdges hp hq (by omega) (by omega) (by omega)

/-- Every edge in `inLeftGapCone y₀ y₁` (`y₁ ≤ p - 2`, `p % 2 = 0`) is non-special. -/
theorem leftGapCone_mem_nonSpecial {p q y₀ y₁ : Nat} (hp : 4 ≤ p) (hq : p ≤ q) (hpe : p % 2 = 0)
    (hy1 : y₁ ≤ p - 2) {e : GridEdge} (hcone : inLeftGapCone y₀ y₁ e = true) :
    e ∈ nonSpecialEdges p q := by
  cases e with
  | vert _ _ => simp [inLeftGapCone] at hcone
  | horiz x y =>
    simp only [inLeftGapCone, decide_eq_true_eq] at hcone
    have h2x : 2 * x + 2 < p := by omega
    exact horiz_mem_nonSpecialEdges hp hq h2x (by omega) (by omega)

/-! ### Section 3.4: Left/Right Non-Emptiness, Left Gap Witness, and Bottom Non-Emptiness -/

private theorem out_vert_parity_prefix {p q : Nat} (hp : 4 ≤ p) (hq : p ≤ q)
    {C : List MaxBiclique} (hL5 : Lemma5Props p q C) :
    ∀ k, (∀ y, y ≤ 2 * k → y ≤ p - 2 → MaxBiclique.c4 0 y ∉ C) →
      2 * k + 1 ≤ p - 2 → MaxBiclique.star 0 (2 * k + 1) ∈ C := by
  intro k
  induction k with
  | zero =>
    intro hno _
    have he : (GridEdge.vert 0 0).inGrid p q = true := by simp [GridEdge.inGrid]; omega
    obtain ⟨b, hb, hbc⟩ := hL5.isProperCover.2.2 (.vert 0 0) he
    rcases mem_C_of_covers_vert hL5.isProperCover he hb hbc with
      ⟨rfl, hnc⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, hge⟩
    · exfalso; simp [isCornerVert] at hnc
    · exact hb
    · exfalso; exact hno 0 (Nat.le_refl 0) (by omega) hb
    · omega
  | succ k ih =>
    intro hno hk
    have hprev := ih (fun y hy hle => hno y (by omega) hle) (by omega)
    have he : (GridEdge.vert 0 (2 * k + 2)).inGrid p q = true := by simp [GridEdge.inGrid]; omega
    obtain ⟨b, hb, hbc⟩ := hL5.isProperCover.2.2 (.vert 0 (2 * k + 2)) he
    rcases mem_C_of_covers_vert hL5.isProperCover he hb hbc with
      ⟨rfl, hnc⟩ | ⟨rfl, hnc⟩ | ⟨rfl, _⟩ | ⟨rfl, hge⟩
    · exfalso
      have hs1 : isBdyStar p q (.star 0 (2 * k + 1)) = true := by
        simp [isBdyStar, MaxBiclique.isK13, isCornerVert]; omega
      have hs2 : isBdyStar p q (.star 0 (2 * k + 2)) = true := by
        simp [isBdyStar, MaxBiclique.isK13, isCornerVert]; omega
      have hbad := hL5.no_adj_bdyStars _ hprev _ hb hs1 hs2 (by simp)
        (.vert 0 (2 * k + 1)) (by simp [isOutEdge, GridEdge.inGrid]; omega)
      have hc1 : (MaxBiclique.star 0 (2 * k + 1)).coversEdge p q (.vert 0 (2 * k + 1)) = true := by
        simp [MaxBiclique.coversEdge, MaxBiclique.inGrid, GridEdge.inGrid, GridEdge.incident,
          GridEdge.endpoints]; omega
      have hc2 : (MaxBiclique.star 0 (2 * k + 2)).coversEdge p q (.vert 0 (2 * k + 1)) = true := by
        simp [MaxBiclique.coversEdge, MaxBiclique.inGrid, GridEdge.inGrid, GridEdge.incident,
          GridEdge.endpoints]; omega
      simp [hc1, hc2] at hbad
    · exact hb
    · exfalso; exact hno (2 * k + 2) (Nat.le_refl _) (by omega) hb
    · omega

/-- Every proper cover satisfying `Lemma5Props p q C` has at least one `true` entry on
`leftSideBits p q C` (so `1 ≤ trueRunCount (leftSideBits p q C)`). -/
theorem true_mem_leftSideBits {p q : Nat} (hp : 4 ≤ p) (hq : p ≤ q) (hpe : p % 2 = 0)
    {C : List MaxBiclique} (hL5 : Lemma5Props p q C) :
    true ∈ leftSideBits p q C := by
  have hring : bdyRingLen p q = 2 * p + 2 * q - 8 := rfl
  by_cases hex : ∃ y, y ≤ p - 2 ∧ MaxBiclique.c4 0 y ∈ C
  · obtain ⟨y, hy, hmem⟩ := hex
    simp only [leftSideBits, bdySlice, List.mem_map, List.mem_range]
    by_cases hy0 : y = 0
    · subst hy0
      refine ⟨p - 2, by omega, ?_⟩
      have hmod : (p + 2 * q - 6 + (p - 2)) % bdyRingLen p q = 0 := by
        rw [show p + 2 * q - 6 + (p - 2) = bdyRingLen p q by rw [hring]; omega, Nat.mod_self]
      rw [hmod]
      simp [bdyBit, show 0 < bdyRingLen p q by rw [hring]; omega,
        bdySquareCoord, show 0 < q - 2 by omega, hmem]
    · refine ⟨p - 2 - y, by omega, ?_⟩
      have hk_lt : p + 2 * q - 6 + (p - 2 - y) < bdyRingLen p q := by rw [hring]; omega
      rw [Nat.mod_eq_of_lt hk_lt]; simp only [bdyBit, hk_lt, true_and, decide_eq_true_eq]
      simp only [bdySquareCoord, show ¬(p + 2 * q - 6 + (p - 2 - y) < q - 2) by omega, ↓reduceIte,
        show ¬(p + 2 * q - 6 + (p - 2 - y) < p + q - 4) by omega,
        show ¬(p + 2 * q - 6 + (p - 2 - y) < p + 2 * q - 6) by omega]
      have hy_eq : p - 2 - (p + 2 * q - 6 + (p - 2 - y) - (p + 2 * q - 6)) = y := by omega
      rw [hy_eq]; exact hmem
  · exfalso
    have hno : ∀ y, y ≤ p - 2 → MaxBiclique.c4 0 y ∉ C := fun y hy hm => hex ⟨y, hy, hm⟩
    have hk_star : MaxBiclique.star 0 (p - 3) ∈ C := by
      have hm : (p - 4) / 2 * 2 + 1 = p - 3 := by omega
      have hst := out_vert_parity_prefix hp hq hL5 ((p - 4) / 2)
        (fun y _ hle => hno y hle) (by omega)
      simpa [show 2 * ((p - 4) / 2) + 1 = p - 3 by omega] using hst
    have he : (GridEdge.vert 0 (p - 2)).inGrid p q = true := by simp [GridEdge.inGrid]; omega
    obtain ⟨b, hb, hbc⟩ := hL5.isProperCover.2.2 (.vert 0 (p - 2)) he
    rcases mem_C_of_covers_vert hL5.isProperCover he hb hbc with
      ⟨rfl, hnc⟩ | ⟨rfl, hnc⟩ | ⟨rfl, _⟩ | ⟨rfl, hge⟩
    · exfalso
      have hs1 : isBdyStar p q (.star 0 (p - 3)) = true := by simp [isBdyStar, MaxBiclique.isK13, isCornerVert]; omega
      have hs2 : isBdyStar p q (.star 0 (p - 2)) = true := by simp [isBdyStar, MaxBiclique.isK13, isCornerVert]; omega
      have hbad := hL5.no_adj_bdyStars _ hk_star _ hb hs1 hs2
        (by simp [MaxBiclique.star.injEq]; omega)
        (.vert 0 (p - 3)) (by simp [isOutEdge, GridEdge.inGrid]; omega)
      have hc1 : (MaxBiclique.star 0 (p - 3)).coversEdge p q (.vert 0 (p - 3)) = true := by
        simp [MaxBiclique.coversEdge, MaxBiclique.inGrid, GridEdge.inGrid, GridEdge.incident,
          GridEdge.endpoints]; omega
      have hc2 : (MaxBiclique.star 0 (p - 2)).coversEdge p q (.vert 0 (p - 3)) = true := by
        simp [MaxBiclique.coversEdge, MaxBiclique.inGrid, GridEdge.inGrid, GridEdge.incident,
          GridEdge.endpoints]; omega
      simp [hc1, hc2] at hbad
    · exfalso; simp [isCornerVert] at hnc; omega
    · exact hno (p - 2) (Nat.le_refl _) hb
    · omega

/-- Every proper cover satisfying `Lemma5Props` has `1 ≤ trueRunCount (leftSideBits p q C)`. -/
theorem trueRunCount_left_pos {p q : Nat} (hp : 4 ≤ p) (hq : p ≤ q) (hpe : p % 2 = 0)
    {C : List MaxBiclique} (hL5 : Lemma5Props p q C) :
    1 ≤ trueRunCount (leftSideBits p q C) :=
  trueRunCount_pos_of_mem_true (true_mem_leftSideBits hp hq hpe hL5)

/-- Every proper cover satisfying `Lemma5Props` has `1 ≤ trueRunCount (rightSideBits p q C)`. -/
theorem trueRunCount_right_pos {p q : Nat} (hp : 4 ≤ p) (hq : p ≤ q) (hpe : p % 2 = 0)
    {C : List MaxBiclique} (hL5 : Lemma5Props p q C) :
    1 ≤ trueRunCount (rightSideBits p q C) := by
  have hIn := isProperMaxCover_all_inGrid hL5.isProperCover; rw [← leftSideBits_flip hp hq hIn]
  exact trueRunCount_left_pos hp hq hpe (lemma5Props_flip hL5)

private theorem bdyStar_disjoint_out {p q : Nat} {C : List MaxBiclique}
    (hL5 : Lemma5Props p q C) {x1 y1 x2 y2 : Nat}
    (hb1 : MaxBiclique.star x1 y1 ∈ C) (hb2 : MaxBiclique.star x2 y2 ∈ C)
    (hne : (x1, y1) ≠ (x2, y2)) (hs1 : isBdyStar p q (.star x1 y1) = true)
    (hs2 : isBdyStar p q (.star x2 y2) = true) (e : GridEdge)
    (heo : isOutEdge p q e = true)
    (hc1 : (MaxBiclique.star x1 y1).coversEdge p q e = true)
    (hc2 : (MaxBiclique.star x2 y2).coversEdge p q e = true) : False := by
  have hne' : MaxBiclique.star x1 y1 ≠ MaxBiclique.star x2 y2 := by intro h; exact hne (by cases h; rfl)
  have hbad := hL5.no_adj_bdyStars _ hb1 _ hb2 hs1 hs2 hne' e heo; simp [hc1, hc2] at hbad

private theorem bdyStar_c4_disjoint_out {p q : Nat} {C : List MaxBiclique}
    (hL5 : Lemma5Props p q C) {sx sy cx cy : Nat}
    (hb1 : MaxBiclique.star sx sy ∈ C) (hb2 : MaxBiclique.c4 cx cy ∈ C)
    (hs : isBdyStar p q (.star sx sy) = true) (hc : isBdy4Cycle p q (.c4 cx cy) = true)
    (e : GridEdge) (heo : isOutEdge p q e = true)
    (hc1 : (MaxBiclique.star sx sy).coversEdge p q e = true)
    (hc2 : (MaxBiclique.c4 cx cy).coversEdge p q e = true) : False := by
  have hbad := hL5.no_bdyStar_c4_out_overlap _ hb1 _ hb2 hs hc e heo; simp [hc1, hc2] at hbad

private theorem not_mem_of_special_cover {p q : Nat} (hp : 2 ≤ p) (hq : p ≤ q) (hpe : p % 2 = 0)
    {C : List MaxBiclique} (hC : IsProperMaxCover p q C) (hlen : C.length = p * q / 2 - 1)
    {e : GridEdge} (he : e ∈ specialEdges p q) {b₁ : MaxBiclique} (hb1 : b₁ ∈ C)
    (hc1 : b₁.coversEdge p q e = true) (b₂ : MaxBiclique) (hne : b₁ ≠ b₂)
    (hc2 : b₂.coversEdge p q e = true) : b₂ ∉ C := fun hb2 =>
  hne (unique_cover_on_special hp hq hpe hC hlen e he b₁ hb1 b₂ hb2 hc1 hc2)

private theorem vert_mem_specialEdges {p q x y : Nat} (_hp : 4 ≤ p) (_hq : p ≤ q)
    (hx1 : 1 ≤ x) (_hx2 : x ≤ q - 2) (hy1 : x ≤ y) (hy2 : y + 1 ≤ p - 1 - x)
    (h2x : 2 * x + 2 < p) :
    GridEdge.vert x y ∈ specialEdges p q := by
  rw [mem_specialEdges_iff]
  have hein : (GridEdge.vert x y).inGrid p q = true := by simp only [GridEdge.inGrid, decide_eq_true_eq]; omega
  simp [inSpecialEdges, hein, GridEdge.endpoints, GridEdge.isHoriz, layerOf]
  have h1 : min x (min (q - 1 - x) (min y (p - 1 - y))) = x := by omega
  have h2 : min x (min (q - 1 - x) (min (y + 1) (p - 1 - (y + 1)))) = x := by omega
  rw [h1, h2]; exact ⟨rfl, h2x⟩

private theorem star_covers_horiz_l {p q x y : Nat} (hx : x + 1 < q) (hy : y < p) :
    (MaxBiclique.star x y).coversEdge p q (.horiz x y) = true := by
  simp [MaxBiclique.coversEdge, MaxBiclique.inGrid, GridEdge.inGrid, GridEdge.incident,
    GridEdge.endpoints]; omega

private theorem star_covers_horiz_r {p q x y : Nat} (hx : x + 1 < q) (hy : y < p) :
    (MaxBiclique.star (x + 1) y).coversEdge p q (.horiz x y) = true := by
  simp [MaxBiclique.coversEdge, MaxBiclique.inGrid, GridEdge.inGrid, GridEdge.incident,
    GridEdge.endpoints]; omega

private theorem star_covers_vert_b {p q x y : Nat} (hx : x < q) (hy : y + 1 < p) :
    (MaxBiclique.star x y).coversEdge p q (.vert x y) = true := by
  simp [MaxBiclique.coversEdge, MaxBiclique.inGrid, GridEdge.inGrid, GridEdge.incident,
    GridEdge.endpoints]; omega

private theorem star_covers_vert_t {p q x y : Nat} (hx : x < q) (hy : y + 1 < p) :
    (MaxBiclique.star x (y + 1)).coversEdge p q (.vert x y) = true := by
  simp [MaxBiclique.coversEdge, MaxBiclique.inGrid, GridEdge.inGrid, GridEdge.incident,
    GridEdge.endpoints]; omega

private theorem c4_covers_horiz_b {p q cx cy : Nat} (hx : cx + 1 < q) (hy : cy + 1 < p) :
    (MaxBiclique.c4 cx cy).coversEdge p q (.horiz cx cy) = true := by
  simp [MaxBiclique.coversEdge, MaxBiclique.inGrid, GridEdge.inGrid]; omega

private theorem c4_covers_horiz_t {p q cx cy : Nat} (hx : cx + 1 < q) (hy : cy + 1 < p) :
    (MaxBiclique.c4 cx cy).coversEdge p q (.horiz cx (cy + 1)) = true := by
  simp [MaxBiclique.coversEdge, MaxBiclique.inGrid, GridEdge.inGrid]; omega

private theorem c4_covers_vert_l {p q cx cy : Nat} (hx : cx + 1 < q) (hy : cy + 1 < p) :
    (MaxBiclique.c4 cx cy).coversEdge p q (.vert cx cy) = true := by
  simp [MaxBiclique.coversEdge, MaxBiclique.inGrid, GridEdge.inGrid]; omega

private theorem c4_covers_vert_r {p q cx cy : Nat} (hx : cx + 1 < q) (hy : cy + 1 < p) :
    (MaxBiclique.c4 cx cy).coversEdge p q (.vert (cx + 1) cy) = true := by
  simp [MaxBiclique.coversEdge, MaxBiclique.inGrid, GridEdge.inGrid]; omega

private theorem star_cov_h {p q : Nat} (hx hy sx sy : Nat) (hxq : hx + 1 < q) (hyp : hy < p)
    (hsx : sx = hx ∨ sx = hx + 1) (hsy : sy = hy) :
    (MaxBiclique.star sx sy).coversEdge p q (.horiz hx hy) = true := by
  subst hsy; rcases hsx with rfl | rfl
  · exact star_covers_horiz_l hxq hyp
  · exact star_covers_horiz_r hxq hyp

private theorem star_cov_v {p q : Nat} (vx vy sx sy : Nat) (vxq : vx < q) (vyp : vy + 1 < p)
    (hsx : sx = vx) (hsy : sy = vy ∨ sy = vy + 1) :
    (MaxBiclique.star sx sy).coversEdge p q (.vert vx vy) = true := by
  subst hsx; rcases hsy with rfl | rfl
  · exact star_covers_vert_b vxq vyp
  · exact star_covers_vert_t vxq vyp

private theorem c4_cov_h {p q : Nat} (hx hy cx cy : Nat) (hxq : hx + 1 < q) (cyp : cy + 1 < p)
    (hcx : cx = hx) (hcy : cy = hy ∨ cy + 1 = hy) :
    (MaxBiclique.c4 cx cy).coversEdge p q (.horiz hx hy) = true := by
  subst hcx; rcases hcy with rfl | rfl
  · exact c4_covers_horiz_b hxq cyp
  · exact c4_covers_horiz_t hxq cyp

private theorem c4_cov_v {p q : Nat} (vx vy cx cy : Nat) (cxq : cx + 1 < q) (vyp : vy + 1 < p)
    (hcx : cx = vx ∨ cx + 1 = vx) (hcy : cy = vy) :
    (MaxBiclique.c4 cx cy).coversEdge p q (.vert vx vy) = true := by
  subst hcy; rcases hcx with rfl | rfl
  · exact c4_covers_vert_l cxq vyp
  · exact c4_covers_vert_r cxq vyp

private theorem sp_vert {p q : Nat} (x y : Nat) (hp : 4 ≤ p) (hq : p ≤ q)
    (hx1 : 1 ≤ x) (hx2 : x ≤ q - 2) (hy1 : x ≤ y) (hy2 : y + 1 ≤ p - 1 - x)
    (h2x : 2 * x + 2 < p) : GridEdge.vert x y ∈ specialEdges p q :=
  vert_mem_specialEdges hp hq hx1 hx2 hy1 hy2 h2x

private theorem sp_horiz {p q : Nat} (x y : Nat) (hp : 4 ≤ p) (hq : p ≤ q)
    (hy1 : 1 ≤ y) (hy2 : y ≤ p - 2) (hx1 : min y (p - 1 - y) ≤ x)
    (hx2 : x + 1 ≤ q - 1 - min y (p - 1 - y)) : GridEdge.horiz x y ∈ specialEdges p q :=
  horiz_mem_specialEdges hp hq hy1 hy2 hx1 hx2

/-- Filtering a duplicate-free list preserves `Nodup`. -/
theorem nodup_filter_list {α : Type} (p : α → Bool) :
    ∀ {l : List α}, l.Nodup → (l.filter p).Nodup
  | [], h => h
  | a :: t, h => by
    have ht := List.nodup_cons.mp h; cases hp : p a
    · simp only [List.filter]; rw [hp]; exact nodup_filter_list p ht.2
    · simp only [List.filter]; rw [hp]
      exact List.nodup_cons.mpr ⟨fun hm => ht.1 (List.mem_filter.mp hm).1, nodup_filter_list p ht.2⟩

private theorem star_forbids_c4_out_v {p q : Nat} {C : List MaxBiclique} (hL5 : Lemma5Props p q C)
    {sx sy cx cy vx vy : Nat} (hm1 : MaxBiclique.star sx sy ∈ C) (hm2 : MaxBiclique.c4 cx cy ∈ C)
    (hs : isBdyStar p q (.star sx sy) = true) (hc : isBdy4Cycle p q (.c4 cx cy) = true)
    (ho : isOutEdge p q (.vert vx vy) = true) (vxq : vx < q) (vyp : vy + 1 < p)
    (cxq : cx + 1 < q) (hsx : sx = vx) (hsy : sy = vy ∨ sy = vy + 1)
    (hcx : cx = vx ∨ cx + 1 = vx) (hcy : cy = vy) : False :=
  bdyStar_c4_disjoint_out hL5 hm1 hm2 hs hc (.vert vx vy) ho
    (star_cov_v vx vy sx sy vxq vyp hsx hsy) (c4_cov_v vx vy cx cy cxq vyp hcx hcy)

private theorem star_forbids_c4_out_h {p q : Nat} {C : List MaxBiclique} (hL5 : Lemma5Props p q C)
    {sx sy cx cy hx hy : Nat} (hm1 : MaxBiclique.star sx sy ∈ C) (hm2 : MaxBiclique.c4 cx cy ∈ C)
    (hs : isBdyStar p q (.star sx sy) = true) (hc : isBdy4Cycle p q (.c4 cx cy) = true)
    (ho : isOutEdge p q (.horiz hx hy) = true) (hxq : hx + 1 < q) (hyp : hy < p)
    (cyp : cy + 1 < p) (hsx : sx = hx ∨ sx = hx + 1) (hsy : sy = hy)
    (hcx : cx = hx) (hcy : cy = hy ∨ cy + 1 = hy) : False :=
  bdyStar_c4_disjoint_out hL5 hm1 hm2 hs hc (.horiz hx hy) ho
    (star_cov_h hx hy sx sy hxq hyp hsx hsy) (c4_cov_h hx hy cx cy hxq cyp hcx hcy)

private theorem leftGap_base_stars {p q y₀ y₁ : Nat} (hp : 4 ≤ p) (hq : p ≤ q)
    {C : List MaxBiclique} (hL5 : Lemma5Props p q C)
    (hy0 : MaxBiclique.c4 0 y₀ ∈ C) (hy1 : MaxBiclique.c4 0 y₁ ∈ C)
    (hgap : y₀ + 1 < y₁) (hy1_le : y₁ ≤ p - 2)
    (hno : ∀ y, y₀ < y → y < y₁ → MaxBiclique.c4 0 y ∉ C) :
    (y₁ - y₀ - 1) % 2 = 0 ∧
      (∀ j, 2 * j < y₁ - y₀ - 1 → MaxBiclique.star 0 (y₀ + 2 * j + 2) ∈ C) ∧
      (∀ j, 2 * j ≤ y₁ - y₀ - 1 → MaxBiclique.star 0 (y₀ + 2 * j + 1) ∉ C) := by
  have hforb0 : MaxBiclique.star 0 (y₀ + 1) ∉ C := fun hm =>
    star_forbids_c4_out_v hL5 hm hy0
      (by simp [isBdyStar, MaxBiclique.isK13, isCornerVert]; omega)
      (by simp [isBdy4Cycle, MaxBiclique.inGrid]; omega)
      (by simp [isOutEdge, GridEdge.inGrid]; omega)
      (by omega) (by omega) (by omega) rfl (by omega) (by omega) rfl
  have hforb1 : MaxBiclique.star 0 y₁ ∉ C := fun hm =>
    star_forbids_c4_out_v hL5 hm hy1
      (by simp [isBdyStar, MaxBiclique.isK13, isCornerVert]; omega)
      (by simp [isBdy4Cycle, MaxBiclique.inGrid]; omega)
      (by simp [isOutEdge, GridEdge.inGrid]; omega)
      (by omega) (by omega) (by omega) rfl (by omega) (by omega) rfl
  have hforb_succ : ∀ y, 1 ≤ y → MaxBiclique.star 0 y ∈ C → MaxBiclique.star 0 (y + 1) ∉ C := by
    intro y hy1_pos hm1 hm2
    by_cases hcor : y + 1 < p - 1
    · exact bdyStar_disjoint_out hL5 hm1 hm2 (by simp)
        (by simp [isBdyStar, MaxBiclique.isK13, isCornerVert]; omega)
        (by simp [isBdyStar, MaxBiclique.isK13, isCornerVert]; omega) (.vert 0 y)
        (by simp [isOutEdge, GridEdge.inGrid]; omega)
        (star_covers_vert_b (by omega) (by omega)) (star_covers_vert_t (by omega) (by omega))
    · have hpr := hL5.isProperCover.2.1 _ hm2
      simp [MaxBiclique.isProper, isCornerVert] at hpr; omega
  have hstep : ∀ j, 2 * j < y₁ - y₀ - 1 →
      MaxBiclique.star 0 (y₀ + 2 * j + 1) ∉ C ∧
        MaxBiclique.star 0 (y₀ + 2 * j + 2) ∈ C ∧
        MaxBiclique.star 0 (y₀ + 2 * j + 3) ∉ C := by
    intro j
    have hstep_from : ∀ y, y₀ < y → y < y₁ → MaxBiclique.star 0 y ∉ C →
        MaxBiclique.star 0 (y + 1) ∈ C ∧ MaxBiclique.star 0 (y + 2) ∉ C := by
      intro y hy_lo hy_hi hnf
      have he : (GridEdge.vert 0 y).inGrid p q = true := by simp [GridEdge.inGrid]; omega
      have hst : MaxBiclique.star 0 (y + 1) ∈ C := by
        obtain ⟨b, hb, hbc⟩ := hL5.isProperCover.2.2 (.vert 0 y) he
        rcases mem_C_of_covers_vert hL5.isProperCover he hb hbc with
          ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
        · exact False.elim (hnf hb)
        · exact hb
        · exact False.elim (hno y hy_lo hy_hi hb)
        · omega
      exact ⟨hst, hforb_succ (y + 1) (by omega) hst⟩
    induction j with
    | zero => intro _; have hs := hstep_from (y₀ + 1) (by omega) (by omega) hforb0; exact ⟨hforb0, hs⟩
    | succ j ih =>
      intro hj; have ih' := ih (by omega); have hs := hstep_from (y₀ + 2 * j + 3) (by omega) (by omega) ih'.2.2
      exact ⟨by simpa [Nat.mul_add, Nat.add_assoc] using ih'.2.2,
        by simpa [Nat.mul_add, Nat.add_assoc] using hs.1,
        by simpa [Nat.mul_add, Nat.add_assoc] using hs.2⟩
  have heven : (y₁ - y₀ - 1) % 2 = 0 := by
    by_cases hev : (y₁ - y₀ - 1) % 2 = 0
    · exact hev
    · exfalso
      obtain ⟨m, hm⟩ : ∃ m, y₁ - y₀ - 1 = 2 * m + 1 := ⟨(y₁ - y₀ - 1) / 2, by omega⟩
      exact star_forbids_c4_out_v hL5 (hstep m (by omega)).2.1 hy1
        (by simp [isBdyStar, MaxBiclique.isK13, isCornerVert]; omega)
        (by simp [isBdy4Cycle, MaxBiclique.inGrid]; omega)
        (by simp [isOutEdge, GridEdge.inGrid]; omega)
        (by omega) (by omega) (by omega) rfl (by omega) (by omega) rfl
  refine ⟨heven, fun j hj => (hstep j hj).2.1, fun j hj => ?_⟩
  by_cases hlt : 2 * j < y₁ - y₀ - 1
  · exact (hstep j hlt).1
  · rw [show y₀ + 2 * j + 1 = y₁ by omega]; exact hforb1

private def LeftGapWProp (p q y₀ y₁ : Nat) (C : List MaxBiclique) (x y : Nat) : Prop :=
  GridEdge.horiz x y ∈ nonSpecialEdges p q ∧ inLeftGapCone y₀ y₁ (.horiz x y) = true ∧
    1 ≤ extraMult p q C (.horiz x y)

/-- Any internal gap `(y₀, y₁)` on `leftSideBits p q C` has a horizontal non-special edge in
`inLeftGapCone y₀ y₁` with `1 ≤ extraMult p q C e`. -/
theorem leftGap_extraMult_horiz {p q : Nat} (hp : 4 ≤ p) (hq : p ≤ q) (hpe : p % 2 = 0)
    {C : List MaxBiclique} (hC : IsProperMaxCover p q C) (hlen : C.length = p * q / 2 - 1)
    (hL5 : Lemma5Props p q C) {y₀ y₁ : Nat} (hy1_le : y₁ ≤ p - 2) (hgap : y₀ + 1 < y₁)
    (hy0 : MaxBiclique.c4 0 y₀ ∈ C) (hy1 : MaxBiclique.c4 0 y₁ ∈ C)
    (hno : ∀ y, y₀ < y → y < y₁ → MaxBiclique.c4 0 y ∉ C) :
    ∃ e, e ∈ nonSpecialEdges p q ∧ inLeftGapCone y₀ y₁ e = true ∧
      e.isHoriz = true ∧ 1 ≤ extraMult p q C e := by
  obtain ⟨heven, hbase, hforb⟩ := leftGap_base_stars hp hq hL5 hy0 hy1 hgap hy1_le hno
  obtain ⟨s, h2s⟩ : ∃ s, y₁ - y₀ - 1 = 2 * s := ⟨(y₁ - y₀ - 1) / 2, by omega⟩
  have hs_pos : 1 ≤ s := by omega
  have h2s_lt : 2 * s + 2 < p := by omega
  have hstars : ∀ r, r < s → ∀ j, j < s - r → MaxBiclique.star r (y₀ + r + 2 + 2 * j) ∈ C := by
    intro r
    induction r with
    | zero =>
      intro _ j hj; have h0 := hbase j (by omega)
      rwa [show y₀ + 0 + 2 + 2 * j = y₀ + 2 * j + 2 by omega]
    | succ r ih =>
      intro hr j hj; have ih_r := ih (by omega); have hs1 := ih_r j (by omega); have hs2 := ih_r (j + 1) (by omega)
      have he_h : (GridEdge.horiz r (y₀ + r + 3 + 2 * j)).inGrid p q = true := by simp [GridEdge.inGrid]; omega
      obtain ⟨b, hb, hbc⟩ := hC.2.2 (.horiz r (y₀ + r + 3 + 2 * j)) he_h
      rcases mem_C_of_covers_horiz hC he_h hb hbc with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
      · if hr0 : r = 0 then subst hr0; exact False.elim (hforb (j + 1) (by omega)
            (by rwa [show y₀ + 2 * (j + 1) + 1 = y₀ + 0 + 3 + 2 * j by omega]))
        else exact False.elim (not_mem_of_special_cover (by omega) hq hpe hC hlen
          (sp_vert r (y₀ + r + 2 + 2 * j) hp hq (by omega) (by omega) (by omega) (by omega) (by omega))
          hs1 (star_cov_v r (y₀ + r + 2 + 2 * j) _ _ (by omega) (by omega) rfl (by omega)) _
          (by intro h; injection h with _ h'; omega)
          (star_cov_v r (y₀ + r + 2 + 2 * j) _ _ (by omega) (by omega) rfl (by omega)) hb)
      · rwa [show y₀ + (r + 1) + 2 + 2 * j = y₀ + r + 3 + 2 * j by omega]
      · if hr0 : r = 0 then subst hr0; exact False.elim (hno (y₀ + 0 + 3 + 2 * j) (by omega) (by omega) hb)
        else exact False.elim (not_mem_of_special_cover (by omega) hq hpe hC hlen
          (sp_vert r (y₀ + r + 3 + 2 * j) hp hq (by omega) (by omega) (by omega) (by omega) (by omega))
          hs2 (star_cov_v r (y₀ + r + 3 + 2 * j) _ _ (by omega) (by omega) rfl (by omega)) _ (by simp)
          (c4_cov_v r (y₀ + r + 3 + 2 * j) _ _ (by omega) (by omega) (by omega) rfl) hb)
      · rw [show y₀ + r + 3 + 2 * j - 1 = y₀ + r + 2 + 2 * j by omega] at hb
        if hr0 : r = 0 then subst hr0; exact False.elim (hno (y₀ + 0 + 2 + 2 * j) (by omega) (by omega) hb)
        else exact False.elim (not_mem_of_special_cover (by omega) hq hpe hC hlen
          (sp_vert r (y₀ + r + 2 + 2 * j) hp hq (by omega) (by omega) (by omega) (by omega) (by omega))
          hs1 (star_cov_v r (y₀ + r + 2 + 2 * j) _ _ (by omega) (by omega) rfl (by omega)) _ (by simp)
          (c4_cov_v r (y₀ + r + 2 + 2 * j) _ _ (by omega) (by omega) (by omega) rfl) hb)
  have hw_mk : ∀ x y b₁ b₂, b₁ ∈ C → b₂ ∈ C → b₁ ≠ b₂ →
      b₁.coversEdge p q (.horiz x y) = true → b₂.coversEdge p q (.horiz x y) = true →
      2 * x + 2 < p → y₀ + x + 1 ≤ y → y + x ≤ y₁ →
      (x = 0 → MaxBiclique.c4 0 (y - 1) ∉ C ∨ MaxBiclique.c4 0 y ∉ C) →
      1 ≤ y → LeftGapWProp p q y₀ y₁ C x y := by
    intro x y b₁ b₂ hb1 hb2 hne hc1 hc2 hx2 hlo hhi hnol hy1_ge
    refine ⟨horiz_mem_nonSpecialEdges hp hq hx2 (by omega) (by omega), by simp [inLeftGapCone]; omega, ?_⟩
    apply one_le_extraMult_of_two hC.1 _ hb1 hb2 hne hc1 hc2; cases hact : isActiveLinkEdge p q C (.horiz x y) with
    | false => rfl
    | true =>
      obtain ⟨hx0q, _, _, ha1, ha2⟩ := isActiveLinkEdge_horiz_imp hp hq hact; rcases hx0q with rfl | hxq
      · exact False.elim ((hnol rfl).elim (fun h => h ha1) (fun h => h ha2))
      · omega
  have hslopes : ∀ j, j < s → (∃ x y, LeftGapWProp p q y₀ y₁ C x y) ∨
      (MaxBiclique.c4 j (y₀ + j) ∈ C ∧ MaxBiclique.c4 j (y₁ - j) ∈ C) := by
    intro j; induction j with
    | zero => intro _; exact Or.inr ⟨hy0, by simpa using hy1⟩
    | succ j ih =>
      intro hj; rcases ih (by omega) with hw | ⟨hcL, hcT⟩
      · exact Or.inl hw
      · clear ih
        have hno_j : ∀ yv, y₀ + j + 1 ≤ yv → yv ≤ y₁ - j - 1 → MaxBiclique.c4 j yv ∉ C := by
          intro yv hv1 hv2 hm; by_cases hj0 : j = 0
          · subst hj0; exact hno yv (by omega) (by omega) hm
          · obtain ⟨k, hyeq⟩ : ∃ k, yv = y₀ + j + 2 + 2 * k ∨ yv + 1 = y₀ + j + 2 + 2 * k :=
              if hpar : (yv - (y₀ + j)) % 2 = 0 then ⟨(yv - (y₀ + j + 2)) / 2, Or.inl (by omega)⟩
              else ⟨(yv - (y₀ + j + 1)) / 2, Or.inr (by omega)⟩
            exact not_mem_of_special_cover (by omega) hq hpe hC hlen
              (sp_vert j yv hp hq (by omega) (by omega) (by omega) (by omega) (by omega))
              (hstars j (by omega) k (by omega)) (star_cov_v j yv _ _ (by omega) (by omega) rfl
                (hyeq.elim (fun h => Or.inl h.symm) (fun h => Or.inr h.symm)))
              _ (by simp) (c4_cov_v j yv _ _ (by omega) (by omega) (by omega) rfl) hm
        have he1 : (GridEdge.vert (j + 1) (y₀ + j + 1)).inGrid p q = true := by simp [GridEdge.inGrid]; omega
        obtain ⟨b1, hb1, hbc1⟩ := hC.2.2 (.vert (j + 1) (y₀ + j + 1)) he1
        have step1 : (∃ x y, LeftGapWProp p q y₀ y₁ C x y) ∨ MaxBiclique.c4 (j + 1) (y₀ + j + 1) ∈ C := by
          rcases mem_C_of_covers_vert hC he1 hb1 hbc1 with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
          · exact Or.inl ⟨j, y₀ + j + 1, hw_mk j (y₀ + j + 1) _ _ hcL hb1 (by simp)
              (c4_cov_h j (y₀ + j + 1) _ _ (by omega) (by omega) rfl (by omega))
              (star_cov_h j (y₀ + j + 1) _ _ (by omega) (by omega) (by omega) rfl) (by omega) (by omega) (by omega)
              (fun hj0 => Or.inr (by subst hj0; exact hno (y₀ + 1) (by omega) (by omega))) (by omega)⟩
          · exact False.elim (not_mem_of_special_cover (by omega) hq hpe hC hlen
              (sp_vert (j + 1) (y₀ + j + 2) hp hq (by omega) (by omega) (by omega) (by omega) (by omega))
              (hstars (j + 1) hj 0 (by omega))
              (star_cov_v (j + 1) (y₀ + j + 2) _ _ (by omega) (by omega) rfl (by omega))
              (.star (j + 1) (y₀ + j + 2)) (by intro h; injection h with _ h'; omega)
              (star_cov_v (j + 1) (y₀ + j + 2) _ _ (by omega) (by omega) rfl (by omega)) hb1)
          · exact Or.inr hb1
          · rw [show j + 1 - 1 = j by omega] at hb1; exact False.elim (hno_j (y₀ + j + 1) (by omega) (by omega) hb1)
        rcases step1 with hw | hcL1
        · exact Or.inl hw
        · have he2 : (GridEdge.vert (j + 1) (y₁ - j - 1)).inGrid p q = true := by simp [GridEdge.inGrid]; omega
          obtain ⟨b2, hb2, hbc2⟩ := hC.2.2 (.vert (j + 1) (y₁ - j - 1)) he2
          rcases mem_C_of_covers_vert hC he2 hb2 hbc2 with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
          · exact False.elim (not_mem_of_special_cover (by omega) hq hpe hC hlen
              (sp_vert (j + 1) (y₁ - j - 2) hp hq (by omega) (by omega) (by omega) (by omega) (by omega))
              (hstars (j + 1) hj (s - j - 2) (by omega))
              (star_cov_v (j + 1) (y₁ - j - 2) _ _ (by omega) (by omega) rfl (by omega))
              (.star (j + 1) (y₁ - j - 1)) (by intro h; injection h with _ h'; omega)
              (star_cov_v (j + 1) (y₁ - j - 2) _ _ (by omega) (by omega) rfl (by omega)) hb2)
          · have hb2' : MaxBiclique.star (j + 1) (y₁ - j) ∈ C := by
              rw [show y₁ - j = (y₁ - j - 1) + 1 by omega]; exact hb2
            exact Or.inl ⟨j, y₁ - j, hw_mk j (y₁ - j) _ _ hcT hb2' (by simp)
              (c4_cov_h j (y₁ - j) _ _ (by omega) (by omega) rfl (by omega))
              (star_cov_h j (y₁ - j) _ _ (by omega) (by omega) (by omega) rfl) (by omega) (by omega) (by omega)
              (fun hj0 => Or.inl (by subst hj0; exact hno (y₁ - 1) (by omega) (by omega))) (by omega)⟩
          · exact Or.inr ⟨hcL1, by rw [show y₁ - (j + 1) = y₁ - j - 1 by omega]; exact hb2⟩
          · rw [show j + 1 - 1 = j by omega] at hb2; exact False.elim (hno_j (y₁ - j - 1) (by omega) (by omega) hb2)
  have ret : ∀ {x y}, LeftGapWProp p q y₀ y₁ C x y →
      ∃ e ∈ nonSpecialEdges p q, inLeftGapCone y₀ y₁ e = true ∧ e.isHoriz = true ∧ 1 ≤ extraMult p q C e :=
    fun h => ⟨_, h.1, h.2.1, rfl, h.2.2⟩
  rcases hslopes (s - 1) (by omega) with ⟨x, y, hw⟩ | ⟨hcL, hcT⟩
  · exact ret hw
  · have hst := hstars (s - 1) (by omega) 0 (by omega)
    rw [show y₀ + (s - 1) + 2 + 2 * 0 = y₀ + s + 1 by omega] at hst
    have hno_s : ∀ yv, yv = y₀ + s ∨ yv = y₀ + s + 1 → MaxBiclique.c4 (s - 1) yv ∉ C := fun yv hyv hm =>
      if hs1 : s = 1 then by subst hs1; rcases hyv with rfl | rfl <;> exact hno _ (by omega) (by omega) hm
      else not_mem_of_special_cover (by omega) hq hpe hC hlen
        (sp_vert (s - 1) yv hp hq (by omega) (by omega) (by omega) (by omega) (by omega))
        hst (star_cov_v (s - 1) yv _ _ (by omega) (by omega) rfl (by omega)) _ (by simp)
        (c4_cov_v (s - 1) yv _ _ (by omega) (by omega) (by omega) rfl) hm
    have he1 : (GridEdge.vert s (y₀ + s)).inGrid p q = true := by simp [GridEdge.inGrid]; omega
    obtain ⟨b1, hb1, hbc1⟩ := hC.2.2 (.vert s (y₀ + s)) he1
    rcases mem_C_of_covers_vert hC he1 hb1 hbc1 with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
    · exact ret (hw_mk (s - 1) (y₀ + s) _ _ hcL hb1 (by simp)
        (c4_cov_h (s - 1) (y₀ + s) _ _ (by omega) (by omega) rfl (by omega))
        (star_cov_h (s - 1) (y₀ + s) _ _ (by omega) (by omega) (by omega) rfl) (by omega) (by omega) (by omega)
        (fun _ => Or.inr (hno (y₀ + s) (by omega) (by omega))) (by omega))
    · exact ret (hw_mk (s - 1) (y₀ + s + 1) _ _ hst hb1 (by intro h; injection h with h'; omega)
        (star_cov_h (s - 1) (y₀ + s + 1) _ _ (by omega) (by omega) (by omega) rfl)
        (star_cov_h (s - 1) (y₀ + s + 1) _ _ (by omega) (by omega) (by omega) rfl) (by omega) (by omega) (by omega)
        (fun _ => Or.inl (hno (y₀ + s + 1 - 1) (by omega) (by omega))) (by omega))
    · have he2 : (GridEdge.vert s (y₀ + s + 1)).inGrid p q = true := by simp [GridEdge.inGrid]; omega
      obtain ⟨b2, hb2, hbc2⟩ := hC.2.2 (.vert s (y₀ + s + 1)) he2
      rcases mem_C_of_covers_vert hC he2 hb2 hbc2 with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
      · exact ret (hw_mk (s - 1) (y₀ + s + 1) _ _ hst hb2 (by intro h; injection h with h'; omega)
          (star_cov_h (s - 1) (y₀ + s + 1) _ _ (by omega) (by omega) (by omega) rfl)
          (star_cov_h (s - 1) (y₀ + s + 1) _ _ (by omega) (by omega) (by omega) rfl) (by omega) (by omega) (by omega)
          (fun _ => Or.inl (hno (y₀ + s + 1 - 1) (by omega) (by omega))) (by omega))
      · have hb2' : MaxBiclique.star s (y₀ + s + 2) ∈ C := by rw [show y₀ + s + 2 = y₀ + s + 1 + 1 by omega]; exact hb2
        exact ret (hw_mk (s - 1) (y₀ + s + 2) _ _ hcT hb2' (by simp)
          (c4_cov_h (s - 1) (y₀ + s + 2) _ _ (by omega) (by omega) rfl (by omega))
          (star_cov_h (s - 1) (y₀ + s + 2) _ _ (by omega) (by omega) (by omega) rfl) (by omega) (by omega) (by omega)
          (fun _ => Or.inl (hno (y₀ + s + 2 - 1) (by omega) (by omega))) (by omega))
      · exact ret (hw_mk s (y₀ + s + 1) _ _ hb1 hb2 (by intro h; injection h with _ h'; omega)
          (c4_cov_h s (y₀ + s + 1) _ _ (by omega) (by omega) rfl (by omega))
          (c4_cov_h s (y₀ + s + 1) _ _ (by omega) (by omega) rfl (by omega))
          (by omega) (by omega) (by omega) (fun _ => by exfalso; omega) (by omega))
      · exact False.elim (hno_s (y₀ + s + 1) (Or.inr rfl) hb2)
    · exact False.elim (hno_s (y₀ + s) (Or.inl rfl) hb1)

/-- Horizontal non-special witness helper on internal gaps `(y₀, y₁)` extracted directly from
`internalGaps (leftSideBits p q C)`. -/
theorem leftSideBits_gap_witness {p q : Nat} (hp : 4 ≤ p) (hq : p ≤ q) (hpe : p % 2 = 0)
    {C : List MaxBiclique} (hC : IsProperMaxCover p q C) (hlen : C.length = p * q / 2 - 1)
    (hL5 : Lemma5Props p q C) {g : Nat × Nat} (hg : g ∈ internalGaps (leftSideBits p q C)) :
    ∃ e, e ∈ nonSpecialEdges p q ∧
      inLeftGapCone (p - 2 - g.2) (p - 2 - g.1) e = true ∧
      e.isHoriz = true ∧ 1 ≤ extraMult p q C e := by
  have hring : bdyRingLen p q = 2 * p + 2 * q - 8 := rfl
  obtain ⟨h12, h2len, ⟨h1lt, h1t⟩, ⟨h2lt, h2t⟩, hmid⟩ := internalGaps_spec hg
  have hlen_l : (leftSideBits p q C).length = p - 1 := by simp [leftSideBits, bdySlice]
  rw [hlen_l] at h2len
  have hget : ∀ i (hi : i < p - 1),
      (leftSideBits p q C)[i]'(by rw [hlen_l]; exact hi) = true ↔
        MaxBiclique.c4 0 (p - 2 - i) ∈ C := by
    intro i hi; simp only [leftSideBits, bdySlice, List.getElem_map, List.getElem_range]
    by_cases him : i = p - 2
    · subst him
      have hmod : (p + 2 * q - 6 + (p - 2)) % bdyRingLen p q = 0 := by
        rw [show p + 2 * q - 6 + (p - 2) = bdyRingLen p q by rw [hring]; omega, Nat.mod_self]
      rw [hmod]
      simp [bdyBit, show 0 < bdyRingLen p q by rw [hring]; omega,
        bdySquareCoord, show 0 < q - 2 by omega]
    · have hk : p + 2 * q - 6 + i < bdyRingLen p q := by rw [hring]; omega
      rw [Nat.mod_eq_of_lt hk]; simp only [bdyBit, hk, true_and, decide_eq_true_eq]
      simp only [bdySquareCoord, show ¬(p + 2 * q - 6 + i < q - 2) by omega, ↓reduceIte,
        show ¬(p + 2 * q - 6 + i < p + q - 4) by omega,
        show ¬(p + 2 * q - 6 + i < p + 2 * q - 6) by omega]
      rw [show p - 2 - (p + 2 * q - 6 + i - (p + 2 * q - 6)) = p - 2 - i by omega]
  have hy0 : MaxBiclique.c4 0 (p - 2 - g.2) ∈ C := (hget g.2 (by omega)).mp h2t
  have hy1 : MaxBiclique.c4 0 (p - 2 - g.1) ∈ C := (hget g.1 (by omega)).mp h1t
  have hno : ∀ y, p - 2 - g.2 < y → y < p - 2 - g.1 → MaxBiclique.c4 0 y ∉ C := by
    intro y hy1' hy2' hm; obtain ⟨_, hmf⟩ := hmid (p - 2 - y) (by omega) (by omega)
    have hmt : (leftSideBits p q C)[p - 2 - y]'(by rw [hlen_l]; omega) = true :=
      (hget (p - 2 - y) (by omega)).mpr (by rw [show p - 2 - (p - 2 - y) = y by omega]; exact hm)
    rw [hmt] at hmf; cases hmf
  exact leftGap_extraMult_horiz hp hq hpe hC hlen hL5 (by omega) (by omega) hy0 hy1 hno

/-- Horizontal non-special witness for any internal gap of `rightSideBits p q C` via `180°` turn. -/
theorem rightSideBits_gap_witness {p q : Nat} (hp : 4 ≤ p) (hq : p ≤ q) (hpe : p % 2 = 0)
    {C : List MaxBiclique} (hC : IsProperMaxCover p q C) (hlen : C.length = p * q / 2 - 1)
    (hL5 : Lemma5Props p q C) {g : Nat × Nat} (hg : g ∈ internalGaps (rightSideBits p q C)) :
    ∃ e, e ∈ nonSpecialEdges p q ∧
      inRightGapCone p q (p - 2 - g.2) (p - 2 - g.1) e = true ∧
      e.isHoriz = true ∧ 1 ≤ extraMult p q C e := by
  have hIn := isProperMaxCover_all_inGrid hC; rw [← leftSideBits_flip hp hq hIn] at hg
  have hC' := isProperMaxCover_flip hC
  have hlen' : (C.map (flipMaxB p q)).length = p * q / 2 - 1 := by simp [hlen]
  obtain ⟨e', he'_ns, hcone', hhor', hex'⟩ :=
    leftSideBits_gap_witness hp hq hpe hC' hlen' (lemma5Props_flip hL5) hg
  rw [mem_nonSpecialEdges_iff] at he'_ns; have hein' := he'_ns.1; let e := flipEdge p q e'
  have hein : e.inGrid p q = true := flipEdge_inGrid hein'; have hinv : flipEdge p q e = e' := flipEdge_invol hein'
  refine ⟨e, ?_, ?_, ?_, ?_⟩
  · rw [mem_nonSpecialEdges_iff]
    refine ⟨hein, ?_⟩; rw [← inSpecialEdges_flip hein, hinv]; exact he'_ns.2
  · simp only [inRightGapCone, hinv]; exact hcone'
  · cases e' <;> exact hhor'
  · rw [← extraMult_flip hp hq hIn hein, hinv]; exact hex'

/-! ### Section 3.5: Bottom/Top Staircase Dichotomy and Width Bounds -/

private theorem botGap_base_stars {p q x₀ x₁ : Nat} (hp : 4 ≤ p) (hq : p ≤ q)
    {C : List MaxBiclique} (hL5 : Lemma5Props p q C)
    (hx0 : MaxBiclique.c4 x₀ 0 ∈ C) (hx1 : MaxBiclique.c4 x₁ 0 ∈ C)
    (hgap : x₀ + 1 < x₁) (hx1_le : x₁ ≤ q - 2)
    (hno : ∀ x, x₀ < x → x < x₁ → MaxBiclique.c4 x 0 ∉ C) :
    (x₁ - x₀ - 1) % 2 = 0 ∧
      (∀ j, 2 * j < x₁ - x₀ - 1 → MaxBiclique.star (x₀ + 2 * j + 2) 0 ∈ C) ∧
      (∀ j, 2 * j ≤ x₁ - x₀ - 1 → MaxBiclique.star (x₀ + 2 * j + 1) 0 ∉ C) := by
  have hforb0 : MaxBiclique.star (x₀ + 1) 0 ∉ C := fun hm =>
    star_forbids_c4_out_h hL5 hm hx0
      (by simp [isBdyStar, MaxBiclique.isK13, isCornerVert]; omega)
      (by simp [isBdy4Cycle, MaxBiclique.inGrid]; omega)
      (by simp [isOutEdge, GridEdge.inGrid]; omega)
      (by omega) (by omega) (by omega) (by omega) rfl rfl (by omega)
  have hforb1 : MaxBiclique.star x₁ 0 ∉ C := fun hm =>
    star_forbids_c4_out_h hL5 hm hx1
      (by simp [isBdyStar, MaxBiclique.isK13, isCornerVert]; omega)
      (by simp [isBdy4Cycle, MaxBiclique.inGrid]; omega)
      (by simp [isOutEdge, GridEdge.inGrid]; omega)
      (by omega) (by omega) (by omega) (by omega) rfl rfl (by omega)
  have hforb_succ : ∀ x, 1 ≤ x → MaxBiclique.star x 0 ∈ C → MaxBiclique.star (x + 1) 0 ∉ C := by
    intro x hx1_pos hm1 hm2
    by_cases hcor : x + 1 < q - 1
    · exact bdyStar_disjoint_out hL5 hm1 hm2 (by simp)
        (by simp [isBdyStar, MaxBiclique.isK13, isCornerVert]; omega)
        (by simp [isBdyStar, MaxBiclique.isK13, isCornerVert]; omega) (.horiz x 0)
        (by simp [isOutEdge, GridEdge.inGrid]; omega)
        (star_covers_horiz_l (by omega) (by omega)) (star_covers_horiz_r (by omega) (by omega))
    · have hpr := hL5.isProperCover.2.1 _ hm2
      simp [MaxBiclique.isProper, isCornerVert] at hpr; omega
  have hstep : ∀ j, 2 * j < x₁ - x₀ - 1 →
      MaxBiclique.star (x₀ + 2 * j + 1) 0 ∉ C ∧
        MaxBiclique.star (x₀ + 2 * j + 2) 0 ∈ C ∧
        MaxBiclique.star (x₀ + 2 * j + 3) 0 ∉ C := by
    intro j
    have hstep_from : ∀ x, x₀ < x → x < x₁ → MaxBiclique.star x 0 ∉ C →
        MaxBiclique.star (x + 1) 0 ∈ C ∧ MaxBiclique.star (x + 2) 0 ∉ C := by
      intro x hx_lo hx_hi hnf
      have he : (GridEdge.horiz x 0).inGrid p q = true := by simp [GridEdge.inGrid]; omega
      have hst : MaxBiclique.star (x + 1) 0 ∈ C := by
        obtain ⟨b, hb, hbc⟩ := hL5.isProperCover.2.2 (.horiz x 0) he
        rcases mem_C_of_covers_horiz hL5.isProperCover he hb hbc with
          ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
        · exact False.elim (hnf hb)
        · exact hb
        · exact False.elim (hno x hx_lo hx_hi hb)
        · omega
      exact ⟨hst, hforb_succ (x + 1) (by omega) hst⟩
    induction j with
    | zero => intro _; have hs := hstep_from (x₀ + 1) (by omega) (by omega) hforb0; exact ⟨hforb0, hs⟩
    | succ j ih =>
      intro hj; have ih' := ih (by omega); have hs := hstep_from (x₀ + 2 * j + 3) (by omega) (by omega) ih'.2.2
      exact ⟨by simpa [Nat.mul_add, Nat.add_assoc] using ih'.2.2,
        by simpa [Nat.mul_add, Nat.add_assoc] using hs.1,
        by simpa [Nat.mul_add, Nat.add_assoc] using hs.2⟩
  have heven : (x₁ - x₀ - 1) % 2 = 0 := by
    by_cases hev : (x₁ - x₀ - 1) % 2 = 0
    · exact hev
    · exfalso
      obtain ⟨m, hm⟩ : ∃ m, x₁ - x₀ - 1 = 2 * m + 1 := ⟨(x₁ - x₀ - 1) / 2, by omega⟩
      exact star_forbids_c4_out_h hL5 (hstep m (by omega)).2.1 hx1
        (by simp [isBdyStar, MaxBiclique.isK13, isCornerVert]; omega)
        (by simp [isBdy4Cycle, MaxBiclique.inGrid]; omega)
        (by simp [isOutEdge, GridEdge.inGrid]; omega)
        (by omega) (by omega) (by omega) (by omega) rfl rfl (by omega)
  refine ⟨heven, fun j hj => (hstep j hj).2.1, fun j hj => ?_⟩
  by_cases hlt : 2 * j < x₁ - x₀ - 1
  · exact (hstep j hlt).1
  · rw [show x₀ + 2 * j + 1 = x₁ by omega]; exact hforb1

private theorem botGap_stars {p q x₀ x₁ : Nat} (hp : 4 ≤ p) (hq : p ≤ q) (hpe : p % 2 = 0)
    {C : List MaxBiclique} (hC : IsProperMaxCover p q C) (hlen : C.length = p * q / 2 - 1)
    (hL5 : Lemma5Props p q C) (hx0 : MaxBiclique.c4 x₀ 0 ∈ C) (hx1 : MaxBiclique.c4 x₁ 0 ∈ C)
    (hgap : x₀ + 1 < x₁) (hx1_le : x₁ ≤ q - 2)
    (hno : ∀ x, x₀ < x → x < x₁ → MaxBiclique.c4 x 0 ∉ C) :
    ∃ s, x₁ - x₀ - 1 = 2 * s ∧ 1 ≤ s ∧
      ∀ r, r < min s (p - 1) → ∀ j, j < s - r →
        MaxBiclique.star (x₀ + r + 2 + 2 * j) r ∈ C := by
  obtain ⟨_, hbase, hforb⟩ := botGap_base_stars hp hq hL5 hx0 hx1 hgap hx1_le hno
  obtain ⟨s, h2s⟩ : ∃ s, x₁ - x₀ - 1 = 2 * s := ⟨(x₁ - x₀ - 1) / 2, by omega⟩
  refine ⟨s, h2s, by omega, ?_⟩
  intro r
  induction r with
  | zero =>
    intro _ j hj; have h0 := hbase j (by omega)
    rwa [show x₀ + 0 + 2 + 2 * j = x₀ + 2 * j + 2 by omega]
  | succ r ih =>
    intro hr j hj; have ih_r := ih (by omega); have hs1 := ih_r j (by omega); have hs2 := ih_r (j + 1) (by omega)
    have he_v : (GridEdge.vert (x₀ + r + 3 + 2 * j) r).inGrid p q = true := by simp [GridEdge.inGrid]; omega
    obtain ⟨b, hb, hbc⟩ := hC.2.2 (.vert (x₀ + r + 3 + 2 * j) r) he_v
    rcases mem_C_of_covers_vert hC he_v hb hbc with
      ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
    · exfalso
      by_cases hr0 : r = 0
      · subst hr0; exact hforb (j + 1) (by omega)
          (by rwa [show x₀ + 2 * (j + 1) + 1 = x₀ + 0 + 3 + 2 * j by omega])
      · exact not_mem_of_special_cover (by omega) hq hpe hC hlen
          (sp_horiz (x₀ + r + 2 + 2 * j) r hp hq (by omega) (by omega) (by omega) (by omega))
          hs1 (star_cov_h (x₀ + r + 2 + 2 * j) r _ _ (by omega) (by omega) (by omega) rfl) _
          (by intro h; injection h with h' _; omega)
          (star_cov_h (x₀ + r + 2 + 2 * j) r _ _ (by omega) (by omega) (by omega) rfl) hb
    · rwa [show x₀ + (r + 1) + 2 + 2 * j = x₀ + r + 3 + 2 * j by omega]
    · exfalso
      by_cases hr0 : r = 0
      · subst hr0; exact hno (x₀ + 0 + 3 + 2 * j) (by omega) (by omega) hb
      · exact not_mem_of_special_cover (by omega) hq hpe hC hlen
          (sp_horiz (x₀ + r + 3 + 2 * j) r hp hq (by omega) (by omega) (by omega) (by omega))
          hs2 (star_cov_h (x₀ + r + 3 + 2 * j) r _ _ (by omega) (by omega) (by omega) rfl) _
          (by simp) (c4_cov_h (x₀ + r + 3 + 2 * j) r _ _ (by omega) (by omega) rfl (by omega)) hb
    · exfalso
      rw [show x₀ + r + 3 + 2 * j - 1 = x₀ + r + 2 + 2 * j by omega] at hb
      by_cases hr0 : r = 0
      · subst hr0; exact hno (x₀ + 0 + 2 + 2 * j) (by omega) (by omega) hb
      · exact not_mem_of_special_cover (by omega) hq hpe hC hlen
          (sp_horiz (x₀ + r + 2 + 2 * j) r hp hq (by omega) (by omega) (by omega) (by omega))
          hs1 (star_cov_h (x₀ + r + 2 + 2 * j) r _ _ (by omega) (by omega) (by omega) rfl) _
          (by simp) (c4_cov_h (x₀ + r + 2 + 2 * j) r _ _ (by omega) (by omega) rfl (by omega)) hb

private def BotVertWProp (p q x₀ x₁ : Nat) (C : List MaxBiclique) (x y : Nat) : Prop :=
  GridEdge.vert x y ∈ nonSpecialEdges p q ∧ inBotGapCone x₀ x₁ (.vert x y) = true ∧
    1 ≤ extraMult p q C (.vert x y)

private theorem botGap_mkVertWitness {p q x₀ x₁ : Nat} (hp : 4 ≤ p) (hq : p ≤ q)
    {C : List MaxBiclique} (hC : IsProperMaxCover p q C) (hx1_le : x₁ ≤ q - 2)
    (x y : Nat) {b₁ b₂ : MaxBiclique} (hb1 : b₁ ∈ C) (hb2 : b₂ ∈ C) (hne : b₁ ≠ b₂)
    (hc1 : b₁.coversEdge p q (.vert x y) = true) (hc2 : b₂.coversEdge p q (.vert x y) = true)
    (hy_lt : y < p - 2) (hx_lo : x₀ + y + 1 ≤ x) (hx_hi : x + y ≤ x₁)
    (hnol : y = 0 → MaxBiclique.c4 (x - 1) 0 ∉ C ∨ MaxBiclique.c4 x 0 ∉ C) :
    BotVertWProp p q x₀ x₁ C x y := by
  have hein : (GridEdge.vert x y).inGrid p q = true := by simp [GridEdge.inGrid]; omega
  refine ⟨botGapCone_mem_nonSpecial (x₀ := x₀) (x₁ := x₁) hp hq hx1_le hein
      (by simp [inBotGapCone]; omega),
    by simp [inBotGapCone]; omega, ?_⟩
  apply one_le_extraMult_of_two hC.1 _ hb1 hb2 hne hc1 hc2; cases hact : isActiveLinkEdge p q C (.vert x y) with
  | false => rfl
  | true =>
    obtain ⟨hy0p, _, _, ha1, ha2⟩ := isActiveLinkEdge_vert_imp hp hq hact; rcases hy0p with rfl | hyp
    · exfalso; rcases hnol rfl with hn | hn
      · exact hn ha1
      · exact hn ha2
    · exfalso; omega

private theorem botGap_no_c4_below {p q x₀ x₁ s : Nat} (hp : 4 ≤ p) (hq : p ≤ q) (hpe : p % 2 = 0)
    {C : List MaxBiclique} (hC : IsProperMaxCover p q C) (hlen : C.length = p * q / 2 - 1)
    (h2s : x₁ - x₀ - 1 = 2 * s) (hx1_le : x₁ ≤ q - 2)
    (hno : ∀ x, x₀ < x → x < x₁ → MaxBiclique.c4 x 0 ∉ C)
    (hstars : ∀ r, r < min s (p - 1) → ∀ j, j < s - r →
      MaxBiclique.star (x₀ + r + 2 + 2 * j) r ∈ C)
    {j : Nat} (hj : j < min s (p - 1)) :
    ∀ xv, x₀ + j + 1 ≤ xv → xv ≤ x₁ - j - 1 → MaxBiclique.c4 xv j ∉ C := by
  intro xv hv1 hv2 hm
  by_cases hj0 : j = 0
  · subst hj0; exact hno xv (by omega) (by omega) hm
  · have hsp := sp_horiz xv j hp hq (by omega) (by omega) (by omega) (by omega)
    by_cases hpar : (xv - (x₀ + j)) % 2 = 0
    · obtain ⟨k, hxeq⟩ : ∃ k, xv = x₀ + j + 2 + 2 * k := ⟨(xv - (x₀ + j + 2)) / 2, by omega⟩
      exact not_mem_of_special_cover (by omega) hq hpe hC hlen hsp
        (hstars j hj k (by omega)) (star_cov_h xv j _ _ (by omega) (by omega) (by omega) rfl) _
        (by simp) (c4_cov_h xv j _ _ (by omega) (by omega) rfl (by omega)) hm
    · obtain ⟨k, hxeq⟩ : ∃ k, xv + 1 = x₀ + j + 2 + 2 * k := ⟨(xv - (x₀ + j + 1)) / 2, by omega⟩
      exact not_mem_of_special_cover (by omega) hq hpe hC hlen hsp
        (hstars j hj k (by omega)) (star_cov_h xv j _ _ (by omega) (by omega) (by omega) rfl) _
        (by simp) (c4_cov_h xv j _ _ (by omega) (by omega) rfl (by omega)) hm

private theorem botGap_slopes {p q x₀ x₁ s : Nat} (hp : 4 ≤ p) (hq : p ≤ q) (hpe : p % 2 = 0)
    {C : List MaxBiclique} (hC : IsProperMaxCover p q C) (hlen : C.length = p * q / 2 - 1)
    (hx0 : MaxBiclique.c4 x₀ 0 ∈ C) (hx1 : MaxBiclique.c4 x₁ 0 ∈ C)
    (h2s : x₁ - x₀ - 1 = 2 * s) (hs_pos : 1 ≤ s) (hx1_le : x₁ ≤ q - 2)
    (hno : ∀ x, x₀ < x → x < x₁ → MaxBiclique.c4 x 0 ∉ C)
    (hstars : ∀ r, r < min s (p - 1) → ∀ j, j < s - r →
      MaxBiclique.star (x₀ + r + 2 + 2 * j) r ∈ C)
    (j : Nat) (hj : j < min s (p - 1)) :
    (∃ x y, BotVertWProp p q x₀ x₁ C x y) ∨
      (MaxBiclique.c4 (x₀ + j) j ∈ C ∧ MaxBiclique.c4 (x₁ - j) j ∈ C) := by
  induction j with
  | zero => exact Or.inr ⟨hx0, by simpa using hx1⟩
  | succ j ih =>
    rcases ih (by omega) with hw | ⟨hcL, hcR⟩
    · exact Or.inl hw
    · clear ih
      have hno_j := botGap_no_c4_below hp hq hpe hC hlen h2s hx1_le hno hstars (by omega : j < min s (p - 1))
      have he1 : (GridEdge.horiz (x₀ + j + 1) (j + 1)).inGrid p q = true := by simp [GridEdge.inGrid]; omega
      obtain ⟨b1, hb1, hbc1⟩ := hC.2.2 (.horiz (x₀ + j + 1) (j + 1)) he1
      have step1 : (∃ x y, BotVertWProp p q x₀ x₁ C x y) ∨
          MaxBiclique.c4 (x₀ + j + 1) (j + 1) ∈ C := by
        rcases mem_C_of_covers_horiz hC he1 hb1 hbc1 with
          ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
        · exact Or.inl ⟨x₀ + j + 1, j, botGap_mkVertWitness hp hq hC hx1_le (x₀ + j + 1) j
            hcL hb1 (by simp) (c4_cov_v (x₀ + j + 1) j _ _ (by omega) (by omega) (by omega) rfl)
            (star_cov_v (x₀ + j + 1) j _ _ (by omega) (by omega) rfl (by omega))
            (by omega) (by omega) (by omega)
            (fun hj0 => Or.inr (by subst hj0; exact hno (x₀ + 1) (by omega) (by omega)))⟩
        · exfalso
          exact not_mem_of_special_cover (by omega) hq hpe hC hlen
            (sp_horiz (x₀ + j + 2) (j + 1) hp hq (by omega) (by omega) (by omega) (by omega))
            (hstars (j + 1) hj 0 (by omega))
            (star_cov_h (x₀ + j + 2) (j + 1) _ _ (by omega) (by omega) (by omega) rfl)
            (.star (x₀ + j + 2) (j + 1)) (by intro h; injection h with h' _; omega)
            (star_cov_h (x₀ + j + 2) (j + 1) _ _ (by omega) (by omega) (by omega) rfl) hb1
        · exact Or.inr hb1
        · exfalso; rw [show j + 1 - 1 = j by omega] at hb1
          exact hno_j (x₀ + j + 1) (by omega) (by omega) hb1
      rcases step1 with hw | hcL1
      · exact Or.inl hw
      · have he2 : (GridEdge.horiz (x₁ - j - 1) (j + 1)).inGrid p q = true := by
          simp [GridEdge.inGrid]; omega
        obtain ⟨b2, hb2, hbc2⟩ := hC.2.2 (.horiz (x₁ - j - 1) (j + 1)) he2
        rcases mem_C_of_covers_horiz hC he2 hb2 hbc2 with
          ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
        · exfalso
          exact not_mem_of_special_cover (by omega) hq hpe hC hlen
            (sp_horiz (x₁ - j - 2) (j + 1) hp hq (by omega) (by omega) (by omega) (by omega))
            (hstars (j + 1) hj (s - j - 2) (by omega))
            (star_cov_h (x₁ - j - 2) (j + 1) _ _ (by omega) (by omega) (by omega) rfl)
            (.star (x₁ - j - 1) (j + 1)) (by intro h; injection h with h' _; omega)
            (star_cov_h (x₁ - j - 2) (j + 1) _ _ (by omega) (by omega) (by omega) rfl) hb2
        · left
          have hb2' : MaxBiclique.star (x₁ - j) (j + 1) ∈ C := by
            rw [show x₁ - j = (x₁ - j - 1) + 1 by omega]; exact hb2
          exact ⟨x₁ - j, j, botGap_mkVertWitness hp hq hC hx1_le (x₁ - j) j hcR hb2' (by simp)
            (c4_cov_v (x₁ - j) j _ _ (by omega) (by omega) (by omega) rfl)
            (star_cov_v (x₁ - j) j _ _ (by omega) (by omega) rfl (by omega))
            (by omega) (by omega) (by omega)
            (fun hj0 => Or.inl (by subst hj0; exact hno (x₁ - 1) (by omega) (by omega)))⟩
        · exact Or.inr ⟨by simpa [Nat.add_assoc] using hcL1,
            by rw [show x₁ - (j + 1) = x₁ - j - 1 by omega]; exact hb2⟩
        · exfalso; rw [show j + 1 - 1 = j by omega] at hb2
          exact hno_j (x₁ - j - 1) (by omega) (by omega) hb2

private theorem botGap_apex_hi_left {p q x₀ x₁ s : Nat} (hp : 4 ≤ p) (hq : p ≤ q)
    {C : List MaxBiclique} (hC : IsProperMaxCover p q C)
    (hL5 : Lemma5Props p q C) (h2s : x₁ - x₀ - 1 = 2 * s) (hsp : p - 1 ≤ s) (hx1_le : x₁ ≤ q - 2)
    (hcL : MaxBiclique.c4 (x₀ + p - 2) (p - 2) ∈ C)
    (hs_top : MaxBiclique.star (x₀ + p) (p - 2) ∈ C) :
    BotVertWProp p q x₀ x₁ C (x₀ + p) (p - 2) := by
  have hein : (GridEdge.vert (x₀ + p) (p - 2)).inGrid p q = true := by simp [GridEdge.inGrid]; omega
  refine ⟨botGapCone_mem_nonSpecial (x₀ := x₀) (x₁ := x₁) hp hq hx1_le hein
      (by simp [inBotGapCone]; omega),
    by simp [inBotGapCone]; omega, ?_⟩
  have he_top : (GridEdge.horiz (x₀ + p - 1) (p - 1)).inGrid p q = true := by simp [GridEdge.inGrid]; omega
  obtain ⟨b, hb, hbc⟩ := hC.2.2 (.horiz (x₀ + p - 1) (p - 1)) he_top
  rcases mem_C_of_covers_horiz hC he_top hb hbc with
    ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exfalso
    exact star_forbids_c4_out_h (hx := x₀ + p - 2) (hy := p - 1) hL5 hb hcL
      (by simp [isBdyStar, MaxBiclique.isK13, isCornerVert]; omega)
      (by simp [isBdy4Cycle, MaxBiclique.inGrid]; omega)
      (by simp [isOutEdge, GridEdge.inGrid]; omega)
      (by omega) (by omega) (by omega) (by omega) rfl rfl (by omega)
  · have hb' : MaxBiclique.star (x₀ + p) (p - 1) ∈ C := by
      rw [show x₀ + p = x₀ + p - 1 + 1 by omega]; exact hb
    have hnc4 : MaxBiclique.c4 (x₀ + p - 1) (p - 2) ∉ C := fun hm =>
      star_forbids_c4_out_h hL5 hb' hm
        (by simp [isBdyStar, MaxBiclique.isK13, isCornerVert]; omega)
        (by simp [isBdy4Cycle, MaxBiclique.inGrid]; omega)
        (by simp [isOutEdge, GridEdge.inGrid]; omega)
        (by omega) (by omega) (by omega) (by omega) rfl rfl (by omega)
    apply one_le_extraMult_of_two hC.1 _ hs_top hb' (by intro h; injection h with _ h'; omega)
      (star_covers_vert_b (by omega) (by omega))
      (star_cov_v (x₀ + p) (p - 2) _ _ (by omega) (by omega) rfl (by omega))
    cases hact : isActiveLinkEdge p q C (.vert (x₀ + p) (p - 2)) with
    | false => rfl
    | true =>
      obtain ⟨_, _, _, ha1, _⟩ := isActiveLinkEdge_vert_imp hp hq hact; exact False.elim (hnc4 ha1)
  · omega
  · rw [show p - 1 - 1 = p - 2 by omega] at hb
    cases hact : isActiveLinkEdge p q C (.vert (x₀ + p) (p - 2)) with
    | false =>
      exact one_le_extraMult_of_two hC.1 hact hs_top hb (by simp)
        (star_covers_vert_b (by omega) (by omega))
        (c4_cov_v (x₀ + p) (p - 2) _ _ (by omega) (by omega) (by omega) rfl)
    | true =>
      obtain ⟨_, _, _, ha1, ha2⟩ := isActiveLinkEdge_vert_imp hp hq hact
      exact one_le_extraMult_of_three hC.1 hs_top ha1 ha2 (by simp) (by simp)
        (by intro h; injection h with h' _; omega)
        (star_covers_vert_b (by omega) (by omega))
        (c4_cov_v (x₀ + p) (p - 2) _ _ (by omega) (by omega) (by omega) rfl)
        (c4_covers_vert_l (by omega) (by omega))

private def BotApexTag (p q x y s : Nat) (C : List MaxBiclique) : Prop :=
  (y = s - 1 ∧ ∃ sy, MaxBiclique.star x sy ∈ C ∧ (MaxBiclique.star x sy).coversEdge p q (.vert x y) = true) ∨
    (y = s ∧ MaxBiclique.c4 (x - 1) y ∈ C ∧ MaxBiclique.c4 x y ∈ C)

private theorem botGap_apex_lo {p q x₀ x₁ s : Nat} (hp : 4 ≤ p) (hq : p ≤ q) (hpe : p % 2 = 0)
    {C : List MaxBiclique} (hC : IsProperMaxCover p q C) (hlen : C.length = p * q / 2 - 1)
    (h2s : x₁ - x₀ - 1 = 2 * s) (hs_pos : 1 ≤ s) (hsp : s ≤ p - 2) (hx1_le : x₁ ≤ q - 2)
    (hno : ∀ x, x₀ < x → x < x₁ → MaxBiclique.c4 x 0 ∉ C)
    (hstars : ∀ r, r < min s (p - 1) → ∀ j, j < s - r →
      MaxBiclique.star (x₀ + r + 2 + 2 * j) r ∈ C)
    (hcL : MaxBiclique.c4 (x₀ + (s - 1)) (s - 1) ∈ C)
    (hcR : MaxBiclique.c4 (x₁ - (s - 1)) (s - 1) ∈ C) :
    (∃ x y, BotVertWProp p q x₀ x₁ C x y ∧ BotApexTag p q x y s C) ∨
      (s = p - 2 ∧ MaxBiclique.c4 (x₀ + p - 2) (p - 2) ∈ C ∧
        MaxBiclique.c4 (x₀ + p - 1) (p - 2) ∈ C) := by
  have hst := hstars (s - 1) (by omega) 0 (by omega)
  rw [show x₀ + (s - 1) + 2 + 2 * 0 = x₀ + s + 1 by omega] at hst
  have hno_s : ∀ xv, xv = x₀ + s ∨ xv = x₀ + s + 1 → MaxBiclique.c4 xv (s - 1) ∉ C := by
    intro xv hxv hm
    by_cases hs1 : s = 1
    · subst hs1; rcases hxv with rfl | rfl <;> exact hno _ (by omega) (by omega) hm
    · exact not_mem_of_special_cover (by omega) hq hpe hC hlen
        (sp_horiz xv (s - 1) hp hq (by omega) (by omega) (by omega) (by omega))
        hst (star_cov_h xv (s - 1) _ _ (by omega) (by omega) (by omega) rfl) _ (by simp)
        (c4_cov_h xv (s - 1) _ _ (by omega) (by omega) rfl (by omega)) hm
  have he1 : (GridEdge.horiz (x₀ + s) s).inGrid p q = true := by simp [GridEdge.inGrid]; omega
  obtain ⟨b1, hb1, hbc1⟩ := hC.2.2 (.horiz (x₀ + s) s) he1
  rcases mem_C_of_covers_horiz hC he1 hb1 hbc1 with
    ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact Or.inl ⟨x₀ + s, s - 1, botGap_mkVertWitness hp hq hC hx1_le (x₀ + s) (s - 1) hcL hb1
      (by simp) (c4_cov_v (x₀ + s) (s - 1) _ _ (by omega) (by omega) (by omega) rfl)
      (star_cov_v (x₀ + s) (s - 1) _ _ (by omega) (by omega) rfl (by omega))
      (by omega) (by omega) (by omega)
      (fun hs0 => Or.inr (by have hs1' : s = 1 := (by omega); subst hs1'; exact hno (x₀ + 1) (by omega) (by omega))),
      Or.inl ⟨rfl, s, hb1, star_cov_v (x₀ + s) (s - 1) _ _ (by omega) (by omega) rfl (by omega)⟩⟩
  · exact Or.inl ⟨x₀ + s + 1, s - 1, botGap_mkVertWitness hp hq hC hx1_le (x₀ + s + 1) (s - 1)
      hst hb1 (by intro h; injection h with _ h'; omega)
      (star_covers_vert_b (by omega) (by omega))
      (star_cov_v (x₀ + s + 1) (s - 1) _ _ (by omega) (by omega) rfl (by omega))
      (by omega) (by omega) (by omega)
      (fun hs0 => Or.inl (by have hs1' : s = 1 := (by omega); subst hs1'; exact hno (x₀ + 1) (by omega) (by omega))),
      Or.inl ⟨rfl, s, hb1, star_cov_v (x₀ + s + 1) (s - 1) _ _ (by omega) (by omega) rfl (by omega)⟩⟩
  · have he2 : (GridEdge.horiz (x₀ + s + 1) s).inGrid p q = true := by simp [GridEdge.inGrid]; omega
    obtain ⟨b2, hb2, hbc2⟩ := hC.2.2 (.horiz (x₀ + s + 1) s) he2
    rcases mem_C_of_covers_horiz hC he2 hb2 hbc2 with
      ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
    · exact Or.inl ⟨x₀ + s + 1, s - 1, botGap_mkVertWitness hp hq hC hx1_le (x₀ + s + 1) (s - 1)
        hst hb2 (by intro h; injection h with _ h'; omega)
        (star_covers_vert_b (by omega) (by omega))
        (star_cov_v (x₀ + s + 1) (s - 1) _ _ (by omega) (by omega) rfl (by omega))
        (by omega) (by omega) (by omega)
        (fun hs0 => Or.inl (by have hs1' : s = 1 := (by omega); subst hs1'; exact hno (x₀ + 1) (by omega) (by omega))),
        Or.inl ⟨rfl, s, hb2, star_cov_v (x₀ + s + 1) (s - 1) _ _ (by omega) (by omega) rfl (by omega)⟩⟩
    · have hb2' : MaxBiclique.star (x₀ + s + 2) s ∈ C := by
        rw [show x₀ + s + 2 = x₀ + s + 1 + 1 by omega]; exact hb2
      exact Or.inl ⟨x₀ + s + 2, s - 1, botGap_mkVertWitness hp hq hC hx1_le (x₀ + s + 2) (s - 1)
        hcR hb2' (by simp) (c4_cov_v (x₀ + s + 2) (s - 1) _ _ (by omega) (by omega) (by omega) rfl)
        (star_cov_v (x₀ + s + 2) (s - 1) _ _ (by omega) (by omega) rfl (by omega))
        (by omega) (by omega) (by omega)
        (fun hs0 => Or.inl (by
          have hs1' : s = 1 := (by omega); subst hs1'
          simpa [Nat.add_assoc] using hno (x₀ + 2) (by omega) (by omega))),
        Or.inl ⟨rfl, s, hb2', star_cov_v (x₀ + s + 2) (s - 1) _ _ (by omega) (by omega) rfl (by omega)⟩⟩
    · by_cases hsp2 : s = p - 2
      · subst hsp2
        exact Or.inr ⟨rfl, by rwa [show x₀ + (p - 2) = x₀ + p - 2 by omega] at hb1,
          by rwa [show x₀ + (p - 2) + 1 = x₀ + p - 1 by omega] at hb2⟩
      · exact Or.inl ⟨x₀ + s + 1, s, botGap_mkVertWitness hp hq hC hx1_le (x₀ + s + 1) s hb1 hb2
          (by intro h; injection h with h' _; omega)
          (c4_covers_vert_r (by omega) (by omega)) (c4_covers_vert_l (by omega) (by omega))
          (by omega) (by omega) (by omega) (fun _ => by exfalso; omega),
          Or.inr ⟨rfl, by simpa [Nat.add_sub_cancel] using hb1, hb2⟩⟩
    · exact False.elim (hno_s (x₀ + s + 1) (Or.inr rfl) hb2)
  · exact False.elim (hno_s (x₀ + s) (Or.inl rfl) hb1)

/-- Bottom staircase dichotomy for an internal `Bot` gap `(x₀, x₁)`: either there is a vertical
non-special witness `e ∈ inBotGapCone x₀ x₁` with `1 ≤ extraMult`, or `s = p - 2` and the
adjacent pair `c4 (x₀ + p - 2) (p - 2), c4 (x₀ + p - 1) (p - 2)` lies on `Top`. -/
theorem botGap_dichotomy {p q : Nat} (hp : 4 ≤ p) (hq : p ≤ q) (hpe : p % 2 = 0)
    {C : List MaxBiclique} (hC : IsProperMaxCover p q C) (hlen : C.length = p * q / 2 - 1)
    (hL5 : Lemma5Props p q C) {x₀ x₁ : Nat} (hx1_le : x₁ ≤ q - 2) (hgap : x₀ + 1 < x₁)
    (hx0 : MaxBiclique.c4 x₀ 0 ∈ C) (hx1 : MaxBiclique.c4 x₁ 0 ∈ C)
    (hno : ∀ x, x₀ < x → x < x₁ → MaxBiclique.c4 x 0 ∉ C) :
    (∃ e, e ∈ nonSpecialEdges p q ∧ inBotGapCone x₀ x₁ e = true ∧
      e.isHoriz = false ∧ 1 ≤ extraMult p q C e) ∨
    (x₁ - x₀ - 1 = 2 * (p - 2) ∧ MaxBiclique.c4 (x₀ + p - 2) (p - 2) ∈ C ∧
      MaxBiclique.c4 (x₀ + p - 1) (p - 2) ∈ C) := by
  obtain ⟨s, h2s, hs_pos, hstars⟩ := botGap_stars hp hq hpe hC hlen hL5 hx0 hx1 hgap hx1_le hno
  rcases botGap_slopes hp hq hpe hC hlen hx0 hx1 h2s hs_pos hx1_le hno hstars
      (min s (p - 1) - 1) (by omega) with ⟨x, y, hw1, hw2, hw3⟩ | ⟨hcL, hcR⟩
  · exact Or.inl ⟨.vert x y, hw1, hw2, rfl, hw3⟩
  · by_cases hsp : p - 1 ≤ s
    · rw [show min s (p - 1) - 1 = p - 2 by omega] at hcL
      have hs_top := hstars (p - 2) (by omega) 0 (by omega)
      rw [show x₀ + (p - 2) + 2 + 2 * 0 = x₀ + p by omega] at hs_top
      have hw := botGap_apex_hi_left hp hq hC hL5 h2s hsp hx1_le
        (by simpa [Nat.add_sub_assoc (by omega : 2 ≤ p)] using hcL) hs_top
      exact Or.inl ⟨_, hw.1, hw.2.1, rfl, hw.2.2⟩
    · rw [show min s (p - 1) - 1 = s - 1 by omega] at hcL hcR
      rcases botGap_apex_lo hp hq hpe hC hlen h2s hs_pos (by omega) hx1_le hno hstars hcL hcR with
        ⟨x, y, hw, _⟩ | ⟨rfl, hb1, hb2⟩
      · exact Or.inl ⟨.vert x y, hw.1, hw.2.1, rfl, hw.2.2⟩
      · exact Or.inr ⟨h2s, hb1, hb2⟩

private theorem no_c4_star_horiz_of_noH {p q : Nat} (hp : 4 ≤ p) (hq : p ≤ q) (hpe : p % 2 = 0)
    {C : List MaxBiclique} (hC : IsProperMaxCover p q C) (hlen : C.length = p * q / 2 - 1)
    (hEH : ∀ e ∈ nonSpecialEdges p q, 1 ≤ extraMult p q C e → e.isHoriz = false)
    {hx hy cx cy sx sy : Nat} (hxq : hx + 1 < q) (hy1 : 1 ≤ hy) (hy2 : hy ≤ p - 2)
    (hc : MaxBiclique.c4 cx cy ∈ C) (hs : MaxBiclique.star sx sy ∈ C)
    (hcc : (MaxBiclique.c4 cx cy).coversEdge p q (.horiz hx hy) = true)
    (hsc : (MaxBiclique.star sx sy).coversEdge p q (.horiz hx hy) = true) : False := by
  by_cases hsp : GridEdge.horiz hx hy ∈ specialEdges p q
  · exact not_mem_of_special_cover (by omega) hq hpe hC hlen hsp hc hcc (.star sx sy) (by simp) hsc hs
  · have hein : (GridEdge.horiz hx hy).inGrid p q = true := by simp [GridEdge.inGrid]; omega
    have hns : GridEdge.horiz hx hy ∈ nonSpecialEdges p q := by
      rw [mem_nonSpecialEdges_iff]; exact ⟨hein, by simp [mem_specialEdges_iff] at hsp; exact hsp⟩
    have hex : 1 ≤ extraMult p q C (.horiz hx hy) := by
      cases hact : isActiveLinkEdge p q C (.horiz hx hy) with
      | false => exact one_le_extraMult_of_two hC.1 hact hc hs (by simp) hcc hsc
      | true =>
        obtain ⟨_, _, _, ha1, ha2⟩ := isActiveLinkEdge_horiz_imp hp hq hact
        have hce : cx = hx ∧ (cy = hy ∨ cy + 1 = hy) := by
          simp only [MaxBiclique.coversEdge, MaxBiclique.inGrid, GridEdge.inGrid,
            Bool.and_eq_true, decide_eq_true_eq] at hcc; omega
        rcases hce.2 with hcy0 | hcy1
        · exact one_le_extraMult_of_three hC.1 hs hc ha1 (by simp) (by simp)
            (by intro h; injection h with _ h'; omega) hsc hcc
            (c4_cov_h hx hy _ _ hxq (by omega) rfl (by omega))
        · exact one_le_extraMult_of_three hC.1 hs hc ha2 (by simp) (by simp)
            (by intro h; injection h with _ h'; omega) hsc hcc
            (c4_cov_h hx hy _ _ hxq (by omega) rfl (by omega))
    have hnv := hEH _ hns hex; cases hnv

private theorem botGap_slopes_noH {p q x₀ x₁ s : Nat} (hp : 4 ≤ p) (hq : p ≤ q) (hpe : p % 2 = 0)
    {C : List MaxBiclique} (hC : IsProperMaxCover p q C) (hlen : C.length = p * q / 2 - 1)
    (hEH : ∀ e ∈ nonSpecialEdges p q, 1 ≤ extraMult p q C e → e.isHoriz = false)
    (hx0 : MaxBiclique.c4 x₀ 0 ∈ C) (hx1 : MaxBiclique.c4 x₁ 0 ∈ C)
    (h2s : x₁ - x₀ - 1 = 2 * s) (hx1_le : x₁ ≤ q - 2)
    (hno : ∀ x, x₀ < x → x < x₁ → MaxBiclique.c4 x 0 ∉ C)
    (hstars : ∀ r, r < min s (p - 1) → ∀ j, j < s - r →
      MaxBiclique.star (x₀ + r + 2 + 2 * j) r ∈ C)
    (j : Nat) (hj : j < min s (p - 1)) :
    MaxBiclique.c4 (x₀ + j) j ∈ C ∧ MaxBiclique.c4 (x₁ - j) j ∈ C := by
  induction j with
  | zero => exact ⟨hx0, by simpa using hx1⟩
  | succ j ih =>
    obtain ⟨hcL, hcR⟩ := ih (by omega); clear ih
    have hno_j := botGap_no_c4_below hp hq hpe hC hlen h2s hx1_le hno hstars (by omega : j < min s (p - 1))
    have he1 : (GridEdge.horiz (x₀ + j + 1) (j + 1)).inGrid p q = true := by simp [GridEdge.inGrid]; omega
    obtain ⟨b1, hb1, hbc1⟩ := hC.2.2 (.horiz (x₀ + j + 1) (j + 1)) he1
    have hcL1 : MaxBiclique.c4 (x₀ + j + 1) (j + 1) ∈ C := by
      rcases mem_C_of_covers_horiz hC he1 hb1 hbc1 with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
      · exact False.elim (no_c4_star_horiz_of_noH hp hq hpe hC hlen hEH
          (by omega) (by omega) (by omega) hcL hb1
          (c4_cov_h (x₀ + j) (j + 1) _ _ (by omega) (by omega) rfl (by omega))
          (star_cov_h (x₀ + j) (j + 1) _ _ (by omega) (by omega) (by omega) rfl))
      · exact False.elim (not_mem_of_special_cover (by omega) hq hpe hC hlen
          (sp_horiz (x₀ + j + 2) (j + 1) hp hq (by omega) (by omega) (by omega) (by omega))
          (hstars (j + 1) hj 0 (by omega))
          (star_cov_h (x₀ + j + 2) (j + 1) _ _ (by omega) (by omega) (by omega) rfl)
          (.star (x₀ + j + 2) (j + 1)) (by intro h; injection h with h' _; omega)
          (star_cov_h (x₀ + j + 2) (j + 1) _ _ (by omega) (by omega) (by omega) rfl) hb1)
      · exact hb1
      · exfalso; rw [show j + 1 - 1 = j by omega] at hb1; exact hno_j (x₀ + j + 1) (by omega) (by omega) hb1
    have he2 : (GridEdge.horiz (x₁ - j - 1) (j + 1)).inGrid p q = true := by simp [GridEdge.inGrid]; omega
    obtain ⟨b2, hb2, hbc2⟩ := hC.2.2 (.horiz (x₁ - j - 1) (j + 1)) he2
    have hcR1 : MaxBiclique.c4 (x₁ - (j + 1)) (j + 1) ∈ C := by
      rcases mem_C_of_covers_horiz hC he2 hb2 hbc2 with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
      · exact False.elim (not_mem_of_special_cover (by omega) hq hpe hC hlen
          (sp_horiz (x₁ - j - 2) (j + 1) hp hq (by omega) (by omega) (by omega) (by omega))
          (hstars (j + 1) hj (s - j - 2) (by omega))
          (star_cov_h (x₁ - j - 2) (j + 1) _ _ (by omega) (by omega) (by omega) rfl)
          (.star (x₁ - j - 1) (j + 1)) (by intro h; injection h with h' _; omega)
          (star_cov_h (x₁ - j - 2) (j + 1) _ _ (by omega) (by omega) (by omega) rfl) hb2)
      · exact False.elim (no_c4_star_horiz_of_noH hp hq hpe hC hlen hEH
          (by omega) (by omega) (by omega) hcR hb2
          (c4_cov_h (x₁ - j) (j + 1) _ _ (by omega) (by omega) rfl (by omega))
          (star_cov_h (x₁ - j) (j + 1) _ _ (by omega) (by omega) (by omega) rfl))
      · rwa [show x₁ - (j + 1) = x₁ - j - 1 by omega]
      · exfalso; rw [show j + 1 - 1 = j by omega] at hb2; exact hno_j (x₁ - j - 1) (by omega) (by omega) hb2
    exact ⟨by simpa [Nat.add_assoc] using hcL1, hcR1⟩

private theorem botGap_apex_hi_right {p q x₀ x₁ s : Nat} (hp : 4 ≤ p) (hq : p ≤ q)
    {C : List MaxBiclique} (hC : IsProperMaxCover p q C)
    (hL5 : Lemma5Props p q C) (h2s : x₁ - x₀ - 1 = 2 * s) (hsp : p ≤ s) (hx1_le : x₁ ≤ q - 2)
    (hcR : MaxBiclique.c4 (x₁ - (p - 2)) (p - 2) ∈ C)
    (hs_topR : MaxBiclique.star (x₁ - p + 1) (p - 2) ∈ C) :
    BotVertWProp p q x₀ x₁ C (x₁ - p + 1) (p - 2) := by
  have hein : (GridEdge.vert (x₁ - p + 1) (p - 2)).inGrid p q = true := by simp [GridEdge.inGrid]; omega
  refine ⟨botGapCone_mem_nonSpecial (x₀ := x₀) (x₁ := x₁) hp hq hx1_le hein
      (by simp [inBotGapCone]; omega),
    by simp [inBotGapCone]; omega, ?_⟩
  have he_top : (GridEdge.horiz (x₁ - p + 1) (p - 1)).inGrid p q = true := by simp [GridEdge.inGrid]; omega
  obtain ⟨b, hb, hbc⟩ := hC.2.2 (.horiz (x₁ - p + 1) (p - 1)) he_top
  rcases mem_C_of_covers_horiz hC he_top hb hbc with
    ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · have hnc4 : MaxBiclique.c4 (x₁ - p + 1) (p - 2) ∉ C := fun hm =>
      star_forbids_c4_out_h hL5 hb hm
        (by simp [isBdyStar, MaxBiclique.isK13, isCornerVert]; omega)
        (by simp [isBdy4Cycle, MaxBiclique.inGrid]; omega)
        (by simp [isOutEdge, GridEdge.inGrid]; omega)
        (by omega) (by omega) (by omega) (by omega) rfl rfl (by omega)
    apply one_le_extraMult_of_two hC.1 _ hs_topR hb (by intro h; injection h with _ h'; omega)
      (star_covers_vert_b (by omega) (by omega))
      (star_cov_v (x₁ - p + 1) (p - 2) _ _ (by omega) (by omega) rfl (by omega))
    cases hact : isActiveLinkEdge p q C (.vert (x₁ - p + 1) (p - 2)) with
    | false => rfl
    | true =>
      obtain ⟨_, _, _, _, ha2⟩ := isActiveLinkEdge_vert_imp hp hq hact; exact False.elim (hnc4 ha2)
  · exfalso
    exact star_forbids_c4_out_h (hx := x₁ - (p - 2)) (hy := p - 1) hL5 hb hcR
      (by simp [isBdyStar, MaxBiclique.isK13, isCornerVert]; omega)
      (by simp [isBdy4Cycle, MaxBiclique.inGrid]; omega)
      (by simp [isOutEdge, GridEdge.inGrid]; omega)
      (by omega) (by omega) (by omega) (by omega) rfl rfl (by omega)
  · omega
  · rw [show p - 1 - 1 = p - 2 by omega] at hb
    cases hact : isActiveLinkEdge p q C (.vert (x₁ - p + 1) (p - 2)) with
    | false =>
      exact one_le_extraMult_of_two hC.1 hact hs_topR hb (by simp)
        (star_covers_vert_b (by omega) (by omega))
        (c4_cov_v (x₁ - p + 1) (p - 2) _ _ (by omega) (by omega) (by omega) rfl)
    | true =>
      obtain ⟨_, _, _, ha1, ha2⟩ := isActiveLinkEdge_vert_imp hp hq hact
      exact one_le_extraMult_of_three hC.1 hs_topR ha1 ha2 (by simp) (by simp)
        (by intro h; injection h with h' _; omega)
        (star_covers_vert_b (by omega) (by omega))
        (c4_cov_v (x₁ - p + 1) (p - 2) _ _ (by omega) (by omega) (by omega) rfl)
        (c4_covers_vert_l (by omega) (by omega))

/-- A cone of a `2(p - 2)`-wide bottom gap with top `TT` pair contains no extra edge. -/
theorem botTopTT_cone_clean {p q x₀ x₁ : Nat} (hp : 4 ≤ p) (hq : p ≤ q) (hpe : p % 2 = 0)
    {C : List MaxBiclique} (hC : IsProperMaxCover p q C) (hlen : C.length = p * q / 2 - 1)
    (hL5 : Lemma5Props p q C)
    (hEH : ∀ e ∈ nonSpecialEdges p q, 1 ≤ extraMult p q C e → e.isHoriz = false)
    (hx1_le : x₁ ≤ q - 2) (hx0 : MaxBiclique.c4 x₀ 0 ∈ C) (hx1 : MaxBiclique.c4 x₁ 0 ∈ C)
    (hno : ∀ x, x₀ < x → x < x₁ → MaxBiclique.c4 x 0 ∉ C)
    (h2s : x₁ - x₀ - 1 = 2 * (p - 2))
    (hcT1 : MaxBiclique.c4 (x₀ + p - 2) (p - 2) ∈ C)
    (hcT2 : MaxBiclique.c4 (x₀ + p - 1) (p - 2) ∈ C)
    {e : GridEdge} (hns : e ∈ nonSpecialEdges p q) (hcone : inBotGapCone x₀ x₁ e = true)
    (hex : 1 ≤ extraMult p q C e) : False := by
  cases e with
  | horiz _ _ => simp [inBotGapCone] at hcone
  | vert x y =>
    simp only [inBotGapCone, decide_eq_true_eq] at hcone; rw [mem_nonSpecialEdges_iff] at hns
    simp only [GridEdge.inGrid, decide_eq_true_eq] at hns
    have ⟨_, hbase, hforb⟩ := botGap_base_stars hp hq hL5 hx0 hx1 (by omega) hx1_le hno
    obtain ⟨s', h2s', _, hstars⟩ := botGap_stars hp hq hpe hC hlen hL5 hx0 hx1 (by omega) hx1_le hno
    have hs_eq : s' = p - 2 := by omega
    subst hs_eq
    have hdiag : ∀ j ≤ p - 2, MaxBiclique.c4 (x₀ + j) j ∈ C ∧ MaxBiclique.c4 (x₁ - j) j ∈ C :=
      fun j hj => by
        by_cases hjm : j < p - 2
        · exact botGap_slopes_noH hp hq hpe hC hlen hEH hx0 hx1 h2s' hx1_le hno hstars j (by omega)
        · have hje : j = p - 2 := by omega
          subst hje
          exact ⟨by rwa [← Nat.add_sub_assoc (by omega : 2 ≤ p)],
            by rwa [show x₁ - (p - 2) = x₀ + p - 1 by omega]⟩
    by_cases hyp : y = p - 2
    · subst hyp; have hxeq : x = x₀ + p - 1 := by omega
      subst hxeq
      have hact : isActiveLinkEdge p q C (.vert (x₀ + p - 1) (p - 2)) = true := by
        simp only [isActiveLinkEdge, decide_eq_true_eq, List.mem_range]; let k := p + q - 4 + (q - 2 - (x₀ + p - 1))
        have hk_lt : k < bdyRingLen p q := by simp only [bdyRingLen]; dsimp [k]; omega
        have hk1_lt : k + 1 < bdyRingLen p q := by simp only [bdyRingLen]; dsimp [k]; omega
        refine ⟨k, hk_lt, ?_, ?_⟩
        · simp only [linkAt, Bool.and_eq_true, bdyBit, decide_eq_true_eq]; rw [Nat.mod_eq_of_lt hk1_lt,
            bdySq_top (by dsimp [k]; omega) (by dsimp [k]; omega) (by dsimp [k]; omega),
            bdySq_top (by dsimp [k]; omega) (by dsimp [k]; omega) (by dsimp [k]; omega)]
          exact ⟨⟨hk_lt, by rwa [show q - 2 - (k - (p + q - 4)) = x₀ + p - 1 by dsimp [k]; omega]⟩,
            ⟨hk1_lt, by rwa [show q - 2 - (k + 1 - (p + q - 4)) = x₀ + p - 2 by dsimp [k]; omega]⟩⟩
        · simp only [linkSharedEdgeCoord, show ¬(k < q - 2) by dsimp [k]; omega,
            show ¬(k < p + q - 4) by dsimp [k]; omega, show k < p + 2 * q - 6 by dsimp [k]; omega, ↓reduceIte]
          congr 1; dsimp [k]; omega
      simp only [extraMult, hact, ↓reduceIte] at hex
      have hvin : (GridEdge.vert (x₀ + p - 1) (p - 2)).inGrid p q = true := by simp [GridEdge.inGrid]; omega
      have hsub : (C.filter (fun b => b.coversEdge p q (.vert (x₀ + p - 1) (p - 2)))).length ≤
          ([MaxBiclique.c4 (x₀ + p - 2) (p - 2), MaxBiclique.c4 (x₀ + p - 1) (p - 2)] : List MaxBiclique).length := by
        apply nodup_le_length_of_subset (nodup_filter_list _ hC.1); intro b hb; simp only [List.mem_filter] at hb
        rcases mem_C_of_covers_vert hC hvin hb.1 hb.2 with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
        · exact False.elim (not_mem_of_special_cover (by omega) hq hpe hC hlen
            (sp_horiz (x₀ + p - 2) (p - 2) hp hq (by omega) (by omega) (by omega) (by omega))
            hcT1 (c4_cov_h (x₀ + p - 2) (p - 2) _ _ (by omega) (by omega) rfl (by omega)) _ (by simp)
            (star_cov_h (x₀ + p - 2) (p - 2) _ _ (by omega) (by omega) (by omega) rfl) hb.1)
        · exact False.elim (star_forbids_c4_out_h (hx := x₀ + p - 2) (hy := p - 1) hL5 hb.1 hcT1
            (by simp [isBdyStar, MaxBiclique.isK13, isCornerVert]; omega)
            (by simp [isBdy4Cycle, MaxBiclique.inGrid]; omega) (by simp [isOutEdge, GridEdge.inGrid]; omega)
            (by omega) (by omega) (by omega) (by omega) (by omega) rfl (by omega))
        · simp
        · simp [show x₀ + p - 1 - 1 = x₀ + p - 2 by omega]
      simp only [List.length_cons, List.length_nil] at hsub; simp only [edgeMult] at hex; omega
    · have hylt : y < p - 2 := by omega
      have hact : isActiveLinkEdge p q C (.vert x y) = false := by
        cases h : isActiveLinkEdge p q C (.vert x y) with
        | false => rfl
        | true =>
          obtain ⟨hy0p, _, _, ha1, ha2⟩ := isActiveLinkEdge_vert_imp hp hq h; rcases hy0p with rfl | hyp'
          · if hx1' : x = x₀ + 1 then subst hx1'; exact False.elim (hno (x₀ + 1) (by omega) (by omega) ha2)
            else exact False.elim (hno (x - 1) (by omega) (by omega) ha1)
          · omega
      rw [extraMult, hact] at hex; simp only [Bool.false_eq_true, ↓reduceIte] at hex
      have hc_l : MaxBiclique.c4 (x - 1) y ∈ C → x = x₀ + y + 1 := fun hm =>
        if hne : x = x₀ + y + 1 then hne else False.elim (botGap_no_c4_below hp hq hpe hC hlen h2s' hx1_le hno hstars
          (by omega : y < min (p - 2) (p - 1)) (x - 1) (by omega) (by omega) hm)
      have hc_r : MaxBiclique.c4 x y ∈ C → x = x₁ - y := fun hm =>
        if hne : x = x₁ - y then hne else False.elim (botGap_no_c4_below hp hq hpe hC hlen h2s' hx1_le hno hstars
          (by omega : y < min (p - 2) (p - 1)) x (by omega) (by omega) hm)
      have hs_b : MaxBiclique.star x y ∈ C → (x - (x₀ + y)) % 2 = 0 := fun hm => by
        if hodd : (x - (x₀ + y)) % 2 = 0 then exact hodd else
          exfalso
          if hy0 : y = 0 then
            subst hy0; obtain ⟨k, hxk⟩ : ∃ k, x = x₀ + 2 * k + 1 := ⟨(x - x₀ - 1) / 2, by omega⟩
            rw [hxk] at hm; exact hforb k (by omega) hm
          else if hxl : x = x₀ + y + 1 then
            subst hxl; exact no_c4_star_horiz_of_noH hp hq hpe hC hlen hEH (by omega) (by omega) (by omega)
              (hdiag y (by omega)).1 hm (c4_cov_h (x₀ + y) y _ _ (by omega) (by omega) rfl (by omega))
              (star_cov_h (x₀ + y) y _ _ (by omega) (by omega) (by omega) rfl)
          else
            obtain ⟨k, hxk⟩ : ∃ k, x - 1 = x₀ + y + 2 + 2 * k := ⟨(x - (x₀ + y + 3)) / 2, by omega⟩
            exact not_mem_of_special_cover (by omega) hq hpe hC hlen
              (sp_horiz (x - 1) y hp hq (by omega) (by omega) (by omega) (by omega)) (hstars y (by omega) k (by omega))
              (star_cov_h (x - 1) y _ _ (by omega) (by omega) (by omega) rfl) _
              (by intro h; injection h with h' _; omega)
              (star_cov_h (x - 1) y _ _ (by omega) (by omega) (by omega) rfl) hm
      have hnst_l : x = x₀ + y + 1 → MaxBiclique.star x (y + 1) ∉ C := fun hxl hm => by
        subst hxl; exact no_c4_star_horiz_of_noH hp hq hpe hC hlen hEH (by omega) (by omega) (by omega)
          (hdiag (y + 1) (by omega)).1 hm (c4_cov_h (x₀ + y + 1) (y + 1) _ _ (by omega) (by omega) rfl (by omega))
          (star_cov_h (x₀ + y + 1) (y + 1) _ _ (by omega) (by omega) (by omega) rfl)
      have hnst_r : x = x₁ - y → MaxBiclique.star x (y + 1) ∉ C := fun hxr hm => by
        subst hxr
        exact no_c4_star_horiz_of_noH hp hq hpe hC hlen hEH (by omega) (by omega) (by omega)
          (hdiag (y + 1) (by omega)).2 hm (c4_cov_h (x₁ - y - 1) (y + 1) _ _ (by omega) (by omega) rfl (by omega))
          (star_cov_h (x₁ - y - 1) (y + 1) _ _ (by omega) (by omega) (by omega) rfl)
      have hs_t : MaxBiclique.star x (y + 1) ∈ C → (x - (x₀ + y)) % 2 = 1 := fun hm => by
        if heven : (x - (x₀ + y)) % 2 = 1 then exact heven else
          exfalso
          if hy2 : y + 1 = p - 2 then
            have hxeq : x = x₀ + p - 1 := by omega
            subst hxeq; exact no_c4_star_horiz_of_noH hp hq hpe hC hlen hEH (by omega) (by omega) (by omega)
              hcT1 hm (c4_cov_h (x₀ + p - 2) (p - 2) _ _ (by omega) (by omega) rfl (by omega))
              (star_cov_h (x₀ + p - 2) (p - 2) _ _ (by omega) (by omega) (by omega) hy2)
          else if hxr : x = x₁ - (y + 1) then
            subst hxr; exact no_c4_star_horiz_of_noH hp hq hpe hC hlen hEH (by omega) (by omega) (by omega)
              (hdiag (y + 1) (by omega)).2 hm
              (c4_cov_h (x₁ - (y + 1)) (y + 1) _ _ (by omega) (by omega) rfl (by omega))
              (star_cov_h (x₁ - (y + 1)) (y + 1) _ _ (by omega) (by omega) (by omega) rfl)
          else if hxlow : x + 1 ≤ x₀ + y + 2 then exact hnst_l (by omega) hm
          else
            obtain ⟨k, hkx⟩ : ∃ k, x + 1 = x₀ + (y + 1) + 2 + 2 * k := ⟨(x + 1 - (x₀ + (y + 1) + 2)) / 2, by omega⟩
            exact not_mem_of_special_cover (by omega) hq hpe hC hlen
              (sp_horiz x (y + 1) hp hq (by omega) (by omega) (by omega) (by omega))
              (hstars (y + 1) (by omega) k (by omega)) (star_cov_h x (y + 1) _ _ (by omega) (by omega) (by omega) rfl) _
              (by intro h; injection h with h' _; omega)
              (star_cov_h x (y + 1) _ _ (by omega) (by omega) (by omega) rfl) hm
      have hvin : (GridEdge.vert x y).inGrid p q = true := by simp [GridEdge.inGrid]; exact hns.1
      have hsub : (C.filter (fun b => b.coversEdge p q (.vert x y))).length ≤ 1 := by
        let w : List MaxBiclique :=
          if x = x₀ + y + 1 then [.c4 (x - 1) y] else if x = x₁ - y then [.c4 x y]
          else if (x - (x₀ + y)) % 2 = 0 then [.star x y] else [.star x (y + 1)]
        have hw_len : w.length ≤ 1 := by
          dsimp [w]
          split
          · simp
          · split
            · simp
            · split <;> simp
        refine Nat.le_trans (nodup_le_length_of_subset (nodup_filter_list _ hC.1) fun b hb => ?_) hw_len
        simp only [List.mem_filter] at hb
        rcases mem_C_of_covers_vert hC hvin hb.1 hb.2 with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
        · have hev := hs_b hb.1
          by_cases c1 : x = x₀ + y + 1 <;> by_cases c2 : x = x₁ - y <;>
            simp [w, c1, c2, hev] <;> omega
        · have hodd := hs_t hb.1
          by_cases c1 : x = x₀ + y + 1
          · exact False.elim (hnst_l c1 hb.1)
          · by_cases c2 : x = x₁ - y; · exact False.elim (hnst_r c2 hb.1)
            · simp [w, c1, c2, hodd]
        · have hxr := hc_r hb.1; simp [w, hxr, show x₁ - y ≠ x₀ + y + 1 by omega]
        · simp [w, hc_l hb.1]
      simp only [edgeMult] at hex; omega

/-- Bottom gap witness extracted from `internalGaps (botSideBits p q C)`. -/
private theorem botSideBits_get {p q : Nat} (hp : 4 ≤ p) (hq : p ≤ q) (C : List MaxBiclique)
    {i : Nat} (hi : i < q - 1) :
    (botSideBits p q C)[i]'(by simp [botSideBits, bdySlice]; exact hi) = true ↔ MaxBiclique.c4 i 0 ∈ C := by
  have hiN : i < bdyRingLen p q := by simp only [bdyRingLen]; omega
  simp only [botSideBits, bdySlice, List.getElem_map, List.getElem_range]
  rw [Nat.zero_add, Nat.mod_eq_of_lt hiN]; simp only [bdyBit, hiN, true_and, decide_eq_true_eq]
  by_cases hlt : i < q - 2
  · simp [bdySquareCoord, hlt]
  · simp only [bdySquareCoord, hlt, ↓reduceIte, show i < p + q - 4 by omega]
    rw [show i - (q - 2) = 0 by omega, show q - 2 = i by omega]

/-- Internal gaps on `botSideBits` witness strictly separated boundary `C_4` endpoints. -/
theorem botSideBits_gap_c4 {p q : Nat} (hp : 4 ≤ p) (hq : p ≤ q)
    {C : List MaxBiclique} {x₀ x₁ : Nat} (hg : (x₀, x₁) ∈ internalGaps (botSideBits p q C)) :
    x₀ + 1 < x₁ ∧ x₁ ≤ q - 2 ∧ MaxBiclique.c4 x₀ 0 ∈ C ∧ MaxBiclique.c4 x₁ 0 ∈ C ∧
      ∀ x, x₀ < x → x < x₁ → MaxBiclique.c4 x 0 ∉ C := by
  obtain ⟨h12, h2len, ⟨_, h1t⟩, ⟨_, h2t⟩, hmid⟩ := internalGaps_spec hg
  have hlen_b : (botSideBits p q C).length = q - 1 := by simp [botSideBits, bdySlice]
  rw [hlen_b] at h2len
  exact ⟨h12, by omega, (botSideBits_get hp hq C (by omega)).mp h1t,
    (botSideBits_get hp hq C (by omega)).mp h2t, fun x hx1 hx2 hm => by
      obtain ⟨_, hmf⟩ := hmid x hx1 hx2
      have hmt : (botSideBits p q C)[x]'(by rw [hlen_b]; omega) = true := (botSideBits_get hp hq C (by omega)).mpr hm
      rw [hmt] at hmf; cases hmf⟩

/-- Any internal gap on `botSideBits` either hosts a vertical `extraMult ≥ 1` edge in its
diagonal cone or has width `2*(p-2)` with top-border `TT` 4-cycles. -/
theorem botSideBits_gap_witness {p q : Nat} (hp : 4 ≤ p) (hq : p ≤ q) (hpe : p % 2 = 0)
    {C : List MaxBiclique} (hC : IsProperMaxCover p q C) (hlen : C.length = p * q / 2 - 1)
    (hL5 : Lemma5Props p q C) {g : Nat × Nat} (hg : g ∈ internalGaps (botSideBits p q C)) :
    (∃ e, e ∈ nonSpecialEdges p q ∧ inBotGapCone g.1 g.2 e = true ∧
      e.isHoriz = false ∧ 1 ≤ extraMult p q C e) ∨
    (g.2 - g.1 - 1 = 2 * (p - 2) ∧ MaxBiclique.c4 (g.1 + p - 2) (p - 2) ∈ C ∧
      MaxBiclique.c4 (g.1 + p - 1) (p - 2) ∈ C) := by
  obtain ⟨h12, hx1_le, hx0, hx1, hno⟩ := botSideBits_gap_c4 hp hq hg
  exact botGap_dichotomy hp hq hpe hC hlen hL5 hx1_le h12 hx0 hx1 hno

/-- Top gap witness extracted from `internalGaps (topSideBits p q C)` via `180°` half-turn. -/
theorem topSideBits_gap_witness {p q : Nat} (hp : 4 ≤ p) (hq : p ≤ q) (hpe : p % 2 = 0)
    {C : List MaxBiclique} (hC : IsProperMaxCover p q C) (hlen : C.length = p * q / 2 - 1)
    (hL5 : Lemma5Props p q C) {g : Nat × Nat} (hg : g ∈ internalGaps (topSideBits p q C)) :
    (∃ e, e ∈ nonSpecialEdges p q ∧ inTopGapCone p q g.1 g.2 e = true ∧
      e.isHoriz = false ∧ 1 ≤ extraMult p q C e) ∨
    (g.2 - g.1 - 1 = 2 * (p - 2) ∧ MaxBiclique.c4 (q - 2 - (g.1 + p - 1)) 0 ∈ C ∧
      MaxBiclique.c4 (q - 2 - (g.1 + p - 2)) 0 ∈ C) := by
  have hIn := isProperMaxCover_all_inGrid hC; rw [← botSideBits_flip hp hq hIn] at hg
  have hC' := isProperMaxCover_flip hC
  have hlen' : (C.map (flipMaxB p q)).length = p * q / 2 - 1 := by simp [hlen]
  rcases botSideBits_gap_witness hp hq hpe hC' hlen' (lemma5Props_flip hL5) hg with
    ⟨e', he'_ns, hcone', hhor', hex'⟩ | ⟨hw, hT1, hT2⟩
  · rw [mem_nonSpecialEdges_iff] at he'_ns
    let e := flipEdge p q e'; have hein : e.inGrid p q = true := flipEdge_inGrid he'_ns.1
    have hinv : flipEdge p q e = e' := flipEdge_invol he'_ns.1; refine Or.inl ⟨e, ?_, ?_, ?_, ?_⟩
    · rw [mem_nonSpecialEdges_iff]; exact ⟨hein, by rw [← inSpecialEdges_flip hein, hinv]; exact he'_ns.2⟩
    · simp only [inTopGapCone, hinv]; exact hcone'
    · cases e' <;> exact hhor'
    · rw [← extraMult_flip hp hq hIn hein, hinv]; exact hex'
  · have h2len := (internalGaps_spec hg).2.1
    simp [botSideBits, bdySlice] at h2len
    have hin1 : (MaxBiclique.c4 (q - 2 - (g.1 + p - 1)) 0).inGrid p q = true := by simp [MaxBiclique.inGrid]; omega
    have hin2 : (MaxBiclique.c4 (q - 2 - (g.1 + p - 2)) 0).inGrid p q = true := by simp [MaxBiclique.inGrid]; omega
    have hf1 : flipMaxB p q (.c4 (q - 2 - (g.1 + p - 1)) 0) = .c4 (g.1 + p - 1) (p - 2) := by
      simp [flipMaxB, show q - 2 - (q - 2 - (g.1 + p - 1)) = g.1 + p - 1 by omega]
    have hf2 : flipMaxB p q (.c4 (q - 2 - (g.1 + p - 2)) 0) = .c4 (g.1 + p - 2) (p - 2) := by
      simp [flipMaxB, show q - 2 - (q - 2 - (g.1 + p - 2)) = g.1 + p - 2 by omega]
    exact Or.inr ⟨hw, (mem_flipCover_iff hIn hin1).mp (hf1 ▸ hT2),
      (mem_flipCover_iff hIn hin2).mp (hf2 ▸ hT1)⟩

/-- Under `E_H = 0`, any `Bot` gap whose cone contains a unique vertical `extraMult ≥ 1` edge
`(xS, yS)` has exact half-width `s ∈ {yS, yS + 1}` (`2 * yS ≤ x₁ - x₀ - 1 ≤ 2 * (yS + 1)`). -/
theorem botGap_width_bound {p q : Nat} (hp : 4 ≤ p) (hq : p ≤ q) (hpe : p % 2 = 0)
    {C : List MaxBiclique} (hC : IsProperMaxCover p q C) (hlen : C.length = p * q / 2 - 1)
    (hL5 : Lemma5Props p q C)
    (hEH : ∀ e ∈ nonSpecialEdges p q, 1 ≤ extraMult p q C e → e.isHoriz = false)
    {x₀ x₁ xS yS : Nat} (hx1_le : x₁ ≤ q - 2) (hgap : x₀ + 1 < x₁)
    (hx0 : MaxBiclique.c4 x₀ 0 ∈ C) (hx1 : MaxBiclique.c4 x₁ 0 ∈ C)
    (hno : ∀ x, x₀ < x → x < x₁ → MaxBiclique.c4 x 0 ∉ C)
    (hwit : GridEdge.vert xS yS ∈ nonSpecialEdges p q)
    (hcone : inBotGapCone x₀ x₁ (.vert xS yS) = true)
    (hex : 1 ≤ extraMult p q C (.vert xS yS))
    (huniq : ∀ e, e ∈ nonSpecialEdges p q → inBotGapCone x₀ x₁ e = true →
      1 ≤ extraMult p q C e → e = .vert xS yS) :
    2 * yS ≤ x₁ - x₀ - 1 ∧ x₁ - x₀ - 1 ≤ 2 * (yS + 1) ∧ (x₁ - x₀ - 1) % 2 = 0 ∧
      (x₁ - x₀ - 1 = 2 * yS → yS < p - 2 ∧ MaxBiclique.c4 (xS - 1) yS ∈ C ∧ MaxBiclique.c4 xS yS ∈ C) ∧
      (x₁ - x₀ - 1 = 2 * (yS + 1) →
        ∃ sy, MaxBiclique.star xS sy ∈ C ∧ (MaxBiclique.star xS sy).coversEdge p q (.vert xS yS) = true) := by
  obtain ⟨s, h2s, hs_pos, hstars⟩ := botGap_stars hp hq hpe hC hlen hL5 hx0 hx1 hgap hx1_le hno
  have hltp : s ≤ p - 1 := by
    if hlt : s ≤ p - 1 then exact hlt else
      exfalso; have hsp : p ≤ s := by omega
      obtain ⟨hcL, hcR⟩ := botGap_slopes_noH hp hq hpe hC hlen hEH hx0 hx1 h2s hx1_le hno hstars (p - 2) (by omega)
      have hstL := hstars (p - 2) (by omega) 0 (by omega)
      rw [show x₀ + (p - 2) + 2 + 2 * 0 = x₀ + p by omega] at hstL
      have hstR := hstars (p - 2) (by omega) (s - p + 1) (by omega)
      rw [show x₀ + (p - 2) + 2 + 2 * (s - p + 1) = x₁ - p + 1 by omega] at hstR
      have hwL := botGap_apex_hi_left hp hq hC hL5 h2s (by omega) hx1_le
        (by simpa [Nat.add_sub_assoc (by omega : 2 ≤ p)] using hcL) hstL
      have hwR := botGap_apex_hi_right hp hq hC hL5 h2s hsp hx1_le hcR hstR
      have heq := (huniq (.vert (x₀ + p) (p - 2)) hwL.1 hwL.2.1 hwL.2.2).trans
        (huniq (.vert (x₁ - p + 1) (p - 2)) hwR.1 hwR.2.1 hwR.2.2).symm
      injection heq with hx _; omega
  by_cases hsp1 : s = p - 1
  · subst hsp1
    obtain ⟨hcL, _⟩ := botGap_slopes_noH hp hq hpe hC hlen hEH hx0 hx1 h2s hx1_le hno hstars (p - 2) (by omega)
    have hstL := hstars (p - 2) (by omega) 0 (by omega)
    rw [show x₀ + (p - 2) + 2 + 2 * 0 = x₀ + p by omega] at hstL
    have hwL := botGap_apex_hi_left hp hq hC hL5 h2s (Nat.le_refl _) hx1_le
      (by simpa [Nat.add_sub_assoc (by omega : 2 ≤ p)] using hcL) hstL
    have heq := huniq _ hwL.1 hwL.2.1 hwL.2.2
    injection heq with hx hy; subst hx; subst hy
    refine ⟨by omega, by omega, by omega, fun h => by exfalso; omega, fun _ => ?_⟩
    exact ⟨p - 2, hstL, star_covers_vert_b (by omega) (by omega)⟩
  · obtain ⟨hcL, hcR⟩ := botGap_slopes_noH hp hq hpe hC hlen hEH hx0 hx1 h2s hx1_le hno hstars (s - 1) (by omega)
    rcases botGap_apex_lo hp hq hpe hC hlen h2s hs_pos (by omega) hx1_le hno hstars hcL hcR with
      ⟨x, y, hw, htag⟩ | ⟨rfl, hcT1, hcT2⟩
    · have heq := huniq _ hw.1 hw.2.1 hw.2.2
      injection heq with hx hy; subst hx; subst hy
      rcases htag with ⟨rfl, sy, hsm, hcov⟩ | ⟨rfl, hc1, hc2⟩
      · exact ⟨by omega, by omega, by omega, fun h => by exfalso; omega, fun _ => ⟨sy, hsm, hcov⟩⟩
      · refine ⟨by omega, by omega, by omega, fun _ => ⟨?_, hc1, hc2⟩, fun h => by exfalso; omega⟩
        apply Classical.byContradiction; intro hge
        have hy_eq : y = p - 2 := by simp only [inBotGapCone, decide_eq_true_eq] at hcone; omega
        have hx_eq : x = x₀ + p - 1 := by simp only [inBotGapCone, decide_eq_true_eq] at hcone; omega
        subst hy_eq; subst hx_eq
        exact botTopTT_cone_clean hp hq hpe hC hlen hL5 hEH hx1_le hx0 hx1 hno (by omega)
          (by rwa [show x₀ + p - 1 - 1 = x₀ + p - 2 by omega] at hc1) hc2 hwit hcone hex
    · exact False.elim (botTopTT_cone_clean hp hq hpe hC hlen hL5 hEH hx1_le hx0 hx1 hno
        h2s hcT1 hcT2 hwit hcone hex)

private theorem flip_nonSpecial_extra {p q : Nat} (hp : 4 ≤ p) (hq : p ≤ q)
    {C : List MaxBiclique} (hIn : ∀ b ∈ C, b.inGrid p q = true) {e : GridEdge}
    (he : e ∈ nonSpecialEdges p q) :
    flipEdge p q e ∈ nonSpecialEdges p q ∧
      extraMult p q (C.map (flipMaxB p q)) (flipEdge p q e) = extraMult p q C e := by
  rw [mem_nonSpecialEdges_iff] at he ⊢
  exact ⟨⟨flipEdge_inGrid he.1, by rw [inSpecialEdges_flip he.1]; exact he.2⟩, extraMult_flip hp hq hIn he.1⟩

/-- Under `E_H = 0`, any `Top` gap whose cone contains a unique vertical `extraMult ≥ 1` edge
`(xS, yS)` has `2 * (p - 2 - yS) ≤ u₁ - u₀ - 1 ≤ 2 * (p - 1 - yS)` and exact `c4`/`star` tags. -/
theorem topGap_width_bound {p q : Nat} (hp : 4 ≤ p) (hq : p ≤ q) (hpe : p % 2 = 0)
    {C : List MaxBiclique} (hC : IsProperMaxCover p q C) (hlen : C.length = p * q / 2 - 1)
    (hL5 : Lemma5Props p q C)
    (hEH : ∀ e ∈ nonSpecialEdges p q, 1 ≤ extraMult p q C e → e.isHoriz = false)
    {u₀ u₁ xS yS : Nat} (hg : (u₀, u₁) ∈ internalGaps (topSideBits p q C))
    (hwit : GridEdge.vert xS yS ∈ nonSpecialEdges p q)
    (hcone : inTopGapCone p q u₀ u₁ (.vert xS yS) = true)
    (hex : 1 ≤ extraMult p q C (.vert xS yS))
    (huniq : ∀ e, e ∈ nonSpecialEdges p q → inTopGapCone p q u₀ u₁ e = true →
      1 ≤ extraMult p q C e → e = .vert xS yS) :
    2 * (p - 2 - yS) ≤ u₁ - u₀ - 1 ∧ u₁ - u₀ - 1 ≤ 2 * (p - 1 - yS) ∧ (u₁ - u₀ - 1) % 2 = 0 ∧
      (u₁ - u₀ - 1 = 2 * (p - 2 - yS) → 1 ≤ yS ∧ MaxBiclique.c4 (xS - 1) yS ∈ C ∧ MaxBiclique.c4 xS yS ∈ C) ∧
      (u₁ - u₀ - 1 = 2 * (p - 1 - yS) →
        ∃ sy, MaxBiclique.star xS sy ∈ C ∧ (MaxBiclique.star xS sy).coversEdge p q (.vert xS yS) = true) := by
  have hIn := isProperMaxCover_all_inGrid hC
  have hEH' : ∀ e ∈ nonSpecialEdges p q, 1 ≤ extraMult p q (C.map (flipMaxB p q)) e →
      e.isHoriz = false := fun e hns hex' => by
    obtain ⟨hns', _⟩ := flip_nonSpecial_extra hp hq hIn hns; have hfl := flip_nonSpecial_extra hp hq hIn hns'
    have he_in := ((mem_nonSpecialEdges_iff p q _).mp hns).1; rw [flipEdge_invol he_in] at hfl
    have hh := hEH _ hns' (by rw [← hfl.2]; exact hex'); cases e <;> exact hh
  rw [← botSideBits_flip hp hq hIn] at hg; obtain ⟨h12, hx1_le, hu0, hu1, hno⟩ := botSideBits_gap_c4 hp hq hg
  obtain ⟨hfe_ns, hfe_ex⟩ := flip_nonSpecial_extra hp hq hIn hwit
  have hfe_uniq : ∀ e, e ∈ nonSpecialEdges p q → inBotGapCone u₀ u₁ e = true →
      1 ≤ extraMult p q (C.map (flipMaxB p q)) e → e = flipEdge p q (.vert xS yS) := fun e he he_c he_x => by
    obtain ⟨hfl_ns, _⟩ := flip_nonSpecial_extra hp hq hIn he; have he_in := ((mem_nonSpecialEdges_iff p q _).mp he).1
    have hfl_c : inTopGapCone p q u₀ u₁ (flipEdge p q e) = true := by
      simp only [inTopGapCone, flipEdge_invol he_in]; exact he_c
    have hxm := extraMult_flip hp hq hIn (flipEdge_inGrid he_in); rw [flipEdge_invol he_in] at hxm
    have hfl_eq := huniq _ hfl_ns hfl_c (hxm ▸ he_x); have hinv := congrArg (flipEdge p q) hfl_eq
    rwa [flipEdge_invol he_in] at hinv
  have hy_bd : yS ≤ p - 2 := by
    have := ((mem_nonSpecialEdges_iff p q _).mp hwit).1; simp only [GridEdge.inGrid, decide_eq_true_eq] at this; omega
  have hb := botGap_width_bound hp hq hpe (isProperMaxCover_flip hC) (by simp [hlen])
    (lemma5Props_flip hL5) hEH' hx1_le h12 hu0 hu1 hno hfe_ns hcone
    (by simp only [flipEdge] at hfe_ex; rwa [hfe_ex]) hfe_uniq
  refine ⟨by omega, by omega, hb.2.2.1, fun hw => ?_, fun hw => ?_⟩
  · obtain ⟨hylt, hc1, hc2⟩ := hb.2.2.2.1 (by omega)
    have hx_bd : 1 ≤ xS ∧ xS + 1 < q := by
      simp only [inTopGapCone, flipEdge, inBotGapCone, decide_eq_true_eq] at hcone; omega
    have hin1 : (MaxBiclique.c4 (xS - 1) yS).inGrid p q = true := by simp [MaxBiclique.inGrid]; omega
    have hin2 : (MaxBiclique.c4 xS yS).inGrid p q = true := by simp [MaxBiclique.inGrid]; omega
    refine ⟨by omega, (mem_flipCover_iff hIn hin1).mp ?_, (mem_flipCover_iff hIn hin2).mp ?_⟩
    · simpa [flipMaxB, show q - 2 - (xS - 1) = q - 1 - xS by omega] using hc2
    · simpa [flipMaxB, show q - 2 - xS = q - 1 - xS - 1 by omega] using hc1
  · obtain ⟨sy', hsm, hcov⟩ := hb.2.2.2.2 (by omega)
    have hsy_bd : sy' < p := by
      simp only [MaxBiclique.coversEdge, MaxBiclique.inGrid, Bool.and_eq_true, decide_eq_true_eq] at hcov
      exact hcov.1.2.2
    have hxin : xS < q := by
      have := ((mem_nonSpecialEdges_iff p q _).mp hwit).1
      simp only [GridEdge.inGrid, decide_eq_true_eq] at this; exact this.1
    have hin : (MaxBiclique.star xS (p - 1 - sy')).inGrid p q = true := by simp [MaxBiclique.inGrid]; omega
    refine ⟨p - 1 - sy', (mem_flipCover_iff hIn hin).mp ?_, ?_⟩
    · simpa [flipMaxB, show q - 1 - xS = q - 1 - xS by rfl, show p - 1 - (p - 1 - sy') = sy' by omega] using hsm
    · have hfl := flipMaxB_coversEdge hin ((mem_nonSpecialEdges_iff p q _).mp hwit).1
        (b := .star xS (p - 1 - sy')) (e := .vert xS yS)
      simp only [flipMaxB, flipEdge, show p - 1 - (p - 1 - sy') = sy' by omega] at hfl
      rw [← hfl]; exact hcov

/-! ## Section 4: Claims 10–11, Lemma 6, and Theorem 1 -/

/-- Internal boundary gap endpoint pairs are pairwise distinct. -/
theorem internalGaps_nodup (bs : List Bool) : (internalGaps bs).Nodup := by
  suffices h : ∀ {gs : List (Nat × Nat)}, gs.Pairwise (fun g₁ g₂ => g₁.2 ≤ g₂.1) →
      (∀ g ∈ gs, g.1 < g.2) → gs.Nodup from
    h (internalGaps_pairwise bs) (fun _ hg => Nat.lt_of_succ_lt (internalGaps_spec hg).1)
  intro gs; induction gs with
  | nil => intro _ _; exact List.nodup_nil
  | cons g t ih =>
    intro hpw hst; rcases List.pairwise_cons.mp hpw with ⟨hgt, hpt⟩
    exact List.nodup_cons.mpr ⟨fun hm => Nat.not_lt.mpr (hgt g hm) (hst g List.mem_cons_self),
      ih hpt (fun x hx => hst x (List.mem_cons_of_mem _ hx))⟩

private theorem eq_one_and_mem_of_length_eq_listSum {α β : Type} [DecidableEq α]
    (L : List α) (f : α → Nat) (Ws : List β) (hnd : Ws.Nodup) (hLnd : L.Nodup)
    (w : β → α) (hw : ∀ x ∈ Ws, w x ∈ L ∧ 1 ≤ f (w x))
    (hinj : ∀ x₁ ∈ Ws, ∀ x₂ ∈ Ws, w x₁ = w x₂ → x₁ = x₂) (heq : Ws.length = listSum L f) :
    ∀ a ∈ L, 1 ≤ f a → f a = 1 ∧ a ∈ Ws.map w := by
  suffices hgen : ∀ L' : List α, L'.Nodup → ∀ S : List α, S.Nodup →
      (∀ a ∈ S, a ∈ L' ∧ 1 ≤ f a) → S.length = listSum L' f →
      ∀ a ∈ L', 1 ≤ f a → f a = 1 ∧ a ∈ S from
    hgen L hLnd (Ws.map w) (nodup_map_of_injOn Ws w hnd hinj)
      (fun a ha => by rw [List.mem_map] at ha; obtain ⟨x, hx, rfl⟩ := ha; exact hw x hx)
      (by simpa [List.length_map] using heq)
  intro L'; induction L' with
  | nil => intro _ _ _ _ _ a ha; cases ha
  | cons x t ih =>
    intro hL'nd S hSnd hSub hlen; have ht_nd : t.Nodup := (List.nodup_cons.mp hL'nd).2
    by_cases hxS : x ∈ S
    · obtain ⟨S₁, S₂, rfl⟩ := List.append_of_mem hxS
      rcases List.nodup_append.mp hSnd with ⟨h1, h2, hdisj⟩; have h2' := List.nodup_cons.mp h2
      have hS'_nd : (S₁ ++ S₂).Nodup := List.nodup_append.mpr
        ⟨h1, h2'.2, fun a ha b hb => hdisj a ha b (List.mem_cons_of_mem x hb)⟩
      have hx_not : x ∉ S₁ ++ S₂ := fun hm => by
        rcases List.mem_append.mp hm with m | m
        · exact hdisj x m x List.mem_cons_self rfl
        · exact h2'.1 m
      have hS'_sub : ∀ a ∈ S₁ ++ S₂, a ∈ t ∧ 1 ≤ f a := fun a ha => by
        have hm : a ∈ S₁ ++ x :: S₂ := List.mem_append.mpr
          (Or.elim (List.mem_append.mp ha) Or.inl (fun m => Or.inr (List.mem_cons_of_mem _ m)))
        rcases List.mem_cons.mp (hSub a hm).1 with rfl | hat; exact False.elim (hx_not ha); exact ⟨hat, (hSub a hm).2⟩
      have hfx : 1 ≤ f x := (hSub x (List.mem_append_right _ List.mem_cons_self)).2
      have hle := length_le_listSum_of_witness t f (S₁ ++ S₂) hS'_nd id hS'_sub (fun _ _ _ _ h => h)
      simp only [List.length_append, List.length_cons, listSum_cons] at hlen; rw [List.length_append] at hle
      have ih' := ih ht_nd (S₁ ++ S₂) hS'_nd hS'_sub (by rw [List.length_append]; omega)
      intro a ha hfa; rcases List.mem_cons.mp ha with rfl | hat
      · exact ⟨by omega, List.mem_append_right _ List.mem_cons_self⟩
      · obtain ⟨hf, hm⟩ := ih' a hat hfa
        exact ⟨hf, List.mem_append.mpr
          (Or.elim (List.mem_append.mp hm) Or.inl (fun m => Or.inr (List.mem_cons_of_mem _ m)))⟩
    · have hS_sub : ∀ a ∈ S, a ∈ t ∧ 1 ≤ f a := fun a ha => by
        rcases List.mem_cons.mp (hSub a ha).1 with rfl | hat; exact False.elim (hxS ha); exact ⟨hat, (hSub a ha).2⟩
      have hle := length_le_listSum_of_witness t f S hSnd id hS_sub (fun _ _ _ _ h => h)
      rw [listSum_cons] at hlen; have ih' := ih ht_nd S hSnd hS_sub (by omega)
      intro a ha hfa; rcases List.mem_cons.mp ha with rfl | hat
      · omega
      · exact ih' a hat hfa

private theorem hasThreeConsec_iff (acc : Nat) (xs : List Bool) :
    hasThreeConsec acc xs = true ↔ ∃ r ∈ splitRuns acc xs, 3 ≤ r := by
  induction xs generalizing acc with
  | nil => by_cases h0 : acc = 0 <;> simp [hasThreeConsec, splitRuns, h0]
  | cons b t ih =>
    cases b
    · by_cases h0 : acc = 0 <;> simp [hasThreeConsec, splitRuns, h0, ih 0]
    · simp [hasThreeConsec, splitRuns, ih (acc + 1)]

private theorem no_three_consec_bdyBit {p q : Nat} {C : List MaxBiclique}
    (hex : ∃ k₀ < bdyRingLen p q, bdyBit p q C k₀ = false) (hle2 : ∀ r ∈ fenceLengths p q C, r ≤ 2) :
    ∀ j < bdyRingLen p q, ¬(bdyBit p q C j = true ∧ bdyBit p q C ((j + 1) % bdyRingLen p q) = true ∧
      bdyBit p q C ((j + 2) % bdyRingLen p q) = true) := by
  intro j hj ⟨hb1, hb2, hb3⟩; let n := bdyRingLen p q
  have hfind : ∃ k₀, (List.range n).find? (fun k => !bdyBit p q C k) = some k₀ := by
    cases hf : (List.range n).find? (fun k => !bdyBit p q C k) with
    | some k₀ => exact ⟨k₀, rfl⟩
    | none => exfalso; obtain ⟨k, hk, hkf⟩ := hex
              have hn := List.find?_eq_none.mp hf k (List.mem_range.mpr hk); simp [hkf] at hn
  obtain ⟨k₀, hk₀⟩ := hfind
  have hk0_f : bdyBit p q C k₀ = false := by simpa using List.find?_some hk₀
  have hk0_lt : k₀ < n := List.mem_range.mp (List.mem_of_find?_eq_some hk₀)
  obtain ⟨hrot_len, hrot_get⟩ := bdyRing_rot_get n k₀ hk0_lt
  let rot := (List.range n).drop (k₀ + 1) ++ (List.range n).take (k₀ + 1); let ys := rot.map (bdyBit p q C)
  have hys_len : ys.length = n := by rw [List.length_map]; exact hrot_len
  let j0 := (j + n - (k₀ + 1)) % n; have hj0_lt : j0 < n := Nat.mod_lt _ (by omega)
  have hidx : (k₀ + 1 + j0) % n = j := by
    dsimp only [j0]
    by_cases hle : k₀ + 1 ≤ j
    · rw [show j + n - (k₀ + 1) = n + (j - (k₀ + 1)) by omega, Nat.add_mod_left,
        Nat.mod_eq_of_lt (by omega : j - (k₀ + 1) < n), show k₀ + 1 + (j - (k₀ + 1)) = j by omega, Nat.mod_eq_of_lt hj]
    · rw [Nat.mod_eq_of_lt (by omega : j + n - (k₀ + 1) < n),
        show k₀ + 1 + (j + n - (k₀ + 1)) = n + j by omega, Nat.add_mod_left, Nat.mod_eq_of_lt hj]
  have hmodk0 : ∀ t, (k₀ + 1 + t) % n = (j + 1) % n → t = n - 1 → False := fun t heq ht => by
    rw [ht, show k₀ + 1 + (n - 1) = n + k₀ by omega, Nat.add_mod_left, Nat.mod_eq_of_lt hk0_lt] at heq
    rw [← heq, hk0_f] at hb2; cases hb2
  have hj0_ne1 : j0 ≠ n - 1 := fun ht => by
    rw [ht, show k₀ + 1 + (n - 1) = n + k₀ by omega, Nat.add_mod_left, Nat.mod_eq_of_lt hk0_lt] at hidx
    rw [← hidx, hk0_f] at hb1; cases hb1
  have hj0_ne2 : j0 + 1 ≠ n - 1 := hmodk0 (j0 + 1) (by
    rw [show k₀ + 1 + (j0 + 1) = (k₀ + 1 + j0) + 1 by omega, ← Nat.mod_add_mod, hidx])
  have hi2 : j0 + 2 < n := by omega
  have hthree : hasThreeConsec 0 ys = true := by
    apply hasThreeConsec_of_three ys 0 j0 (by rw [hys_len, Nat.zero_add]; exact hi2)
    intro k hk; simp only [Nat.not_lt_zero, ↓reduceIte, Nat.sub_zero]
    have hkn : k < n := by rcases hk with rfl | rfl | rfl <;> omega
    rw [List.getElem?_eq_getElem (by rw [hys_len]; exact hkn), Option.getD_some]
    dsimp only [ys]; rw [List.getElem_map, hrot_get k hkn]; rcases hk with rfl | rfl | rfl
    · rwa [hidx]
    · rw [show k₀ + 1 + (j0 + 1) = (k₀ + 1 + j0) + 1 by omega, ← Nat.mod_add_mod, hidx]; exact hb2
    · rw [show k₀ + 1 + (j0 + 2) = (k₀ + 1 + j0) + 2 by omega, ← Nat.mod_add_mod, hidx]; exact hb3
  have hfl_eq : fenceLengths p q C = splitRuns 0 ys := by
    change (match (List.range n).find? (fun k => !bdyBit p q C k) with
      | none => if n = 0 then [] else [n] | some k₀' => splitRuns 0 _) = splitRuns 0 ys; rw [hk₀]
  obtain ⟨r, hr, hr3⟩ := (hasThreeConsec_iff 0 ys).mp hthree; have hbad := hle2 r (hfl_eq ▸ hr); omega

/-- Bundled Claim 10 invariants for any normalized cover `C` of size `p * q / 2 - 1`. -/
structure Claim10Props (p q : Nat) (C : List MaxBiclique) : Prop where
  bot_mem_true : true ∈ botSideBits p q C
  top_mem_true : true ∈ topSideBits p q C
  left_one_run : trueRunCount (leftSideBits p q C) = 1
  right_one_run : trueRunCount (rightSideBits p q C) = 1
  no_horiz_extra : ∀ e ∈ nonSpecialEdges p q, 1 ≤ extraMult p q C e → e.isHoriz = false
  extra_le_one : ∀ e ∈ nonSpecialEdges p q, 1 ≤ extraMult p q C e → extraMult p q C e = 1
  extra_in_botCone : ∀ e ∈ nonSpecialEdges p q, 1 ≤ extraMult p q C e →
    ∃ g ∈ internalGaps (botSideBits p q C), inBotGapCone g.1 g.2 e = true
  extra_in_topCone : ∀ e ∈ nonSpecialEdges p q, 1 ≤ extraMult p q C e →
    ∃ g ∈ internalGaps (topSideBits p q C), inTopGapCone p q g.1 g.2 e = true
  fence_le_two : ∀ r ∈ fenceLengths p q C, r ≤ 2
  tt_eq_fence2 : ∀ k, k < bdyRingLen p q → bdyBit p q C k = true →
    bdyBit p q C ((k + 1) % bdyRingLen p q) = true →
    (∃ g ∈ internalGaps (topSideBits p q C), g.2 - g.1 - 1 = 2 * (p - 2) ∧
      k = q - 2 - (g.1 + p - 1) ∧ 2 ≤ k ∧ k ≤ q - 5) ∨
    (∃ g ∈ internalGaps (botSideBits p q C), g.2 - g.1 - 1 = 2 * (p - 2) ∧
      k = q + p - 4 + (q - 2 - (g.1 + p - 1)) ∧ q + p - 2 ≤ k ∧ k ≤ 2 * q - 5)
  botCone_uniq : ∀ g ∈ internalGaps (botSideBits p q C), ∀ e₁ ∈ nonSpecialEdges p q,
    ∀ e₂ ∈ nonSpecialEdges p q, inBotGapCone g.1 g.2 e₁ = true → inBotGapCone g.1 g.2 e₂ = true →
    1 ≤ extraMult p q C e₁ → 1 ≤ extraMult p q C e₂ → e₁ = e₂
  topCone_uniq : ∀ g ∈ internalGaps (topSideBits p q C), ∀ e₁ ∈ nonSpecialEdges p q,
    ∀ e₂ ∈ nonSpecialEdges p q, inTopGapCone p q g.1 g.2 e₁ = true → inTopGapCone p q g.1 g.2 e₂ = true →
    1 ≤ extraMult p q C e₁ → 1 ≤ extraMult p q C e₂ → e₁ = e₂

private theorem cone_gap_le_and_exact (nsV : List GridEdge) (f : GridEdge → Nat)
    (hnsV_nd : nsV.Nodup) (gs : List (Nat × Nat)) (hgs_nd : gs.Nodup)
    (cone : (Nat × Nat) → GridEdge → Bool)
    (hdisj : ∀ g₁ ∈ gs, ∀ g₂ ∈ gs, g₁ ≠ g₂ → ∀ e, cone g₁ e = true → cone g₂ e = true → False) :
    (gs.filter (fun g => nsV.any (fun e => cone g e && decide (1 ≤ f e)))).length ≤ listSum nsV f ∧
      ((gs.filter (fun g => nsV.any (fun e => cone g e && decide (1 ≤ f e)))).length = listSum nsV f →
        (∀ e ∈ nsV, 1 ≤ f e → f e = 1 ∧ ∃ g ∈ gs, cone g e = true) ∧
        (∀ g ∈ gs, ∀ e₁ ∈ nsV, ∀ e₂ ∈ nsV, cone g e₁ = true → cone g e₂ = true →
          1 ≤ f e₁ → 1 ≤ f e₂ → e₁ = e₂)) := by
  let Gc := gs.filter (fun g => nsV.any (fun e => cone g e && decide (1 ≤ f e)))
  have hex : ∀ g ∈ Gc, ∃ e, e ∈ nsV ∧ cone g e = true ∧ 1 ≤ f e := fun g hg => by
    have hbc := (List.mem_filter.mp hg).2; rw [any_iff_exists] at hbc; obtain ⟨e, he, hep⟩ := hbc
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hep; exact ⟨e, he, hep.1, hep.2⟩
  let w : Nat × Nat → GridEdge := fun g => if h : g ∈ Gc then Classical.choose (hex g h) else .vert 0 0
  have hinj : ∀ g₁ ∈ Gc, ∀ g₂ ∈ Gc, w g₁ = w g₂ → g₁ = g₂ := fun g₁ hg1 g₂ hg2 heq => by
    obtain ⟨e1, he1⟩ : ∃ e1, w g₁ = e1 := ⟨_, rfl⟩
    have p1 : cone g₁ e1 = true := by
      rw [← he1]; simpa only [w, hg1, ↓reduceDIte] using (Classical.choose_spec (hex g₁ hg1)).2.1
    have p2 : cone g₂ e1 = true := by
      rw [← he1, heq]; simpa only [w, hg2, ↓reduceDIte] using (Classical.choose_spec (hex g₂ hg2)).2.1
    by_cases hne : g₁ = g₂; · exact hne
    · exact False.elim (hdisj g₁ (List.mem_filter.mp hg1).1 g₂ (List.mem_filter.mp hg2).1 hne e1 p1 p2)
  have hw : ∀ g ∈ Gc, w g ∈ nsV ∧ 1 ≤ f (w g) := fun g hg => by
    have := Classical.choose_spec (hex g hg); simp only [w, hg, ↓reduceDIte]; exact ⟨this.1, this.2.2⟩
  have hGc_nd : Gc.Nodup := nodup_filter_list _ hgs_nd
  have hle := length_le_listSum_of_witness nsV f Gc hGc_nd w hw hinj
  refine ⟨hle, fun heq => ⟨fun e he hfe => ?_, fun g hg e1 he1 e2 he2 hc1 hc2 hf1 hf2 => ?_⟩⟩
  · have hall := eq_one_and_mem_of_length_eq_listSum nsV f Gc hGc_nd hnsV_nd w hw hinj heq e he hfe
    refine ⟨hall.1, ?_⟩; rw [List.mem_map] at hall; obtain ⟨g, hg, hwg⟩ := hall.2
    have hp := Classical.choose_spec (hex g hg); simp only [w, hg, ↓reduceDIte] at hwg; rw [hwg] at hp
    exact ⟨g, (List.mem_filter.mp hg).1, hp.2.1⟩
  · apply Classical.byContradiction; intro hne
    have hdisj_w : ∀ e', cone g e' = true → w g ≠ e' → e' ∉ Gc.map w := fun e' hce' hne' hm => by
      rw [List.mem_map] at hm; obtain ⟨g', hg', hwg'⟩ := hm
      have hwg'_c : Classical.choose (hex g' hg') = e' := by simpa only [w, hg', ↓reduceDIte] using hwg'
      have hp' := Classical.choose_spec (hex g' hg'); rw [hwg'_c] at hp'
      by_cases heqg : g' = g
      · subst heqg; exact hne' hwg'
      · exact hdisj g' (List.mem_filter.mp hg').1 g hg heqg e' hp'.2.1 hce'
    obtain ⟨e', he', hc', hf', hnotin⟩ : ∃ e', e' ∈ nsV ∧ cone g e' = true ∧ 1 ≤ f e' ∧ e' ∉ Gc.map w := by
      by_cases h1 : w g = e1
      · exact ⟨e2, he2, hc2, hf2, hdisj_w e2 hc2 fun h2 => hne (h1.symm.trans h2)⟩
      · exact ⟨e1, he1, hc1, hf1, hdisj_w e1 hc1 h1⟩
    have hbd := length_le_listSum_of_witness nsV f (e' :: Gc.map w)
      (List.nodup_cons.mpr ⟨hnotin, nodup_map_of_injOn Gc w hGc_nd hinj⟩) id
      (fun a ha => by
        rcases List.mem_cons.mp ha with rfl | ham
        · exact ⟨he', hf'⟩
        · rw [List.mem_map] at ham; obtain ⟨g', hg', rfl⟩ := ham; exact hw g' hg')
      (fun _ _ _ _ h => h)
    simp only [List.length_cons, List.length_map] at hbd; dsimp only [Gc] at hbd; omega

private theorem claim10_lr_le {p q : Nat} (hp : 4 ≤ p) (hq : p ≤ q) (hpe : p % 2 = 0)
    {C : List MaxBiclique} (hC : IsProperMaxCover p q C) (hlen : C.length = p * q / 2 - 1)
    (hL5 : Lemma5Props p q C) :
    (internalGaps (leftSideBits p q C)).length + (internalGaps (rightSideBits p q C)).length ≤
      listSum ((nonSpecialEdges p q).filter GridEdge.isHoriz) (extraMult p q C) := by
  let nsH := (nonSpecialEdges p q).filter GridEdge.isHoriz
  let gL := internalGaps (leftSideBits p q C); let gR := internalGaps (rightSideBits p q C)
  let WsLR := gL.map Sum.inl ++ gR.map Sum.inr
  have hnd_LR : WsLR.Nodup := List.nodup_append.mpr
    ⟨nodup_map_of_injOn gL Sum.inl (internalGaps_nodup _) (fun _ _ _ _ h => Sum.inl.inj h),
     nodup_map_of_injOn gR Sum.inr (internalGaps_nodup _) (fun _ _ _ _ h => Sum.inr.inj h),
     fun _ hx _ hy hxy => by
       rw [List.mem_map] at hx hy; obtain ⟨_, _, rfl⟩ := hx; obtain ⟨_, _, rfl⟩ := hy; cases hxy⟩
  let coneLR : Nat × Nat ⊕ Nat × Nat → GridEdge → Bool
    | .inl g => inLeftGapCone (p - 2 - g.2) (p - 2 - g.1) | .inr g => inRightGapCone p q (p - 2 - g.2) (p - 2 - g.1)
  have hex_L : ∀ g ∈ gL, ∃ e, e ∈ nsH ∧ inLeftGapCone (p - 2 - g.2) (p - 2 - g.1) e = true ∧
      1 ≤ extraMult p q C e := fun g hg => by
    obtain ⟨e, he, hc, hh, hx⟩ := leftSideBits_gap_witness hp hq hpe hC hlen hL5 hg
    exact ⟨e, List.mem_filter.mpr ⟨he, hh⟩, hc, hx⟩
  have hex_R : ∀ g ∈ gR, ∃ e, e ∈ nsH ∧ inRightGapCone p q (p - 2 - g.2) (p - 2 - g.1) e = true ∧
      1 ≤ extraMult p q C e := fun g hg => by
    obtain ⟨e, he, hc, hh, hx⟩ := rightSideBits_gap_witness hp hq hpe hC hlen hL5 hg
    exact ⟨e, List.mem_filter.mpr ⟨he, hh⟩, hc, hx⟩
  let wLR : Nat × Nat ⊕ Nat × Nat → GridEdge
    | .inl g => if h : g ∈ gL then Classical.choose (hex_L g h) else .horiz 0 0
    | .inr g => if h : g ∈ gR then Classical.choose (hex_R g h) else .horiz 0 0
  have hw_cone : ∀ s ∈ WsLR, coneLR s (wLR s) = true := fun s hs => by
    rcases List.mem_append.mp hs with h | h <;> rw [List.mem_map] at h <;> obtain ⟨g, hg, rfl⟩ := h
    · simpa only [wLR, coneLR, hg, ↓reduceDIte] using (Classical.choose_spec (hex_L g hg)).2.1
    · simpa only [wLR, coneLR, hg, ↓reduceDIte] using (Classical.choose_spec (hex_R g hg)).2.1
  have hinj : ∀ s₁ ∈ WsLR, ∀ s₂ ∈ WsLR, wLR s₁ = wLR s₂ → s₁ = s₂ := fun s₁ hs1 s₂ hs2 heq => by
    have p1 := hw_cone s₁ hs1; have p2 := heq ▸ hw_cone s₂ hs2
    rcases List.mem_append.mp hs1 with h1 | h1 <;> rw [List.mem_map] at h1 <;> obtain ⟨g₁, hg1, rfl⟩ := h1 <;>
      rcases List.mem_append.mp hs2 with h2 | h2 <;> rw [List.mem_map] at h2 <;> obtain ⟨g₂, hg2, rfl⟩ := h2
    · cases he1 : wLR (.inl g₁) with
      | vert _ _ => rw [he1] at p1; simp [coneLR, inLeftGapCone] at p1
      | horiz x y =>
        rw [he1] at p1 p2; simp only [coneLR, inLeftGapCone, decide_eq_true_eq] at p1 p2
        by_cases hne : g₁ = g₂; · subst hne; rfl
        · rcases pairwise_rel_of_ne (internalGaps_pairwise _) hg1 hg2 hne with h12 | h21 <;> omega
    · cases he1 : wLR (.inl g₁) with
      | vert _ _ => rw [he1] at p1; simp [coneLR, inLeftGapCone] at p1
      | horiz x y =>
        rw [he1] at p1 p2
        simp only [coneLR, inLeftGapCone, inRightGapCone, flipEdge, decide_eq_true_eq] at p1 p2; omega
    · cases he1 : wLR (.inr g₁) with
      | vert _ _ => rw [he1] at p1; simp [coneLR, inRightGapCone, inLeftGapCone, flipEdge] at p1
      | horiz x y =>
        rw [he1] at p1 p2
        simp only [coneLR, inLeftGapCone, inRightGapCone, flipEdge, decide_eq_true_eq] at p1 p2; omega
    · cases he1 : wLR (.inr g₁) with
      | vert _ _ => rw [he1] at p1; simp [coneLR, inRightGapCone, inLeftGapCone, flipEdge] at p1
      | horiz x y =>
        rw [he1] at p1 p2; simp only [coneLR, inRightGapCone, inLeftGapCone, flipEdge, decide_eq_true_eq] at p1 p2
        by_cases hne : g₁ = g₂; · subst hne; rfl
        · rcases pairwise_rel_of_ne (internalGaps_pairwise _) hg1 hg2 hne with h12 | h21 <;> omega
  have hw_LR : ∀ s ∈ WsLR, wLR s ∈ nsH ∧ 1 ≤ extraMult p q C (wLR s) := fun s hs => by
    rcases List.mem_append.mp hs with h | h <;> rw [List.mem_map] at h <;> obtain ⟨g, hg, rfl⟩ := h
    · have := Classical.choose_spec (hex_L g hg); simp only [wLR, hg, ↓reduceDIte]; exact ⟨this.1, this.2.2⟩
    · have := Classical.choose_spec (hex_R g hg); simp only [wLR, hg, ↓reduceDIte]; exact ⟨this.1, this.2.2⟩
  simpa [WsLR, List.length_append, List.length_map] using
    length_le_listSum_of_witness nsH (extraMult p q C) WsLR hnd_LR wLR hw_LR hinj

private theorem claim10_tt_data {p q : Nat} (hp : 4 ≤ p) (hq : p ≤ q)
    {C : List MaxBiclique} (hex_f : ∃ k₀ < bdyRingLen p q, bdyBit p q C k₀ = false)
    (B_TT T_TT : List (Nat × Nat)) (hB_nd : B_TT.Nodup) (hT_nd : T_TT.Nodup)
    (hBTT : ∀ g ∈ B_TT, g ∈ internalGaps (botSideBits p q C) ∧ g.2 - g.1 - 1 = 2 * (p - 2) ∧
      MaxBiclique.c4 (g.1 + p - 2) (p - 2) ∈ C ∧ MaxBiclique.c4 (g.1 + p - 1) (p - 2) ∈ C)
    (hTTT : ∀ g ∈ T_TT, g ∈ internalGaps (topSideBits p q C) ∧ g.2 - g.1 - 1 = 2 * (p - 2) ∧
      MaxBiclique.c4 (q - 2 - (g.1 + p - 1)) 0 ∈ C ∧ MaxBiclique.c4 (q - 2 - (g.1 + p - 2)) 0 ∈ C) :
    B_TT.length + T_TT.length + ((fenceLengths p q C).filter (fun L => decide (3 ≤ L))).length ≤
      fenceCount p q C 2 + listSum (fenceLengths p q C) (fun L => if 3 ≤ L then L - 1 else 0) ∧
    ((∀ r ∈ fenceLengths p q C, r ≤ 2) →
      listSum (fenceLengths p q C) (fun L => if 3 ≤ L then L - 1 else 0) = 0 →
      B_TT.length + T_TT.length = fenceCount p q C 2 →
      ∀ k, k < bdyRingLen p q → bdyBit p q C k = true → bdyBit p q C ((k + 1) % bdyRingLen p q) = true →
        (∃ g ∈ internalGaps (topSideBits p q C), g.2 - g.1 - 1 = 2 * (p - 2) ∧
          k = q - 2 - (g.1 + p - 1) ∧ 2 ≤ k ∧ k ≤ q - 5) ∨
        (∃ g ∈ internalGaps (botSideBits p q C), g.2 - g.1 - 1 = 2 * (p - 2) ∧
          k = q + p - 4 + (q - 2 - (g.1 + p - 1)) ∧ q + p - 2 ≤ k ∧ k ≤ 2 * q - 5)) := by
  let kT : Nat × Nat → Nat := fun g => q + p - 4 + (q - 2 - (g.1 + p - 1))
  let kB : Nat × Nat → Nat := fun g => q - 2 - (g.1 + p - 1)
  have hN : bdyRingLen p q = 2 * p + 2 * q - 8 := rfl
  have hB_lt : ∀ g ∈ B_TT, g.2 < q - 1 := fun g hg => by
    have hsp := internalGaps_spec (hBTT g hg).1; simp [botSideBits, bdySlice] at hsp; exact hsp.2.1
  have hT_lt : ∀ g ∈ T_TT, g.2 < q - 1 := fun g hg => by
    have hsp := internalGaps_spec (hTTT g hg).1; simp [topSideBits, bdySlice] at hsp; exact hsp.2.1
  have hkT_props : ∀ g ∈ B_TT, q + p - 2 ≤ kT g ∧ kT g ≤ 2 * q - 5 ∧
      bdyBit p q C (kT g) = true ∧ bdyBit p q C ((kT g + 1) % bdyRingLen p q) = true := fun g hg => by
    obtain ⟨_, hw, hc1, hc2⟩ := hBTT g hg; have hg2 := hB_lt g hg; dsimp only [kT]
    have hk_lt : q + p - 4 + (q - 2 - (g.1 + p - 1)) < bdyRingLen p q := by rw [hN]; omega
    have hk1_lt : q + p - 4 + (q - 2 - (g.1 + p - 1)) + 1 < bdyRingLen p q := by rw [hN]; omega
    refine ⟨by omega, by omega, ?_, ?_⟩
    · simp only [bdyBit, hk_lt, true_and, decide_eq_true_eq]
      rw [bdySq_top (by omega) (by omega) (by omega)]
      rwa [show q - 2 - (q + p - 4 + (q - 2 - (g.1 + p - 1)) - (p + q - 4)) = g.1 + p - 1 by omega]
    · rw [Nat.mod_eq_of_lt hk1_lt]; simp only [bdyBit, hk1_lt, true_and, decide_eq_true_eq]
      rw [bdySq_top (by omega) (by omega) (by omega)]
      rwa [show q - 2 - (q + p - 4 + (q - 2 - (g.1 + p - 1)) + 1 - (p + q - 4)) = g.1 + p - 2 by omega]
  have hkB_props : ∀ g ∈ T_TT, 2 ≤ kB g ∧ kB g ≤ q - 5 ∧
      bdyBit p q C (kB g) = true ∧ bdyBit p q C ((kB g + 1) % bdyRingLen p q) = true := fun g hg => by
    obtain ⟨_, hw, hc1, hc2⟩ := hTTT g hg; have hg2 := hT_lt g hg; dsimp only [kB]
    have hk_lt : q - 2 - (g.1 + p - 1) < bdyRingLen p q := by rw [hN]; omega
    have hk1_lt : q - 2 - (g.1 + p - 1) + 1 < bdyRingLen p q := by rw [hN]; omega
    refine ⟨by omega, by omega, ?_, ?_⟩
    · simp only [bdyBit, hk_lt, true_and, decide_eq_true_eq, bdySquareCoord,
        show q - 2 - (g.1 + p - 1) < q - 2 by omega, ↓reduceIte]; exact hc1
    · rw [Nat.mod_eq_of_lt hk1_lt]; simp only [bdyBit, hk1_lt, true_and, decide_eq_true_eq, bdySquareCoord,
        show q - 2 - (g.1 + p - 1) + 1 < q - 2 by omega, ↓reduceIte]
      rwa [show q - 2 - (g.1 + p - 1) + 1 = q - 2 - (g.1 + p - 2) by omega]
  let Ks := B_TT.map kT ++ T_TT.map kB
  have hK_nd : Ks.Nodup := List.nodup_append.mpr
    ⟨nodup_map_of_injOn _ kT hB_nd fun g₁ hg1 g₂ hg2 heq => if hne : g₁ = g₂ then hne else by
      have hpw := pairwise_rel_of_ne (internalGaps_pairwise _) (hBTT g₁ hg1).1 (hBTT g₂ hg2).1 hne
      have := (hBTT g₁ hg1).2.1; have := (hBTT g₂ hg2).2.1; have := hB_lt g₁ hg1; have := hB_lt g₂ hg2
      rcases hpw with _ | _ <;> dsimp only [kT] at heq <;> omega,
     nodup_map_of_injOn _ kB hT_nd fun g₁ hg1 g₂ hg2 heq => if hne : g₁ = g₂ then hne else by
      have hpw := pairwise_rel_of_ne (internalGaps_pairwise _) (hTTT g₁ hg1).1 (hTTT g₂ hg2).1 hne
      have := (hTTT g₁ hg1).2.1; have := (hTTT g₂ hg2).2.1; have := hT_lt g₁ hg1; have := hT_lt g₂ hg2
      rcases hpw with _ | _ <;> dsimp only [kB] at heq <;> omega,
     fun _ hk1 _ hk2 heq => by
      rw [List.mem_map] at hk1 hk2; obtain ⟨g₁, hg1, rfl⟩ := hk1; obtain ⟨g₂, hg2, rfl⟩ := hk2
      have := hkT_props g₁ hg1; have := hkB_props g₂ hg2; omega⟩
  have hK_all : ∀ k ∈ Ks, k + 1 < bdyRingLen p q ∧ bdyBit p q C k = true ∧
      bdyBit p q C ((k + 1) % bdyRingLen p q) = true := fun k hk => by
    rcases List.mem_append.mp hk with h | h <;> rw [List.mem_map] at h <;> obtain ⟨g, hg, rfl⟩ := h
    · exact ⟨by rw [hN]; have := (hkT_props g hg).2.1; omega, (hkT_props g hg).2.2⟩
    · exact ⟨by rw [hN]; have := (hkB_props g hg).2.1; omega, (hkB_props g hg).2.2⟩
  have hK_no : ∀ k₁ ∈ Ks, ∀ k₂ ∈ Ks, k₁ ≠ k₂ →
      k₁ ≠ (k₂ + 1) % bdyRingLen p q ∧ k₂ ≠ (k₁ + 1) % bdyRingLen p q := fun k₁ hk1 k₂ hk2 hne => by
    rw [Nat.mod_eq_of_lt (hK_all k₂ hk2).1, Nat.mod_eq_of_lt (hK_all k₁ hk1).1]
    rcases List.mem_append.mp hk1 with h1 | h1 <;> rw [List.mem_map] at h1 <;> obtain ⟨g₁, hg1, rfl⟩ := h1 <;>
      rcases List.mem_append.mp hk2 with h2 | h2 <;> rw [List.mem_map] at h2 <;> obtain ⟨g₂, hg2, rfl⟩ := h2
    · have hpw := pairwise_rel_of_ne (internalGaps_pairwise _)
        (hBTT g₁ hg1).1 (hBTT g₂ hg2).1 (fun h => hne (by subst h; rfl))
      have := (hBTT g₁ hg1).2.1; have := (hBTT g₂ hg2).2.1; have := hB_lt g₁ hg1; have := hB_lt g₂ hg2
      rcases hpw with _ | _ <;> dsimp only [kT] at * <;> omega
    · have := hkT_props g₁ hg1; have := hkB_props g₂ hg2; omega
    · have := hkB_props g₁ hg1; have := hkT_props g₂ hg2; omega
    · have hpw := pairwise_rel_of_ne (internalGaps_pairwise _)
        (hTTT g₁ hg1).1 (hTTT g₂ hg2).1 (fun h => hne (by subst h; rfl))
      have := (hTTT g₁ hg1).2.1; have := (hTTT g₂ hg2).2.1; have := hT_lt g₁ hg1; have := hT_lt g₂ hg2
      rcases hpw with _ | _ <;> dsimp only [kB] at * <;> omega
  have hTT_bd := card_disjointTT_le_fences hex_f Ks hK_nd
    (fun k hk => Nat.lt_of_succ_lt (hK_all k hk).1) (fun k hk => (hK_all k hk).2) hK_no
  have hKs_len : Ks.length = B_TT.length + T_TT.length := by simp [Ks, List.length_append, List.length_map]
  refine ⟨by rwa [← hKs_len], fun hle2 htail0 hTT_eq k hk hb1 hb2 => ?_⟩
  by_cases hmem : k ∈ Ks
  · rcases List.mem_append.mp hmem with h | h <;> rw [List.mem_map] at h <;> obtain ⟨g, hg, rfl⟩ := h
    · exact Or.inr ⟨g, (hBTT g hg).1, (hBTT g hg).2.1, rfl, (hkT_props g hg).1, (hkT_props g hg).2.1⟩
    · exact Or.inl ⟨g, (hTTT g hg).1, (hTTT g hg).2.1, rfl, (hkB_props g hg).1, (hkB_props g hg).2.1⟩
  · exfalso; have h3c := no_three_consec_bdyBit hex_f hle2
    have hk_no : ∀ k₁ ∈ Ks, k ≠ k₁ →
        k ≠ (k₁ + 1) % bdyRingLen p q ∧ k₁ ≠ (k + 1) % bdyRingLen p q := fun k₁ hk1 _ =>
      let ⟨h1lt, h1b, h1n⟩ := hK_all k₁ hk1
      ⟨fun heq => h3c k₁ (Nat.lt_of_succ_lt h1lt) ⟨h1b, h1n, (by rw [heq, Nat.mod_add_mod] :
          (k + 1) % bdyRingLen p q = (k₁ + 2) % bdyRingLen p q) ▸ hb2⟩,
       fun heq => h3c k hk ⟨hb1, hb2, (by rw [heq, Nat.mod_add_mod] :
          (k₁ + 1) % bdyRingLen p q = (k + 2) % bdyRingLen p q) ▸ h1n⟩⟩
    have hadd := card_disjointTT_le_fences hex_f (k :: Ks) (List.nodup_cons.mpr ⟨hmem, hK_nd⟩)
      (fun x hx => by rcases List.mem_cons.mp hx with rfl | hx'; exact hk; exact Nat.lt_of_succ_lt (hK_all x hx').1)
      (fun x hx => by rcases List.mem_cons.mp hx with rfl | hx'; exact ⟨hb1, hb2⟩; exact (hK_all x hx').2)
      (fun x₁ hx1 x₂ hx2 hne => by
        rcases List.mem_cons.mp hx1 with rfl | hx1' <;> rcases List.mem_cons.mp hx2 with rfl | hx2'
        · exact False.elim (hne rfl)
        · exact hk_no x₂ hx2' hne
        · exact ⟨(hk_no x₁ hx1' (Ne.symm hne)).2, (hk_no x₁ hx1' (Ne.symm hne)).1⟩
        · exact hK_no x₁ hx1' x₂ hx2' hne)
    simp only [List.length_cons, hKs_len, htail0, Nat.add_zero] at hadd; omega

/-- **Claim 10:** Complete staircase decomposition of `S(G_{p,q})`-minimal covers. -/
theorem claim10_staircase_decomposition {p q : Nat} (hp : 4 ≤ p) (hq : p ≤ q) (hpe : p % 2 = 0)
    {C : List MaxBiclique} (hC : IsProperMaxCover p q C) (hlen : C.length = p * q / 2 - 1) :
    Claim10Props p q C := by
  have hL5 := lemma5Props_of_pq_half_minus_one hp hq hpe hC hlen
  have hex_f := claim8_not_all_bdy4Cycles hp hq hpe hC hlen; have hfb := fenceLengths_bounds_of_exists_false hex_f
  have hw := extraMult_sum_eq_and_le_w hp hq hpe hC hlen; have hc9 := claim9_ineq hp hq hpe hC hlen
  have hsum := sum_side_trueRuns_eq hp hq hpe hC hlen; let nsH := (nonSpecialEdges p q).filter GridEdge.isHoriz
  let nsV := (nonSpecialEdges p q).filter (fun e => !e.isHoriz)
  let EH := listSum nsH (extraMult p q C); let EV := listSum nsV (extraMult p q C)
  have hEVH : EH + EV = w_param p q C - numLinks p q C - bdyStarCount p q C := by
    rw [← hw.2.2]; dsimp only [EH, EV, nsH, nsV]; rw [listSum_filter, listSum_filter, ← listSum_add]
    exact listSum_congr fun e _ => by cases e.isHoriz <;> simp
  have hLR_le := claim10_lr_le hp hq hpe hC hlen hL5
  let gB := internalGaps (botSideBits p q C); let gT := internalGaps (topSideBits p q C)
  let pB : Nat × Nat → Bool := fun g => nsV.any (fun e => inBotGapCone g.1 g.2 e && decide (1 ≤ extraMult p q C e))
  let pT : Nat × Nat → Bool := fun g => nsV.any (fun e => inTopGapCone p q g.1 g.2 e && decide (1 ≤ extraMult p q C e))
  let B_cone := gB.filter pB; let B_TT := gB.filter (fun g => !pB g)
  let T_cone := gT.filter pT; let T_TT := gT.filter (fun g => !pT g)
  have hpart : ∀ (gs : List (Nat × Nat)) (P : Nat × Nat → Bool),
      gs.length = (gs.filter P).length + (gs.filter (fun g => !P g)).length := fun gs P => by
    simp only [length_filter_eq_listSum]; rw [← listSum_ones gs, ← listSum_add]
    exact listSum_congr fun g _ => by cases P g <;> simp
  have hgB_split := hpart gB pB; have hgT_split := hpart gT pT
  have hcB := cone_gap_le_and_exact nsV (extraMult p q C) (nodup_filter_list _ (nonSpecialEdges_nodup p q))
    gB (internalGaps_nodup _) (fun g => inBotGapCone g.1 g.2) (fun g₁ hg1 g₂ hg2 hne e p1 p2 => by
      rcases pairwise_rel_of_ne (internalGaps_pairwise _) hg1 hg2 hne with h12 | h21
      · have hd := botGapCone_disjoint (x₀ := g₁.1) (x₁' := g₂.2) h12 (e := e); simp [p1, p2] at hd
      · have hd := botGapCone_disjoint (x₀ := g₂.1) (x₁' := g₁.2) h21 (e := e); simp [p1, p2] at hd)
  have hcT := cone_gap_le_and_exact nsV (extraMult p q C) (nodup_filter_list _ (nonSpecialEdges_nodup p q))
    gT (internalGaps_nodup _) (fun g => inTopGapCone p q g.1 g.2) (fun g₁ hg1 g₂ hg2 hne e p1 p2 => by
      simp only [inTopGapCone] at p1 p2
      rcases pairwise_rel_of_ne (internalGaps_pairwise _) hg1 hg2 hne with h12 | h21
      · have hd := botGapCone_disjoint (x₀ := g₁.1) (x₁' := g₂.2) h12 (e := flipEdge p q e)
        rw [p1, p2] at hd; rcases hd with h | h <;> cases h
      · have hd := botGapCone_disjoint (x₀ := g₂.1) (x₁' := g₁.2) h21 (e := flipEdge p q e)
        rw [p1, p2] at hd; rcases hd with h | h <;> cases h)
  have hBTT_spec : ∀ g ∈ B_TT, g ∈ gB ∧ g.2 - g.1 - 1 = 2 * (p - 2) ∧
      MaxBiclique.c4 (g.1 + p - 2) (p - 2) ∈ C ∧ MaxBiclique.c4 (g.1 + p - 1) (p - 2) ∈ C := fun g hg => by
    have hm := List.mem_filter.mp hg
    rcases botSideBits_gap_witness hp hq hpe hC hlen hL5 hm.1 with ⟨e, he, hc, hnv, hx⟩ | htt
    · exfalso; have hb : pB g = true :=
        (any_iff_exists _ _).mpr ⟨e, List.mem_filter.mpr ⟨he, by simp [hnv]⟩, by simp [hc, hx]⟩
      rw [hb] at hm; cases hm.2
    · exact ⟨hm.1, htt⟩
  have hTTT_spec : ∀ g ∈ T_TT, g ∈ gT ∧ g.2 - g.1 - 1 = 2 * (p - 2) ∧
      MaxBiclique.c4 (q - 2 - (g.1 + p - 1)) 0 ∈ C ∧ MaxBiclique.c4 (q - 2 - (g.1 + p - 2)) 0 ∈ C := fun g hg => by
    have hm := List.mem_filter.mp hg
    rcases topSideBits_gap_witness hp hq hpe hC hlen hL5 hm.1 with ⟨e, he, hc, hnv, hx⟩ | htt
    · exfalso; have ht : pT g = true :=
        (any_iff_exists _ _).mpr ⟨e, List.mem_filter.mpr ⟨he, by simp [hnv]⟩, by simp [hc, hx]⟩
      rw [ht] at hm; cases hm.2
    · exact ⟨hm.1, htt⟩
  obtain ⟨hTT_bd, hTT_fn⟩ := claim10_tt_data hp hq hex_f B_TT T_TT
    (nodup_filter_list _ (internalGaps_nodup _)) (nodup_filter_list _ (internalGaps_nodup _)) hBTT_spec hTTT_spec
  have hlen_f : (fenceLengths p q C).length = fenceCount p q C 1 + fenceCount p q C 2 +
      ((fenceLengths p q C).filter (fun r => decide (3 ≤ r))).length := by
    simp only [fenceCount, length_filter_eq_listSum]
    rw [← listSum_ones (fenceLengths p q C), ← listSum_add, ← listSum_add]
    exact listSum_congr fun r hr => by
      have := (hfb.1 r hr).1
      by_cases h1 : r = 1; · subst h1; simp
      · by_cases h2 : r = 2; · subst h2; simp
        · simp [beq_false_of_ne h1, beq_false_of_ne h2, show 3 ≤ r by omega]
  have htail_f : listSum (fenceLengths p q C) (fun r => if 3 ≤ r then r - 1 else 0) =
      listSum (List.range (bdyRingLen p q + 1)) (fun i => if 3 ≤ i then (i - 2) * fenceCount p q C i else 0) +
      ((fenceLengths p q C).filter (fun r => decide (3 ≤ r))).length := by
    have hb1 := bucket_sum_range (bdyRingLen p q) (fenceLengths p q C)
      (fun r hr => Nat.le_of_lt (hfb.1 r hr).2) (fun i => if 3 ≤ i then i - 2 else 0)
    have hb2 : listSum (List.range (bdyRingLen p q + 1))
        (fun i => (if 3 ≤ i then i - 2 else 0) * ((fenceLengths p q C).filter (· == i)).length) =
        listSum (List.range (bdyRingLen p q + 1)) (fun i => if 3 ≤ i then (i - 2) * fenceCount p q C i else 0) :=
      listSum_congr fun i _ => by simp only [fenceCount]; split <;> simp
    rw [hb2] at hb1; rw [hb1, length_filter_eq_listSum, ← listSum_add]
    exact listSum_congr fun r _ => by by_cases h3 : 3 ≤ r <;> simp [h3]; omega
  have htL := trueRunCount_left_pos hp hq hpe hL5; have htR := trueRunCount_right_pos hp hq hpe hL5
  have hgL_len := internalGaps_length (leftSideBits p q C); have hgR_len := internalGaps_length (rightSideBits p q C)
  have hgB_len : gB.length = trueRunCount (botSideBits p q C) - 1 := internalGaps_length _
  have hgT_len : gT.length = trueRunCount (topSideBits p q C) - 1 := internalGaps_length _
  have hB_le : B_cone.length ≤ EV := hcB.1; have hT_le : T_cone.length ≤ EV := hcT.1; have hc9_2 := hc9.2.2
  dsimp only [B_cone, T_cone, B_TT, T_TT, pB, pT, EH, EV, nsH, nsV] at hEVH hLR_le hgB_split
  dsimp only [B_cone, T_cone, B_TT, T_TT, pB, pT, EH, EV, nsH, nsV] at hgT_split hB_le hT_le hTT_bd
  have hEH0 : EH = 0 := by dsimp only [EH, nsH]; omega
  have hB_eq : B_cone.length = EV := by dsimp only [B_cone, pB, EV, nsV]; omega
  have hT_eq : T_cone.length = EV := by dsimp only [T_cone, pT, EV, nsV]; omega
  have h3_zero : ((fenceLengths p q C).filter (fun r => decide (3 ≤ r))).length = 0 := by omega
  have hle2 : ∀ r ∈ fenceLengths p q C, r ≤ 2 := fun r hr => Classical.byContradiction fun hgt => by
    have hmem : r ∈ (fenceLengths p q C).filter (fun r => decide (3 ≤ r)) :=
      List.mem_filter.mpr ⟨hr, decide_eq_true (show 3 ≤ r by omega)⟩
    have := List.length_pos_of_mem hmem; omega
  have hsum3_zero : listSum (fenceLengths p q C) (fun L => if 3 ≤ L then L - 1 else 0) = 0 := by
    rw [← listSum_zero (fenceLengths p q C)]
    exact listSum_congr fun r hr => by simp [show ¬(3 ≤ r) by have := hle2 r hr; omega]
  have hmem_true : ∀ bs : List Bool, 1 ≤ trueRunCount bs → true ∈ bs := fun bs h => by
    induction bs with
    | nil => simp [trueRunCount] at h
    | cons b t ih =>
      cases b with
      | false => rw [trueRunCount_cons_false] at h; exact List.mem_cons_of_mem _ (ih h)
      | true => exact List.mem_cons_self
  have hnoH : ∀ e ∈ nonSpecialEdges p q, 1 ≤ extraMult p q C e → e.isHoriz = false := fun e he hx => by
    cases hh : e.isHoriz with
    | false => rfl
    | true => exfalso; have := le_listSum_of_mem (f := extraMult p q C) (List.mem_filter.mpr ⟨he, hh⟩); omega
  have hTT_eq : B_TT.length + T_TT.length = fenceCount p q C 2 := by
    dsimp only [B_TT, T_TT, pB, pT, nsV]; rw [hsum3_zero, h3_zero, Nat.add_zero] at htail_f; omega
  have hV_all := hcB.2 hB_eq; have hT_all := hcT.2 hT_eq
  refine ⟨hmem_true _ (by omega), hmem_true _ (by omega), by omega, by omega, hnoH,
    fun e he hx => (hV_all.1 e (List.mem_filter.mpr ⟨he, by simp [hnoH e he hx]⟩) hx).1,
    fun e he hx => (hV_all.1 e (List.mem_filter.mpr ⟨he, by simp [hnoH e he hx]⟩) hx).2,
    fun e he hx => (hT_all.1 e (List.mem_filter.mpr ⟨he, by simp [hnoH e he hx]⟩) hx).2,
    hle2, hTT_fn hle2 hsum3_zero hTT_eq,
    fun g hg e₁ he1 e₂ he2 hc1 hc2 hx1 hx2 => hV_all.2 g hg e₁ (List.mem_filter.mpr ⟨he1, by simp [hnoH e₁ he1 hx1]⟩)
      e₂ (List.mem_filter.mpr ⟨he2, by simp [hnoH e₂ he2 hx2]⟩) hc1 hc2 hx1 hx2,
    fun g hg e₁ he1 e₂ he2 hc1 hc2 hx1 hx2 => hT_all.2 g hg e₁ (List.mem_filter.mpr ⟨he1, by simp [hnoH e₁ he1 hx1]⟩)
      e₂ (List.mem_filter.mpr ⟨he2, by simp [hnoH e₂ he2 hx2]⟩) hc1 hc2 hx1 hx2⟩

/-! ### Section 4B: Vertical Reflection, Claim 11, Lemma 6, & Theorem 1 -/

private theorem leftSideBits_get {p q : Nat} (hp : 4 ≤ p) (hq : p ≤ q) (C : List MaxBiclique)
    {i : Nat} (hi : i < p - 1) :
    (leftSideBits p q C)[i]'(by simp [leftSideBits, bdySlice]; exact hi) = true ↔
      MaxBiclique.c4 0 (p - 2 - i) ∈ C := by
  have hring : bdyRingLen p q = 2 * p + 2 * q - 8 := rfl
  simp only [leftSideBits, bdySlice, List.getElem_map, List.getElem_range]
  by_cases him : i = p - 2
  · subst him
    rw [show (p + 2 * q - 6 + (p - 2)) % bdyRingLen p q = 0 by
      rw [show p + 2 * q - 6 + (p - 2) = bdyRingLen p q by rw [hring]; omega, Nat.mod_self]]
    simp [bdyBit, show 0 < bdyRingLen p q by rw [hring]; omega, bdySquareCoord, show 0 < q - 2 by omega]
  · have hk : p + 2 * q - 6 + i < bdyRingLen p q := by rw [hring]; omega
    rw [Nat.mod_eq_of_lt hk]; simp only [bdyBit, hk, true_and, decide_eq_true_eq]
    simp only [bdySquareCoord, show ¬(p + 2 * q - 6 + i < q - 2) by omega,
      show ¬(p + 2 * q - 6 + i < p + q - 4) by omega, show ¬(p + 2 * q - 6 + i < p + 2 * q - 6) by omega, ↓reduceIte]
    rw [show p - 2 - (p + 2 * q - 6 + i - (p + 2 * q - 6)) = p - 2 - i by omega]

/-- Bit `i` of `topSideBits` records `C_4 (q - 2 - i) (p - 2) ∈ C`. -/
theorem topSideBits_get {p q : Nat} (hp : 4 ≤ p) (hq : p ≤ q) (C : List MaxBiclique)
    {i : Nat} (hi : i < q - 1) :
    (topSideBits p q C)[i]'(by simp [topSideBits, bdySlice]; exact hi) = true ↔
      MaxBiclique.c4 (q - 2 - i) (p - 2) ∈ C := by
  have hring : bdyRingLen p q = 2 * p + 2 * q - 8 := rfl
  have hk : q + p - 4 + i < bdyRingLen p q := by rw [hring]; omega
  simp only [topSideBits, bdySlice, List.getElem_map, List.getElem_range]; rw [Nat.mod_eq_of_lt hk]
  simp only [bdyBit, hk, true_and, decide_eq_true_eq]
  by_cases him : i = q - 2
  · subst him; simp only [bdySquareCoord, show ¬(q + p - 4 + (q - 2) < q - 2) by omega,
      show ¬(q + p - 4 + (q - 2) < p + q - 4) by omega,
      show ¬(q + p - 4 + (q - 2) < p + 2 * q - 6) by omega, ↓reduceIte]
    rw [show q - 2 - (q - 2) = 0 by omega, show p - 2 - (q + p - 4 + (q - 2) - (p + 2 * q - 6)) = p - 2 by omega]
  · rw [bdySq_top (by omega) (by omega) (by omega), show q - 2 - (q + p - 4 + i - (p + q - 4)) = q - 2 - i by omega]

private theorem mem_vflipCover_iff {p q : Nat} {C : List MaxBiclique}
    (hIn : ∀ b ∈ C, b.inGrid p q = true) {b : MaxBiclique} (hb : b.inGrid p q = true) :
    vflipMaxB p b ∈ C.map (vflipMaxB p) ↔ b ∈ C := by
  rw [List.mem_map]; constructor
  · rintro ⟨a, ha, heq⟩; have h1 := congrArg (vflipMaxB p) heq
    rw [vflipMaxB_invol (hIn a ha), vflipMaxB_invol hb] at h1; exact h1 ▸ ha
  · intro hm; exact ⟨b, hm, rfl⟩

/-- `leftSideBits` reverses under vertical reflection `vflip`. -/
theorem leftSideBits_vflip {p q : Nat} (hp : 4 ≤ p) (hq : p ≤ q)
    {C : List MaxBiclique} (hIn : ∀ b ∈ C, b.inGrid p q = true) :
    leftSideBits p q (C.map (vflipMaxB p)) = (leftSideBits p q C).reverse := by
  apply List.ext_getElem (by simp [leftSideBits, bdySlice])
  intro i hi _; have hi' : i < p - 1 := by simp [leftSideBits, bdySlice] at hi; exact hi
  rw [List.getElem_reverse, Bool.eq_iff_iff, leftSideBits_get hp hq _ hi',
    leftSideBits_get hp hq C (by simp [leftSideBits, bdySlice]; omega)]
  have hin : (MaxBiclique.c4 0 i).inGrid p q = true := by simp [MaxBiclique.inGrid]; omega
  simp only [leftSideBits, bdySlice, List.length_map, List.length_range]
  rw [show p - 2 - (p - 1 - 1 - i) = i by omega, ← mem_vflipCover_iff hIn hin]
  rfl

/-- `botSideBits` of vertically reflected cover equals `(topSideBits p q C).reverse`. -/
theorem botSideBits_vflip {p q : Nat} (hp : 4 ≤ p) (hq : p ≤ q)
    {C : List MaxBiclique} (hIn : ∀ b ∈ C, b.inGrid p q = true) :
    botSideBits p q (C.map (vflipMaxB p)) = (topSideBits p q C).reverse := by
  apply List.ext_getElem (by simp [botSideBits, topSideBits, bdySlice])
  intro i hi _; have hi' : i < q - 1 := by simp [botSideBits, bdySlice] at hi; exact hi
  rw [List.getElem_reverse, Bool.eq_iff_iff, botSideBits_get hp hq _ hi',
    topSideBits_get hp hq C (by simp [topSideBits, bdySlice]; omega)]
  have hin : (MaxBiclique.c4 i (p - 2)).inGrid p q = true := by simp [MaxBiclique.inGrid]; omega
  simp only [topSideBits, bdySlice, List.length_map, List.length_range]
  have heq : vflipMaxB p (.c4 i (p - 2)) = .c4 i 0 := by simp [vflipMaxB, show p - 2 - (p - 2) = 0 by omega]
  rw [show q - 2 - (q - 1 - 1 - i) = i by omega, ← heq, mem_vflipCover_iff hIn hin]

/-- Half-turn rotation `flipMaxB` exchanges `topSideBits` and `botSideBits`. -/
theorem topSideBits_flip {p q : Nat} (hp : 4 ≤ p) (hq : p ≤ q)
    {C : List MaxBiclique} (hIn : ∀ b ∈ C, b.inGrid p q = true) :
    topSideBits p q (C.map (flipMaxB p q)) = botSideBits p q C := by
  apply List.ext_getElem (by simp [topSideBits, botSideBits, bdySlice])
  intro i hi _; have hi' : i < q - 1 := by simp [topSideBits, bdySlice] at hi; exact hi
  rw [Bool.eq_iff_iff, topSideBits_get hp hq _ hi', botSideBits_get hp hq C hi']
  have hin : (MaxBiclique.c4 i 0).inGrid p q = true := by simp [MaxBiclique.inGrid]; omega
  rw [← mem_flipCover_iff hIn hin]; simp [flipMaxB]

/-- Number of overlapping `(true, true)` adjacent pairs in a Boolean list. -/
def countTT : List Bool → Nat
  | a :: b :: t => (if a && b then 1 else 0) + countTT (b :: t)
  | _ => 0

/-- Boolean indicator for `bs[i] && bs[i + 1]`. -/
def adjTT (bs : List Bool) (i : Nat) : Bool :=
  if h : i + 1 < bs.length then bs[i] && bs[i + 1] else false

/-- True count decomposes into `true`-run count plus adjacent `TT` count. -/
theorem countTrue_eq_trueRunCount_add_countTT (bs : List Bool) :
    countTrue bs = trueRunCount bs + countTT bs := by
  induction bs with
  | nil => rfl
  | cons a t ih =>
    cases t with
    | nil => cases a <;> rfl
    | cons b r =>
      cases a <;> cases b <;> dsimp only [countTrue, trueRunCount, countFT, countTT] at ih ⊢ <;> dsimp at ih ⊢ <;> omega

/-- `countTT bs` equals the number of indices `i` satisfying `adjTT bs i`. -/
theorem countTT_eq_filter_length (bs : List Bool) :
    countTT bs = ((List.range (bs.length - 1)).filter (adjTT bs)).length := by
  induction bs with
  | nil => rfl
  | cons a t ih =>
    cases t with
    | nil => simp [countTT]
    | cons b r =>
      simp only [countTT, List.length_cons, Nat.add_sub_cancel, length_filter_eq_listSum, listSum_range_succ']
      have h1 : ∀ i ∈ List.range r.length, adjTT (a :: b :: r) (i + 1) = adjTT (b :: r) i :=
        fun i _ => by simp [adjTT]
      have h2 : listSum (List.range r.length) (fun i => if adjTT (a :: b :: r) (i + 1) = true then 1 else 0) =
          listSum (List.range r.length) (fun i => if adjTT (b :: r) i = true then 1 else 0) :=
        listSum_congr fun i hi => by rw [h1 i hi]
      rw [length_filter_eq_listSum, show (b :: r).length - 1 = r.length by simp] at ih
      rw [ih, h2]; simp [adjTT]

private theorem leadingFalse_eq_of_first {bs : List Bool} {k : Nat} (hk : k < bs.length)
    (ht : bs[k]'hk = true) (hprev : ∀ i (hi : i < bs.length), i < k → bs[i]'hi = false) :
    leadingFalse bs = k := by
  induction bs generalizing k with
  | nil => simp at hk
  | cons a t ih =>
    cases a
    · cases k with
      | zero => simp at ht
      | succ m => rw [leadingFalse, ih (by simpa using hk) ht fun i hi him => hprev (i + 1) (by simp; omega) (by omega)]
    · cases k with
      | zero => rfl
      | succ m => have := hprev 0 (by simp) (Nat.zero_lt_succ m); cases this

private theorem getElem_false_of_countTrue_one {bs : List Bool} (h1 : countTrue bs = 1)
    {i j : Nat} (hi : i < bs.length) (hj : j < bs.length) (hjt : bs[j]'hj = true) (hne : i ≠ j) :
    bs[i]'hi = false := by
  have h0 : ∀ {ts : List Bool}, countTrue ts = 0 → ∀ {m : Nat} (hm : m < ts.length), ts[m]'hm = false := by
    intro ts htz m hm
    induction ts generalizing m with
    | nil => simp at hm
    | cons a r ihr =>
      cases a
      · cases m with
        | zero => rfl
        | succ _ => exact ihr htz (by simpa using hm)
      · simp [countTrue] at htz
  induction bs generalizing i j with
  | nil => simp at hi
  | cons a t ih =>
    cases a
    · cases i with
      | zero => rfl
      | succ i' =>
        cases j with
        | zero => cases hjt
        | succ j' =>
          exact ih (by simpa [countTrue] using h1) (by simpa using hi) (by simpa using hj) hjt (by omega)
    · have ht0 : countTrue t = 0 := by simpa [countTrue] using h1
      cases j with
      | zero =>
        cases i with
        | zero => omega
        | succ _ => exact h0 ht0 (by simpa using hi)
      | succ j' =>
        have hjt' : t[j']'(by simpa using hj) = true := hjt
        rw [h0 ht0 (by simpa using hj)] at hjt'; cases hjt'

/-- On `S(G_{p,q})`-minimal covers, `leftSideBits` has one `true` at even `yL ≤ p - 2`. -/
theorem leftSideBits_single_even {p q : Nat} (hp : 4 ≤ p) (hq : p ≤ q) (hpe : p % 2 = 0)
    {C : List MaxBiclique} (hC : IsProperMaxCover p q C) (_hlen : C.length = p * q / 2 - 1)
    (hL5 : Lemma5Props p q C) (hc10 : Claim10Props p q C) :
    let yL := trailingFalse (leftSideBits p q C)
    yL ≤ p - 2 ∧ yL % 2 = 0 ∧ MaxBiclique.c4 0 yL ∈ C ∧ ∀ y, y ≠ yL → MaxBiclique.c4 0 y ∉ C := by
  intro yL
  have hlen_l : (leftSideBits p q C).length = p - 1 := by simp [leftSideBits, bdySlice]
  have hct0 : countTT (leftSideBits p q C) = 0 := by
    apply Classical.byContradiction; intro hne; have hflt := countTT_eq_filter_length (leftSideBits p q C)
    match hf : (List.range ((leftSideBits p q C).length - 1)).filter (adjTT (leftSideBits p q C)) with
    | [] => rw [hf, List.length_nil] at hflt; exact hne hflt
    | i :: _ =>
      have hm := List.mem_filter.mp (hf ▸ List.mem_cons_self)
      have hlt : i < (leftSideBits p q C).length - 1 := List.mem_range.mp hm.1
      have hi1 : i + 1 < (leftSideBits p q C).length := by omega
      have hadj := hm.2; dsimp only [adjTT] at hadj
      rw [dite_eq_left_of_eq_true (eq_true hi1), Bool.and_eq_true] at hadj; let k := p + 2 * q - 6 + i
      have hring : bdyRingLen p q = 2 * p + 2 * q - 8 := rfl
      have hk : k < bdyRingLen p q := by dsimp [k]; rw [hring]; omega
      have ha : bdyBit p q C k = true := by
        have h1 := hadj.1; simp only [leftSideBits, bdySlice, List.getElem_map, List.getElem_range] at h1
        rwa [Nat.mod_eq_of_lt hk] at h1
      have hb : bdyBit p q C ((k + 1) % bdyRingLen p q) = true := by
        have h2 := hadj.2; simp only [leftSideBits, bdySlice, List.getElem_map, List.getElem_range] at h2
        rwa [show p + 2 * q - 6 + (i + 1) = k + 1 by dsimp [k]; omega] at h2
      rcases hc10.tt_eq_fence2 k hk ha hb with ⟨_, _, _, _, _, hkq⟩ | ⟨_, _, _, _, _, hkq⟩ <;>
        · dsimp [k] at hkq; omega
  have hct1 : countTrue (leftSideBits p q C) = 1 := by
    rw [countTrue_eq_trueRunCount_add_countTT, hc10.left_one_run, hct0]
  obtain ⟨hylt, ⟨hidx, hget⟩, _⟩ := trailingFalse_eq_spec (leftSideBits p q C) (true_mem_leftSideBits hp hq hpe hL5)
  have hget' : (leftSideBits p q C)[p - 2 - yL]'(by rw [hlen_l]; omega) = true := by
    simpa only [show p - 2 - yL = (leftSideBits p q C).length - 1 - yL by dsimp [yL]; rw [hlen_l]; omega] using hget
  have hc4_in : MaxBiclique.c4 0 yL ∈ C := by
    have h1 := hget'
    rw [leftSideBits_get hp hq C (by omega), show p - 2 - (p - 2 - yL) = yL by omega] at h1; exact h1
  have huniq : ∀ y, y ≠ yL → MaxBiclique.c4 0 y ∉ C := fun y hne hm => by
    have hin : (MaxBiclique.c4 0 y).inGrid p q = true := isProperMaxCover_all_inGrid hC _ hm
    simp only [MaxBiclique.inGrid, decide_eq_true_eq] at hin
    have hbit : (leftSideBits p q C)[p - 2 - y]'(by rw [hlen_l]; omega) = true :=
      (leftSideBits_get hp hq C (by omega)).mpr (by rw [show p - 2 - (p - 2 - y) = y by omega]; exact hm)
    have hf := getElem_false_of_countTrue_one hct1 (i := p - 2 - y)
      (by rw [hlen_l]; omega) (by rw [hlen_l]; omega) hget' (by omega)
    rw [hf] at hbit; cases hbit
  have heven : yL % 2 = 0 := by
    apply Classical.byContradiction; intro hodd
    have hst := out_vert_parity_prefix hp hq hL5 ((yL - 1) / 2) (fun y hy _ => huniq y (by omega)) (by omega)
    rw [show 2 * ((yL - 1) / 2) + 1 = yL by omega] at hst
    exact bdyStar_c4_disjoint_out hL5 hst hc4_in
      (by simp [isBdyStar, MaxBiclique.isK13, isCornerVert]; omega)
      (by simp [isBdy4Cycle, MaxBiclique.inGrid]; omega) (.vert 0 yL) (by simp [isOutEdge, GridEdge.inGrid]; omega)
      (star_cov_v 0 yL 0 yL (by omega) (by omega) rfl (Or.inl rfl))
      (c4_cov_v 0 yL 0 yL (by omega) (by omega) (Or.inl rfl) rfl)
  exact ⟨by rw [hlen_l] at hylt; omega, heven, hc4_in, huniq⟩

private theorem edgeMult_le_one_unique {p q : Nat} {C : List MaxBiclique} {e : GridEdge}
    (hex0 : extraMult p q C e = 0) (hact : isActiveLinkEdge p q C e = false)
    {b₁ b₂ : MaxBiclique} (hb1 : b₁ ∈ C) (hb2 : b₂ ∈ C)
    (hc1 : b₁.coversEdge p q e = true) (hc2 : b₂.coversEdge p q e = true) : b₁ = b₂ := by
  have hm1 : edgeMult p q C e ≤ 1 := by
    rw [extraMult, hact] at hex0; simp only [Bool.false_eq_true, ↓reduceIte] at hex0; omega
  apply Classical.byContradiction; intro hne
  have hle := nodup_le_length_of_subset (A := [b₁, b₂]) (B := C.filter (fun b => b.coversEdge p q e))
    (by simp [hne]) (fun b hb => List.mem_filter.mpr (by
      rcases List.mem_cons.mp hb with rfl | hb'
      · exact ⟨hb1, hc1⟩
      · rcases List.mem_cons.mp hb' with rfl | hb''
        · exact ⟨hb2, hc2⟩
        · cases hb''))
  simp only [edgeMult, List.length_cons, List.length_nil] at hm1 hle; omega

private theorem unique_cover_vert_below_diag {p q x y : Nat} (hp : 4 ≤ p) (hq : p ≤ q) (hpe : p % 2 = 0)
    {C : List MaxBiclique} (hC : IsProperMaxCover p q C) (hlen : C.length = p * q / 2 - 1)
    (hc10 : Claim10Props p q C) (hx : x + y < p - 1)
    (hy0 : 1 ≤ x → y = 0 → MaxBiclique.c4 (x - 1) 0 ∉ C) {b₁ b₂ : MaxBiclique}
    (hb1 : b₁ ∈ C) (hb2 : b₂ ∈ C) (hc1 : b₁.coversEdge p q (.vert x y) = true)
    (hc2 : b₂.coversEdge p q (.vert x y) = true) : b₁ = b₂ := by
  by_cases hsp : GridEdge.vert x y ∈ specialEdges p q
  · exact unique_cover_on_special (by omega) hq hpe hC hlen _ hsp b₁ hb1 b₂ hb2 hc1 hc2
  · have hein : (GridEdge.vert x y).inGrid p q = true := by simp [GridEdge.inGrid]; omega
    have hns : GridEdge.vert x y ∈ nonSpecialEdges p q := (mem_nonSpecialEdges_iff p q _).mpr
      ⟨hein, Bool.eq_false_iff.mpr fun hs => hsp ((mem_specialEdges_iff p q _).mpr hs)⟩
    have hex0 : extraMult p q C (.vert x y) = 0 := by
      apply Classical.byContradiction; intro hne; obtain ⟨g, hg, hc⟩ := hc10.extra_in_topCone _ hns (by omega)
      have h2 := (internalGaps_spec hg).2.1; simp [topSideBits, bdySlice] at h2
      simp [inTopGapCone, flipEdge, inBotGapCone] at hc; omega
    have hact : isActiveLinkEdge p q C (.vert x y) = false := by
      cases h : isActiveLinkEdge p q C (.vert x y) with
      | false => rfl
      | true =>
        obtain ⟨hy, hx1, _, ha1, _⟩ := isActiveLinkEdge_vert_imp hp hq h; rcases hy with rfl | rfl
        · exact False.elim (hy0 hx1 rfl ha1)
        · omega
    exact edgeMult_le_one_unique hex0 hact hb1 hb2 hc1 hc2

private theorem unique_cover_horiz_below_diag {p q x y : Nat} (hp : 4 ≤ p) (hq : p ≤ q) (hpe : p % 2 = 0)
    {C : List MaxBiclique} (hC : IsProperMaxCover p q C) (hlen : C.length = p * q / 2 - 1)
    (hc10 : Claim10Props p q C) (hx : x < p - 2) (hy : y < p - 1)
    (hx0 : x = 0 → 1 ≤ y → MaxBiclique.c4 0 (y - 1) ∉ C) {b₁ b₂ : MaxBiclique}
    (hb1 : b₁ ∈ C) (hb2 : b₂ ∈ C) (hc1 : b₁.coversEdge p q (.horiz x y) = true)
    (hc2 : b₂.coversEdge p q (.horiz x y) = true) : b₁ = b₂ := by
  by_cases hsp : GridEdge.horiz x y ∈ specialEdges p q
  · exact unique_cover_on_special (by omega) hq hpe hC hlen _ hsp b₁ hb1 b₂ hb2 hc1 hc2
  · have hein : (GridEdge.horiz x y).inGrid p q = true := by simp [GridEdge.inGrid]; omega
    have hns : GridEdge.horiz x y ∈ nonSpecialEdges p q := (mem_nonSpecialEdges_iff p q _).mpr
      ⟨hein, Bool.eq_false_iff.mpr fun hs => hsp ((mem_specialEdges_iff p q _).mpr hs)⟩
    have hex0 : extraMult p q C (.horiz x y) = 0 := by
      apply Classical.byContradiction; intro hne
      have hhz := hc10.no_horiz_extra _ hns (by omega); simp [GridEdge.isHoriz] at hhz
    have hact : isActiveLinkEdge p q C (.horiz x y) = false := by
      cases h : isActiveLinkEdge p q C (.horiz x y) with
      | false => rfl
      | true =>
        obtain ⟨hxq, hy1, _, ha1, _⟩ := isActiveLinkEdge_horiz_imp hp hq h; rcases hxq with rfl | _
        · exact False.elim (hx0 rfl hy1 ha1)
        · omega
    exact edgeMult_le_one_unique hex0 hact hb1 hb2 hc1 hc2

/-- On minimal even-height covers, `leadingFalse (botSideBits)` equals `trailingFalse (leftSideBits)`. -/
theorem leftMargin_bot_eq {p q : Nat} (hp : 4 ≤ p) (hq : p ≤ q) (hpe : p % 2 = 0)
    {C : List MaxBiclique} (hC : IsProperMaxCover p q C) (hlen : C.length = p * q / 2 - 1)
    (hL5 : Lemma5Props p q C) (hc10 : Claim10Props p q C) :
    leadingFalse (botSideBits p q C) = trailingFalse (leftSideBits p q C) := by
  let yL := trailingFalse (leftSideBits p q C)
  obtain ⟨hyL_le, hyL_even, hc4_yL, huniq⟩ := leftSideBits_single_even hp hq hpe hC hlen hL5 hc10
  have hQ : ∀ m, m ≤ yL / 2 → (∀ x y, x + y < 2 * m → MaxBiclique.c4 x y ∉ C) ∧
      (∀ x y, x + y = 2 * m → MaxBiclique.star x y ∉ C ∧ (2 * m < yL → MaxBiclique.c4 x y ∉ C)) := by
    intro m
    induction m with
    | zero =>
      intro _; refine ⟨fun _ _ h => by omega, fun x y hxy => ?_⟩
      have hx0 : x = 0 := by omega
      have hy0 : y = 0 := by omega
      subst hx0; subst hy0
      exact ⟨fun hm => by have := hC.2.1 _ hm; simp [MaxBiclique.isProper, isCornerVert] at this,
        fun hpos => huniq 0 (by omega)⟩
    | succ m ih =>
      intro hm1; obtain ⟨hprev_lt, hprev_eq⟩ := ih (by omega); have h2m_lt : 2 * m < yL := by omega
      have hstar_odd : ∀ x y, x + y = 2 * m + 1 → MaxBiclique.star x y ∈ C := fun x y hxy => by
        if hx0 : x = 0 then
          subst hx0; have he : (GridEdge.vert 0 (y - 1)).inGrid p q = true := by simp [GridEdge.inGrid]; omega
          obtain ⟨b, hb, hbc⟩ := hC.2.2 (.vert 0 (y - 1)) he
          rcases mem_C_of_covers_vert hC he hb hbc with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
          · exact False.elim ((hprev_eq 0 (y - 1) (by omega)).1 hb)
          · rwa [show y - 1 + 1 = y by omega] at hb
          · exact False.elim ((hprev_eq 0 (y - 1) (by omega)).2 h2m_lt hb)
          · omega
        else
          have he : (GridEdge.horiz (x - 1) y).inGrid p q = true := by simp [GridEdge.inGrid]; omega
          obtain ⟨b, hb, hbc⟩ := hC.2.2 (.horiz (x - 1) y) he
          rcases mem_C_of_covers_horiz hC he hb hbc with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
          · exact False.elim ((hprev_eq (x - 1) y (by omega)).1 hb)
          · rwa [show x - 1 + 1 = x by omega] at hb
          · exact False.elim ((hprev_eq (x - 1) y (by omega)).2 h2m_lt hb)
          · exact False.elim (hprev_lt (x - 1) (y - 1) (by omega) hb)
      have hc4_odd : ∀ x y, x + y = 2 * m + 1 → MaxBiclique.c4 x y ∉ C := fun x y hxy hm => by
        have hne := unique_cover_vert_below_diag hp hq hpe hC hlen hc10 (by omega)
          (fun _ hy0 => by subst hy0; exact (hprev_eq (x - 1) 0 (by omega)).2 h2m_lt)
          (hstar_odd x y hxy) hm (star_cov_v x y x y (by omega) (by omega) rfl (Or.inl rfl))
          (c4_cov_v x y x y (by omega) (by omega) (Or.inl rfl) rfl)
        cases hne
      have hstar_ev : ∀ x y, x + y = 2 * m + 2 → MaxBiclique.star x y ∉ C := fun x y hxy hm => by
        if hx1 : 1 ≤ x then
          have hne := unique_cover_horiz_below_diag hp hq hpe hC hlen hc10 (by omega) (by omega)
            (fun _ _ => (hprev_eq 0 (y - 1) (by omega)).2 h2m_lt) (hstar_odd (x - 1) y (by omega)) hm
            (star_cov_h (x - 1) y (x - 1) y (by omega) (by omega) (Or.inl rfl) rfl)
            (star_cov_h (x - 1) y x y (by omega) (by omega) (Or.inr (by omega)) rfl)
          injection hne with hx _; omega
        else
          have hx0 : x = 0 := by omega
          subst hx0
          have hne := unique_cover_vert_below_diag hp hq hpe hC hlen hc10 (by omega) (fun _ _ => by omega)
            (hstar_odd 0 (y - 1) (by omega)) hm
            (star_cov_v 0 (y - 1) 0 (y - 1) (by omega) (by omega) rfl (Or.inl rfl))
            (star_cov_v 0 (y - 1) 0 y (by omega) (by omega) rfl (Or.inr (by omega)))
          injection hne with _ hy_; omega
      have hc4_ev : 2 * m + 2 < yL → ∀ x y, x + y = 2 * m + 2 → MaxBiclique.c4 x y ∉ C := fun h2m2 x => by
        induction x with
        | zero => intro y hxy; exact huniq y (by omega)
        | succ x ihx =>
          intro y hxy hm
          have he : (GridEdge.horiz x (y + 1)).inGrid p q = true := by simp [GridEdge.inGrid]; omega
          obtain ⟨b, hb, hbc⟩ := hC.2.2 (.horiz x (y + 1)) he
          have hst : MaxBiclique.star (x + 1) (y + 1) ∈ C := by
            rcases mem_C_of_covers_horiz hC he hb hbc with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
            · exact False.elim (hstar_ev x (y + 1) (by omega) hb)
            · exact hb
            · exact False.elim (ihx (y + 1) (by omega) hb)
            · exact False.elim (hc4_odd x y (by omega) (by rwa [show y + 1 - 1 = y by omega] at hb))
          have hne := unique_cover_vert_below_diag hp hq hpe hC hlen hc10 (by omega)
            (fun _ hy0 => by subst hy0; exact hc4_odd x 0 (by omega)) hst hm
            (star_cov_v (x + 1) y (x + 1) (y + 1) (by omega) (by omega) rfl (Or.inr rfl))
            (c4_cov_v (x + 1) y (x + 1) y (by omega) (by omega) (Or.inl rfl) rfl)
          cases hne
      refine ⟨fun x y hlt => ?_, fun x y hxy => ⟨hstar_ev x y hxy, fun h => hc4_ev h x y hxy⟩⟩
      rcases Nat.lt_trichotomy (x + y) (2 * m) with h1 | h2 | h3
      · exact hprev_lt x y h1
      · exact (hprev_eq x y h2).2 h2m_lt
      · exact hc4_odd x y (by omega)
  obtain ⟨hless, hstars_eq⟩ := hQ (yL / 2) (Nat.le_refl _)
  rw [show 2 * (yL / 2) = yL by omega] at hless hstars_eq
  have hdiag : ∀ x, x ≤ yL → MaxBiclique.c4 x (yL - x) ∈ C := fun x => by
    induction x with
    | zero => intro _; simpa using hc4_yL
    | succ x ih =>
      intro hx1
      have ih' : MaxBiclique.c4 x (yL - (x + 1) + 1) ∈ C := by
        rw [show yL - (x + 1) + 1 = yL - x by omega]; exact ih (by omega)
      have hst_no : MaxBiclique.star (x + 1) (yL - (x + 1) + 1) ∉ C := fun hsm => by
        have hne := unique_cover_horiz_below_diag hp hq hpe hC hlen hc10 (by omega) (by omega)
          (fun hx0 hy1 => by
            subst hx0; have := hless 0 (yL - 1) (by omega)
            simpa [show yL - (0 + 1) + 1 - 1 = yL - 1 by omega] using this)
          ih' hsm
          (c4_cov_h x (yL - (x + 1) + 1) x (yL - (x + 1) + 1) (by omega) (by omega) rfl (Or.inl rfl))
          (star_cov_h x (yL - (x + 1) + 1) (x + 1) (yL - (x + 1) + 1) (by omega) (by omega) (Or.inr (by omega)) rfl)
        cases hne
      have he : (GridEdge.vert (x + 1) (yL - (x + 1))).inGrid p q = true := by simp [GridEdge.inGrid]; omega
      obtain ⟨b, hb, hbc⟩ := hC.2.2 (.vert (x + 1) (yL - (x + 1))) he
      rcases mem_C_of_covers_vert hC he hb hbc with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
      · exact False.elim ((hstars_eq (x + 1) (yL - (x + 1)) (by omega)).1 hb)
      · exact False.elim (hst_no hb)
      · exact hb
      · exact False.elim (hless (x + 1 - 1) (yL - (x + 1)) (by omega) hb)
  have hbot_len : (botSideBits p q C).length = q - 1 := by simp [botSideBits, bdySlice]
  have hdiag_end : MaxBiclique.c4 yL 0 ∈ C := by have h1 := hdiag yL (Nat.le_refl _); rwa [Nat.sub_self] at h1
  exact leadingFalse_eq_of_first (by rw [hbot_len]; omega)
    ((botSideBits_get hp hq C (by omega)).mpr hdiag_end)
    (fun i hi hlt => Bool.eq_false_iff.mpr fun ht =>
      hless i 0 (by omega) ((botSideBits_get hp hq C (by rw [hbot_len] at hi; exact hi)).mp ht))

/-- Complementary margin sums on `botSideBits` and `topSideBits` equal `p - 2`. -/
theorem margins_sum_eq {p q : Nat} (hp : 4 ≤ p) (hq : p ≤ q) (hpe : p % 2 = 0)
    {C : List MaxBiclique} (hC : IsProperMaxCover p q C) (hlen : C.length = p * q / 2 - 1) :
    leadingFalse (botSideBits p q C) + trailingFalse (topSideBits p q C) = p - 2 ∧
    trailingFalse (botSideBits p q C) + leadingFalse (topSideBits p q C) = p - 2 := by
  have hhalf : ∀ {D : List MaxBiclique}, IsProperMaxCover p q D → D.length = p * q / 2 - 1 →
      leadingFalse (botSideBits p q D) + trailingFalse (topSideBits p q D) = p - 2 := fun {D} hD hDl => by
    have hIn := isProperMaxCover_all_inGrid hD; have hLD := lemma5Props_of_pq_half_minus_one hp hq hpe hD hDl
    have hcD := claim10_staircase_decomposition hp hq hpe hD hDl
    have hLM := leftMargin_bot_eq hp hq hpe hD hDl hLD hcD
    have ⟨hy_le, _, hc4, huniq⟩ := leftSideBits_single_even hp hq hpe hD hDl hLD hcD
    let yD := trailingFalse (leftSideBits p q D)
    have hlen_l : (leftSideBits p q D).length = p - 1 := by simp [leftSideBits, bdySlice]
    have hlt_l : p - 2 - yD < (leftSideBits p q D).length := by dsimp [yD] at hy_le ⊢; rw [hlen_l]; omega
    have hbit_d : (leftSideBits p q D)[p - 2 - yD]'hlt_l = true :=
      (leftSideBits_get hp hq D (by dsimp [yD] at hy_le ⊢; omega)).mpr (by
        rwa [show p - 2 - (p - 2 - yD) = yD by dsimp [yD] at hy_le ⊢; omega])
    have hleadL : leadingFalse (leftSideBits p q D) = p - 2 - yD :=
      leadingFalse_eq_of_first (k := p - 2 - yD) hlt_l hbit_d
        (fun i hi hilt => Bool.eq_false_iff.mpr fun ht => huniq (p - 2 - i) (by dsimp [yD] at *; omega)
          ((leftSideBits_get hp hq D (by rw [hlen_l] at hi; exact hi)).mp ht))
    let Dv := D.map (vflipMaxB p)
    have hDv := isProperMaxCover_vflip hD; have hDvl : Dv.length = p * q / 2 - 1 := by simp [Dv, hDl]
    have hLMv := leftMargin_bot_eq hp hq hpe hDv hDvl
      (lemma5Props_of_pq_half_minus_one hp hq hpe hDv hDvl)
      (claim10_staircase_decomposition hp hq hpe hDv hDvl)
    rw [botSideBits_vflip hp hq hIn, leftSideBits_vflip hp hq hIn] at hLMv
    have hrevT : leadingFalse (topSideBits p q D).reverse = trailingFalse (topSideBits p q D) := by
      simp [trailingFalse, hcD.top_mem_true]
    have hrevL : trailingFalse (leftSideBits p q D).reverse = leadingFalse (leftSideBits p q D) := by
      simp [trailingFalse, true_mem_leftSideBits hp hq hpe hLD]
    dsimp only [yD] at hleadL; rw [hrevT, hrevL, hleadL, ← hLM] at hLMv; omega
  have h1 := hhalf hC hlen; have hIn := isProperMaxCover_all_inGrid hC
  have h2 := hhalf (isProperMaxCover_flip hC) (by simp [hlen])
  rw [botSideBits_flip hp hq hIn, topSideBits_flip hp hq hIn] at h2
  exact ⟨h1, by omega⟩

/-- Double-staircase cone-width dichotomy (`wB + wT ∈ {2(p-2), 2(p-1)+2}`). -/
theorem doubleStaircase_width_dichotomy {p q : Nat} (hp : 4 ≤ p) (hq : p ≤ q) (hpe : p % 2 = 0)
    {C : List MaxBiclique} (hC : IsProperMaxCover p q C) (hlen : C.length = p * q / 2 - 1)
    (hL5 : Lemma5Props p q C) (hc10 : Claim10Props p q C) {xS yS : Nat}
    (hv : GridEdge.vert xS yS ∈ nonSpecialEdges p q) (hex : 1 ≤ extraMult p q C (.vert xS yS))
    {gB gT : Nat × Nat} (hgB : gB ∈ internalGaps (botSideBits p q C))
    (hcB : inBotGapCone gB.1 gB.2 (.vert xS yS) = true)
    (hgT : gT ∈ internalGaps (topSideBits p q C))
    (hcT : inTopGapCone p q gT.1 gT.2 (.vert xS yS) = true) :
    (gB.2 - gB.1 - 1) + (gT.2 - gT.1 - 1) = 2 * (p - 2) ∨
      (gB.2 - gB.1 - 1) + (gT.2 - gT.1 - 1) = 2 * (p - 2) + 4 := by
  obtain ⟨h12, hx1_le, hx0, hx1, hno⟩ := botSideBits_gap_c4 hp hq hgB
  have hspB := internalGaps_spec hgB; have hspT := internalGaps_spec hgT
  have hb := botGap_width_bound hp hq hpe hC hlen hL5 hc10.no_horiz_extra hx1_le h12 hx0 hx1 hno
    hv hcB hex (fun e he hec hex' => hc10.botCone_uniq gB hgB e he _ hv hec hcB hex' hex)
  have ht := topGap_width_bound hp hq hpe hC hlen hL5 hc10.no_horiz_extra hgT hv hcT hex
    (fun e he hec hex' => hc10.topCone_uniq gT hgT e he _ hv hec hcT hex' hex)
  have hno3 : ∀ sy, 1 ≤ yS → yS < p - 2 → MaxBiclique.c4 (xS - 1) yS ∈ C → MaxBiclique.c4 xS yS ∈ C →
      MaxBiclique.star xS sy ∈ C → (MaxBiclique.star xS sy).coversEdge p q (.vert xS yS) = true → False := by
    intro sy hy1 hy2 hc1 hc2 hsm hcov; have hex1 := hc10.extra_le_one _ hv hex
    have hact : isActiveLinkEdge p q C (.vert xS yS) = false := by
      cases h : isActiveLinkEdge p q C (.vert xS yS) with
      | false => rfl
      | true => obtain ⟨hy0p, _⟩ := isActiveLinkEdge_vert_imp hp hq h; rcases hy0p with rfl | rfl <;> omega
    have hx_pos : 1 ≤ xS := by simp [inBotGapCone] at hcB; omega
    have hvin : (GridEdge.vert xS yS).inGrid p q = true := ((mem_nonSpecialEdges_iff p q _).mp hv).1
    have hc4in2 : (MaxBiclique.c4 xS yS).inGrid p q = true := isProperMaxCover_all_inGrid hC _ hc2
    simp only [GridEdge.inGrid, decide_eq_true_eq] at hvin
    simp only [MaxBiclique.inGrid, decide_eq_true_eq] at hc4in2
    have hnd : ([MaxBiclique.c4 (xS - 1) yS, MaxBiclique.c4 xS yS, MaxBiclique.star xS sy] :
        List MaxBiclique).Nodup := by simp [MaxBiclique.c4.injEq]; omega
    have h3 := nodup_le_length_of_subset (A := [.c4 (xS - 1) yS, .c4 xS yS, .star xS sy])
      (B := C.filter (fun b => b.coversEdge p q (.vert xS yS))) hnd fun b hb => List.mem_filter.mpr (by
        rcases List.mem_cons.mp hb with rfl | hb'
        · exact ⟨hc1, c4_cov_v xS yS (xS - 1) yS (by omega) (by omega) (Or.inr (by omega)) rfl⟩
        · rcases List.mem_cons.mp hb' with rfl | hb''
          · exact ⟨hc2, c4_cov_v xS yS xS yS (by omega) (by omega) (Or.inl rfl) rfl⟩
          · rcases List.mem_cons.mp hb'' with rfl | hm
            · exact ⟨hsm, hcov⟩
            · cases hm)
    simp only [extraMult, hact, Bool.false_eq_true, ↓reduceIte,
      edgeMult, List.length_cons, List.length_nil] at hex1 h3; omega
  rcases show gB.2 - gB.1 - 1 = 2 * yS ∨ gB.2 - gB.1 - 1 = 2 * (yS + 1) by omega with hwB | hwB <;>
    rcases show gT.2 - gT.1 - 1 = 2 * (p - 2 - yS) ∨ gT.2 - gT.1 - 1 = 2 * (p - 1 - yS) by omega with hwT | hwT
  · left; omega
  · obtain ⟨hylt, hc1, hc2⟩ := hb.2.2.2.1 hwB; obtain ⟨sy, hsm, hcov⟩ := ht.2.2.2.2 hwT
    exact False.elim (hno3 sy (by omega) hylt hc1 hc2 hsm hcov)
  · obtain ⟨sy, hsm, hcov⟩ := hb.2.2.2.2 hwB; obtain ⟨hyge, hc1, hc2⟩ := ht.2.2.2.1 hwT
    exact False.elim (hno3 sy hyge (by omega) hc1 hc2 hsm hcov)
  · right
    have : yS ≤ p - 2 := by have := ((mem_nonSpecialEdges_iff p q _).mp hv).1; simp [GridEdge.inGrid] at this; omega
    omega


end PNP.GHM19GridBicliqueTheorem
