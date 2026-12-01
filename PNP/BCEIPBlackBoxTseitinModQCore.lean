/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/

import PNP.BCEIPBlackBoxTFNPCore

/-!
# Black-Box `PPA_q` vs `PPA_p` Separation via Mod-`q` 4D Grid Tseitin (`NS_{ZMod p}` `Ω(m³)`)

This module formalizes the unconditional black-box `PPA_q ⋈ PPA_p` separation for all distinct
primes `p ≠ q` (Beame–Cook–Edmonds–Impagliazzo–Pitassi *JCSS* 1998, Section 4; Beame–Impagliazzo–
Krajíček–Pitassi–Pudlák 1994):

1. **Mod-`q` Tseitin Search Problem (`gridTseitinModQProblem q m`):**
   On the degree-`≤ 8` 4D grid `grid4Graph (m + 2)` (`m^4` size `(m+2)^4`, expansion
   `(m+2)^3 / 9`), edge weights `x : Fin G.numE → Fin q` incur `+x(e)` at `.1` and `-x(e)` at `.2`
   modulo `q`, with unit defect `q - 1 ≡ -1 (mod q)` at vertex `0` and `0` elsewhere. Choice-free
   totality holds because `∑_v vertexSum(v) = 0 ≠ -1 : ZMod q`.
2. **Constant-Depth Linear Reduction (`PPA_q`, Depth `(8, 0)`):**
   Every vertex-incident port gadget decomposes into `2 * q` ports per edge plus one star vertex `★`
   at `0`, yielding `gridTseitinModQ_reduces_to_modQCount : QueryReduces 8 0 (gridTseitinModQProblem q m hq)
   (modPCountProblem q (2 * G.numE) hq)`.
3. **`Ω((m+2)^3 / 9)` `ZMod p` Nullstellensatz Lower Bound (`p ≠ q` Primes):**
   Constructs `gridTseitinNSAxioms p q m` and `gridTseitinNSQueryDomain p q m` (`degMul = 2`) and
   proves that every `π : NSProof (ZMod p) (gridTseitinNSAxioms p q m)` satisfies
   `(m + 2) ^ 3 / 9 ≤ π.degree` via 4D grid giant-component extraction and path-shift coset
   invariance on `Sol(r)`.
-/

set_option maxHeartbeats 1600000

namespace PNP.BCEIPTFNP

open PNP.QueryTFNP
open PNP.QueryTFNPBridge
open PNP.PolynomialCalculusPHP
open PNP.IdealProofSystem
open PNP.DAGResolutionWidthSize

/-! ## Section 1: `gridTseitinModQProblem` & Choice-Free Totality -/

/-- Canonical 4D grid graph used for mod-`q` Tseitin at parameter `m`. -/
def tseitinGrid (m : Nat) : TseitinGraph :=
  grid4Graph (m + 2) (by omega)

/-- Vertex target charge in `ZMod q`: `-1` (`q - 1`) at vertex `0`, and `0` at all other vertices. -/
def gridTseitinCharge (q m : Nat) (v : Fin (tseitinGrid m).numV) : ZMod q :=
  if v.val = 0 then ((q - 1 : Nat) : ZMod q) else 0

/-- Directed incidence sign of edge `e` at vertex `v`: `+1` at `.1`, `-1` at `.2`, else `0`. -/
def gridTseitinEdgeSign (q : Nat) (G : TseitinGraph) (v : Fin G.numV) (e : Fin G.numE) : ZMod q :=
  if (G.endpoints e).1 = v then 1 else if (G.endpoints e).2 = v then -1 else 0

/-- Incident net flow modulo `q` at vertex `v` under edge oracle `x : Fin G.numE → Fin q`. -/
def gridTseitinVertexSum (q m : Nat) (x : Fin (tseitinGrid m).numE → Fin q)
    (v : Fin (tseitinGrid m).numV) : ZMod q :=
  ((incEdges (tseitinGrid m) v).map fun e =>
    gridTseitinEdgeSign q (tseitinGrid m) v e * ((x e).val : ZMod q)).sum

private theorem list_sum_map_swap {α β S : Type*} [AddCommMonoid S]
    (xs : List α) (ys : List β) (f : α → β → S) :
    (xs.map fun a => (ys.map fun b => f a b).sum).sum =
      (ys.map fun b => (xs.map fun a => f a b).sum).sum := by
  induction xs with
  | nil => simp
  | cons a rest ih =>
    simp only [List.map_cons, List.sum_cons, ih]
    clear ih
    induction ys with
    | nil => simp
    | cons b bs ihb =>
      simp only [List.map_cons, List.sum_cons] at ihb ⊢
      rw [← ihb]; abel

private theorem list_sum_filter_ite_zmod {α S : Type*} [AddCommMonoid S]
    (xs : List α) (p : α → Bool) (f : α → S) :
    ((xs.filter p).map f).sum = (xs.map fun a => if p a then f a else 0).sum := by
  induction xs with
  | nil => simp
  | cons a rest ih =>
    rw [List.filter_cons]; cases hp : p a <;> simp [hp, ih]

private theorem sum_finRange_edgeSign_zero {q : Nat} (G : TseitinGraph) (e : Fin G.numE) :
    ((List.finRange G.numV).map fun v => gridTseitinEdgeSign q G v e).sum = 0 := by
  have h0 : ∀ v : Fin G.numV, gridTseitinEdgeSign q G v e =
      (if v = (G.endpoints e).1 then (1 : ZMod q) else 0) +
        (if v = (G.endpoints e).2 then (-1 : ZMod q) else 0) := by
    intro v
    have hns := G.no_self_loop e
    dsimp only [gridTseitinEdgeSign]
    by_cases h1 : (G.endpoints e).1 = v <;> by_cases h2 : (G.endpoints e).2 = v
    · exact False.elim (hns (h1.trans h2.symm))
    · subst h1; simp only [↓reduceIte, hns, add_zero]
    · subst h2; have hs := hns.symm; simp only [hns, hs, ↓reduceIte, zero_add]
    · simp only [h1, h2, ↓reduceIte, Ne.symm h1, Ne.symm h2, add_zero]
  have hm : ((List.finRange G.numV).map fun v => gridTseitinEdgeSign q G v e).sum =
      ((List.finRange G.numV).map fun v =>
        if v = (G.endpoints e).1 then (1 : ZMod q) else 0).sum +
      ((List.finRange G.numV).map fun v =>
        if v = (G.endpoints e).2 then (-1 : ZMod q) else 0).sum := by
    rw [← Fin.sum_univ_def, ← Fin.sum_univ_def, ← Fin.sum_univ_def, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun v _ => h0 v
  rw [hm, ← Fin.sum_univ_def, ← Fin.sum_univ_def]
  simp

/-- Across all vertices in `tseitinGrid m`, net mod-`q` flows always sum to `0`. -/
theorem gridTseitinSum_all_zero (q m : Nat) (x : Fin (tseitinGrid m).numE → Fin q) :
    ((List.finRange (tseitinGrid m).numV).map (gridTseitinVertexSum q m x)).sum = 0 := by
  have hv : ∀ v : Fin (tseitinGrid m).numV, gridTseitinVertexSum q m x v =
      ((List.finRange (tseitinGrid m).numE).map fun e =>
        gridTseitinEdgeSign q (tseitinGrid m) v e * ((x e).val : ZMod q)).sum := by
    intro v
    dsimp only [gridTseitinVertexSum, incEdges]
    rw [list_sum_filter_ite_zmod]
    congr 1; apply List.map_congr_left; intro e _
    dsimp only [gridTseitinEdgeSign]
    by_cases h1 : ((tseitinGrid m).endpoints e).1 = v <;>
      by_cases h2 : ((tseitinGrid m).endpoints e).2 = v <;>
      simp [h1, h2]
  have h1 : ((List.finRange (tseitinGrid m).numV).map (gridTseitinVertexSum q m x)).sum =
      ((List.finRange (tseitinGrid m).numV).map fun v =>
        ((List.finRange (tseitinGrid m).numE).map fun e =>
          gridTseitinEdgeSign q (tseitinGrid m) v e * ((x e).val : ZMod q)).sum).sum := by
    congr 1; exact List.map_congr_left fun v _ => hv v
  rw [h1, list_sum_map_swap]
  apply List.sum_eq_zero
  intro s hs
  obtain ⟨e, _, rfl⟩ := List.mem_map.mp hs
  have hmul : ((List.finRange (tseitinGrid m).numV).map fun v =>
      gridTseitinEdgeSign q (tseitinGrid m) v e * ((x e).val : ZMod q)).sum =
      ((List.finRange (tseitinGrid m).numV).map fun v =>
        gridTseitinEdgeSign q (tseitinGrid m) v e).sum * ((x e).val : ZMod q) := by
    rw [← Fin.sum_univ_def, ← Fin.sum_univ_def, Finset.sum_mul]
  rw [hmul, sum_finRange_edgeSign_zero, zero_mul]

/-- Total target charge across all vertices equals `-1 ≠ 0` in `ZMod q` when `2 ≤ q`. -/
theorem gridTseitinCharge_total {q m : Nat} (hq : 2 ≤ q) :
    ((List.finRange (tseitinGrid m).numV).map (gridTseitinCharge q m)).sum = (-1 : ZMod q) := by
  have hne : ((q - 1 : Nat) : ZMod q) = (-1 : ZMod q) := by
    have hq0 : ((q : Nat) : ZMod q) = 0 := ZMod.natCast_self q
    have hq1 : (q - 1) + 1 = q := Nat.sub_add_cancel (by omega)
    have hadd : ((q - 1 : Nat) : ZMod q) + 1 = ((q : Nat) : ZMod q) := by
      calc ((q - 1 : Nat) : ZMod q) + 1 = (((q - 1) + 1 : Nat) : ZMod q) := by push_cast; rfl
        _ = ((q : Nat) : ZMod q) := by rw [hq1]
    rw [hq0] at hadd
    exact eq_neg_of_add_eq_zero_left hadd
  have h0lt : 0 < (tseitinGrid m).numV := by
    dsimp only [tseitinGrid, grid4Graph]; positivity
  rw [← Fin.sum_univ_def, Finset.sum_eq_single (⟨0, h0lt⟩ : Fin (tseitinGrid m).numV)]
  · simp [gridTseitinCharge, hne]
  · intro v _ hv0
    have hvval : v.val ≠ 0 := fun h => hv0 (Fin.ext h)
    simp [gridTseitinCharge, hvval]
  · intro hmem; exact False.elim (hmem (Finset.mem_univ _))

/-- Choice-free totality for `gridTseitinModQProblem q m`: some vertex fails its mod-`q` balance. -/
theorem gridTseitinModQ_total {q m : Nat} (hq : 2 ≤ q)
    (x : Fin (tseitinGrid m).numE → Fin q) :
    ∃ v : Fin (tseitinGrid m).numV, gridTseitinVertexSum q m x v ≠ gridTseitinCharge q m v := by
  by_contra hall
  push Not at hall
  have hsumEq : ((List.finRange (tseitinGrid m).numV).map (gridTseitinVertexSum q m x)).sum =
      ((List.finRange (tseitinGrid m).numV).map (gridTseitinCharge q m)).sum := by
    congr 1; exact List.map_congr_left fun v _ => hall v
  rw [gridTseitinSum_all_zero, gridTseitinCharge_total hq] at hsumEq
  have h01 : (0 : ZMod q) = 1 := by
    have := congrArg Neg.neg hsumEq; simp at this; exact this
  have hlt : 1 < q := by omega
  have hval := congrArg ZMod.val h01
  have : NeZero q := ⟨by omega⟩
  rw [ZMod.val_zero, ← Nat.cast_one (R := ZMod q), ZMod.val_natCast, Nat.mod_eq_of_lt hlt] at hval
  omega

/-- Canonical `PPA_q` search problem: mod-`q` Tseitin on the degree-`≤ 8` 4D grid `tseitinGrid m`. -/
def gridTseitinModQProblem (q m : Nat) (hq : 2 ≤ q := by decide) : QueryTFNPProblem where
  Q := Fin (tseitinGrid m).numE
  Ans := Fin q
  Sol := Fin (tseitinGrid m).numV
  Verify x v := gridTseitinVertexSum q m x v ≠ gridTseitinCharge q m v
  total := gridTseitinModQ_total hq

/-! ## Section 2: Constant-Depth Linear Reduction (`(8, 0)`) to `modPCountProblem q` -/

/-- Port index `(e, side, slot)` embedded strictly before `★ := q * (2 * E)`. -/
def tseitinPortIdx (q m : Nat) (e : Fin (tseitinGrid m).numE) (side : Bool) (slot : Fin q) :
    Fin (q * (2 * (tseitinGrid m).numE) + 1) :=
  ⟨(e.val * 2 + (if side then 1 else 0)) * q + slot.val, by
    have he := e.isLt
    have hs := slot.isLt
    have hmul : (e.val * 2 + (if side then 1 else 0)) * q + slot.val <
        2 * (tseitinGrid m).numE * q := by
      have hb : e.val * 2 + (if side then 1 else 0) + 1 ≤ 2 * (tseitinGrid m).numE := by
        split_ifs <;> omega
      calc (e.val * 2 + (if side then 1 else 0)) * q + slot.val
          < (e.val * 2 + (if side then 1 else 0)) * q + q := Nat.add_lt_add_left hs _
        _ = (e.val * 2 + (if side then 1 else 0) + 1) * q := by ring
        _ ≤ (2 * (tseitinGrid m).numE) * q := Nat.mul_le_mul_right q hb
    nlinarith⟩

/-- Distinguished star vertex `★ := q * (2 * E)` attached to grid vertex `0`. -/
def tseitinStarIdx (q m : Nat) : Fin (q * (2 * (tseitinGrid m).numE) + 1) :=
  ⟨q * (2 * (tseitinGrid m).numE), Nat.lt_succ_self _⟩

private theorem tseitinPortIdx_lt_star (q m : Nat) (e : Fin (tseitinGrid m).numE)
    (side : Bool) (slot : Fin q) :
    (tseitinPortIdx q m e side slot).val < (tseitinStarIdx q m).val := by
  have he := e.isLt
  have hs := slot.isLt
  have hb : e.val * 2 + (if side then 1 else 0) + 1 ≤ 2 * (tseitinGrid m).numE := by
    split_ifs <;> omega
  dsimp only [tseitinPortIdx, tseitinStarIdx]
  calc (e.val * 2 + (if side then 1 else 0)) * q + slot.val
      < (e.val * 2 + (if side then 1 else 0)) * q + q := Nat.add_lt_add_left hs _
    _ = (e.val * 2 + (if side then 1 else 0) + 1) * q := by ring
    _ ≤ (2 * (tseitinGrid m).numE) * q := Nat.mul_le_mul_right q hb
    _ = q * (2 * (tseitinGrid m).numE) := Nat.mul_comm _ _

private def decodeTseitinVert (q m : Nat) (hq : 2 ≤ q)
    (idx : Fin (q * (2 * (tseitinGrid m).numE) + 1)) :
    Option (Fin (tseitinGrid m).numE × Bool × Fin q) :=
  if hlt : idx.val < q * (2 * (tseitinGrid m).numE) then
    let qPos : 0 < q := by omega
    let eSide := idx.val / q
    let slotVal := idx.val % q
    let eVal := eSide / 2
    let side := decide (eSide % 2 = 1)
    have heSideLt : eSide < 2 * (tseitinGrid m).numE := Nat.div_lt_of_lt_mul hlt
    have heLt : eVal < (tseitinGrid m).numE := by dsimp only [eVal]; omega
    some (⟨eVal, heLt⟩, side, ⟨slotVal, Nat.mod_lt idx.val qPos⟩)
  else none

private theorem decodeTseitinVert_port (q m : Nat) (hq : 2 ≤ q)
    (e : Fin (tseitinGrid m).numE) (side : Bool) (slot : Fin q) :
    decodeTseitinVert q m hq (tseitinPortIdx q m e side slot) = some (e, side, slot) := by
  have hlt := tseitinPortIdx_lt_star q m e side slot
  dsimp only [decodeTseitinVert, tseitinStarIdx] at hlt ⊢
  simp only [hlt, ↓reduceDIte]
  have hqPos : 0 < q := by omega
  have hs := slot.isLt
  have hdiv : ((e.val * 2 + (if side then 1 else 0)) * q + slot.val) / q =
      e.val * 2 + (if side then 1 else 0) := by
    rw [Nat.add_comm, Nat.mul_comm, Nat.add_mul_div_left _ _ hqPos, Nat.div_eq_of_lt hs, Nat.zero_add]
  have hmod : ((e.val * 2 + (if side then 1 else 0)) * q + slot.val) % q = slot.val := by
    rw [Nat.add_comm, Nat.mul_comm, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hs]
  dsimp only [tseitinPortIdx] at hdiv hmod ⊢
  simp only [hdiv, hmod]
  have heVal : (e.val * 2 + (if side then 1 else 0)) / 2 = e.val := by
    (cases side <;> simp); omega
  have hside : decide ((e.val * 2 + (if side then 1 else 0)) % 2 = 1) = side := by
    cases side <;> simp
  exact congrArg some (Prod.ext (Fin.ext heVal) (Prod.ext hside (Fin.eta _ _)))

private theorem tseitinPortIdx_decode {q m : Nat} (hq : 2 ≤ q)
    {idx : Fin (q * (2 * (tseitinGrid m).numE) + 1)}
    {e : Fin (tseitinGrid m).numE} {side : Bool} {slot : Fin q}
    (hdec : decodeTseitinVert q m hq idx = some (e, side, slot)) :
    tseitinPortIdx q m e side slot = idx := by
  dsimp only [decodeTseitinVert] at hdec
  split_ifs at hdec with hlt
  · injection hdec with h
    have he := congrArg (fun t => t.1.val) h
    have hs := congrArg (fun t => t.2.1) h
    have hk := congrArg (fun t => t.2.2.val) h
    dsimp only at he hs hk
    apply Fin.ext
    dsimp only [tseitinPortIdx]
    have hrem : (if side then 1 else 0) = (idx.val / q) % 2 := by
      rcases Nat.mod_two_eq_zero_or_one (idx.val / q) with hm | hm <;> simp [← hs, hm]
    rw [← he, ← hk, hrem]
    nlinarith [Nat.div_add_mod (idx.val / q) 2, Nat.div_add_mod idx.val q]

private theorem tseitinPortIdx_lt_of_edge_lt {q m : Nat}
    {e₁ e₂ : Fin (tseitinGrid m).numE} (he : e₁.val < e₂.val)
    (s₁ s₂ : Bool) (k₁ k₂ : Fin q) :
    (tseitinPortIdx q m e₁ s₁ k₁).val < (tseitinPortIdx q m e₂ s₂ k₂).val := by
  have hk₁ := k₁.isLt
  have hb₁ : e₁.val * 2 + (if s₁ then 1 else 0) + 1 ≤ e₂.val * 2 := by
    split_ifs <;> omega
  have hb₂ : e₂.val * 2 ≤ e₂.val * 2 + (if s₂ then 1 else 0) := by
    split_ifs <;> omega
  dsimp only [tseitinPortIdx]
  calc (e₁.val * 2 + (if s₁ then 1 else 0)) * q + k₁.val
      < (e₁.val * 2 + (if s₁ then 1 else 0)) * q + q := Nat.add_lt_add_left hk₁ _
    _ = (e₁.val * 2 + (if s₁ then 1 else 0) + 1) * q := by ring
    _ ≤ (e₂.val * 2) * q := Nat.mul_le_mul_right q hb₁
    _ ≤ (e₂.val * 2 + (if s₂ then 1 else 0)) * q := Nat.mul_le_mul_right q hb₂
    _ ≤ (e₂.val * 2 + (if s₂ then 1 else 0)) * q + k₂.val := Nat.le_add_right _ _

/-- Grid vertex owning port or star `idx`. -/
def tseitinOwnerVertex (q m : Nat) (hq : 2 ≤ q)
    (idx : Fin (q * (2 * (tseitinGrid m).numE) + 1)) : Fin (tseitinGrid m).numV :=
  match decodeTseitinVert q m hq idx with
  | none => ⟨0, by dsimp only [tseitinGrid, grid4Graph]; positivity⟩
  | some (e, side, _) =>
    if side then ((tseitinGrid m).endpoints e).2 else ((tseitinGrid m).endpoints e).1

private def isTseitinInternal (q : Nat) (side : Bool) (slot c : Fin q) : Bool :=
  if !side then decide (c.val ≤ slot.val) else decide ((q - c.val) % q ≤ slot.val)

private def internalBlock (q m : Nat) (e : Fin (tseitinGrid m).numE) (side : Bool) (c : Fin q) :
    List (Fin (q * (2 * (tseitinGrid m).numE) + 1)) :=
  if c.val = 0 then
    (List.finRange q).map fun k => tseitinPortIdx q m e side k
  else
    ((List.finRange q).filter fun k => decide (c.val ≤ k.val)).map (tseitinPortIdx q m e false) ++
    ((List.finRange q).filter fun k => decide (q - c.val ≤ k.val)).map (tseitinPortIdx q m e true)

private theorem list_filter_ge_length (q d : Nat) (hd : d ≤ q) :
    ((List.finRange q).filter fun k : Fin q => decide (d ≤ k.val)).length = q - d := by
  let f : Fin (q - d) → Fin q := fun i => ⟨i.val + d, by omega⟩
  have hfinj : Function.Injective f := fun i₁ i₂ h =>
    Fin.ext (by have := congrArg Fin.val h; dsimp only [f] at this; omega)
  have hmem : ∀ x : Fin q, x ∈ (Finset.univ : Finset (Fin (q - d))).image f ↔ d ≤ x.val := by
    intro x; rw [Finset.mem_image]; constructor
    · rintro ⟨i, _, rfl⟩; dsimp only [f]; omega
    · intro hx; exact ⟨⟨x.val - d, by omega⟩, Finset.mem_univ _, Fin.ext (by dsimp only [f]; omega)⟩
  have heq : Finset.univ.filter (fun x : Fin q => d ≤ x.val) =
      (Finset.univ : Finset (Fin (q - d))).image f := by
    ext x; simp only [Finset.mem_filter, Finset.mem_univ, true_and, hmem]
  have hnd : ((List.finRange q).filter fun k : Fin q => decide (d ≤ k.val)).Nodup :=
    (List.nodup_finRange q).filter _
  rw [← List.toFinset_card_of_nodup hnd]
  have hts : ((List.finRange q).filter fun k : Fin q => decide (d ≤ k.val)).toFinset =
      Finset.univ.filter (fun x : Fin q => d ≤ x.val) := by
    ext x; simp
  rw [hts, heq, Finset.card_image_of_injective _ hfinj, Finset.card_univ, Fintype.card_fin]

private theorem list_filter_lt_length (q d : Nat) (hd : d ≤ q) :
    ((List.finRange q).filter fun k : Fin q => decide (k.val < d)).length = d := by
  let f : Fin d → Fin q := fun i => ⟨i.val, lt_of_lt_of_le i.isLt hd⟩
  have hfinj : Function.Injective f := fun i₁ i₂ h =>
    Fin.ext (by have := congrArg Fin.val h; exact this)
  have hmem : ∀ x : Fin q, x ∈ (Finset.univ : Finset (Fin d)).image f ↔ x.val < d := by
    intro x; rw [Finset.mem_image]; constructor
    · rintro ⟨i, _, rfl⟩; exact i.isLt
    · intro hx; exact ⟨⟨x.val, hx⟩, Finset.mem_univ _, Fin.ext rfl⟩
  have heq : Finset.univ.filter (fun x : Fin q => x.val < d) =
      (Finset.univ : Finset (Fin d)).image f := by
    ext x; simp only [Finset.mem_filter, Finset.mem_univ, true_and, hmem]
  have hnd : ((List.finRange q).filter fun k : Fin q => decide (k.val < d)).Nodup :=
    (List.nodup_finRange q).filter _
  rw [← List.toFinset_card_of_nodup hnd]
  have hts : ((List.finRange q).filter fun k : Fin q => decide (k.val < d)).toFinset =
      Finset.univ.filter (fun x : Fin q => x.val < d) := by
    ext x; simp
  rw [hts, heq, Finset.card_image_of_injective _ hfinj, Finset.card_univ, Fintype.card_fin]

private theorem internalBlock_length {q m : Nat} (e : Fin (tseitinGrid m).numE)
    (side : Bool) (c : Fin q) :
    (internalBlock q m e side c).length = q := by
  dsimp only [internalBlock]
  by_cases hc : c.val = 0
  · simp [hc]
  · simp only [hc, ↓reduceIte, List.length_append, List.length_map,
      list_filter_ge_length q c.val (le_of_lt c.isLt),
      list_filter_ge_length q (q - c.val) (Nat.sub_le q c.val)]
    have hcLt := c.isLt
    omega

private def internalBlockVec (q m : Nat) (e : Fin (tseitinGrid m).numE) (side : Bool) (c : Fin q) :
    Fin q → Fin (q * (2 * (tseitinGrid m).numE) + 1) :=
  let xs := internalBlock q m e side c
  fun i => xs[i.val]'(by rw [internalBlock_length]; exact i.isLt)

private theorem internalBlock_pairwise_lt {q m : Nat} (e : Fin (tseitinGrid m).numE)
    (side : Bool) (c : Fin q) : (internalBlock q m e side c).Pairwise (· < ·) := by
  have hfr : (List.finRange q).Pairwise (· < ·) := by
    rw [List.pairwise_iff_get]
    intro i j hij
    simp only [List.get_eq_getElem, List.getElem_finRange]
    exact hij
  have hmap : ∀ s : Bool, ∀ l : List (Fin q), l.Pairwise (· < ·) →
      (l.map (tseitinPortIdx q m e s)).Pairwise (· < ·) := by
    intro s l hl
    refine hl.map _ fun a b hab => ?_
    dsimp only [tseitinPortIdx]
    exact Fin.mk_lt_mk.mpr (Nat.add_lt_add_left (Fin.mk_lt_mk.mp hab) _)
  dsimp only [internalBlock]
  by_cases hc : c.val = 0
  · simp only [hc, ↓reduceIte]
    exact hmap side (List.finRange q) hfr
  · simp only [hc, ↓reduceIte]
    refine List.pairwise_append.mpr ⟨hmap false _ (hfr.filter _), hmap true _ (hfr.filter _), ?_⟩
    intro x hx y hy
    obtain ⟨a, _, rfl⟩ := List.mem_map.mp hx
    obtain ⟨b, _, rfl⟩ := List.mem_map.mp hy
    dsimp only [tseitinPortIdx]
    apply Fin.mk_lt_mk.mpr
    have ha := a.isLt
    calc (e.val * 2 + 0) * q + a.val
        < (e.val * 2 + 0) * q + q := Nat.add_lt_add_left ha _
      _ = (e.val * 2 + 1) * q := by ring
      _ ≤ (e.val * 2 + 1) * q + b.val := Nat.le_add_right _ _

private theorem portIsExposed_eq_decide (q : Nat) (side : Bool) (slot c : Fin q) :
    (if c.val = 0 then false
     else if !side then decide (slot.val < c.val)
     else decide (slot.val < q - c.val)) =
      (if !side then decide (slot.val < c.val) else decide (slot.val < (q - c.val) % q)) := by
  by_cases hc : c.val = 0
  · simp only [hc, ↓reduceIte]
    cases side <;> simp [Nat.mod_self]
  · simp only [hc, ↓reduceIte]
    cases side
    · simp
    · have hsub : q - c.val < q := by omega
      simp [Nat.mod_eq_of_lt hsub]

private def portIsExposed (q : Nat) (side : Bool) (c slot : Fin q) : Bool :=
  if !side then decide (slot.val < c.val) else decide (slot.val < (q - c.val) % q)

private theorem mem_internalBlock_iff {q m : Nat} {e : Fin (tseitinGrid m).numE}
    {side : Bool} {c : Fin q} {j : Fin (q * (2 * (tseitinGrid m).numE) + 1)} :
    j ∈ internalBlock q m e side c ↔
      ∃ (side' : Bool) (slot' : Fin q),
        j = tseitinPortIdx q m e side' slot' ∧
        portIsExposed q side' c slot' = false ∧
        (c.val = 0 → side' = side) := by
  dsimp only [internalBlock, portIsExposed]
  by_cases hc : c.val = 0
  · simp only [hc, ↓reduceIte, List.mem_map, List.mem_finRange, true_and]
    constructor
    · rintro ⟨k, rfl⟩
      refine ⟨side, k, rfl, ?_, fun _ => rfl⟩
      cases side <;> simp [Nat.mod_self]
    · rintro ⟨side', k, rfl, _, hside⟩
      refine ⟨k, ?_⟩
      rw [hside trivial]
  · simp only [hc, ↓reduceIte, List.mem_append, List.mem_map, List.mem_filter,
      List.mem_finRange, true_and, decide_eq_true_eq]
    have hsub : q - c.val < q := by omega
    constructor
    · rintro (⟨k, hk, rfl⟩ | ⟨k, hk, rfl⟩)
      · exact ⟨false, k, rfl, by simp; omega, fun h => False.elim h⟩
      · exact ⟨true, k, rfl, by simp [Nat.mod_eq_of_lt hsub]; omega, fun h => False.elim h⟩
    · rintro ⟨side', k, rfl, hexp, _⟩
      cases side'
      · left; exact ⟨k, by simp at hexp; omega, rfl⟩
      · right; exact ⟨k, by simp [Nat.mod_eq_of_lt hsub] at hexp; omega, rfl⟩

private theorem internalBlock_self_consistent {q m : Nat} (e : Fin (tseitinGrid m).numE)
    (side : Bool) (c : Fin q) {j : Fin (q * (2 * (tseitinGrid m).numE) + 1)}
    (hj : j ∈ internalBlock q m e side c) :
    ∃ side' slot', j = tseitinPortIdx q m e side' slot' ∧
      portIsExposed q side' c slot' = false ∧
      internalBlock q m e side' c = internalBlock q m e side c := by
  obtain ⟨side', slot', rfl, hexp, hside⟩ := mem_internalBlock_iff.mp hj
  refine ⟨side', slot', rfl, hexp, ?_⟩
  dsimp only [internalBlock]
  by_cases hc : c.val = 0
  · simp only [hc, ↓reduceIte, hside hc]
  · simp [hc]

private def exposedEdgePorts (q m : Nat) (v : Fin (tseitinGrid m).numV)
    (e : Fin (tseitinGrid m).numE) (c : Fin q) : List (Fin (q * (2 * (tseitinGrid m).numE) + 1)) :=
  if ((tseitinGrid m).endpoints e).1 = v then
    ((List.finRange q).filter fun k => decide (k.val < c.val)).map (tseitinPortIdx q m e false)
  else if ((tseitinGrid m).endpoints e).2 = v then
    ((List.finRange q).filter fun k => decide (k.val < (q - c.val) % q)).map (tseitinPortIdx q m e true)
  else []

private theorem exposedEdgePorts_length_zmod {q m : Nat} (v : Fin (tseitinGrid m).numV)
    (e : Fin (tseitinGrid m).numE) (c : Fin q) :
    ((exposedEdgePorts q m v e c).length : ZMod q) =
      gridTseitinEdgeSign q (tseitinGrid m) v e * ((c.val : Nat) : ZMod q) := by
  dsimp only [exposedEdgePorts, gridTseitinEdgeSign]
  by_cases h1 : ((tseitinGrid m).endpoints e).1 = v
  · simp only [h1, ↓reduceIte, List.length_map,
      list_filter_lt_length q c.val (le_of_lt c.isLt), one_mul]
  · by_cases h2 : ((tseitinGrid m).endpoints e).2 = v
    · simp only [h1, h2, ↓reduceIte, List.length_map,
        list_filter_lt_length q ((q - c.val) % q) (Nat.le_of_lt (by
          have := c.isLt; exact Nat.mod_lt _ (Nat.zero_lt_of_lt this)))]
      rw [neg_one_mul]
      have hmod : (((q - c.val) % q : Nat) : ZMod q) = ((q - c.val : Nat) : ZMod q) :=
        ZMod.natCast_mod (q - c.val) q
      rw [hmod]
      have hq0 : ((q : Nat) : ZMod q) = 0 := ZMod.natCast_self q
      have hadd : ((q - c.val : Nat) : ZMod q) + ((c.val : Nat) : ZMod q) = ((q : Nat) : ZMod q) := by
        rw [← Nat.cast_add, Nat.sub_add_cancel (le_of_lt c.isLt)]
      rw [hq0] at hadd
      exact eq_neg_of_add_eq_zero_left hadd
    · simp [h1, h2]

private def exposedVertexList (q m : Nat) (x : Fin (tseitinGrid m).numE → Fin q)
    (v : Fin (tseitinGrid m).numV) : List (Fin (q * (2 * (tseitinGrid m).numE) + 1)) :=
  ((incEdges (tseitinGrid m) v).flatMap fun e => exposedEdgePorts q m v e (x e)) ++
    if v.val = 0 then [tseitinStarIdx q m] else []

private theorem exposedVertexList_length_zmod {q m : Nat}
    (x : Fin (tseitinGrid m).numE → Fin q) (v : Fin (tseitinGrid m).numV) :
    ((exposedVertexList q m x v).length : ZMod q) =
      gridTseitinVertexSum q m x v + (if v.val = 0 then (1 : ZMod q) else 0) := by
  dsimp only [exposedVertexList, gridTseitinVertexSum]
  rw [List.length_append, Nat.cast_add, List.length_flatMap]
  congr 1
  · have hsum : ∀ (es : List (Fin (tseitinGrid m).numE)),
        (((es.map fun e => (exposedEdgePorts q m v e (x e)).length).sum : Nat) : ZMod q) =
          (es.map fun e => gridTseitinEdgeSign q (tseitinGrid m) v e * ((x e).val : ZMod q)).sum := by
      intro es
      induction es with
      | nil => simp
      | cons e rest ih =>
        simp only [List.map_cons, List.sum_cons, Nat.cast_add, exposedEdgePorts_length_zmod, ih]
    exact hsum (incEdges (tseitinGrid m) v)
  · by_cases hv : v.val = 0 <;> simp [hv]

private theorem exposedVertexList_pairwise_lt {q m : Nat}
    (x : Fin (tseitinGrid m).numE → Fin q) (v : Fin (tseitinGrid m).numV) :
    (exposedVertexList q m x v).Pairwise (· < ·) := by
  have hfrq : (List.finRange q).Pairwise (· < ·) := by
    rw [List.pairwise_iff_get]
    intro i j hij
    simp only [List.get_eq_getElem, List.getElem_finRange]; exact hij
  have hinc : (incEdges (tseitinGrid m) v).Pairwise (· < ·) := by
    dsimp only [incEdges]
    refine List.Pairwise.filter _ ?_
    rw [List.pairwise_iff_get]
    intro i j hij
    simp only [List.get_eq_getElem, List.getElem_finRange]; exact hij
  have hport : ∀ e, (exposedEdgePorts q m v e (x e)).Pairwise (· < ·) := by
    intro e
    dsimp only [exposedEdgePorts]
    split_ifs
    · exact (hfrq.filter _).map _ fun _ _ h => Fin.mk_lt_mk.mpr (Nat.add_lt_add_left (Fin.mk_lt_mk.mp h) _)
    · exact (hfrq.filter _).map _ fun _ _ h => Fin.mk_lt_mk.mpr (Nat.add_lt_add_left (Fin.mk_lt_mk.mp h) _)
    · exact List.Pairwise.nil
  have hflat : ((incEdges (tseitinGrid m) v).flatMap fun e => exposedEdgePorts q m v e (x e)).Pairwise (· < ·) := by
    refine List.pairwise_flatMap.mpr ⟨fun e _ => hport e, ?_⟩
    exact hinc.imp fun {e₁ e₂} he a ha b hb => by
      dsimp only [exposedEdgePorts] at ha hb
      split_ifs at ha <;> split_ifs at hb <;> (try cases ha) <;> (try cases hb) <;>
        · obtain ⟨_, _, rfl⟩ := List.mem_map.mp ha
          obtain ⟨_, _, rfl⟩ := List.mem_map.mp hb
          exact tseitinPortIdx_lt_of_edge_lt (Fin.mk_lt_mk.mp he) _ _ _ _
  dsimp only [exposedVertexList]
  refine List.pairwise_append.mpr ⟨hflat, ?_, ?_⟩
  · split_ifs <;> simp
  · intro a ha b hb
    split_ifs at hb with hv
    · simp only [List.mem_singleton] at hb
      subst hb
      obtain ⟨e, _, hae⟩ := List.mem_flatMap.mp ha
      dsimp only [exposedEdgePorts] at hae
      split_ifs at hae
      · obtain ⟨k, _, rfl⟩ := List.mem_map.mp hae
        exact tseitinPortIdx_lt_star q m e false k
      · obtain ⟨k, _, rfl⟩ := List.mem_map.mp hae
        exact tseitinPortIdx_lt_star q m e true k
      · cases hae
    · cases hb

private theorem mem_exposedVertexList_port_iff {q m : Nat} (hq : 2 ≤ q)
    (x : Fin (tseitinGrid m).numE → Fin q) (v : Fin (tseitinGrid m).numV)
    (e : Fin (tseitinGrid m).numE) (side : Bool) (slot : Fin q) :
    tseitinPortIdx q m e side slot ∈ exposedVertexList q m x v ↔
      tseitinOwnerVertex q m hq (tseitinPortIdx q m e side slot) = v ∧
        portIsExposed q side (x e) slot = true := by
  have hown : tseitinOwnerVertex q m hq (tseitinPortIdx q m e side slot) =
      if side then ((tseitinGrid m).endpoints e).2 else ((tseitinGrid m).endpoints e).1 := by
    dsimp only [tseitinOwnerVertex]; rw [decodeTseitinVert_port]
  have hneqStar : ∀ w, tseitinPortIdx q m e side slot = tseitinStarIdx q m → w = 0 → False := by
    intro _ h _
    have hlt := tseitinPortIdx_lt_star q m e side slot
    omega
  dsimp only [exposedVertexList]
  rw [List.mem_append, List.mem_flatMap]
  have hnotStar : ¬ (tseitinPortIdx q m e side slot ∈
      if v.val = 0 then [tseitinStarIdx q m] else []) := by
    split_ifs with hv
    · simp only [List.mem_singleton]
      exact fun heq => hneqStar v heq hv
    · simp
  rw [or_iff_left hnotStar]
  constructor
  · rintro ⟨e', he', hmem⟩
    dsimp only [exposedEdgePorts] at hmem
    by_cases h1 : ((tseitinGrid m).endpoints e').1 = v
    · simp only [h1, ↓reduceIte, List.mem_map, List.mem_filter, List.mem_finRange,
        true_and, decide_eq_true_eq] at hmem
      obtain ⟨k, hk, hEq⟩ := hmem
      have hdec := congrArg (decodeTseitinVert q m hq) hEq
      rw [decodeTseitinVert_port, decodeTseitinVert_port] at hdec
      injection hdec with hdec'
      have heeq : e' = e := congrArg Prod.fst hdec'
      have hside : false = side := congrArg (fun p => p.2.1) hdec'
      have hslot : k = slot := congrArg (fun p => p.2.2) hdec'
      subst heeq hside hslot
      exact ⟨by simpa [hown] using h1, by dsimp only [portIsExposed]; simp [hk]⟩
    · by_cases h2 : ((tseitinGrid m).endpoints e').2 = v
      · simp only [h1, h2, ↓reduceIte, List.mem_map, List.mem_filter, List.mem_finRange,
          true_and, decide_eq_true_eq] at hmem
        obtain ⟨k, hk, hEq⟩ := hmem
        have hdec := congrArg (decodeTseitinVert q m hq) hEq
        rw [decodeTseitinVert_port, decodeTseitinVert_port] at hdec
        injection hdec with hdec'
        have heeq : e' = e := congrArg Prod.fst hdec'
        have hside : true = side := congrArg (fun p => p.2.1) hdec'
        have hslot : k = slot := congrArg (fun p => p.2.2) hdec'
        subst heeq hside hslot
        exact ⟨by simpa [hown] using h2, by dsimp only [portIsExposed]; simp [hk]⟩
      · simp [h1, h2] at hmem
  · rintro ⟨hv, hexp⟩
    rw [hown] at hv
    have heinc : e ∈ incEdges (tseitinGrid m) v := by
      dsimp only [incEdges]
      refine List.mem_filter.mpr ⟨List.mem_finRange e, ?_⟩
      cases side
      · simp only [Bool.false_eq_true, ↓reduceIte] at hv
        simp [hv]
      · simp only [↓reduceIte] at hv
        simp [hv]
    refine ⟨e, heinc, ?_⟩
    dsimp only [exposedEdgePorts]
    cases side
    · simp only [Bool.false_eq_true, ↓reduceIte] at hv hexp
      simp only [hv, ↓reduceIte, List.mem_map, List.mem_filter, List.mem_finRange,
        true_and, decide_eq_true_eq]
      exact ⟨slot, decide_eq_true_eq.mp hexp, rfl⟩
    · simp only [↓reduceIte] at hv hexp
      have hne1 : ((tseitinGrid m).endpoints e).1 ≠ v := by
        intro h1; exact (tseitinGrid m).no_self_loop e (h1.trans hv.symm)
      simp only [hne1, hv, ↓reduceIte, List.mem_map, List.mem_filter, List.mem_finRange,
        true_and, decide_eq_true_eq]
      exact ⟨slot, decide_eq_true_eq.mp hexp, rfl⟩

private def chunkForItem {N : Nat} [DecidableEq (Fin N)] (q : Nat)
    (L : List (Fin N)) (idx : Fin N) : Option (Fin q → Fin N) :=
  let pos := L.idxOf idx
  let start := (pos / q) * q
  if h : pos < L.length ∧ start + q ≤ L.length then
    some (fun i : Fin q => L[start + i.val]'(by have := i.isLt; omega))
  else none

private def queryEdgesList {E q : Nat} : List (Fin E) → QueryDT (Fin E) (Fin q) (List (Fin E × Fin q))
  | [] => .leaf []
  | e :: rest => .branch e fun c => (queryEdgesList rest).map fun tbl => (e, c) :: tbl

private theorem queryEdgesList_depthLe {E q : Nat} (es : List (Fin E)) :
    (queryEdgesList (q := q) es).DepthLe es.length := by
  induction es with
  | nil => trivial
  | cons e rest ih =>
    intro c
    exact QueryDT.map_depthLe _ ih

private theorem queryEdgesList_eval_lookup {E q : Nat} (es : List (Fin E))
    (x : Fin E → Fin q) (e : Fin E) (he : e ∈ es) :
    ((queryEdgesList es).eval x).lookup e = some (x e) := by
  induction es with
  | nil => cases he
  | cons e' rest ih =>
    simp only [queryEdgesList, QueryDT.eval, QueryDT.map_eval, List.lookup]
    by_cases h : e == e'
    · have heq : e = e' := beq_iff_eq.mp h
      subst heq; simp
    · simp only [h]
      have hne : e ≠ e' := fun heq => h (beq_iff_eq.mpr heq)
      rcases List.mem_cons.mp he with rfl | hrest
      · exact False.elim (hne rfl)
      · exact ih hrest

private def gridTseitinQueryMap (q m : Nat) (hq : 2 ≤ q)
    (idx : Fin (q * (2 * (tseitinGrid m).numE) + 1)) :
    QueryDT (Fin (tseitinGrid m).numE) (Fin q)
      (Fin q → Fin (q * (2 * (tseitinGrid m).numE) + 1)) :=
  match decodeTseitinVert q m hq idx with
  | none =>
    let v0 : Fin (tseitinGrid m).numV := ⟨0, by dsimp only [tseitinGrid, grid4Graph]; positivity⟩
    (queryEdgesList (incEdges (tseitinGrid m) v0)).map fun tbl =>
      let oracle : Fin (tseitinGrid m).numE → Fin q := fun e => (tbl.lookup e).getD ⟨0, by omega⟩
      match chunkForItem q (exposedVertexList q m oracle v0) idx with
      | some B => B
      | none => fun _ => ⟨0, by omega⟩
  | some (e, side, slot) =>
    .branch e fun c =>
      if portIsExposed q side c slot then
        let v := if side then ((tseitinGrid m).endpoints e).2 else ((tseitinGrid m).endpoints e).1
        let rest := (incEdges (tseitinGrid m) v).filter (· != e)
        (queryEdgesList rest).map fun tbl =>
          let oracle : Fin (tseitinGrid m).numE → Fin q := fun e' =>
            if e' = e then c else (tbl.lookup e').getD ⟨0, by omega⟩
          match chunkForItem q (exposedVertexList q m oracle v) idx with
          | some B => B
          | none => fun _ => ⟨0, by omega⟩
      else
        .leaf (internalBlockVec q m e side c)

private theorem incEdges_length_le_8 (m : Nat) (v : Fin (tseitinGrid m).numV) :
    (incEdges (tseitinGrid m) v).length ≤ 8 :=
  grid4_maxDeg_le_8 (m + 2) (by omega) v

private theorem gridTseitinQueryMap_depthLe (q m : Nat) (hq : 2 ≤ q)
    (idx : Fin (q * (2 * (tseitinGrid m).numE) + 1)) :
    (gridTseitinQueryMap q m hq idx).DepthLe 8 := by
  dsimp only [gridTseitinQueryMap]
  cases hdec : decodeTseitinVert q m hq idx with
  | none =>
    exact QueryDT.map_depthLe _ (QueryDT.depthLe_mono (incEdges_length_le_8 m _) (queryEdgesList_depthLe _))
  | some p =>
    rcases p with ⟨e, side, slot⟩
    intro c
    by_cases hexp : portIsExposed q side c slot = true
    · simp only [hexp, ↓reduceIte]
      let v := if side then ((tseitinGrid m).endpoints e).2 else ((tseitinGrid m).endpoints e).1
      have hev : e ∈ incEdges (tseitinGrid m) v := by
        dsimp only [incEdges]
        refine List.mem_filter.mpr ⟨List.mem_finRange e, ?_⟩
        cases side <;> simp [v]
      have hlen : ((incEdges (tseitinGrid m) v).filter (· != e)).length + 1 ≤
          (incEdges (tseitinGrid m) v).length := by
        have hsum : ∀ (l : List (Fin (tseitinGrid m).numE)) (p : Fin (tseitinGrid m).numE → Bool),
            (l.filter p).length + (l.filter fun a => !p a).length = l.length := by
          intro l p
          induction l with
          | nil => simp
          | cons a rest ih => rw [List.filter_cons, List.filter_cons]; cases p a <;> simp <;> omega
        have hsum0 := hsum (incEdges (tseitinGrid m) v) (fun e' => e' != e)
        have hpos : 0 < ((incEdges (tseitinGrid m) v).filter (fun e' => !(e' != e))).length := by
          have hemem : e ∈ (incEdges (tseitinGrid m) v).filter (fun e' => !(e' != e)) :=
            List.mem_filter.mpr ⟨hev, by simp⟩
          cases hfl : (incEdges (tseitinGrid m) v).filter (fun e' => !(e' != e)) with
          | nil => rw [hfl] at hemem; cases hemem
          | cons _ _ => simp
        omega
      have h8 := incEdges_length_le_8 m v
      have h7 : ((incEdges (tseitinGrid m) v).filter (· != e)).length ≤ 7 := by omega
      exact QueryDT.map_depthLe _ (QueryDT.depthLe_mono h7 (queryEdgesList_depthLe _))
    · simp only [hexp, Bool.false_eq_true, ↓reduceIte]
      trivial

private theorem exposedVertexList_eq_of_local_agree {q m : Nat}
    {x₁ x₂ : Fin (tseitinGrid m).numE → Fin q} {v : Fin (tseitinGrid m).numV}
    (h : ∀ e ∈ incEdges (tseitinGrid m) v, x₁ e = x₂ e) :
    exposedVertexList q m x₁ v = exposedVertexList q m x₂ v := by
  dsimp only [exposedVertexList]
  congr 1
  have hflat : ∀ (es : List (Fin (tseitinGrid m).numE)),
      (∀ e ∈ es, x₁ e = x₂ e) →
      (es.flatMap fun e => exposedEdgePorts q m v e (x₁ e)) =
        (es.flatMap fun e => exposedEdgePorts q m v e (x₂ e)) := by
    intro es hes
    induction es with
    | nil => rfl
    | cons e rest ih =>
      simp only [List.flatMap_cons, hes e List.mem_cons_self,
        ih fun e' he' => hes e' (List.mem_cons_of_mem _ he')]
  exact hflat (incEdges (tseitinGrid m) v) h

private theorem gridTseitinQueryMap_eval_star {q m : Nat} (hq : 2 ≤ q)
    (x : Fin (tseitinGrid m).numE → Fin q) :
    (gridTseitinQueryMap q m hq (tseitinStarIdx q m)).eval x =
      let v0 : Fin (tseitinGrid m).numV := ⟨0, by dsimp only [tseitinGrid, grid4Graph]; positivity⟩
      (chunkForItem q (exposedVertexList q m x v0) (tseitinStarIdx q m)).getD (fun _ => ⟨0, by omega⟩) := by
  have hdec : decodeTseitinVert q m hq (tseitinStarIdx q m) = none := by
    dsimp only [decodeTseitinVert, tseitinStarIdx]
    split_ifs with h
    · omega
    · rfl
  dsimp only [gridTseitinQueryMap]
  rw [hdec]
  simp only [QueryDT.map_eval]
  have hEq : exposedVertexList q m (fun e => (((queryEdgesList
      (incEdges (tseitinGrid m) ⟨0, by dsimp only [tseitinGrid, grid4Graph]; positivity⟩)).eval x).lookup e).getD
        ⟨0, by omega⟩) ⟨0, by dsimp only [tseitinGrid, grid4Graph]; positivity⟩ =
      exposedVertexList q m x ⟨0, by dsimp only [tseitinGrid, grid4Graph]; positivity⟩ := by
    refine exposedVertexList_eq_of_local_agree fun e he => ?_
    rw [queryEdgesList_eval_lookup _ x e he]; rfl
  rw [hEq]
  cases chunkForItem q _ (tseitinStarIdx q m) <;> rfl

private theorem gridTseitinQueryMap_eval_port {q m : Nat} (hq : 2 ≤ q)
    (e : Fin (tseitinGrid m).numE) (side : Bool) (slot : Fin q)
    (x : Fin (tseitinGrid m).numE → Fin q) :
    (gridTseitinQueryMap q m hq (tseitinPortIdx q m e side slot)).eval x =
      if portIsExposed q side (x e) slot then
        let v := if side then ((tseitinGrid m).endpoints e).2 else ((tseitinGrid m).endpoints e).1
        (chunkForItem q (exposedVertexList q m x v) (tseitinPortIdx q m e side slot)).getD
          (fun _ => ⟨0, by omega⟩)
      else
        internalBlockVec q m e side (x e) := by
  dsimp only [gridTseitinQueryMap]
  rw [decodeTseitinVert_port]
  simp only [QueryDT.eval]
  by_cases hexp : portIsExposed q side (x e) slot = true
  · simp only [hexp, ↓reduceIte, QueryDT.map_eval]
    let v := if side then ((tseitinGrid m).endpoints e).2 else ((tseitinGrid m).endpoints e).1
    have hEq : exposedVertexList q m (fun e' => if e' = e then x e else
        (((queryEdgesList ((incEdges (tseitinGrid m) v).filter (· != e))).eval x).lookup e').getD
          ⟨0, by omega⟩) v = exposedVertexList q m x v := by
      refine exposedVertexList_eq_of_local_agree fun e' he' => ?_
      by_cases hee : e' = e
      · subst hee; simp
      · simp only [hee, ↓reduceIte]
        have he'f : e' ∈ (incEdges (tseitinGrid m) v).filter (· != e) :=
          List.mem_filter.mpr ⟨he', by simp [hee]⟩
        rw [queryEdgesList_eval_lookup _ x e' he'f]; rfl
    rw [hEq]
    cases chunkForItem q _ (tseitinPortIdx q m e side slot) <;> rfl
  · simp only [hexp, Bool.false_eq_true, ↓reduceIte, QueryDT.eval]

/-- Constant-depth `(8, 0)` linear query reduction from `gridTseitinModQProblem q m` to
`modPCountProblem q (2 * (tseitinGrid m).numE) hq`. -/
theorem gridTseitinModQ_reduces_to_modQCount (q m : Nat) (hq : 2 ≤ q) :
    Nonempty (QueryReduces 8 0 (gridTseitinModQProblem q m hq)
      (modPCountProblem q (2 * (tseitinGrid m).numE) hq)) := by
  refine ⟨{
    queryMap := gridTseitinQueryMap q m hq
    solMap := fun idx => .leaf (tseitinOwnerVertex q m hq idx)
    queryDepth := gridTseitinQueryMap_depthLe q m hq
    solDepth := fun _ => trivial
    sound := ?_
  }⟩
  intro (x : Fin (tseitinGrid m).numE → Fin q) idx hverify
  simp only [QueryDT.eval]
  change inValidPBlock (fun j => (gridTseitinQueryMap q m hq j).eval x) idx = false at hverify
  by_contra hok
  dsimp only [gridTseitinModQProblem] at hok
  push Not at hok
  let y : Fin (q * (2 * (tseitinGrid m).numE) + 1) →
      (Fin q → Fin (q * (2 * (tseitinGrid m).numE) + 1)) :=
    fun j => (gridTseitinQueryMap q m hq j).eval x
  have hinValid : inValidPBlock y idx = true := by
    let v := tseitinOwnerVertex q m hq idx
    have hv_mod : ((exposedVertexList q m x v).length) % q = 0 := by
      have hz := exposedVertexList_length_zmod x v
      rw [hok] at hz
      have hsum0 : gridTseitinCharge q m v + (if v.val = 0 then (1 : ZMod q) else 0) = 0 := by
        by_cases hv0 : v.val = 0
        · simp only [gridTseitinCharge, hv0, ↓reduceIte]
          have hq0 : ((q : Nat) : ZMod q) = 0 := ZMod.natCast_self q
          have hq1 : (q - 1) + 1 = q := Nat.sub_add_cancel (by omega)
          have hadd : ((q - 1 : Nat) : ZMod q) + 1 = ((q : Nat) : ZMod q) := by
            calc ((q - 1 : Nat) : ZMod q) + 1 = (((q - 1) + 1 : Nat) : ZMod q) := by push_cast; rfl
              _ = ((q : Nat) : ZMod q) := by rw [hq1]
          rw [hq0] at hadd
          exact hadd
        · simp [gridTseitinCharge, hv0]
      rw [hsum0] at hz
      exact Nat.mod_eq_zero_of_dvd ((ZMod.natCast_eq_zero_iff _ _).mp hz)
    have hchunk_ok : ∀ (L : List (Fin (q * (2 * (tseitinGrid m).numE) + 1)))
        (hpair : L.Pairwise (· < ·)) (hdiv : L.length % q = 0)
        (a : Fin (q * (2 * (tseitinGrid m).numE) + 1)) (ha : a ∈ L)
        (hall : ∀ b ∈ L,
          (chunkForItem q L b).getD (fun _ => ⟨0, by omega⟩) = y b),
        inValidPBlock y a = true := by
      intro L hpair hdiv a ha hall
      have hnd : L.Nodup := hpair.nodup
      have hpos : L.idxOf a < L.length := List.idxOf_lt_length_of_mem ha
      have hdivpos : q ∣ L.length := Nat.dvd_of_mod_eq_zero hdiv
      have hltdiv : L.idxOf a / q < L.length / q := by
        have hmul := Nat.div_add_mod L.length q
        rw [hdiv, Nat.add_zero] at hmul
        exact Nat.div_lt_div_of_lt_of_dvd hdivpos hpos
      have hstart : (L.idxOf a / q) * q + q ≤ L.length := by
        calc (L.idxOf a / q) * q + q = (L.idxOf a / q + 1) * q := by ring
          _ ≤ (L.length / q) * q := Nat.mul_le_mul_right q hltdiv
          _ = L.length := by rw [Nat.mul_comm, Nat.mul_div_cancel' hdivpos]
      have hsome : chunkForItem q L a =
          some (fun i : Fin q => L[(L.idxOf a / q) * q + i.val]'(by have := i.isLt; omega)) := by
        dsimp only [chunkForItem]
        simp only [hpos, hstart, and_self, ↓reduceDIte]
      let B : Fin q → Fin (q * (2 * (tseitinGrid m).numE) + 1) :=
        fun i => L[(L.idxOf a / q) * q + i.val]'(by have := i.isLt; omega)
      have hya : y a = B := by
        have := (hall a ha).symm
        rw [hsome] at this; exact this
      have hmemk : ∃ k : Fin q, B k = a := by
        have hklt : L.idxOf a % q < q := Nat.mod_lt _ (by omega)
        refine ⟨⟨L.idxOf a % q, hklt⟩, ?_⟩
        have hsum : (L.idxOf a / q) * q + L.idxOf a % q = L.idxOf a := by
          rw [Nat.mul_comm]; exact Nat.div_add_mod _ _
        simp only [B, hsum, List.getElem_idxOf]
      have hmono : ∀ i j : Fin q, i < j → B i < B j := by
        intro i j hij
        have hltIdx : (L.idxOf a / q) * q + i.val < (L.idxOf a / q) * q + j.val := by
          have := Fin.mk_lt_mk.mp hij; omega
        exact (List.pairwise_iff_get.mp hpair) _ _ hltIdx
      have hsame : ∀ k : Fin q, y (B k) = B := by
        intro k
        have hbk_mem : B k ∈ L := List.getElem_mem _
        have hpos_bk : L.idxOf (B k) < L.length := List.idxOf_lt_length_of_mem hbk_mem
        have hidx_bk : L.idxOf (B k) = (L.idxOf a / q) * q + k.val := by
          have hget : L[L.idxOf (B k)]'hpos_bk = B k := List.getElem_idxOf hpos_bk
          exact (hnd.getElem_inj_iff).mp hget
        have hqpos : 0 < q := by omega
        have hquot : ((L.idxOf a / q) * q + k.val) / q = L.idxOf a / q := by
          rw [Nat.add_comm, Nat.mul_comm, Nat.add_mul_div_left _ _ hqpos,
            Nat.div_eq_of_lt k.isLt, Nat.zero_add]
        have hstart_bk : (L.idxOf (B k) / q) * q + q ≤ L.length := by
          rw [hidx_bk, hquot]; exact hstart
        have hsome_bk : chunkForItem q L (B k) = some B := by
          dsimp only [chunkForItem]
          simp only [hpos_bk, hstart_bk, and_self, ↓reduceDIte]
          congr 1; funext i; congr 1; rw [hidx_bk, hquot]
        have := (hall (B k) hbk_mem).symm
        rw [hsome_bk] at this; exact this
      dsimp only [inValidPBlock, validPBlock]
      rw [hya]
      simp only [Bool.and_eq_true, decide_eq_true_eq]
      exact ⟨⟨hmono, hsame⟩, hmemk⟩
    have hchunk_agree : ∀ (v : Fin (tseitinGrid m).numV) (b : Fin (q * (2 * (tseitinGrid m).numE) + 1)),
        b ∈ exposedVertexList q m x v →
        (chunkForItem q (exposedVertexList q m x v) b).getD (fun _ => ⟨0, by omega⟩) = y b := by
      intro v b hb
      dsimp only [exposedVertexList] at hb
      rcases List.mem_append.mp hb with hb1 | hb2
      · obtain ⟨e', _, hb_port⟩ := List.mem_flatMap.mp hb1
        dsimp only [exposedEdgePorts] at hb_port
        split_ifs at hb_port
        · obtain ⟨k, _, rfl⟩ := List.mem_map.mp hb_port
          have hmem := (mem_exposedVertexList_port_iff hq x v e' false k).mp (by
            dsimp only [exposedVertexList]; exact List.mem_append.mpr (Or.inl hb1))
          dsimp only [y]
          rw [gridTseitinQueryMap_eval_port hq e' false k x, hmem.2]
          simp only [↓reduceIte, Bool.false_eq_true]
          have hv' : ((tseitinGrid m).endpoints e').1 = v := by
            have := hmem.1; dsimp only [tseitinOwnerVertex] at this
            rw [decodeTseitinVert_port] at this; simpa using this
          rw [hv']
        · obtain ⟨k, _, rfl⟩ := List.mem_map.mp hb_port
          have hmem := (mem_exposedVertexList_port_iff hq x v e' true k).mp (by
            dsimp only [exposedVertexList]; exact List.mem_append.mpr (Or.inl hb1))
          dsimp only [y]
          rw [gridTseitinQueryMap_eval_port hq e' true k x, hmem.2]
          simp only [↓reduceIte]
          have hv' : ((tseitinGrid m).endpoints e').2 = v := by
            have := hmem.1; dsimp only [tseitinOwnerVertex] at this
            rw [decodeTseitinVert_port] at this; simpa using this
          rw [hv']
        · cases hb_port
      · split_ifs at hb2 with hv0
        · simp only [List.mem_singleton] at hb2; subst hb2
          dsimp only [y]; rw [gridTseitinQueryMap_eval_star hq x]
          have hv0_eq : v = ⟨0, by dsimp only [tseitinGrid, grid4Graph]; positivity⟩ := Fin.ext hv0
          rw [← hv0_eq]
        · cases hb2
    cases hdec : decodeTseitinVert q m hq idx with
    | none =>
      have hstar : idx = tseitinStarIdx q m := by
        by_cases hlt : idx.val < q * (2 * (tseitinGrid m).numE)
        · dsimp only [decodeTseitinVert] at hdec
          simp only [hlt, ↓reduceDIte] at hdec
          cases hdec
        · have hisLt : idx.val < q * (2 * (tseitinGrid m).numE) + 1 := idx.isLt
          exact Fin.ext (by dsimp only [tseitinStarIdx]; omega)
      subst hstar
      have hv0 : v = ⟨0, by dsimp only [tseitinGrid, grid4Graph]; positivity⟩ := by
        dsimp only [v, tseitinOwnerVertex]; rw [hdec]
      have hmemStar : tseitinStarIdx q m ∈ exposedVertexList q m x v := by
        rw [hv0]; dsimp only [exposedVertexList]; simp
      exact hchunk_ok (exposedVertexList q m x v) (exposedVertexList_pairwise_lt x v)
        hv_mod (tseitinStarIdx q m) hmemStar (hchunk_agree v)
    | some p =>
      rcases p with ⟨e, side, slot⟩
      have hidx : idx = tseitinPortIdx q m e side slot := (tseitinPortIdx_decode hq hdec).symm
      subst hidx
      by_cases hexp : portIsExposed q side (x e) slot = true
      · have hmemPort : tseitinPortIdx q m e side slot ∈ exposedVertexList q m x v :=
          (mem_exposedVertexList_port_iff hq x v e side slot).mpr ⟨rfl, hexp⟩
        exact hchunk_ok (exposedVertexList q m x v) (exposedVertexList_pairwise_lt x v)
          hv_mod (tseitinPortIdx q m e side slot) hmemPort (hchunk_agree v)
      · have hself_mem : tseitinPortIdx q m e side slot ∈ internalBlock q m e side (x e) :=
          mem_internalBlock_iff.mpr ⟨side, slot, rfl, Bool.eq_false_of_not_eq_true hexp, fun _ => rfl⟩
        have hy_idx : y (tseitinPortIdx q m e side slot) = internalBlockVec q m e side (x e) := by
          dsimp only [y]; rw [gridTseitinQueryMap_eval_port]
          simp only [hexp, Bool.false_eq_true, ↓reduceIte]
        have hmono : ∀ i j : Fin q, i < j →
            internalBlockVec q m e side (x e) i < internalBlockVec q m e side (x e) j :=
          fun i j hij =>
            (List.pairwise_iff_get.mp (internalBlock_pairwise_lt e side (x e))) _ _ hij
        have hsame : ∀ k : Fin q, y (internalBlockVec q m e side (x e) k) =
            internalBlockVec q m e side (x e) := by
          intro k
          have hmemk : internalBlockVec q m e side (x e) k ∈ internalBlock q m e side (x e) := by
            dsimp only [internalBlockVec]; exact List.getElem_mem _
          obtain ⟨s', sl', heq, hexp', hblk⟩ := internalBlock_self_consistent e side (x e) hmemk
          dsimp only [y]
          rw [heq, gridTseitinQueryMap_eval_port]
          simp only [hexp', Bool.false_eq_true, ↓reduceIte]
          dsimp only [internalBlockVec]
          exact funext fun i => by simp [hblk]
        have hmemk : ∃ k : Fin q, internalBlockVec q m e side (x e) k =
            tseitinPortIdx q m e side slot := by
          obtain ⟨i, hi, hget⟩ := List.mem_iff_getElem.mp hself_mem
          refine ⟨⟨i, by rw [← internalBlock_length e side (x e)]; exact hi⟩, ?_⟩
          dsimp only [internalBlockVec]; exact hget
        dsimp only [inValidPBlock, validPBlock]
        rw [hy_idx]
        simp only [Bool.and_eq_true, decide_eq_true_eq]
        exact ⟨⟨hmono, hsame⟩, hmemk⟩
  rw [hinValid] at hverify
  cases hverify

/-! ## Section 3: `ZMod p` Nullstellensatz Axioms, `NSQueryDomain`, and `Ω(m³)` Lower Bound -/

/-- Total number of `0/1` indicator variables for `gridTseitinModQProblem q m`. -/
def tseitinVarCount (q m : Nat) : Nat := (tseitinGrid m).numE * q

/-- Variable encoding indicator `x_e = a` for edge `e` and residue `a : Fin q`. -/
def tseitinVar (q m : Nat) (e : Fin (tseitinGrid m).numE) (a : Fin q) :
    Fin (tseitinVarCount q m) :=
  ⟨e.val * q + a.val, by
    have he := e.isLt
    have ha := a.isLt
    dsimp only [tseitinVarCount]
    calc e.val * q + a.val < e.val * q + q := Nat.add_lt_add_left ha _
      _ = (e.val + 1) * q := by ring
      _ ≤ (tseitinGrid m).numE * q := Nat.mul_le_mul_right q he⟩

/-- Injectivity of `tseitinVar q m`. -/
theorem tseitinVar_inj (q m : Nat) {e₁ e₂ : Fin (tseitinGrid m).numE} {a₁ a₂ : Fin q}
    (h : tseitinVar q m e₁ a₁ = tseitinVar q m e₂ a₂) : e₁ = e₂ ∧ a₁ = a₂ := by
  have hval := congrArg Fin.val h
  dsimp only [tseitinVar] at hval
  have ha₁ := a₁.isLt; have ha₂ := a₂.isLt
  have hq : 0 < q := lt_of_le_of_lt (Nat.zero_le _) ha₁
  have he : e₁.val = e₂.val := by
    have hdiv := congrArg (· / q) hval
    rwa [Nat.add_comm, Nat.mul_comm, Nat.add_mul_div_left _ _ hq, Nat.div_eq_of_lt ha₁,
      Nat.zero_add, Nat.add_comm _ a₂.val, Nat.mul_comm, Nat.add_mul_div_left _ _ hq,
      Nat.div_eq_of_lt ha₂, Nat.zero_add] at hdiv
  have ha : a₁.val = a₂.val := by
    have hmod := congrArg (· % q) hval
    rwa [Nat.add_comm, Nat.mul_comm, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt ha₁,
      Nat.add_comm _ a₂.val, Nat.mul_comm, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt ha₂] at hmod
  exact ⟨Fin.ext he, Fin.ext ha⟩

private def tseitinPartCircuit (p q m : Nat) (e : Fin (tseitinGrid m).numE) :
    AlgCircuit (ZMod p) (tseitinVarCount q m) :=
  sparsePolyToCircuit (spAdd (spOne (ZMod p))
    (spNeg ((List.finRange q).foldr (fun a acc => spAdd (spVar (ZMod p) (tseitinVar q m e a)) acc) [])))

private theorem evalHom_tseitinPartCircuit {p q m : Nat} {S : Type} [CommRing S]
    (ι : ZMod p →+* S) (e : Fin (tseitinGrid m).numE) (x : Fin (tseitinVarCount q m) → S) :
    (tseitinPartCircuit p q m e).evalHom ι x =
      1 - ((List.finRange q).map fun a => x (tseitinVar q m e a)).sum := by
  dsimp only [tseitinPartCircuit]
  rw [(sparsePolyToCircuit_spec _ _ _).1]
  simp only [spAdd_evalHom, spOne_evalHom, spNeg_evalHom]
  have hfold : ∀ (l : List (Fin q)),
      SparsePoly.evalHom ι (l.foldr (fun a acc => spAdd (spVar (ZMod p) (tseitinVar q m e a)) acc) []) x =
        (l.map fun a => x (tseitinVar q m e a)).sum := by
    intro l
    induction l with
    | nil => simp [SparsePoly.evalHom]
    | cons a rest ih => simp [List.foldr_cons, spAdd_evalHom, spVar_evalHom, ih]
  rw [hfold]; ring

private theorem totalDegree_tseitinPartCircuit_le_one (p q m : Nat) (e : Fin (tseitinGrid m).numE) :
    (tseitinPartCircuit p q m e).toMvPoly.totalDegree ≤ 1 := by
  unfold AlgCircuit.toMvPoly
  dsimp only [tseitinPartCircuit]
  rw [(sparsePolyToCircuit_spec _ _ _).1]
  refine le_trans (totalDegree_sparsePolyToMvPoly_le_spMaxDeg _) ?_
  refine le_trans (spMaxDeg_add_le _ _) (max_le (by simp [spOne, spMaxDeg]) (le_trans (spMaxDeg_neg_le _) ?_))
  have hfold : ∀ (l : List (Fin q)),
      spMaxDeg (l.foldr (fun a acc => spAdd (spVar (ZMod p) (tseitinVar q m e a)) acc) []) ≤ 1 := by
    intro l
    induction l with
    | nil => simp [spMaxDeg]
    | cons a rest ih =>
      exact le_trans (spMaxDeg_add_le _ _) (max_le (by simp [spVar, spMaxDeg]) ih)
  exact hfold _

private theorem totalDegree_tseitinPartCircuit_eq_one {p q m : Nat} (hp : 2 ≤ p) (hq : 2 ≤ q)
    (e : Fin (tseitinGrid m).numE) :
    (tseitinPartCircuit p q m e).toMvPoly.totalDegree = 1 ∧
      (tseitinPartCircuit p q m e).toMvPoly ≠ 0 := by
  have hle := totalDegree_tseitinPartCircuit_le_one p q m e
  have heval : ∀ f : Fin (tseitinVarCount q m) → ZMod p,
      MvPolynomial.eval f (tseitinPartCircuit p q m e).toMvPoly =
        1 - ((List.finRange q).map fun a => f (tseitinVar q m e a)).sum := by
    intro f
    unfold AlgCircuit.toMvPoly
    rw [evalHom_tseitinPartCircuit]
    simp only [map_sub, map_one, map_list_sum, List.map_map, Function.comp_def, MvPolynomial.eval_X]
  have hp1 : (1 : ZMod p) ≠ 0 := by
    have : NeZero p := ⟨by omega⟩
    intro h0
    have hv := congrArg ZMod.val h0
    rw [← Nat.cast_one (R := ZMod p), ZMod.val_natCast, Nat.mod_eq_of_lt (by omega), ZMod.val_zero] at hv
    omega
  have hne0 : (tseitinPartCircuit p q m e).toMvPoly ≠ 0 := by
    intro h0
    have he0 := congrArg (MvPolynomial.eval (fun _ => (0 : ZMod p))) h0
    rw [heval, map_zero] at he0
    simp only [List.map_const', List.sum_replicate, smul_zero, sub_zero] at he0
    exact hp1 he0
  have hge1 : 1 ≤ (tseitinPartCircuit p q m e).toMvPoly.totalDegree := by
    by_contra hlt
    have htd0 : (tseitinPartCircuit p q m e).toMvPoly.totalDegree = 0 := by omega
    have hconst : (tseitinPartCircuit p q m e).toMvPoly =
        MvPolynomial.C ((tseitinPartCircuit p q m e).toMvPoly.coeff 0) :=
      MvPolynomial.totalDegree_eq_zero_iff_eq_C.mp htd0
    let f1 : Fin (tseitinVarCount q m) → ZMod p := fun v =>
      if v = tseitinVar q m e ⟨0, by omega⟩ then 1 else 0
    have hv0 : MvPolynomial.eval (fun _ => (0 : ZMod p)) (tseitinPartCircuit p q m e).toMvPoly =
        MvPolynomial.eval f1 (tseitinPartCircuit p q m e).toMvPoly := by
      rw [hconst, MvPolynomial.eval_C, MvPolynomial.eval_C]
    rw [heval, heval] at hv0
    have hsum0 : ((List.finRange q).map fun a => (0 : ZMod p)).sum = 0 := by simp
    have hsum1 : ((List.finRange q).map fun a => f1 (tseitinVar q m e a)).sum = 1 := by
      rw [← Fin.sum_univ_def, Finset.sum_eq_single (⟨0, by omega⟩ : Fin q)]
      · simp [f1]
      · intro a _ ha
        have hne : tseitinVar q m e a ≠ tseitinVar q m e ⟨0, by omega⟩ :=
          fun heq => ha (tseitinVar_inj q m heq).2
        simp [f1, hne]
      · intro hmem; exact False.elim (hmem (Finset.mem_univ _))
    rw [hsum0, hsum1, sub_zero, sub_self] at hv0
    exact hp1 hv0
  exact ⟨by omega, hne0⟩

private def tseitinConflictCircuit (p q m : Nat) (e : Fin (tseitinGrid m).numE) (a₁ a₂ : Fin q) :
    AlgCircuit (ZMod p) (tseitinVarCount q m) :=
  AlgCircuit.boolAndVars (ZMod p) (tseitinVar q m e a₁) (tseitinVar q m e a₂)

private theorem tseitinConflictCircuit_evalHom {p q m : Nat} {S : Type} [CommRing S]
    (ι : ZMod p →+* S) (e : Fin (tseitinGrid m).numE) (a₁ a₂ : Fin q)
    (x : Fin (tseitinVarCount q m) → S) :
    (tseitinConflictCircuit p q m e a₁ a₂).evalHom ι x =
      x (tseitinVar q m e a₁) * x (tseitinVar q m e a₂) := by
  dsimp only [tseitinConflictCircuit, AlgCircuit.boolAndVars, AlgCircuit.evalHom,
    evalAlgGates, evalAlgGate]
  simp

private theorem totalDegree_tseitinConflictCircuit_le_two (p q m : Nat)
    (e : Fin (tseitinGrid m).numE) (a₁ a₂ : Fin q) :
    (tseitinConflictCircuit p q m e a₁ a₂).toMvPoly.totalDegree ≤ 2 := by
  unfold AlgCircuit.toMvPoly
  rw [tseitinConflictCircuit_evalHom]
  exact le_trans (MvPolynomial.totalDegree_mul _ _)
    (by have := totalDegree_X_le_one (R := ZMod p) (tseitinVar q m e a₁)
        have := totalDegree_X_le_one (R := ZMod p) (tseitinVar q m e a₂); omega)

private def allEdgeAssigns (q E : Nat) : List (Fin E) → List (List (Fin E × Fin q))
  | [] => [[]]
  | e :: rest =>
    (List.finRange q).flatMap fun a => (allEdgeAssigns q E rest).map fun τ => (e, a) :: τ

private theorem mem_allEdgeAssigns_of_func (q E : Nat) (es : List (Fin E)) (f : Fin E → Fin q) :
    (es.map fun e => (e, f e)) ∈ allEdgeAssigns q E es := by
  induction es with
  | nil => simp [allEdgeAssigns]
  | cons e rest ih =>
    dsimp only [allEdgeAssigns, List.map_cons]
    exact List.mem_flatMap.mpr ⟨f e, List.mem_finRange (f e), List.mem_map.mpr ⟨_, ih, rfl⟩⟩

private theorem allEdgeAssigns_length {q E : Nat} (es : List (Fin E))
    {τ : List (Fin E × Fin q)} (hτ : τ ∈ allEdgeAssigns q E es) :
    τ.length = es.length := by
  induction es generalizing τ with
  | nil =>
    simp only [allEdgeAssigns, List.mem_singleton] at hτ
    subst hτ; rfl
  | cons e rest ih =>
    obtain ⟨a, _, hτ'⟩ := List.mem_flatMap.mp hτ
    obtain ⟨τ₀, hτ₀, rfl⟩ := List.mem_map.mp hτ'
    simp [ih hτ₀]

private theorem allEdgeAssigns_map_fst {q E : Nat} (es : List (Fin E))
    {τ : List (Fin E × Fin q)} (hτ : τ ∈ allEdgeAssigns q E es) :
    τ.map Prod.fst = es := by
  induction es generalizing τ with
  | nil =>
    simp only [allEdgeAssigns, List.mem_singleton] at hτ
    subst hτ; rfl
  | cons e rest ih =>
    obtain ⟨a, _, hτ'⟩ := List.mem_flatMap.mp hτ
    obtain ⟨τ₀, hτ₀, rfl⟩ := List.mem_map.mp hτ'
    simp [ih hτ₀]

private theorem allEdgeAssigns_nodupKeys {q E : Nat} {es : List (Fin E)} (hnd : es.Nodup)
    {τ : List (Fin E × Fin q)} (hτ : τ ∈ allEdgeAssigns q E es) :
    NodupKeys τ := by
  rw [NodupKeys, allEdgeAssigns_map_fst es hτ]; exact hnd

private def edgeAssignChargeSum (q m : Nat) (v : Fin (tseitinGrid m).numV)
    (τ : List (Fin (tseitinGrid m).numE × Fin q)) : ZMod q :=
  (τ.map fun pa => gridTseitinEdgeSign q (tseitinGrid m) v pa.1 * ((pa.2.val : Nat) : ZMod q)).sum

private def prodIndicatorSparse (p q m : Nat) :
    List (Fin (tseitinGrid m).numE × Fin q) → SparsePoly (ZMod p) (tseitinVarCount q m)
  | [] => spOne (ZMod p)
  | (e, a) :: rest => spMul (spVar (ZMod p) (tseitinVar q m e a)) (prodIndicatorSparse p q m rest)

private theorem spMaxDeg_prodIndicatorSparse_le (p q m : Nat)
    (τ : List (Fin (tseitinGrid m).numE × Fin q)) :
    spMaxDeg (prodIndicatorSparse p q m τ) ≤ τ.length := by
  induction τ with
  | nil => simp [prodIndicatorSparse, spOne, spMaxDeg]
  | cons pa rest ih =>
    rcases pa with ⟨e, a⟩
    dsimp only [prodIndicatorSparse, List.length_cons]
    exact le_trans (spMaxDeg_mul_le _ _) (by
      have h1 : spMaxDeg (spVar (ZMod p) (tseitinVar q m e a)) ≤ 1 := by simp [spVar, spMaxDeg]
      omega)

private theorem evalHom_prodIndicatorSparse {p q m : Nat} {S : Type} [CommRing S]
    (ι : ZMod p →+* S) (τ : List (Fin (tseitinGrid m).numE × Fin q))
    (x : Fin (tseitinVarCount q m) → S) :
    SparsePoly.evalHom ι (prodIndicatorSparse p q m τ) x =
      (τ.map fun pa => x (tseitinVar q m pa.1 pa.2)).prod := by
  induction τ with
  | nil => simp [prodIndicatorSparse, spOne_evalHom]
  | cons pa rest ih =>
    rcases pa with ⟨e, a⟩
    simp only [prodIndicatorSparse, spMul_evalHom, spVar_evalHom, ih, List.map_cons, List.prod_cons]

private def tseitinVertexCircuit (p q m : Nat) (τ : List (Fin (tseitinGrid m).numE × Fin q)) :
    AlgCircuit (ZMod p) (tseitinVarCount q m) :=
  sparsePolyToCircuit (prodIndicatorSparse p q m τ)

private theorem evalHom_tseitinVertexCircuit {p q m : Nat} {S : Type} [CommRing S]
    (ι : ZMod p →+* S) (τ : List (Fin (tseitinGrid m).numE × Fin q))
    (x : Fin (tseitinVarCount q m) → S) :
    (tseitinVertexCircuit p q m τ).evalHom ι x =
      (τ.map fun pa => x (tseitinVar q m pa.1 pa.2)).prod := by
  dsimp only [tseitinVertexCircuit]
  rw [(sparsePolyToCircuit_spec _ _ _).1]
  exact evalHom_prodIndicatorSparse ι τ x

private theorem totalDegree_tseitinVertexCircuit_le (p q m : Nat)
    (τ : List (Fin (tseitinGrid m).numE × Fin q)) :
    (tseitinVertexCircuit p q m τ).toMvPoly.totalDegree ≤ τ.length := by
  unfold AlgCircuit.toMvPoly
  dsimp only [tseitinVertexCircuit]
  rw [(sparsePolyToCircuit_spec _ _ _).1]
  exact le_trans (totalDegree_sparsePolyToMvPoly_le_spMaxDeg _) (spMaxDeg_prodIndicatorSparse_le p q m τ)

private def badVertexAssigns (q m : Nat) (v : Fin (tseitinGrid m).numV) :
    List (List (Fin (tseitinGrid m).numE × Fin q)) :=
  (allEdgeAssigns q (tseitinGrid m).numE (incEdges (tseitinGrid m) v)).filter
    fun τ => decide (edgeAssignChargeSum q m v τ ≠ gridTseitinCharge q m v)

/-- Canonical `ZMod p` polynomial axiom system encoding `gridTseitinModQProblem q m`. -/
def gridTseitinNSAxioms (p q m : Nat) : List (AlgCircuit (ZMod p) (tseitinVarCount q m)) :=
  let eList := List.finRange (tseitinGrid m).numE
  let vList := List.finRange (tseitinGrid m).numV
  let qList := List.finRange q
  let parts : List (AlgCircuit (ZMod p) (tseitinVarCount q m)) :=
    eList.map (tseitinPartCircuit p q m)
  let conflicts : List (AlgCircuit (ZMod p) (tseitinVarCount q m)) :=
    eList.flatMap fun e => qList.flatMap fun a₁ =>
      (qList.filter fun a₂ => decide (a₁ ≠ a₂)).map fun a₂ =>
        tseitinConflictCircuit p q m e a₁ a₂
  let vertexBads : List (AlgCircuit (ZMod p) (tseitinVarCount q m)) :=
    vList.flatMap fun v => (badVertexAssigns q m v).map (tseitinVertexCircuit p q m)
  parts ++ conflicts ++ vertexBads

private theorem tseitinPart_mem (p q m : Nat) (e : Fin (tseitinGrid m).numE) :
    tseitinPartCircuit p q m e ∈ gridTseitinNSAxioms p q m := by
  refine List.mem_append.mpr (Or.inl (List.mem_append.mpr (Or.inl ?_)))
  exact List.mem_map.mpr ⟨e, List.mem_finRange e, rfl⟩

private theorem tseitinConflict_mem (p q m : Nat) (e : Fin (tseitinGrid m).numE)
    {a₁ a₂ : Fin q} (hne : a₁ ≠ a₂) :
    tseitinConflictCircuit p q m e a₁ a₂ ∈ gridTseitinNSAxioms p q m := by
  refine List.mem_append.mpr (Or.inl (List.mem_append.mpr (Or.inr ?_)))
  refine List.mem_flatMap.mpr ⟨e, List.mem_finRange e, List.mem_flatMap.mpr ⟨a₁, List.mem_finRange a₁,
    List.mem_map.mpr ⟨a₂, List.mem_filter.mpr ⟨List.mem_finRange a₂, decide_eq_true hne⟩, rfl⟩⟩⟩

private theorem tseitinVertex_mem (p q m : Nat) (v : Fin (tseitinGrid m).numV)
    {τ : List (Fin (tseitinGrid m).numE × Fin q)}
    (hmem : τ ∈ allEdgeAssigns q (tseitinGrid m).numE (incEdges (tseitinGrid m) v))
    (hbad : edgeAssignChargeSum q m v τ ≠ gridTseitinCharge q m v) :
    tseitinVertexCircuit p q m τ ∈ gridTseitinNSAxioms p q m := by
  refine List.mem_append.mpr (Or.inr ?_)
  refine List.mem_flatMap.mpr ⟨v, List.mem_finRange v, List.mem_map.mpr ⟨τ, ?_, rfl⟩⟩
  exact List.mem_filter.mpr ⟨hmem, decide_eq_true hbad⟩

private noncomputable def tseitinFindAxiomIdx {p q m : Nat}
    {C : AlgCircuit (ZMod p) (tseitinVarCount q m)}
    (hC : C ∈ gridTseitinNSAxioms p q m) : Fin (gridTseitinNSAxioms p q m).length :=
  ⟨Classical.choose (List.mem_iff_getElem.mp hC),
    (Classical.choose_spec (List.mem_iff_getElem.mp hC)).1⟩

private theorem tseitinFindAxiomIdx_spec {p q m : Nat}
    {C : AlgCircuit (ZMod p) (tseitinVarCount q m)}
    (hC : C ∈ gridTseitinNSAxioms p q m) :
    let axs := gridTseitinNSAxioms p q m
    axs[(tseitinFindAxiomIdx hC).val]'(tseitinFindAxiomIdx hC).isLt = C :=
  (Classical.choose_spec (List.mem_iff_getElem.mp hC)).2

private theorem list_map_mul_left' {S : Type*} [CommRing S] {α : Type*} (c : S)
    (l : List α) (f : α → S) :
    c * (l.map f).sum = (l.map fun a => c * f a).sum := by
  induction l with
  | nil => simp
  | cons a rest ih => simp only [List.map_cons, List.sum_cons, mul_add, ih]

private noncomputable def tseitinExpandStep {p q m d : Nat}
    (partComb : Fin (tseitinGrid m).numE → NSAlgComb (ZMod p) (gridTseitinNSAxioms p q m))
    (hpartDeg : ∀ e, (partComb e).degBound 1)
    (hpartEq : ∀ {S : Type} [CommRing S] (ι : ZMod p →+* S) (x : Fin (tseitinVarCount q m) → S)
        (e : Fin (tseitinGrid m).numE),
      1 - ((List.finRange q).map fun a => x (tseitinVar q m e a)).sum = (partComb e).evalHom ι x)
    (pref : SparsePoly (ZMod p) (tseitinVarCount q m)) (hpref : spMaxDeg pref ≤ d)
    (e : Fin (tseitinGrid m).numE) :
    Σ' c : NSAlgComb (ZMod p) (gridTseitinNSAxioms p q m),
      c.degBound (d + 1) ∧
      ∀ {S : Type} [CommRing S] (ι : ZMod p →+* S) (x : Fin (tseitinVarCount q m) → S),
        SparsePoly.evalHom ι pref x -
          ((List.finRange q).map fun a =>
            SparsePoly.evalHom ι (spMul pref (spVar (ZMod p) (tseitinVar q m e a))) x).sum =
          c.evalHom ι x := by
  let c := NSAlgComb.mulPoly pref (partComb e)
  refine ⟨c, ?_, ?_⟩
  · have hdeg := NSAlgComb.degBound_mulPoly hpref (hpartDeg e)
    simpa [c] using hdeg
  · intro S _ ι x
    dsimp only [c]
    rw [NSAlgComb.evalHom_mulPoly, ← hpartEq ι x e, mul_sub, mul_one, list_map_mul_left']
    congr 1
    congr 1
    apply List.map_congr_left
    intro a _
    simp only [spMul_evalHom, spVar_evalHom]

private noncomputable def tseitinExpandOverList {p q m d : Nat}
    (partComb : Fin (tseitinGrid m).numE → NSAlgComb (ZMod p) (gridTseitinNSAxioms p q m))
    (hpartDeg : ∀ e, (partComb e).degBound 1)
    (hpartEq : ∀ {S : Type} [CommRing S] (ι : ZMod p →+* S) (x : Fin (tseitinVarCount q m) → S)
        (e : Fin (tseitinGrid m).numE),
      1 - ((List.finRange q).map fun a => x (tseitinVar q m e a)).sum = (partComb e).evalHom ι x) :
    ∀ (es : List (Fin (tseitinGrid m).numE))
      (pref : SparsePoly (ZMod p) (tseitinVarCount q m)),
      spMaxDeg pref ≤ d →
      Σ' c : NSAlgComb (ZMod p) (gridTseitinNSAxioms p q m),
        c.degBound (d + es.length) ∧
        ∀ {S : Type} [CommRing S] (ι : ZMod p →+* S) (x : Fin (tseitinVarCount q m) → S),
          SparsePoly.evalHom ι pref x -
            ((allEdgeAssigns q (tseitinGrid m).numE es).map fun δ =>
              SparsePoly.evalHom ι pref x *
                (δ.map fun pa => x (tseitinVar q m pa.1 pa.2)).prod).sum =
            c.evalHom ι x
  | [], pref, _ => by
    refine ⟨NSAlgComb.zero (ZMod p) (gridTseitinNSAxioms p q m),
      NSAlgComb.degBound_zero _ _, fun ι x => ?_⟩
    simp [allEdgeAssigns, NSAlgComb.evalHom_zero]
  | e :: rest, pref, hpref => by
    have hstep := tseitinExpandStep partComb hpartDeg hpartEq pref hpref e
    let subs : List (Fin q) := List.finRange q
    have hsub : ∀ a : Fin q,
        Σ' c : NSAlgComb (ZMod p) (gridTseitinNSAxioms p q m),
          c.degBound (d + 1 + rest.length) ∧
          ∀ {S : Type} [CommRing S] (ι : ZMod p →+* S) (x : Fin (tseitinVarCount q m) → S),
            SparsePoly.evalHom ι (spMul pref (spVar (ZMod p) (tseitinVar q m e a))) x -
              ((allEdgeAssigns q (tseitinGrid m).numE rest).map fun δ =>
                SparsePoly.evalHom ι (spMul pref (spVar (ZMod p) (tseitinVar q m e a))) x *
                  (δ.map fun pa => x (tseitinVar q m pa.1 pa.2)).prod).sum =
              c.evalHom ι x := by
      intro a
      have hsp : spMaxDeg (spMul pref (spVar (ZMod p) (tseitinVar q m e a))) ≤ d + 1 :=
        le_trans (spMaxDeg_mul_le _ _) (by
          have hv : spMaxDeg (spVar (ZMod p) (tseitinVar q m e a)) ≤ 1 := by simp [spVar, spMaxDeg]
          omega)
      exact tseitinExpandOverList partComb hpartDeg hpartEq rest _ hsp
    let sumSub := NSAlgComb.sumList (gridTseitinNSAxioms p q m)
      (subs.map fun a => (hsub a).1)
    have hsumDeg : sumSub.degBound (d + 1 + rest.length) := by
      refine NSAlgComb.degBound_sumList _ ?_
      intro c' hc'
      obtain ⟨a, _, rfl⟩ := List.mem_map.mp hc'
      exact (hsub a).2.1
    let cTotal := NSAlgComb.add hstep.1 sumSub
    have hcDeg : cTotal.degBound (d + (e :: rest).length) := by
      have hstep' : hstep.1.degBound (d + (e :: rest).length) :=
        NSAlgComb.degBound_mono (by simp only [List.length_cons]; omega) hstep.2.1
      have hsum' : sumSub.degBound (d + (e :: rest).length) :=
        NSAlgComb.degBound_mono (by simp only [List.length_cons]; omega) hsumDeg
      exact NSAlgComb.degBound_add hstep' hsum'
    refine ⟨cTotal, hcDeg, fun {S} _ ι x => ?_⟩
    dsimp only [cTotal, sumSub]
    rw [NSAlgComb.evalHom_add, ← hstep.2.2 ι x, NSAlgComb.evalHom_sumList, List.map_map]
    have hmapSub : (subs.map ((fun c' => c'.evalHom ι x) ∘ fun a => (hsub a).1)).sum =
        (subs.map fun a =>
          SparsePoly.evalHom ι (spMul pref (spVar (ZMod p) (tseitinVar q m e a))) x -
            ((allEdgeAssigns q (tseitinGrid m).numE rest).map fun δ =>
              SparsePoly.evalHom ι (spMul pref (spVar (ZMod p) (tseitinVar q m e a))) x *
                (δ.map fun pa => x (tseitinVar q m pa.1 pa.2)).prod).sum).sum := by
      congr 1; apply List.map_congr_left; intro a _
      exact ((hsub a).2.2 ι x).symm
    have hsubSplit : ∀ (l : List (Fin q)) (f g : Fin q → S),
        (l.map fun u => f u - g u).sum = (l.map f).sum - (l.map g).sum := by
      intro l f g
      induction l with
      | nil => simp
      | cons u rest' ih => simp only [List.map_cons, List.sum_cons, ih]; ring
    rw [hmapSub, hsubSplit subs
      (fun a : Fin q => SparsePoly.evalHom ι (spMul pref (spVar (ZMod p) (tseitinVar q m e a))) x)
      (fun a : Fin q => ((allEdgeAssigns q (tseitinGrid m).numE rest).map fun δ =>
        SparsePoly.evalHom ι (spMul pref (spVar (ZMod p) (tseitinVar q m e a))) x *
          (δ.map fun pa => x (tseitinVar q m pa.1 pa.2)).prod).sum)]
    have hflat : ((allEdgeAssigns q (tseitinGrid m).numE (e :: rest)).map fun δ =>
          SparsePoly.evalHom ι pref x *
            (δ.map fun pa => x (tseitinVar q m pa.1 pa.2)).prod).sum =
        (subs.map fun a =>
          ((allEdgeAssigns q (tseitinGrid m).numE rest).map fun δ =>
            SparsePoly.evalHom ι (spMul pref (spVar (ZMod p) (tseitinVar q m e a))) x *
              (δ.map fun pa => x (tseitinVar q m pa.1 pa.2)).prod).sum).sum := by
      have hfm : ∀ (xs : List (Fin q)) (f : Fin q → List (List (Fin (tseitinGrid m).numE × Fin q)))
          (g : List (Fin (tseitinGrid m).numE × Fin q) → S),
          ((xs.flatMap f).map g).sum = (xs.map fun a => ((f a).map g).sum).sum := by
        intro xs f g
        induction xs with
        | nil => simp
        | cons x₀ xs' ih => simp only [List.flatMap_cons, List.map_append, List.sum_append,
            List.map_cons, List.sum_cons, ih]
      dsimp only [allEdgeAssigns, subs]
      rw [hfm (List.finRange q)]
      congr 1
      apply List.map_congr_left
      intro a _
      rw [List.map_map]
      congr 1
      apply List.map_congr_left
      intro δ _
      simp only [Function.comp_def, List.map_cons, List.prod_cons, spMul_evalHom, spVar_evalHom]
      ring
    rw [hflat]
    ring

private theorem list_perm_of_nodup_mem {α : Type*} [DecidableEq α] {l₁ l₂ : List α}
    (h1 : l₁.Nodup) (h2 : l₂.Nodup) (hmem : ∀ a, a ∈ l₁ ↔ a ∈ l₂) : l₁.Perm l₂ := by
  have hcnt : ∀ (l : List α), l.Nodup → ∀ a, l.count a = if a ∈ l then 1 else 0 := by
    intro l hl a
    induction l with
    | nil => simp
    | cons x rest ih =>
      obtain ⟨hx, hrest⟩ := List.nodup_cons.mp hl
      rw [List.count_cons, ih hrest]
      by_cases hax : x == a
      · have heq : x = a := beq_iff_eq.mp hax; subst heq; simp [hx]
      · have hne : x ≠ a := fun h => hax (beq_iff_eq.mpr h); simp [hne, Ne.symm hne]
  refine List.perm_iff_count.mpr fun a => ?_
  rw [hcnt l₁ h1 a, hcnt l₂ h2 a]
  by_cases ha : a ∈ l₁
  · simp [ha, (hmem a).mp ha]
  · simp [ha, mt (hmem a).mpr ha]

private theorem attach_map_sum_eq {α S : Type*} [AddCommMonoid S]
    (l : List α) (f : {a : α // a ∈ l} → S) (g : α → S)
    (hfg : ∀ a (ha : a ∈ l), f ⟨a, ha⟩ = g a) :
    (l.attach.map f).sum = (l.map g).sum := by
  induction l with
  | nil => simp
  | cons a rest ih =>
    simp only [List.attach_cons, List.map_cons, List.sum_cons, List.map_map, Function.comp_def]
    rw [hfg a List.mem_cons_self, ih (fun b => f ⟨b.1, List.mem_cons_of_mem _ b.2⟩)
      (fun b hb => hfg b (List.mem_cons_of_mem _ hb))]

private noncomputable def gridTseitinPathKillsLeaf {p q m : Nat} (hq : 2 ≤ q)
    (ρ : List (Fin (tseitinGrid m).numE × Fin q)) (s : Fin (tseitinGrid m).numV)
    (hndρ : NodupKeys ρ)
    (hsat : ∀ f : Fin (tseitinGrid m).numE → Fin q,
      (∀ pa ∈ ρ, f pa.1 = pa.2) → gridTseitinVertexSum q m f s ≠ gridTseitinCharge q m s)
    (missing : List (Fin (tseitinGrid m).numE))
    (hmissNd : missing.Nodup)
    (hmissSub : ∀ e ∈ missing, e ∈ incEdges (tseitinGrid m) s)
    (hmissDisj : ∀ e ∈ missing, ¬ ∃ pa ∈ ρ, pa.1 = e)
    (hρMiss : ∀ e ∈ incEdges (tseitinGrid m) s, (¬ ∃ pa ∈ ρ, pa.1 = e) → e ∈ missing)
    (δ : List (Fin (tseitinGrid m).numE × Fin q))
    (hδ : δ ∈ allEdgeAssigns q (tseitinGrid m).numE missing) :
    Σ' c : NSAlgComb (ZMod p) (gridTseitinNSAxioms p q m),
      c.degBound (ρ.length + 9) ∧
      ∀ {S : Type} [CommRing S] (ι : ZMod p →+* S) (x : Fin (tseitinVarCount q m) → S),
        SparsePoly.evalHom ι (prodIndicatorSparse p q m ρ) x *
          (δ.map fun pa => x (tseitinVar q m pa.1 pa.2)).prod = c.evalHom ι x := by
  let es := incEdges (tseitinGrid m) s
  let fδ : Fin (tseitinGrid m).numE → Fin q := fun e =>
    ((ρ ++ δ).lookup e).getD ⟨0, by omega⟩
  have hfδ_ρ : ∀ pa ∈ ρ, fδ pa.1 = pa.2 := by
    intro pa hpa
    have hlk := lookup_eq_some_of_mem hndρ hpa
    dsimp only [fδ]; rw [List.lookup_append]; simp [hlk]
  have hndδ : NodupKeys δ := allEdgeAssigns_nodupKeys hmissNd hδ
  have hkeys : δ.map Prod.fst = missing := allEdgeAssigns_map_fst missing hδ
  have hdisj : ∀ pa₁ ∈ ρ, ∀ pa₂ ∈ δ, pa₁.1 ≠ pa₂.1 := by
    intro pa₁ h1 pa₂ h2 heq
    have hkmem : pa₂.1 ∈ missing := hkeys ▸ List.mem_map.mpr ⟨pa₂, h2, rfl⟩
    exact hmissDisj pa₂.1 hkmem ⟨pa₁, h1, heq⟩
  have hfδ_δ : ∀ pa ∈ δ, fδ pa.1 = pa.2 := by
    intro pa hpa
    have hnone : ρ.lookup pa.1 = none := by
      cases hlk : ρ.lookup pa.1 with
      | none => rfl
      | some a => exact False.elim (hdisj _ (mem_of_lookup_some hlk) _ hpa rfl)
    have hlkδ := lookup_eq_some_of_mem hndδ hpa
    dsimp only [fδ]; rw [List.lookup_append, hnone]; simp [hlkδ]
  have hver := hsat fδ hfδ_ρ
  let τ : List (Fin (tseitinGrid m).numE × Fin q) := es.map fun e => (e, fδ e)
  have hτmem : τ ∈ allEdgeAssigns q (tseitinGrid m).numE es :=
    mem_allEdgeAssigns_of_func q (tseitinGrid m).numE es fδ
  have hτbad : edgeAssignChargeSum q m s τ ≠ gridTseitinCharge q m s := by
    have hsumEq : edgeAssignChargeSum q m s τ = gridTseitinVertexSum q m fδ s := by
      dsimp only [edgeAssignChargeSum, gridTseitinVertexSum, τ]; rw [List.map_map]; rfl
    rw [hsumEq]; exact hver
  have hCmem : tseitinVertexCircuit p q m τ ∈ gridTseitinNSAxioms p q m :=
    tseitinVertex_mem p q m s hτmem hτbad
  let outside := ρ.filter fun pa => !es.any fun e => e == pa.1
  let outsidePoly := prodIndicatorSparse p q m outside
  refine ⟨NSAlgComb.singleAx (gridTseitinNSAxioms p q m) (tseitinFindAxiomIdx hCmem) outsidePoly, ?_, ?_⟩
  · have hdb := NSAlgComb.degBound_singleAx (gridTseitinNSAxioms p q m)
      (tseitinFindAxiomIdx hCmem) outsidePoly
    rw [tseitinFindAxiomIdx_spec] at hdb
    have hdeg1 : spMaxDeg outsidePoly ≤ outside.length :=
      spMaxDeg_prodIndicatorSparse_le p q m outside
    have hdeg2 : (tseitinVertexCircuit p q m τ).toMvPoly.totalDegree ≤ τ.length :=
      totalDegree_tseitinVertexCircuit_le p q m τ
    have hesLen : es.length ≤ 8 := incEdges_length_le_8 m s
    have hτlen : τ.length = es.length := by simp [τ]
    have houtle : outside.length ≤ ρ.length := List.length_filter_le _ _
    exact NSAlgComb.degBound_mono (by omega) hdb
  · intro S _ ι x
    rw [NSAlgComb.evalHom_singleAx, tseitinFindAxiomIdx_spec, evalHom_tseitinVertexCircuit]
    dsimp only [outsidePoly]
    rw [evalHom_prodIndicatorSparse, evalHom_prodIndicatorSparse, ← List.prod_append,
      ← List.map_append, ← List.prod_append, ← List.map_append]
    have hperm : (ρ ++ δ).Perm (outside ++ τ) := by
      have hρnd : ρ.Nodup := hndρ.of_map _
      have hδnd : δ.Nodup := hndδ.of_map _
      have hnd1 : (ρ ++ δ).Nodup := List.nodup_append.mpr ⟨hρnd, hδnd, fun pa h1 pb h2 heq =>
        hdisj pa h1 pb h2 (by subst heq; rfl)⟩
      have hesNd : es.Nodup := by dsimp only [es, incEdges]; exact (List.nodup_finRange _).filter _
      have hτnd : τ.Nodup := hesNd.map (fun a b h => congrArg Prod.fst h)
      have hnd2 : (outside ++ τ).Nodup := List.nodup_append.mpr ⟨hρnd.filter _, hτnd,
        fun pa h1 pb h2 heq => by
          subst heq
          have hnot : (es.any fun e => e == pa.1) = false := by
            have := (List.mem_filter.mp h1).2; simpa using this
          obtain ⟨e, he, rfl⟩ := List.mem_map.mp h2
          have htrue : (es.any fun e' => e' == e) = true :=
            List.any_eq_true.mpr ⟨e, he, beq_self_eq_true e⟩
          rw [htrue] at hnot; cases hnot⟩
      refine list_perm_of_nodup_mem hnd1 hnd2 fun pa => ?_
      rw [List.mem_append, List.mem_append]
      constructor
      · rintro (hpa | hpa)
        · by_cases hin : pa.1 ∈ es
          · exact Or.inr (List.mem_map.mpr ⟨pa.1, hin, Prod.ext rfl (hfδ_ρ pa hpa)⟩)
          · exact Or.inl (List.mem_filter.mpr ⟨hpa, by
              simp only [Bool.not_eq_true', List.any_eq_false, beq_iff_eq]
              intro e he heq; exact hin (heq ▸ he)⟩)
        · have hkmem : pa.1 ∈ missing := hkeys ▸ List.mem_map.mpr ⟨pa, hpa, rfl⟩
          exact Or.inr (List.mem_map.mpr ⟨pa.1, hmissSub pa.1 hkmem, Prod.ext rfl (hfδ_δ pa hpa)⟩)
      · rintro (hpa | hpa)
        · exact Or.inl (List.mem_filter.mp hpa).1
        · obtain ⟨e, he, hpa_eq⟩ := List.mem_map.mp hpa
          by_cases hρe : ∃ pa₀ ∈ ρ, pa₀.1 = e
          · obtain ⟨pa₀, hpa₀, hpeq⟩ := hρe
            have heq : pa = pa₀ := by
              rw [← hpa_eq]
              exact Prod.ext hpeq.symm (by rw [← hpeq, hfδ_ρ pa₀ hpa₀])
            exact Or.inl (heq ▸ hpa₀)
          · have hmiss : e ∈ missing := hρMiss e he hρe
            have hδmem : e ∈ δ.map Prod.fst := hkeys.symm ▸ hmiss
            obtain ⟨pa₀, hpa₀, hpeq⟩ := List.mem_map.mp hδmem
            have heq : pa = pa₀ := by
              rw [← hpa_eq]
              exact Prod.ext hpeq.symm (by rw [← hpeq, hfδ_δ pa₀ hpa₀])
            exact Or.inr (heq ▸ hpa₀)
    exact (hperm.map _).prod_eq

private noncomputable def gridTseitinPathKills {p q m : Nat} (hq : 2 ≤ q)
    (ρ : List (Fin (tseitinGrid m).numE × Fin q)) (s : Fin (tseitinGrid m).numV)
    (hndρ : NodupKeys ρ)
    (hsat : ∀ f : Fin (tseitinGrid m).numE → Fin q,
      (∀ pa ∈ ρ, f pa.1 = pa.2) → gridTseitinVertexSum q m f s ≠ gridTseitinCharge q m s) :
    Σ' c : NSAlgComb (ZMod p) (gridTseitinNSAxioms p q m),
      c.degBound (ρ.length + 9) ∧
      ∀ {S : Type} [CommRing S] (ι : ZMod p →+* S) (x : Fin (tseitinVarCount q m) → S),
        (ρ.map fun pa => x (tseitinVar q m pa.1 pa.2)).prod = c.evalHom ι x := by
  let partCombFn : Fin (tseitinGrid m).numE → NSAlgComb (ZMod p) (gridTseitinNSAxioms p q m) :=
    fun e => NSAlgComb.singleAx (gridTseitinNSAxioms p q m)
      (tseitinFindAxiomIdx (tseitinPart_mem p q m e)) (spOne (ZMod p))
  have hpartDeg : ∀ e, (partCombFn e).degBound 1 := fun e => by
    have h := NSAlgComb.degBound_singleAx (gridTseitinNSAxioms p q m)
      (tseitinFindAxiomIdx (tseitinPart_mem p q m e)) (spOne (ZMod p))
    rw [tseitinFindAxiomIdx_spec] at h
    have h1 := totalDegree_tseitinPartCircuit_le_one p q m e
    have h0 : spMaxDeg (spOne (ZMod p) (n := tseitinVarCount q m)) = 0 := by simp [spOne, spMaxDeg]
    exact NSAlgComb.degBound_mono (by omega) h
  have hpartEq : ∀ {S : Type} [CommRing S] (ι : ZMod p →+* S) (x : Fin (tseitinVarCount q m) → S)
      (e : Fin (tseitinGrid m).numE),
      1 - ((List.finRange q).map fun a => x (tseitinVar q m e a)).sum = (partCombFn e).evalHom ι x :=
    fun ι x e => by
      dsimp only [partCombFn]
      rw [NSAlgComb.evalHom_singleAx, tseitinFindAxiomIdx_spec, spOne_evalHom, one_mul,
        evalHom_tseitinPartCircuit]
  let pathSp : SparsePoly (ZMod p) (tseitinVarCount q m) := prodIndicatorSparse p q m ρ
  have hpathDeg : spMaxDeg pathSp ≤ ρ.length := spMaxDeg_prodIndicatorSparse_le p q m ρ
  let es := incEdges (tseitinGrid m) s
  let missing := es.filter fun e => !ρ.any fun pa => pa.1 == e
  have hesLen : es.length ≤ 8 := incEdges_length_le_8 m s
  have hmissLen : missing.length ≤ 8 := le_trans (List.length_filter_le _ _) hesLen
  have hmissNd : missing.Nodup := by
    refine List.Nodup.filter _ ?_
    dsimp only [es, incEdges]; exact (List.nodup_finRange _).filter _
  have hmissSub : ∀ e ∈ missing, e ∈ es := fun e he => (List.mem_filter.mp he).1
  have hmissDisj : ∀ e ∈ missing, ¬ ∃ pa ∈ ρ, pa.1 = e := by
    intro e he ⟨pa, hpa, hpeq⟩
    have hnot : (ρ.any fun p => p.1 == e) = false := by
      have := (List.mem_filter.mp he).2; simpa using this
    have htrue : (ρ.any fun p => p.1 == e) = true :=
      List.any_eq_true.mpr ⟨pa, hpa, beq_iff_eq.mpr hpeq⟩
    rw [htrue] at hnot; cases hnot
  have hρMiss : ∀ e ∈ es, (¬ ∃ pa ∈ ρ, pa.1 = e) → e ∈ missing := fun e he hne =>
    List.mem_filter.mpr ⟨he, by
      simp only [Bool.not_eq_true', List.any_eq_false, beq_iff_eq]
      intro pa hpa hpeq; exact hne ⟨pa, hpa, hpeq⟩⟩
  have hexp := tseitinExpandOverList partCombFn hpartDeg hpartEq missing pathSp hpathDeg
  let leafFn : (δ : {x : List (Fin (tseitinGrid m).numE × Fin q) //
      x ∈ allEdgeAssigns q (tseitinGrid m).numE missing}) →
      Σ' c : NSAlgComb (ZMod p) (gridTseitinNSAxioms p q m),
        c.degBound (ρ.length + 9) ∧
        ∀ {S : Type} [CommRing S] (ι : ZMod p →+* S) (x : Fin (tseitinVarCount q m) → S),
          SparsePoly.evalHom ι pathSp x * (δ.1.map fun pa => x (tseitinVar q m pa.1 pa.2)).prod =
            c.evalHom ι x :=
    fun δ => gridTseitinPathKillsLeaf hq ρ s hndρ hsat missing hmissNd hmissSub hmissDisj hρMiss δ.1 δ.2
  let leavesComb := NSAlgComb.sumList (gridTseitinNSAxioms p q m)
    ((allEdgeAssigns q (tseitinGrid m).numE missing).attach.map fun δ => (leafFn δ).1)
  have hleavesDeg : leavesComb.degBound (ρ.length + 9) := by
    refine NSAlgComb.degBound_sumList _ ?_
    intro c hc
    obtain ⟨δ, _, rfl⟩ := List.mem_map.mp hc
    exact (leafFn δ).2.1
  have hstepDeg : hexp.1.degBound (ρ.length + 9) :=
    NSAlgComb.degBound_mono (by omega) hexp.2.1
  let cRes := NSAlgComb.add hexp.1 leavesComb
  refine ⟨cRes, NSAlgComb.degBound_add hstepDeg hleavesDeg, fun {S} _ ι x => ?_⟩
  dsimp only [cRes, leavesComb]
  rw [NSAlgComb.evalHom_add, ← hexp.2.2 ι x, NSAlgComb.evalHom_sumList, List.map_map]
  have hleafSum : ((allEdgeAssigns q (tseitinGrid m).numE missing).attach.map
      ((fun c => c.evalHom ι x) ∘ fun δ => (leafFn δ).1)).sum =
      ((allEdgeAssigns q (tseitinGrid m).numE missing).map fun δ =>
        SparsePoly.evalHom ι pathSp x * (δ.map fun pa => x (tseitinVar q m pa.1 pa.2)).prod).sum :=
    attach_map_sum_eq (allEdgeAssigns q (tseitinGrid m).numE missing)
      (fun δ => (leafFn δ).1.evalHom ι x)
      (fun δ => SparsePoly.evalHom ι pathSp x * (δ.map fun pa => x (tseitinVar q m pa.1 pa.2)).prod)
      fun δ hδ => ((leafFn ⟨δ, hδ⟩).2.2 ι x).symm
  rw [hleafSum, sub_add_cancel]
  dsimp only [pathSp]
  rw [evalHom_prodIndicatorSparse]

/-- Canonical `NSQueryDomain` over `ZMod p` for `gridTseitinModQProblem q m` (`degMul = 9`). -/
noncomputable def gridTseitinNSQueryDomain (p q m : Nat) (_hp : 2 ≤ p) (hq : 2 ≤ q) :
    NSQueryDomain (ZMod p) (gridTseitinNSAxioms p q m) (gridTseitinModQProblem q m hq) where
  ansList := List.finRange q
  ansComplete := List.mem_finRange
  degMul := 9
  degMul_ge := by decide
  litPoly e a := spVar (ZMod p) (tseitinVar q m e a)
  litDeg _ _ := by simp [spVar, spMaxDeg]
  partComb e :=
    NSAlgComb.singleAx (gridTseitinNSAxioms p q m) (tseitinFindAxiomIdx (tseitinPart_mem p q m e))
      (spOne (ZMod p))
  partDeg e := by
    refine NSAlgComb.degBound_mono ?_
      (NSAlgComb.degBound_singleAx (gridTseitinNSAxioms p q m)
        (tseitinFindAxiomIdx (tseitinPart_mem p q m e)) (spOne (ZMod p)))
    rw [tseitinFindAxiomIdx_spec]
    have h1 := totalDegree_tseitinPartCircuit_le_one p q m e
    have h0 : spMaxDeg (spOne (ZMod p) (n := tseitinVarCount q m)) = 0 := by simp [spOne, spMaxDeg]
    omega
  part_eq ι x e := by
    let e' : Fin (tseitinGrid m).numE := e
    change 1 - ((List.finRange q).map fun a =>
        SparsePoly.evalHom ι (spVar (ZMod p) (tseitinVar q m e' a)) x).sum =
      (NSAlgComb.singleAx (gridTseitinNSAxioms p q m)
        (tseitinFindAxiomIdx (tseitinPart_mem p q m e')) (spOne (ZMod p))).evalHom ι x
    rw [NSAlgComb.evalHom_singleAx, tseitinFindAxiomIdx_spec, spOne_evalHom, one_mul,
      evalHom_tseitinPartCircuit]
    simp only [spVar_evalHom]
  conflictComb e a₁ a₂ hne :=
    NSAlgComb.singleAx (gridTseitinNSAxioms p q m)
      (tseitinFindAxiomIdx (tseitinConflict_mem p q m e hne)) (spOne (ZMod p))
  conflictDeg e a₁ a₂ hne := by
    refine NSAlgComb.degBound_mono ?_
      (NSAlgComb.degBound_singleAx (gridTseitinNSAxioms p q m)
        (tseitinFindAxiomIdx (tseitinConflict_mem p q m e hne)) (spOne (ZMod p)))
    rw [tseitinFindAxiomIdx_spec]
    have h2 := totalDegree_tseitinConflictCircuit_le_two p q m e a₁ a₂
    have h0 : spMaxDeg (spOne (ZMod p) (n := tseitinVarCount q m)) = 0 := by simp [spOne, spMaxDeg]
    omega
  conflict_eq ι x e a₁ a₂ hne := by
    let e' : Fin (tseitinGrid m).numE := e
    let a1 : Fin q := a₁
    let a2 : Fin q := a₂
    have hne' : a1 ≠ a2 := hne
    change SparsePoly.evalHom ι (spVar (ZMod p) (tseitinVar q m e' a1)) x *
        SparsePoly.evalHom ι (spVar (ZMod p) (tseitinVar q m e' a2)) x =
      (NSAlgComb.singleAx (gridTseitinNSAxioms p q m)
        (tseitinFindAxiomIdx (tseitinConflict_mem p q m e' hne')) (spOne (ZMod p))).evalHom ι x
    rw [NSAlgComb.evalHom_singleAx, tseitinFindAxiomIdx_spec, spOne_evalHom, one_mul,
      tseitinConflictCircuit_evalHom]
    simp [spVar_evalHom]
  idemComb e a :=
    NSAlgComb.singleBool (gridTseitinNSAxioms p q m) (tseitinVar q m e a) (spOne (ZMod p))
  idemDeg e a := by
    refine NSAlgComb.degBound_mono ?_
      (NSAlgComb.degBound_singleBool (gridTseitinNSAxioms p q m) (tseitinVar q m e a) (spOne (ZMod p)))
    have h0 : spMaxDeg (spOne (ZMod p) (n := tseitinVarCount q m)) = 0 := by simp [spOne, spMaxDeg]
    omega
  idem_eq ι x e a := by
    rw [NSAlgComb.evalHom_singleBool, spOne_evalHom, one_mul]
    simp only [spVar_evalHom, sq]
  extendTotal ρ hnd := by
    let ρ' : List (Fin (tseitinGrid m).numE × Fin q) := ρ
    have hnd' : NodupKeys ρ' := hnd
    refine ⟨fun (e : Fin (tseitinGrid m).numE) => (ρ'.lookup e).getD ⟨0, by omega⟩, fun p hp => ?_⟩
    let p' : Fin (tseitinGrid m).numE × Fin q := p
    have hlk := lookup_eq_some_of_mem hnd' (show p' ∈ ρ' from hp)
    change (ρ'.lookup p'.1).getD ⟨0, by omega⟩ = p'.2
    rw [hlk]; rfl
  pathKills ρ s hndρ hsat := by
    let ρ' : List (Fin (tseitinGrid m).numE × Fin q) := ρ
    let s' : Fin (tseitinGrid m).numV := s
    have hres := gridTseitinPathKills (p := p) (q := q) (m := m) hq ρ' s' hndρ hsat
    refine ⟨hres.1, hres.2.1, fun {S} _ ι x => ?_⟩
    rw [← hres.2.2 ι x]
    simp only [spVar_evalHom]
    rfl

/-! ## Section 4: Giant-Component `ZMod p` Pseudorandom Functional & `Ω(m³)` NS Lower Bound -/

private theorem mem_cutEdges_grid {m : Nat} {S : List (Fin (tseitinGrid m).numV)}
    {e : Fin (tseitinGrid m).numE} :
    e ∈ cutEdges (tseitinGrid m) S ↔
      (((tseitinGrid m).endpoints e).1 ∈ S ∧ ((tseitinGrid m).endpoints e).2 ∉ S) ∨
      (((tseitinGrid m).endpoints e).1 ∉ S ∧ ((tseitinGrid m).endpoints e).2 ∈ S) := by
  dsimp only [cutEdges]
  rw [List.mem_filter]
  have h1 : memBool ((tseitinGrid m).endpoints e).1 S = true ↔
      ((tseitinGrid m).endpoints e).1 ∈ S := by
    dsimp only [memBool]
    simp only [List.any_eq_true, decide_eq_true_eq]
    exact ⟨fun ⟨y, hy, heq⟩ => heq ▸ hy, fun h => ⟨_, h, rfl⟩⟩
  have h2 : memBool ((tseitinGrid m).endpoints e).2 S = true ↔
      ((tseitinGrid m).endpoints e).2 ∈ S := by
    dsimp only [memBool]
    simp only [List.any_eq_true, decide_eq_true_eq]
    exact ⟨fun ⟨y, hy, heq⟩ => heq ▸ hy, fun h => ⟨_, h, rfl⟩⟩
  cases hb1 : memBool ((tseitinGrid m).endpoints e).1 S <;>
    cases hb2 : memBool ((tseitinGrid m).endpoints e).2 S
  · have hn1 : ((tseitinGrid m).endpoints e).1 ∉ S := fun h => by
      have := h1.mpr h; rw [hb1] at this; cases this
    have hn2 : ((tseitinGrid m).endpoints e).2 ∉ S := fun h => by
      have := h2.mpr h; rw [hb2] at this; cases this
    simp [List.mem_finRange, hn1, hn2]
  · have hn1 : ((tseitinGrid m).endpoints e).1 ∉ S := fun h => by
      have := h1.mpr h; rw [hb1] at this; cases this
    have hp2 : ((tseitinGrid m).endpoints e).2 ∈ S := h2.mp hb2
    simp [List.mem_finRange, hn1, hp2]
  · have hp1 : ((tseitinGrid m).endpoints e).1 ∈ S := h1.mp hb1
    have hn2 : ((tseitinGrid m).endpoints e).2 ∉ S := fun h => by
      have := h2.mpr h; rw [hb2] at this; cases this
    simp [List.mem_finRange, hp1, hn2]
  · have hp1 : ((tseitinGrid m).endpoints e).1 ∈ S := h1.mp hb1
    have hp2 : ((tseitinGrid m).endpoints e).2 ∈ S := h2.mp hb2
    simp [List.mem_finRange, hp1, hp2]

private def adjWithout (m : Nat) (B : Finset (Fin (tseitinGrid m).numE))
    (u v : Fin (tseitinGrid m).numV) : Bool :=
  decide (∃ e : Fin (tseitinGrid m).numE, e ∉ B ∧
    (((tseitinGrid m).endpoints e).1 = u ∧ ((tseitinGrid m).endpoints e).2 = v ∨
     ((tseitinGrid m).endpoints e).2 = u ∧ ((tseitinGrid m).endpoints e).1 = v))

private theorem adjWithout_symm {m : Nat} {B : Finset (Fin (tseitinGrid m).numE)}
    {u v : Fin (tseitinGrid m).numV} :
    adjWithout m B u v = adjWithout m B v u := by
  dsimp only [adjWithout]
  apply decide_eq_decide.mpr
  constructor <;> rintro ⟨e, heB, (⟨h1, h2⟩ | ⟨h1, h2⟩)⟩
  · exact ⟨e, heB, Or.inr ⟨h2, h1⟩⟩
  · exact ⟨e, heB, Or.inl ⟨h2, h1⟩⟩
  · exact ⟨e, heB, Or.inr ⟨h2, h1⟩⟩
  · exact ⟨e, heB, Or.inl ⟨h2, h1⟩⟩

private def compStep (m : Nat) (B : Finset (Fin (tseitinGrid m).numE))
    (S : Finset (Fin (tseitinGrid m).numV)) : Finset (Fin (tseitinGrid m).numV) :=
  S ∪ Finset.univ.filter fun v => ∃ u ∈ S, adjWithout m B u v = true

private def compOfAux (m : Nat) (B : Finset (Fin (tseitinGrid m).numE))
    (u : Fin (tseitinGrid m).numV) : Nat → Finset (Fin (tseitinGrid m).numV)
  | 0 => {u}
  | k + 1 => compStep m B (compOfAux m B u k)

private def compOf (m : Nat) (B : Finset (Fin (tseitinGrid m).numE))
    (u : Fin (tseitinGrid m).numV) : Finset (Fin (tseitinGrid m).numV) :=
  compOfAux m B u (tseitinGrid m).numV

private theorem compOfAux_subset_succ (m : Nat) (B : Finset (Fin (tseitinGrid m).numE))
    (u : Fin (tseitinGrid m).numV) (k : Nat) :
    compOfAux m B u k ⊆ compOfAux m B u (k + 1) :=
  Finset.subset_union_left

private theorem compOfAux_mono (m : Nat) (B : Finset (Fin (tseitinGrid m).numE))
    (u : Fin (tseitinGrid m).numV) {k₁ k₂ : Nat} (hk : k₁ ≤ k₂) :
    compOfAux m B u k₁ ⊆ compOfAux m B u k₂ := by
  induction hk with
  | refl => exact Finset.Subset.refl _
  | step _ ih => exact Finset.Subset.trans ih (compOfAux_subset_succ m B u _)

private theorem mem_compOfAux_self (m : Nat) (B : Finset (Fin (tseitinGrid m).numE))
    (u : Fin (tseitinGrid m).numV) (k : Nat) : u ∈ compOfAux m B u k :=
  compOfAux_mono m B u (Nat.zero_le k) (Finset.mem_singleton_self u)

private theorem mem_compOf_self (m : Nat) (B : Finset (Fin (tseitinGrid m).numE))
    (u : Fin (tseitinGrid m).numV) : u ∈ compOf m B u :=
  mem_compOfAux_self m B u _

private theorem compStep_mono {m : Nat} {B : Finset (Fin (tseitinGrid m).numE)}
    {S₁ S₂ : Finset (Fin (tseitinGrid m).numV)} (h : S₁ ⊆ S₂) :
    compStep m B S₁ ⊆ compStep m B S₂ := by
  intro v hv
  rcases Finset.mem_union.mp hv with hv1 | hv2
  · exact Finset.mem_union_left _ (h hv1)
  · obtain ⟨u, hu, hadj⟩ := (Finset.mem_filter.mp hv2).2
    exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ v, u, h hu, hadj⟩)

private theorem compOfAux_stable (m : Nat) (B : Finset (Fin (tseitinGrid m).numE))
    (u : Fin (tseitinGrid m).numV) {k : Nat}
    (hstab : compOfAux m B u (k + 1) = compOfAux m B u k) :
    ∀ j, k ≤ j → compOfAux m B u j = compOfAux m B u k := by
  have hadd : ∀ d, compOfAux m B u (k + d) = compOfAux m B u k := by
    intro d
    induction d with
    | zero => rfl
    | succ d ih =>
      calc compOfAux m B u (k + (d + 1)) = compStep m B (compOfAux m B u (k + d)) := rfl
        _ = compStep m B (compOfAux m B u k) := by rw [ih]
        _ = compOfAux m B u k := hstab
  intro j hj
  rw [← Nat.add_sub_of_le hj]
  exact hadd (j - k)

private theorem compStep_compOf_eq (m : Nat) (B : Finset (Fin (tseitinGrid m).numE))
    (u : Fin (tseitinGrid m).numV) :
    compStep m B (compOf m B u) = compOf m B u := by
  by_contra hne
  have hall : ∀ k < (tseitinGrid m).numV, compOfAux m B u (k + 1) ≠ compOfAux m B u k := by
    intro k hk heq
    apply hne
    have heqN := compOfAux_stable m B u heq (tseitinGrid m).numV (Nat.le_of_lt hk)
    have heqS := compOfAux_stable m B u heq ((tseitinGrid m).numV + 1) (by omega)
    dsimp only [compOf]
    exact heqS.trans heqN.symm
  have hcard : ∀ k ≤ (tseitinGrid m).numV, k + 1 ≤ (compOfAux m B u k).card := by
    intro k hk
    induction k with
    | zero => simp [compOfAux]
    | succ k ih =>
      have hklt : k < (tseitinGrid m).numV := by omega
      have hss : compOfAux m B u k ⊂ compOfAux m B u (k + 1) :=
        Finset.ssubset_iff_subset_ne.mpr
          ⟨compOfAux_subset_succ m B u k, (hall k hklt).symm⟩
      have hlt : (compOfAux m B u k).card < (compOfAux m B u (k + 1)).card :=
        Finset.card_lt_card hss
      have ih' := ih (Nat.le_of_lt hklt)
      omega
  have hbig := hcard (tseitinGrid m).numV (le_refl _)
  have hle : (compOfAux m B u (tseitinGrid m).numV).card ≤ (tseitinGrid m).numV := by
    simpa [Fintype.card_fin] using Finset.card_le_univ (compOfAux m B u (tseitinGrid m).numV)
  omega

private theorem compOf_closed {m : Nat} {B : Finset (Fin (tseitinGrid m).numE)}
    {u v w : Fin (tseitinGrid m).numV} (hv : v ∈ compOf m B u)
    (hadj : adjWithout m B v w = true) : w ∈ compOf m B u := by
  rw [← compStep_compOf_eq m B u]
  exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ w, v, hv, hadj⟩)

private theorem compOfAux_symm {m : Nat} {B : Finset (Fin (tseitinGrid m).numE)}
    {u v : Fin (tseitinGrid m).numV} :
    ∀ k, v ∈ compOfAux m B u k → u ∈ compOfAux m B v k := by
  intro k
  induction k generalizing u v with
  | zero =>
    intro h
    simp only [compOfAux, Finset.mem_singleton] at h ⊢
    exact h.symm
  | succ k ih =>
    intro h
    rcases Finset.mem_union.mp h with h1 | h2
    · exact compOfAux_subset_succ m B v k (ih h1)
    · obtain ⟨x, hx, hadj⟩ := (Finset.mem_filter.mp h2).2
      have hux : u ∈ compOfAux m B x k := ih hx
      have hx1 : x ∈ compOfAux m B v 1 := by
        dsimp only [compOfAux, compStep]
        refine Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ x, v,
          Finset.mem_singleton_self v, ?_⟩)
        rwa [adjWithout_symm]
      have hsub : ∀ j, compOfAux m B x j ⊆ compOfAux m B v (j + 1) := by
        intro j
        induction j with
        | zero =>
          intro z hz
          simp only [compOfAux, Finset.mem_singleton] at hz
          exact hz ▸ hx1
        | succ j ihj =>
          exact compStep_mono ihj
      exact hsub k hux

private theorem compOf_eq_of_mem {m : Nat} {B : Finset (Fin (tseitinGrid m).numE)}
    {u v : Fin (tseitinGrid m).numV} (hv : v ∈ compOf m B u) :
    compOf m B v = compOf m B u := by
  have hu : u ∈ compOf m B v := compOfAux_symm (tseitinGrid m).numV hv
  have hsub : ∀ {a b}, b ∈ compOf m B a → compOf m B b ⊆ compOf m B a := by
    intro a b hb z hz
    have haux : ∀ k z, z ∈ compOfAux m B b k → z ∈ compOf m B a := by
      intro k
      induction k with
      | zero =>
        intro z hz0
        simp only [compOfAux, Finset.mem_singleton] at hz0
        exact hz0 ▸ hb
      | succ k ihk =>
        intro z hz1
        rcases Finset.mem_union.mp hz1 with h1 | h2
        · exact ihk z h1
        · obtain ⟨w, hw, hadj⟩ := (Finset.mem_filter.mp h2).2
          exact compOf_closed (ihk w hw) hadj
    exact haux _ z hz
  exact Finset.Subset.antisymm (hsub hv) (hsub hu)

private theorem compOf_antimono {m : Nat} {B₁ B₂ : Finset (Fin (tseitinGrid m).numE)}
    (hB : B₁ ⊆ B₂) (u : Fin (tseitinGrid m).numV) :
    compOf m B₂ u ⊆ compOf m B₁ u := by
  have hadj : ∀ x y, adjWithout m B₂ x y = true → adjWithout m B₁ x y = true := by
    intro x y hxy
    dsimp only [adjWithout] at hxy ⊢
    obtain ⟨e, he, hor⟩ := of_decide_eq_true hxy
    exact decide_eq_true ⟨e, fun h => he (hB h), hor⟩
  have haux : ∀ k, compOfAux m B₂ u k ⊆ compOfAux m B₁ u k := by
    intro k
    induction k with
    | zero => exact Finset.Subset.refl _
    | succ k ih =>
      intro v hv
      rcases Finset.mem_union.mp hv with h1 | h2
      · exact Finset.mem_union_left _ (ih h1)
      · obtain ⟨x, hx, hxadj⟩ := (Finset.mem_filter.mp h2).2
        exact Finset.mem_union_right _
          (Finset.mem_filter.mpr ⟨Finset.mem_univ v, x, ih hx, hadj x v hxadj⟩)
  exact haux _

private theorem cutEdges_closed_le {m : Nat} {B : Finset (Fin (tseitinGrid m).numE)}
    {S : Finset (Fin (tseitinGrid m).numV)}
    (hclosed : ∀ u ∈ S, ∀ v, adjWithout m B u v = true → v ∈ S) :
    (cutEdges (tseitinGrid m) S.toList).length ≤ B.card := by
  have hsub : (cutEdges (tseitinGrid m) S.toList).toFinset ⊆ B := by
    intro e he
    have heL : e ∈ cutEdges (tseitinGrid m) S.toList := List.mem_toFinset.mp he
    rw [mem_cutEdges_grid] at heL
    by_contra heB
    rcases heL with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · have hadj : adjWithout m B ((tseitinGrid m).endpoints e).1 ((tseitinGrid m).endpoints e).2 =
          true := decide_eq_true ⟨e, heB, Or.inl ⟨rfl, rfl⟩⟩
      exact h2 (Finset.mem_toList.mpr (hclosed _ (Finset.mem_toList.mp h1) _ hadj))
    · have hadj : adjWithout m B ((tseitinGrid m).endpoints e).2 ((tseitinGrid m).endpoints e).1 =
          true := decide_eq_true ⟨e, heB, Or.inr ⟨rfl, rfl⟩⟩
      exact h1 (Finset.mem_toList.mpr (hclosed _ (Finset.mem_toList.mp h2) _ hadj))
  have hnd : (cutEdges (tseitinGrid m) S.toList).Nodup := by
    dsimp only [cutEdges]; exact (List.nodup_finRange _).filter _
  rw [← List.toFinset_card_of_nodup hnd]
  exact Finset.card_le_card hsub

private def giantComp (m : Nat) (B : Finset (Fin (tseitinGrid m).numE)) :
    Finset (Fin (tseitinGrid m).numV) :=
  Finset.univ.filter fun v => 2 * (tseitinGrid m).numV / 3 < (compOf m B v).card

private theorem giantComp_nonempty {m : Nat} {B : Finset (Fin (tseitinGrid m).numE)}
    (hB : B.card < (m + 2) ^ 3 / 9) : (giantComp m B).Nonempty := by
  have hge1 : 1 ≤ (m + 2) ^ 3 / 9 := by omega
  have hm3 : 9 ≤ (m + 2) ^ 3 := by omega
  have hm_ge3 : 3 ≤ m + 2 := by
    by_contra hm_lt
    have : m + 2 ≤ 2 := by omega
    have : (m + 2) ^ 3 ≤ 2 ^ 3 := Nat.pow_le_pow_left this 3
    omega
  have hNV : (tseitinGrid m).numV = (m + 2) ^ 4 := rfl
  have hNV_ge : 81 ≤ (m + 2) ^ 4 := by
    have : 3 ^ 4 ≤ (m + 2) ^ 4 := Nat.pow_le_pow_left hm_ge3 4
    omega
  have hexp_bad : ∀ S : Finset (Fin (tseitinGrid m).numV),
      (∀ u ∈ S, ∀ v, adjWithout m B u v = true → v ∈ S) →
      ¬ ((m + 2) ^ 4 / 3 < S.card ∧ S.card ≤ 2 * (m + 2) ^ 4 / 3) := by
    intro S hclosed ⟨hlo, hhi⟩
    let S' : Finset (Fin ((m + 2) ^ 4)) := S
    have hlen : S'.toList.length = S'.card := Finset.length_toList S'
    have hexp := grid4_expansion (m + 2) (by omega) S'.toList S'.nodup_toList
      (hlen ▸ hlo) (hlen ▸ hhi)
    have hcut := cutEdges_closed_le hclosed
    change (m + 2) ^ 3 / 9 ≤ (cutEdges (tseitinGrid m) S.toList).length at hexp
    omega
  by_contra hnoGiant
  have hsmall : ∀ u : Fin (tseitinGrid m).numV, (compOf m B u).card ≤ (m + 2) ^ 4 / 3 := by
    intro u
    by_contra hgt
    have hlo : (m + 2) ^ 4 / 3 < (compOf m B u).card := by omega
    have hhi : (compOf m B u).card ≤ 2 * (m + 2) ^ 4 / 3 := by
      by_contra hgt2
      apply hnoGiant
      refine ⟨u, Finset.mem_filter.mpr ⟨Finset.mem_univ u, ?_⟩⟩
      change 2 * (m + 2) ^ 4 / 3 < (compOf m B u).card
      omega
    exact hexp_bad (compOf m B u) (fun x hx y hadj => compOf_closed hx hadj) ⟨hlo, hhi⟩
  have hfind : ∀ (vs : List (Fin (tseitinGrid m).numV)) (U : Finset (Fin (tseitinGrid m).numV)),
      (∀ u ∈ U, ∀ v, adjWithout m B u v = true → v ∈ U) →
      U.card ≤ (m + 2) ^ 4 / 3 →
      (m + 2) ^ 4 / 3 < (U ∪ vs.toFinset).card →
      ∃ U' : Finset (Fin (tseitinGrid m).numV),
        (∀ u ∈ U', ∀ v, adjWithout m B u v = true → v ∈ U') ∧
        (m + 2) ^ 4 / 3 < U'.card ∧ U'.card ≤ 2 * (m + 2) ^ 4 / 3 := by
    intro vs
    induction vs with
    | nil =>
      intro U _ hU hgt
      simp only [List.toFinset_nil, Finset.union_empty] at hgt
      omega
    | cons v rest ih =>
      intro U hUcl hUle hgt
      let U1 := U ∪ compOf m B v
      have hU1cl : ∀ x ∈ U1, ∀ y, adjWithout m B x y = true → y ∈ U1 := by
        intro x hx y hadj
        rcases Finset.mem_union.mp hx with hx1 | hx2
        · exact Finset.mem_union_left _ (hUcl x hx1 y hadj)
        · exact Finset.mem_union_right _ (compOf_closed hx2 hadj)
      by_cases hU1big : (m + 2) ^ 4 / 3 < U1.card
      · refine ⟨U1, hU1cl, hU1big, ?_⟩
        have hc : U1.card ≤ U.card + (compOf m B v).card := Finset.card_union_le U _
        have hvle := hsmall v
        omega
      · have hU1le : U1.card ≤ (m + 2) ^ 4 / 3 := by omega
        have hsub : U ∪ (v :: rest).toFinset ⊆ U1 ∪ rest.toFinset := by
          intro z hz
          rcases Finset.mem_union.mp hz with hzU | hzvr
          · exact Finset.mem_union_left _ (Finset.mem_union_left _ hzU)
          · simp only [List.toFinset_cons, Finset.mem_insert] at hzvr
            rcases hzvr with rfl | hzr
            · exact Finset.mem_union_left _ (Finset.mem_union_right _ (mem_compOf_self m B z))
            · exact Finset.mem_union_right _ hzr
        have hgt1 : (m + 2) ^ 4 / 3 < (U1 ∪ rest.toFinset).card :=
          lt_of_lt_of_le hgt (Finset.card_le_card hsub)
        exact ih U1 hU1cl hU1le hgt1
  have huniv : (∅ ∪ (List.finRange (tseitinGrid m).numV).toFinset).card = (m + 2) ^ 4 := by
    have heq : (∅ ∪ (List.finRange (tseitinGrid m).numV).toFinset) = Finset.univ := by
      ext v; simp
    rw [heq, Finset.card_univ, Fintype.card_fin, hNV]
  obtain ⟨U', hcl, hlo, hhi⟩ := hfind (List.finRange (tseitinGrid m).numV) ∅
    (fun _ h => False.elim (Finset.notMem_empty _ h)) (by simp) (by rw [huniv]; omega)
  exact hexp_bad U' hcl ⟨hlo, hhi⟩

private theorem giantComp_mem_compOf {m : Nat} {B : Finset (Fin (tseitinGrid m).numE)}
    {u v : Fin (tseitinGrid m).numV} (hu : u ∈ giantComp m B) (hv : v ∈ giantComp m B) :
    v ∈ compOf m B u := by
  have huCard := (Finset.mem_filter.mp hu).2
  have hvCard := (Finset.mem_filter.mp hv).2
  have hinter : (compOf m B u ∩ compOf m B v).Nonempty := by
    by_contra hdisj
    have hdisj' : Disjoint (compOf m B u) (compOf m B v) :=
      Finset.disjoint_iff_inter_eq_empty.mpr (Finset.not_nonempty_iff_eq_empty.mp hdisj)
    have hunion : (compOf m B u ∪ compOf m B v).card =
        (compOf m B u).card + (compOf m B v).card := Finset.card_union_of_disjoint hdisj'
    have hle : (compOf m B u ∪ compOf m B v).card ≤ (tseitinGrid m).numV := by
      simpa [Fintype.card_fin] using Finset.card_le_univ (compOf m B u ∪ compOf m B v)
    omega
  obtain ⟨w, hw⟩ := hinter
  obtain ⟨hwu, hwv⟩ := Finset.mem_inter.mp hw
  have h1 := compOf_eq_of_mem hwu
  have h2 := compOf_eq_of_mem hwv
  rw [← h1, h2]
  exact mem_compOf_self m B v

private theorem giantComp_antimono {m : Nat} {B₁ B₂ : Finset (Fin (tseitinGrid m).numE)}
    (hB : B₁ ⊆ B₂) : giantComp m B₂ ⊆ giantComp m B₁ := by
  intro v hv
  have hvCard := (Finset.mem_filter.mp hv).2
  refine Finset.mem_filter.mpr ⟨Finset.mem_univ v, ?_⟩
  exact lt_of_lt_of_le hvCard (Finset.card_le_card (compOf_antimono hB v))

private def zmodShift (q : Nat) (hq : 0 < q) (a : Fin q) (δ : ZMod q) : Fin q :=
  letI : NeZero q := ⟨Nat.ne_of_gt hq⟩
  ⟨(((a.val : Nat) : ZMod q) + δ).val, ZMod.val_lt _⟩

private theorem zmodShift_zero (q : Nat) (hq : 0 < q) (a : Fin q) :
    zmodShift q hq a 0 = a := by
  have : NeZero q := ⟨Nat.ne_of_gt hq⟩
  apply Fin.ext
  dsimp only [zmodShift]
  rw [add_zero, ZMod.val_natCast_of_lt a.isLt]

private theorem zmodShift_add (q : Nat) (hq : 0 < q) (a : Fin q) (δ₁ δ₂ : ZMod q) :
    zmodShift q hq (zmodShift q hq a δ₁) δ₂ = zmodShift q hq a (δ₁ + δ₂) := by
  have : NeZero q := ⟨Nat.ne_of_gt hq⟩
  apply Fin.ext
  dsimp only [zmodShift]
  rw [ZMod.natCast_zmod_val, add_assoc]

private theorem zmodShift_cast (q : Nat) (hq : 0 < q) (a : Fin q) (δ : ZMod q) :
    (((zmodShift q hq a δ).val : Nat) : ZMod q) = ((a.val : Nat) : ZMod q) + δ := by
  have : NeZero q := ⟨Nat.ne_of_gt hq⟩
  dsimp only [zmodShift]
  exact ZMod.natCast_zmod_val _

private theorem gridTseitinVertexSum_update (q m : Nat) (hq : 0 < q)
    (x : Fin (tseitinGrid m).numE → Fin q) (e : Fin (tseitinGrid m).numE) (δ : ZMod q)
    (v : Fin (tseitinGrid m).numV) :
    gridTseitinVertexSum q m (Function.update x e (zmodShift q hq (x e) δ)) v =
      gridTseitinVertexSum q m x v + gridTseitinEdgeSign q (tseitinGrid m) v e * δ := by
  have hv_sum : ∀ y : Fin (tseitinGrid m).numE → Fin q, gridTseitinVertexSum q m y v =
      ∑ e' : Fin (tseitinGrid m).numE,
        gridTseitinEdgeSign q (tseitinGrid m) v e' * ((y e').val : ZMod q) := by
    intro y
    dsimp only [gridTseitinVertexSum, incEdges]
    rw [list_sum_filter_ite_zmod, ← Fin.sum_univ_def]
    refine Finset.sum_congr rfl fun e' _ => ?_
    dsimp only [gridTseitinEdgeSign]
    by_cases h1 : ((tseitinGrid m).endpoints e').1 = v <;>
      by_cases h2 : ((tseitinGrid m).endpoints e').2 = v <;>
      simp [h1, h2]
  rw [hv_sum, hv_sum]
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ e)]
  rw [← Finset.add_sum_erase Finset.univ
    (fun e' => gridTseitinEdgeSign q (tseitinGrid m) v e' * ((x e').val : ZMod q))
    (Finset.mem_univ e)]
  have hrest : ∑ e' ∈ Finset.univ.erase e,
      gridTseitinEdgeSign q (tseitinGrid m) v e' *
        (((Function.update x e (zmodShift q hq (x e) δ) e').val : Nat) : ZMod q) =
      ∑ e' ∈ Finset.univ.erase e,
        gridTseitinEdgeSign q (tseitinGrid m) v e' * ((x e').val : ZMod q) := by
    refine Finset.sum_congr rfl fun e' he' => ?_
    rw [Function.update_of_ne (Finset.ne_of_mem_erase he')]
  rw [hrest, Function.update_self, zmodShift_cast]
  ring

private def validOutside (q m : Nat) (r : Fin (tseitinGrid m).numV)
    (x : Fin (tseitinGrid m).numE → Fin q) : Prop :=
  ∀ v : Fin (tseitinGrid m).numV, v ≠ r → gridTseitinVertexSum q m x v = gridTseitinCharge q m v

private theorem validOutside_root_val {q m : Nat} (hq : 2 ≤ q)
    {r : Fin (tseitinGrid m).numV} {x : Fin (tseitinGrid m).numE → Fin q}
    (hx : validOutside q m r x) :
    gridTseitinVertexSum q m x r = gridTseitinCharge q m r + 1 := by
  have h0 := gridTseitinSum_all_zero q m x
  have h1 := gridTseitinCharge_total (m := m) hq
  rw [← Fin.sum_univ_def, ← Finset.add_sum_erase _ _ (Finset.mem_univ r)] at h0 h1
  have hrest : ∑ v ∈ Finset.univ.erase r, gridTseitinVertexSum q m x v =
      ∑ v ∈ Finset.univ.erase r, gridTseitinCharge q m v :=
    Finset.sum_congr rfl fun v hv => hx v (Finset.ne_of_mem_erase hv)
  rw [hrest] at h0
  calc gridTseitinVertexSum q m x r
      = (gridTseitinVertexSum q m x r + ∑ v ∈ Finset.univ.erase r, gridTseitinCharge q m v) -
        ∑ v ∈ Finset.univ.erase r, gridTseitinCharge q m v := by ring
    _ = 0 - ∑ v ∈ Finset.univ.erase r, gridTseitinCharge q m v := by rw [h0]
    _ = -(∑ v ∈ Finset.univ.erase r, gridTseitinCharge q m v) := by ring
    _ = gridTseitinCharge q m r + 1 := by
      have : gridTseitinCharge q m r + ∑ v ∈ Finset.univ.erase r, gridTseitinCharge q m v = -1 := h1
      calc -(∑ v ∈ Finset.univ.erase r, gridTseitinCharge q m v)
          = gridTseitinCharge q m r -
            (gridTseitinCharge q m r + ∑ v ∈ Finset.univ.erase r, gridTseitinCharge q m v) := by ring
        _ = gridTseitinCharge q m r - (-1) := by rw [this]
        _ = gridTseitinCharge q m r + 1 := by ring

private noncomputable def solCountWithRoot (q m : Nat)
    (B : Finset (Fin (tseitinGrid m).numE)) (α : Fin (tseitinGrid m).numE → Fin q)
    (r : Fin (tseitinGrid m).numV) : Nat := by
  classical
  exact (Finset.univ.filter fun x : Fin (tseitinGrid m).numE → Fin q =>
    (∀ e ∈ B, x e = α e) ∧ validOutside q m r x).card

private theorem solCountWithRoot_adj {q m : Nat} (hq : 2 ≤ q)
    (B : Finset (Fin (tseitinGrid m).numE)) (α : Fin (tseitinGrid m).numE → Fin q)
    {u w : Fin (tseitinGrid m).numV} (hadj : adjWithout m B u w = true) :
    solCountWithRoot q m B α u = solCountWithRoot q m B α w := by
  classical
  dsimp only [adjWithout] at hadj
  obtain ⟨e, heB, hor⟩ := of_decide_eq_true hadj
  have hqpos : 0 < q := by omega
  have hns := (tseitinGrid m).no_self_loop e
  have hne_uw : u ≠ w := by
    rcases hor with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · intro h; apply hns; rw [h1, h2, h]
    · intro h; apply hns; rw [h2, h1, h]
  let δ_fwd : ZMod q := if ((tseitinGrid m).endpoints e).1 = u then -1 else 1
  have hedge : ∀ (x : Fin (tseitinGrid m).numE → Fin q) (v : Fin (tseitinGrid m).numV),
      gridTseitinEdgeSign q (tseitinGrid m) v e * δ_fwd =
        if v = u then -1 else if v = w then 1 else 0 := by
    intro _ v
    rcases hor with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · have hδ : δ_fwd = -1 := by simp [δ_fwd, h1]
      rw [hδ]
      dsimp only [gridTseitinEdgeSign]
      by_cases hvu : v = u
      · subst hvu; simp [h1]
      · by_cases hvw : v = w
        · subst hvw
          have hne1 : ((tseitinGrid m).endpoints e).1 ≠ v := by rw [← h2]; exact hns
          simp [hne1, h2, hvu]
        · have hv1 : ((tseitinGrid m).endpoints e).1 ≠ v := by rw [h1]; exact Ne.symm hvu
          have hv2 : ((tseitinGrid m).endpoints e).2 ≠ v := by rw [h2]; exact Ne.symm hvw
          simp [hv1, hv2, hvu, hvw]
    · have hne : ((tseitinGrid m).endpoints e).1 ≠ u := fun h => hns (h.trans h1.symm)
      have hδ : δ_fwd = 1 := by simp [δ_fwd, hne]
      rw [hδ, mul_one]
      dsimp only [gridTseitinEdgeSign]
      by_cases hvu : v = u
      · subst hvu
        have hv1 : ((tseitinGrid m).endpoints e).1 ≠ v := by rw [← h1]; exact hns
        simp [hv1, h1]
      · by_cases hvw : v = w
        · subst hvw; simp [h2, hvu]
        · have hv1 : ((tseitinGrid m).endpoints e).1 ≠ v := by rw [h2]; exact Ne.symm hvw
          have hv2 : ((tseitinGrid m).endpoints e).2 ≠ v := by rw [h1]; exact Ne.symm hvu
          simp [hv1, hv2, hvu, hvw]
  let fwd : (Fin (tseitinGrid m).numE → Fin q) → (Fin (tseitinGrid m).numE → Fin q) :=
    fun x => Function.update x e (zmodShift q hqpos (x e) δ_fwd)
  let bwd : (Fin (tseitinGrid m).numE → Fin q) → (Fin (tseitinGrid m).numE → Fin q) :=
    fun x => Function.update x e (zmodShift q hqpos (x e) (-δ_fwd))
  have hfb : ∀ x, bwd (fwd x) = x := fun x => by
    dsimp only [fwd, bwd]
    rw [Function.update_idem, Function.update_self, zmodShift_add, add_neg_cancel,
      zmodShift_zero, Function.update_eq_self]
  have hbf : ∀ x, fwd (bwd x) = x := fun x => by
    dsimp only [fwd, bwd]
    rw [Function.update_idem, Function.update_self, zmodShift_add, neg_add_cancel,
      zmodShift_zero, Function.update_eq_self]
  have hmaps_fwd : ∀ x, ((∀ e' ∈ B, x e' = α e') ∧ validOutside q m u x) →
      (∀ e' ∈ B, fwd x e' = α e') ∧ validOutside q m w (fwd x) := by
    rintro x ⟨hB', hvx⟩
    refine ⟨fun e' he' => ?_, fun v hvw => ?_⟩
    · have hnee : e' ≠ e := fun h => heB (h ▸ he')
      dsimp only [fwd]; rw [Function.update_of_ne hnee]; exact hB' e' he'
    · dsimp only [fwd]
      rw [gridTseitinVertexSum_update q m hqpos x e δ_fwd v, hedge x v]
      by_cases hvu : v = u
      · subst hvu
        simp only [↓reduceIte, validOutside_root_val hq hvx]
        ring
      · simp only [hvu, hvw, ↓reduceIte, add_zero]
        exact hvx v hvu
  have hmaps_bwd : ∀ x, ((∀ e' ∈ B, x e' = α e') ∧ validOutside q m w x) →
      (∀ e' ∈ B, bwd x e' = α e') ∧ validOutside q m u (bwd x) := by
    rintro x ⟨hB', hvx⟩
    refine ⟨fun e' he' => ?_, fun v hvu => ?_⟩
    · have hnee : e' ≠ e := fun h => heB (h ▸ he')
      dsimp only [bwd]; rw [Function.update_of_ne hnee]; exact hB' e' he'
    · dsimp only [bwd]
      rw [gridTseitinVertexSum_update q m hqpos x e (-δ_fwd) v, mul_neg, hedge x v]
      by_cases hvw : v = w
      · simp only [hvw, Ne.symm hne_uw, ↓reduceIte, validOutside_root_val hq hvx]
        ring
      · simp only [hvu, hvw, ↓reduceIte, neg_zero, add_zero]
        exact hvx v hvw
  dsimp only [solCountWithRoot]
  refine Finset.card_bij (fun x _ => fwd x) ?_ ?_ ?_
  · intro x hx
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
    convert hmaps_fwd x hx
  · intro x₁ _ x₂ _ heq
    have := congrArg bwd heq
    simpa only [hfb] using this
  · intro y hy
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy
    refine ⟨bwd y, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, hbf y⟩
    convert hmaps_bwd y hy

private theorem solCountWithRoot_eq_of_mem_compOf {q m : Nat} (hq : 2 ≤ q)
    (B : Finset (Fin (tseitinGrid m).numE)) (α : Fin (tseitinGrid m).numE → Fin q)
    {u v : Fin (tseitinGrid m).numV} (hv : v ∈ compOf m B u) :
    solCountWithRoot q m B α u = solCountWithRoot q m B α v := by
  have haux : ∀ k, ∀ z ∈ compOfAux m B u k, solCountWithRoot q m B α u = solCountWithRoot q m B α z := by
    intro k
    induction k with
    | zero =>
      intro z hz
      simp only [compOfAux, Finset.mem_singleton] at hz
      subst hz; rfl
    | succ k ih =>
      intro z hz
      rcases Finset.mem_union.mp hz with h1 | h2
      · exact ih z h1
      · obtain ⟨w, hw, hadj⟩ := (Finset.mem_filter.mp h2).2
        exact (ih w hw).trans (solCountWithRoot_adj hq B α hadj)
  exact haux _ v hv

private theorem solCountWithRoot_partition {q m : Nat}
    (B : Finset (Fin (tseitinGrid m).numE)) (α : Fin (tseitinGrid m).numE → Fin q)
    (r : Fin (tseitinGrid m).numV) {e : Fin (tseitinGrid m).numE} (heB : e ∉ B) :
    solCountWithRoot q m B α r =
      ∑ c : Fin q, solCountWithRoot q m (insert e B) (Function.update α e c) r := by
  classical
  dsimp only [solCountWithRoot]
  have hbi : (Finset.univ.filter fun x : Fin (tseitinGrid m).numE → Fin q =>
        (∀ e' ∈ B, x e' = α e') ∧ validOutside q m r x) =
      Finset.univ.biUnion (fun c : Fin q =>
        Finset.univ.filter fun x : Fin (tseitinGrid m).numE → Fin q =>
          (∀ e' ∈ insert e B, x e' = Function.update α e c e') ∧ validOutside q m r x) := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion]
    constructor
    · rintro ⟨hB, hr⟩
      refine ⟨x e, fun e' he' => ?_, hr⟩
      rcases Finset.mem_insert.mp he' with rfl | he'B
      · simp
      · have hne : e' ≠ e := fun h => heB (h ▸ he'B)
        simp [hne, hB e' he'B]
    · rintro ⟨c, hB, hr⟩
      refine ⟨fun e' he' => ?_, hr⟩
      have hne : e' ≠ e := fun h => heB (h ▸ he')
      have h1 := hB e' (Finset.mem_insert_of_mem he')
      simpa only [Function.update_of_ne hne] using h1
  have hdisj : Set.PairwiseDisjoint (Finset.univ : Finset (Fin q))
      (fun c : Fin q => Finset.univ.filter fun x : Fin (tseitinGrid m).numE → Fin q =>
        (∀ e' ∈ insert e B, x e' = Function.update α e c e') ∧ validOutside q m r x) := by
    intro c₁ _ c₂ _ hne
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro x hx₁ hx₂
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx₁ hx₂
    have h1 := hx₁.1 e (Finset.mem_insert_self _ _)
    have h2 := hx₂.1 e (Finset.mem_insert_self _ _)
    simp only [Function.update_self] at h1 h2
    exact hne (h1.symm.trans h2)
  convert congrArg Finset.card hbi |>.trans (Finset.card_biUnion hdisj) using 2

private theorem div_mul_add_lt' {a b k : Nat} (hb : b < k) : (a * k + b) / k = a := by
  have hk : 0 < k := Nat.lt_of_le_of_lt (Nat.zero_le b) hb
  rw [Nat.add_comm, Nat.mul_comm, Nat.add_mul_div_left _ _ hk, Nat.div_eq_of_lt hb, Nat.zero_add]

private theorem mod_mul_add_lt' {a b k : Nat} (hb : b < k) : (a * k + b) % k = b := by
  rw [Nat.add_comm, Nat.mul_comm, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hb]

private theorem vOfCoords_vCoords' (N : Nat) (hN : 0 < N) (v : Fin (N ^ 4)) :
    vOfCoords N (vCoord0 N hN v) (vCoord1 N hN v) (vCoord2 N hN v) (vCoord3 N hN v) = v := by
  apply Fin.ext
  dsimp only [vOfCoords, vCoord0, vCoord1, vCoord2, vCoord3]
  have h1 : v.val / N * N + v.val % N = v.val := by rw [Nat.mul_comm, Nat.div_add_mod]
  have h2 : (v.val / N / N) * N + (v.val / N) % N = v.val / N := by rw [Nat.mul_comm, Nat.div_add_mod]
  have h3 : v.val / (N * N) / N * N + v.val / (N * N) % N = v.val / (N * N) := by
    rw [Nat.mul_comm, Nat.div_add_mod]
  rw [Nat.div_div_eq_div_mul] at h2 h3
  rw [h3, h2, h1]

private theorem vCoords_vOfCoords' (N : Nat) (hN : 0 < N) (c0 c1 c2 c3 : Fin N) :
    vCoord0 N hN (vOfCoords N c0 c1 c2 c3) = c0 ∧
    vCoord1 N hN (vOfCoords N c0 c1 c2 c3) = c1 ∧
    vCoord2 N hN (vOfCoords N c0 c1 c2 c3) = c2 ∧
    vCoord3 N hN (vOfCoords N c0 c1 c2 c3) = c3 := by
  have h1 : c1.val < N := c1.isLt; have h2 : c2.val < N := c2.isLt; have h3 : c3.val < N := c3.isLt
  have hN2 : c1.val * N + c2.val < N * N := by
    calc c1.val * N + c2.val < c1.val * N + N := Nat.add_lt_add_left h2 _
      _ = (c1.val + 1) * N := by ring
      _ ≤ N * N := Nat.mul_le_mul_right N h1
  have hN3 : (c1.val * N + c2.val) * N + c3.val < N * N * N := by
    calc (c1.val * N + c2.val) * N + c3.val < (c1.val * N + c2.val) * N + N := Nat.add_lt_add_left h3 _
      _ = (c1.val * N + c2.val + 1) * N := by ring
      _ ≤ (N * N) * N := Nat.mul_le_mul_right N hN2
  have hval : (vOfCoords N c0 c1 c2 c3).val = ((c0.val * N + c1.val) * N + c2.val) * N + c3.val := rfl
  have hq3 : (vOfCoords N c0 c1 c2 c3).val / N = (c0.val * N + c1.val) * N + c2.val := by
    rw [hval, div_mul_add_lt' h3]
  have hr3 : (vOfCoords N c0 c1 c2 c3).val % N = c3.val := by
    rw [hval, mod_mul_add_lt' h3]
  have hq2 : (vOfCoords N c0 c1 c2 c3).val / (N * N) = c0.val * N + c1.val := by
    rw [← Nat.div_div_eq_div_mul, hq3, div_mul_add_lt' h2]
  have hq1 : (vOfCoords N c0 c1 c2 c3).val / (N * N * N) = c0.val := by
    rw [← Nat.div_div_eq_div_mul, hq2, div_mul_add_lt' h1]
  have hr1 : ((vOfCoords N c0 c1 c2 c3).val / (N * N)) % N = c1.val := by
    rw [hq2, mod_mul_add_lt' h1]
  have hr2 : ((vOfCoords N c0 c1 c2 c3).val / N) % N = c2.val := by
    rw [hq3, mod_mul_add_lt' h2]
  exact ⟨Fin.ext (by dsimp only [vCoord0]; exact hq1),
    Fin.ext (by dsimp only [vCoord1]; exact hr1),
    Fin.ext (by dsimp only [vCoord2]; exact hr2),
    Fin.ext (by dsimp only [vCoord3]; exact hr3)⟩

private theorem eDecode_eOfCoords' {N : Nat} (hN : 2 ≤ N) (a : Fin 4) (i0 i1 i2 : Fin N)
    (p : Fin (N - 1)) :
    eAxis N hN (eOfCoords N a i0 i1 i2 p) = a ∧
    eI0 N hN (eOfCoords N a i0 i1 i2 p) = i0 ∧
    eI1 N hN (eOfCoords N a i0 i1 i2 p) = i1 ∧
    eI2 N hN (eOfCoords N a i0 i1 i2 p) = i2 ∧
    ePos N hN (eOfCoords N a i0 i1 i2 p) = p := by
  have hp := p.isLt; have h2 := i2.isLt; have h1 := i1.isLt; have h0 := i0.isLt
  have hv : (eOfCoords N a i0 i1 i2 p).val =
      (((a.val * N + i0.val) * N + i1.val) * N + i2.val) * (N - 1) + p.val := rfl
  have hd_p : (eOfCoords N a i0 i1 i2 p).val / (N - 1) =
      ((a.val * N + i0.val) * N + i1.val) * N + i2.val := by rw [hv, div_mul_add_lt' hp]
  have hm_p : (eOfCoords N a i0 i1 i2 p).val % (N - 1) = p.val := by rw [hv, mod_mul_add_lt' hp]
  have hd_2 : (eOfCoords N a i0 i1 i2 p).val / (N * (N - 1)) =
      (a.val * N + i0.val) * N + i1.val := by
    rw [Nat.mul_comm N (N - 1), ← Nat.div_div_eq_div_mul, hd_p, div_mul_add_lt' h2]
  have hd_1 : (eOfCoords N a i0 i1 i2 p).val / (N * (N * (N - 1))) = a.val * N + i0.val := by
    rw [Nat.mul_comm N (N * (N - 1)), ← Nat.div_div_eq_div_mul, hd_2, div_mul_add_lt' h1]
  have hd_0 : (eOfCoords N a i0 i1 i2 p).val / (N * (N * (N * (N - 1)))) = a.val := by
    rw [Nat.mul_comm N (N * (N * (N - 1))), ← Nat.div_div_eq_div_mul, hd_1, div_mul_add_lt' h0]
  have hm_2 : ((eOfCoords N a i0 i1 i2 p).val / (N - 1)) % N = i2.val := by
    rw [hd_p, mod_mul_add_lt' h2]
  have hm_1 : ((eOfCoords N a i0 i1 i2 p).val / (N * (N - 1))) % N = i1.val := by
    rw [hd_2, mod_mul_add_lt' h1]
  have hm_0 : ((eOfCoords N a i0 i1 i2 p).val / (N * (N * (N - 1)))) % N = i0.val := by
    rw [hd_1, mod_mul_add_lt' h0]
  exact ⟨Fin.ext (by dsimp only [eAxis]; exact hd_0),
    Fin.ext (by dsimp only [eI0]; exact hm_0),
    Fin.ext (by dsimp only [eI1]; exact hm_1),
    Fin.ext (by dsimp only [eI2]; exact hm_2),
    Fin.ext (by dsimp only [ePos]; exact hm_p)⟩

private theorem tseitinGrid_endpoints_eOfCoords {m : Nat} (a : Fin 4)
    (i0 i1 i2 : Fin (m + 2)) (p : Fin (m + 2 - 1)) :
    (tseitinGrid m).endpoints (eOfCoords (m + 2) a i0 i1 i2 p) =
      let p0 : Fin (m + 2) := ⟨p.val, by omega⟩
      let p1 : Fin (m + 2) := ⟨p.val + 1, by omega⟩
      match a.val with
      | 0 => (vOfCoords (m + 2) p0 i0 i1 i2, vOfCoords (m + 2) p1 i0 i1 i2)
      | 1 => (vOfCoords (m + 2) i0 p0 i1 i2, vOfCoords (m + 2) i0 p1 i1 i2)
      | 2 => (vOfCoords (m + 2) i0 i1 p0 i2, vOfCoords (m + 2) i0 i1 p1 i2)
      | _ => (vOfCoords (m + 2) i0 i1 i2 p0, vOfCoords (m + 2) i0 i1 i2 p1) := by
  dsimp only [tseitinGrid, grid4Graph, grid4Endpoints]
  obtain ⟨ha, h0, h1, h2, hp⟩ := eDecode_eOfCoords' (by omega : 2 ≤ m + 2) a i0 i1 i2 p
  have hpv : (ePos (m + 2) (by omega) (eOfCoords (m + 2) a i0 i1 i2 p)).val = p.val :=
    congrArg Fin.val hp
  simp only [ha, h0, h1, h2, hpv]
  rfl

private def vCoordSum (m : Nat) (v : Fin (tseitinGrid m).numV) : Nat :=
  let hN : 0 < m + 2 := by omega
  (vCoord0 (m + 2) hN v).val + (vCoord1 (m + 2) hN v).val +
    (vCoord2 (m + 2) hN v).val + (vCoord3 (m + 2) hN v).val

private theorem vCoordSum_pos_of_ne_zero {m : Nat} {v : Fin (tseitinGrid m).numV} (hv : v.val ≠ 0) :
    1 ≤ vCoordSum m v := by
  have hN : 0 < m + 2 := by omega
  have hvc := vOfCoords_vCoords' (m + 2) hN v
  dsimp only [vCoordSum]
  by_contra h0
  have hz0 : (vCoord0 (m + 2) hN v).val = 0 := by omega
  have hz1 : (vCoord1 (m + 2) hN v).val = 0 := by omega
  have hz2 : (vCoord2 (m + 2) hN v).val = 0 := by omega
  have hz3 : (vCoord3 (m + 2) hN v).val = 0 := by omega
  have hvv : v.val = 0 := by
    have := congrArg Fin.val hvc
    dsimp only [vOfCoords] at this
    rw [hz0, hz1, hz2, hz3] at this
    simpa using this.symm
  exact hv hvv

private theorem vCoordSum_le {m : Nat} (v : Fin (tseitinGrid m).numV) :
    vCoordSum m v ≤ 4 * (m + 2) := by
  have hN : 0 < m + 2 := by omega
  have h0 := (vCoord0 (m + 2) hN v).isLt
  have h1 := (vCoord1 (m + 2) hN v).isLt
  have h2 := (vCoord2 (m + 2) hN v).isLt
  have h3 := (vCoord3 (m + 2) hN v).isLt
  dsimp only [vCoordSum]
  omega

private theorem vCoordSum_vOfCoords {m : Nat} (c0 c1 c2 c3 : Fin (m + 2)) :
    vCoordSum m (vOfCoords (m + 2) c0 c1 c2 c3) = c0.val + c1.val + c2.val + c3.val := by
  have hN : 0 < m + 2 := by omega
  obtain ⟨h0, h1, h2, h3⟩ := vCoords_vOfCoords' (m + 2) hN c0 c1 c2 c3
  dsimp only [vCoordSum]
  rw [h0, h1, h2, h3]

private theorem vCoordSum_endpoints {m : Nat} (e : Fin (tseitinGrid m).numE) :
    vCoordSum m ((tseitinGrid m).endpoints e).1 + 1 = vCoordSum m ((tseitinGrid m).endpoints e).2 := by
  dsimp only [tseitinGrid, grid4Graph, grid4Endpoints]
  rcases ha : (eAxis (m + 2) (by omega) e).val with _ | _ | _ | k
  · simp only [vCoordSum_vOfCoords]; omega
  · simp only [vCoordSum_vOfCoords]; omega
  · simp only [vCoordSum_vOfCoords]; omega
  · have hlt := (eAxis (m + 2) (by omega) e).isLt
    have hk : k = 0 := by omega
    subst hk
    simp only [vCoordSum_vOfCoords]; omega

private def parentEdge (m : Nat) (v : Fin (tseitinGrid m).numV) : Fin (tseitinGrid m).numE :=
  let hN : 0 < m + 2 := by omega
  let c0 := vCoord0 (m + 2) hN v
  let c1 := vCoord1 (m + 2) hN v
  let c2 := vCoord2 (m + 2) hN v
  let c3 := vCoord3 (m + 2) hN v
  if h0 : 0 < c0.val then
    eOfCoords (m + 2) 0 c1 c2 c3 ⟨c0.val - 1, by have := c0.isLt; omega⟩
  else if h1 : 0 < c1.val then
    eOfCoords (m + 2) 1 c0 c2 c3 ⟨c1.val - 1, by have := c1.isLt; omega⟩
  else if h2 : 0 < c2.val then
    eOfCoords (m + 2) 2 c0 c1 c3 ⟨c2.val - 1, by have := c2.isLt; omega⟩
  else if h3 : 0 < c3.val then
    eOfCoords (m + 2) 3 c0 c1 c2 ⟨c3.val - 1, by have := c3.isLt; omega⟩
  else
    eOfCoords (m + 2) 0 0 0 0 ⟨0, by omega⟩

private theorem parentEdge_snd {m : Nat} {v : Fin (tseitinGrid m).numV} (hv : v.val ≠ 0) :
    ((tseitinGrid m).endpoints (parentEdge m v)).2 = v := by
  have hN : 0 < m + 2 := by omega
  have hpos := vCoordSum_pos_of_ne_zero hv
  have hvc := vOfCoords_vCoords' (m + 2) hN v
  dsimp only [parentEdge]
  by_cases h0 : 0 < (vCoord0 (m + 2) hN v).val
  · simp only [h0, ↓reduceDIte, tseitinGrid_endpoints_eOfCoords]
    exact (congrArg (vOfCoords (m + 2) · _ _ _) (Fin.ext (by dsimp; omega))).trans hvc
  · simp only [h0, ↓reduceDIte]
    by_cases h1 : 0 < (vCoord1 (m + 2) hN v).val
    · simp only [h1, ↓reduceDIte, tseitinGrid_endpoints_eOfCoords]
      exact (congrArg (vOfCoords (m + 2) _ · _ _) (Fin.ext (by dsimp; omega))).trans hvc
    · simp only [h1, ↓reduceDIte]
      by_cases h2 : 0 < (vCoord2 (m + 2) hN v).val
      · simp only [h2, ↓reduceDIte, tseitinGrid_endpoints_eOfCoords]
        exact (congrArg (vOfCoords (m + 2) _ _ · _) (Fin.ext (by dsimp; omega))).trans hvc
      · simp only [h2, ↓reduceDIte]
        have h3 : 0 < (vCoord3 (m + 2) hN v).val := by dsimp only [vCoordSum] at hpos; omega
        simp only [h3, ↓reduceDIte, tseitinGrid_endpoints_eOfCoords]
        exact (congrArg (vOfCoords (m + 2) _ _ _ ·) (Fin.ext (by dsimp; omega))).trans hvc

private def isTreeEdge (m : Nat) (e : Fin (tseitinGrid m).numE) : Bool :=
  decide (((tseitinGrid m).endpoints e).2.val ≠ 0 ∧
    parentEdge m ((tseitinGrid m).endpoints e).2 = e)

private theorem isTreeEdge_parentEdge {m : Nat} {v : Fin (tseitinGrid m).numV} (hv : v.val ≠ 0) :
    isTreeEdge m (parentEdge m v) = true := by
  dsimp only [isTreeEdge]
  rw [parentEdge_snd hv]
  exact decide_eq_true ⟨hv, rfl⟩

private theorem incEdges_other_treeEdge_lvl {m : Nat} {v : Fin (tseitinGrid m).numV}
    {e : Fin (tseitinGrid m).numE} (he : e ∈ incEdges (tseitinGrid m) v)
    (ht : isTreeEdge m e = true) (hne : e ≠ parentEdge m v) :
    vCoordSum m ((tseitinGrid m).endpoints e).2 = vCoordSum m v + 1 := by
  have heq : parentEdge m ((tseitinGrid m).endpoints e).2 = e := (of_decide_eq_true ht).2
  have h12 : ((tseitinGrid m).endpoints e).1 = v ∨ ((tseitinGrid m).endpoints e).2 = v := by
    dsimp only [incEdges] at he
    have hmem := of_decide_eq_true (List.mem_filter.mp he).2
    simp only [Bool.or_eq_true, decide_eq_true_eq] at hmem
    exact hmem
  rcases h12 with h1 | h2
  · rw [← h1]; exact (vCoordSum_endpoints e).symm
  · exfalso; apply hne; rw [← heq, h2]

private def levelStep (q m : Nat) (hq : 0 < q) (lvl : Nat)
    (x : Fin (tseitinGrid m).numE → Fin q) : Fin (tseitinGrid m).numE → Fin q :=
  fun e =>
    let w := ((tseitinGrid m).endpoints e).2
    if isTreeEdge m e && decide (vCoordSum m w = lvl) then
      zmodShift q hq (x e) (gridTseitinVertexSum q m x w - gridTseitinCharge q m w)
    else x e

private theorem levelStep_non_tree {q m : Nat} (hq : 0 < q) (lvl : Nat)
    (x : Fin (tseitinGrid m).numE → Fin q) {e : Fin (tseitinGrid m).numE}
    (ht : isTreeEdge m e = false) :
    levelStep q m hq lvl x e = x e := by
  simp [levelStep, ht]

private theorem levelStep_ne_lvl {q m : Nat} (hq : 0 < q) (lvl : Nat)
    (x : Fin (tseitinGrid m).numE → Fin q) {e : Fin (tseitinGrid m).numE}
    (hne : vCoordSum m ((tseitinGrid m).endpoints e).2 ≠ lvl) :
    levelStep q m hq lvl x e = x e := by
  simp [levelStep, hne]

private theorem levelStep_gt_unchanged {q m : Nat} (hq : 0 < q) (lvl : Nat)
    (x : Fin (tseitinGrid m).numE → Fin q) {v : Fin (tseitinGrid m).numV}
    (hv : v.val ≠ 0) (hgt : lvl < vCoordSum m v) :
    ∀ e ∈ incEdges (tseitinGrid m) v, levelStep q m hq lvl x e = x e := by
  intro e he
  cases ht : isTreeEdge m e
  · exact levelStep_non_tree hq lvl x ht
  · by_cases hp : e = parentEdge m v
    · subst hp
      rw [levelStep_ne_lvl hq lvl x (by rw [parentEdge_snd hv]; omega)]
    · have hl := incEdges_other_treeEdge_lvl he ht hp
      exact levelStep_ne_lvl hq lvl x (by omega)

private theorem levelStep_at_lvl_eq {q m : Nat} (hq : 0 < q) (lvl : Nat)
    (x : Fin (tseitinGrid m).numE → Fin q) {v : Fin (tseitinGrid m).numV}
    (hv : v.val ≠ 0) (hlvl : vCoordSum m v = lvl) :
    gridTseitinVertexSum q m (levelStep q m hq lvl x) v = gridTseitinCharge q m v := by
  let ep := parentEdge m v
  let δ := gridTseitinVertexSum q m x v - gridTseitinCharge q m v
  let y := Function.update x ep (zmodShift q hq (x ep) δ)
  have hagree : ∀ e ∈ incEdges (tseitinGrid m) v, levelStep q m hq lvl x e = y e := by
    intro e he
    by_cases hp : e = ep
    · subst hp
      dsimp only [levelStep, y]
      rw [parentEdge_snd hv, isTreeEdge_parentEdge hv, hlvl]
      simp [δ]
    · dsimp only [y]
      rw [Function.update_of_ne hp]
      cases ht : isTreeEdge m e
      · exact levelStep_non_tree hq lvl x ht
      · have hl := incEdges_other_treeEdge_lvl he ht hp
        exact levelStep_ne_lvl hq lvl x (by omega)
  have hsumEq : gridTseitinVertexSum q m (levelStep q m hq lvl x) v =
      gridTseitinVertexSum q m y v := by
    dsimp only [gridTseitinVertexSum]
    congr 1; apply List.map_congr_left
    intro e he; rw [hagree e he]
  rw [hsumEq]
  dsimp only [y]
  rw [gridTseitinVertexSum_update q m hq x ep δ v]
  have hsnd : ((tseitinGrid m).endpoints ep).2 = v := parentEdge_snd hv
  have hne1 : ((tseitinGrid m).endpoints ep).1 ≠ v := by
    rw [← hsnd]; exact (tseitinGrid m).no_self_loop ep
  have hesign : gridTseitinEdgeSign q (tseitinGrid m) v ep = -1 := by
    dsimp only [gridTseitinEdgeSign]
    simp [hne1, hsnd]
  rw [hesign]
  dsimp only [δ]
  ring

private def gridVZero (m : Nat) : Fin (tseitinGrid m).numV :=
  ⟨0, by dsimp only [tseitinGrid, grid4Graph]; positivity⟩

private theorem levelStep_eq_self_of_valid {q m : Nat} (hq : 0 < q) (lvl : Nat)
    {x : Fin (tseitinGrid m).numE → Fin q} (hx : validOutside q m (gridVZero m) x) :
    levelStep q m hq lvl x = x := by
  funext e
  dsimp only [levelStep]
  split_ifs with hcond
  · have ht : isTreeEdge m e = true := (Bool.and_eq_true _ _).mp hcond |>.1
    have hne0 : ((tseitinGrid m).endpoints e).2.val ≠ 0 := (of_decide_eq_true ht).1
    have hneFin : ((tseitinGrid m).endpoints e).2 ≠ gridVZero m := fun h =>
      hne0 (congrArg Fin.val h)
    rw [hx _ hneFin, sub_self, zmodShift_zero]
  · rfl

private def levelSolve (q m : Nat) (hq : 0 < q) (y : Fin (tseitinGrid m).numE → Fin q) :
    Nat → (Fin (tseitinGrid m).numE → Fin q)
  | 0 => y
  | s + 1 => levelStep q m hq (4 * (m + 2) - s) (levelSolve q m hq y s)

private def solveTreeFlow (q m : Nat) (hq : 0 < q) (y : Fin (tseitinGrid m).numE → Fin q) :
    Fin (tseitinGrid m).numE → Fin q :=
  levelSolve q m hq y (4 * (m + 2))

private theorem levelSolve_non_tree {q m : Nat} (hq : 0 < q)
    (y : Fin (tseitinGrid m).numE → Fin q) {e : Fin (tseitinGrid m).numE}
    (ht : isTreeEdge m e = false) :
    ∀ s, levelSolve q m hq y s e = y e := by
  intro s
  induction s with
  | zero => rfl
  | succ s ih =>
    dsimp only [levelSolve]
    rw [levelStep_non_tree hq _ _ ht, ih]

private theorem levelSolve_valid_above {q m : Nat} (hq : 0 < q)
    (y : Fin (tseitinGrid m).numE → Fin q) :
    ∀ s ≤ 4 * (m + 2), ∀ v : Fin (tseitinGrid m).numV, v.val ≠ 0 →
      4 * (m + 2) - s < vCoordSum m v →
      gridTseitinVertexSum q m (levelSolve q m hq y s) v = gridTseitinCharge q m v := by
  intro s
  induction s with
  | zero =>
    intro _ v _ hgt
    exfalso
    have hle := vCoordSum_le v
    omega
  | succ s ih =>
    intro hs v hv hgt
    have hs' : s ≤ 4 * (m + 2) := by omega
    dsimp only [levelSolve]
    by_cases hgt' : 4 * (m + 2) - s < vCoordSum m v
    · have hunc := levelStep_gt_unchanged hq (4 * (m + 2) - s)
        (levelSolve q m hq y s) hv hgt'
      have hsumEq : gridTseitinVertexSum q m
          (levelStep q m hq (4 * (m + 2) - s) (levelSolve q m hq y s)) v =
          gridTseitinVertexSum q m (levelSolve q m hq y s) v := by
        dsimp only [gridTseitinVertexSum]
        congr 1; apply List.map_congr_left
        intro e he; rw [hunc e he]
      rw [hsumEq]
      exact ih hs' v hv hgt'
    · have heq : vCoordSum m v = 4 * (m + 2) - s := by omega
      exact levelStep_at_lvl_eq hq (4 * (m + 2) - s) (levelSolve q m hq y s) hv heq

private theorem solveTreeFlow_validOutside {q m : Nat} (hq : 0 < q)
    (y : Fin (tseitinGrid m).numE → Fin q) :
    validOutside q m (gridVZero m) (solveTreeFlow q m hq y) := by
  intro v hv0
  have hv : v.val ≠ 0 := fun h => hv0 (Fin.ext h)
  have hpos := vCoordSum_pos_of_ne_zero hv
  exact levelSolve_valid_above hq y (4 * (m + 2)) (le_refl _) v hv (by omega)

private theorem solveTreeFlow_of_validOutside {q m : Nat} (hq : 0 < q)
    {x : Fin (tseitinGrid m).numE → Fin q} (hx : validOutside q m (gridVZero m) x) :
    solveTreeFlow q m hq x = x := by
  have haux : ∀ s, levelSolve q m hq x s = x := by
    intro s
    induction s with
    | zero => rfl
    | succ s ih =>
      dsimp only [levelSolve]
      rw [ih]
      exact levelStep_eq_self_of_valid hq _ hx
  exact haux _

private theorem levelStep_eq_of_above_agree {q m : Nat} (hq : 0 < q) (lvl : Nat)
    {x₁ x₂ : Fin (tseitinGrid m).numE → Fin q}
    (hagree : ∀ e : Fin (tseitinGrid m).numE,
      (isTreeEdge m e = false ∨ lvl < vCoordSum m ((tseitinGrid m).endpoints e).2) →
      x₁ e = x₂ e) :
    ∀ e : Fin (tseitinGrid m).numE,
      (isTreeEdge m e = false ∨ lvl ≤ vCoordSum m ((tseitinGrid m).endpoints e).2) →
      levelStep q m hq lvl x₁ e = levelStep q m hq lvl x₂ e := by
  intro e he
  cases ht : isTreeEdge m e
  · rw [levelStep_non_tree hq lvl x₁ ht, levelStep_non_tree hq lvl x₂ ht]
    exact hagree e (Or.inl ht)
  · rcases he with hbad | hge
    · rw [ht] at hbad; cases hbad
    · by_cases hlvl : vCoordSum m ((tseitinGrid m).endpoints e).2 = lvl
      · let w := ((tseitinGrid m).endpoints e).2
        have hwv : w.val ≠ 0 := (of_decide_eq_true ht).1
        have hep : parentEdge m w = e := (of_decide_eq_true ht).2
        dsimp only [levelStep]
        simp only [ht, hlvl, decide_true, Bool.true_and, ↓reduceIte]
        change zmodShift q hq (x₁ e) (gridTseitinVertexSum q m x₁ w - gridTseitinCharge q m w) =
          zmodShift q hq (x₂ e) (gridTseitinVertexSum q m x₂ w - gridTseitinCharge q m w)
        have : NeZero q := ⟨Nat.ne_of_gt hq⟩
        apply Fin.ext
        dsimp only [zmodShift]
        congr 1
        have hsum_add : gridTseitinVertexSum q m x₁ w + ((x₁ e).val : ZMod q) =
            gridTseitinVertexSum q m x₂ w + ((x₂ e).val : ZMod q) := by
          have hfv : ∀ x : Fin (tseitinGrid m).numE → Fin q,
              gridTseitinVertexSum q m x w + ((x e).val : ZMod q) =
              ((incEdges (tseitinGrid m) w).map fun e' =>
                if e' = e then 0 else gridTseitinEdgeSign q (tseitinGrid m) w e' * ((x e').val : ZMod q)).sum := by
            intro x
            have hew : e ∈ incEdges (tseitinGrid m) w := by
              dsimp only [incEdges]; exact List.mem_filter.mpr ⟨List.mem_finRange e, by simp [w]⟩
            have hnd : (incEdges (tseitinGrid m) w).Nodup := by
              dsimp only [incEdges]; exact (List.nodup_finRange _).filter _
            dsimp only [gridTseitinVertexSum]
            rw [← List.sum_toFinset _ hnd]
            have hnd' : (incEdges (tseitinGrid m) w).Nodup := hnd
            rw [← List.sum_toFinset _ hnd']
            rw [← Finset.add_sum_erase (incEdges (tseitinGrid m) w).toFinset _ (List.mem_toFinset.mpr hew)]
            rw [← Finset.add_sum_erase (incEdges (tseitinGrid m) w).toFinset
              (fun e' => if e' = e then 0 else gridTseitinEdgeSign q (tseitinGrid m) w e' * ((x e').val : ZMod q))
              (List.mem_toFinset.mpr hew)]
            have hs1 : ((tseitinGrid m).endpoints e).1 ≠ w := fun h =>
              (tseitinGrid m).no_self_loop e h
            have hsign : gridTseitinEdgeSign q (tseitinGrid m) w e = -1 := by
              dsimp only [gridTseitinEdgeSign]; simp [hs1, w]
            simp only [ite_true, zero_add, hsign, neg_one_mul]
            have hrest : ∑ e' ∈ (incEdges (tseitinGrid m) w).toFinset.erase e,
                gridTseitinEdgeSign q (tseitinGrid m) w e' * ((x e').val : ZMod q) =
                ∑ e' ∈ (incEdges (tseitinGrid m) w).toFinset.erase e,
                  if e' = e then 0 else gridTseitinEdgeSign q (tseitinGrid m) w e' * ((x e').val : ZMod q) := by
              refine Finset.sum_congr rfl fun e' he' => ?_
              simp only [Finset.ne_of_mem_erase he', ↓reduceIte]
            rw [hrest]; ring
          rw [hfv x₁, hfv x₂]
          congr 1; apply List.map_congr_left; intro e' he'
          by_cases hee : e' = e
          · simp [hee]
          · simp only [hee, ↓reduceIte]
            have hagree' : x₁ e' = x₂ e' := by
              apply hagree e'
              cases ht' : isTreeEdge m e' with
              | false => exact Or.inl rfl
              | true =>
                right
                have hl' := incEdges_other_treeEdge_lvl he' ht' (by rw [hep]; exact hee)
                change lvl < vCoordSum m ((tseitinGrid m).endpoints e').2
                rw [hl']; change vCoordSum m w = lvl at hlvl; omega
            rw [hagree']
        calc ((x₁ e).val : ZMod q) + (gridTseitinVertexSum q m x₁ w - gridTseitinCharge q m w)
            = (gridTseitinVertexSum q m x₁ w + ((x₁ e).val : ZMod q)) - gridTseitinCharge q m w := by ring
          _ = (gridTseitinVertexSum q m x₂ w + ((x₂ e).val : ZMod q)) - gridTseitinCharge q m w := by
              rw [hsum_add]
          _ = ((x₂ e).val : ZMod q) + (gridTseitinVertexSum q m x₂ w - gridTseitinCharge q m w) := by ring
      · have hgt : lvl < vCoordSum m ((tseitinGrid m).endpoints e).2 := by omega
        rw [levelStep_ne_lvl hq lvl x₁ hlvl, levelStep_ne_lvl hq lvl x₂ hlvl]
        exact hagree e (Or.inr hgt)

private theorem solveTreeFlow_eq_of_non_tree_eq {q m : Nat} (hq : 0 < q)
    {y₁ y₂ : Fin (tseitinGrid m).numE → Fin q}
    (hnt : ∀ e : Fin (tseitinGrid m).numE, isTreeEdge m e = false → y₁ e = y₂ e) :
    solveTreeFlow q m hq y₁ = solveTreeFlow q m hq y₂ := by
  have haux : ∀ s ≤ 4 * (m + 2), ∀ e : Fin (tseitinGrid m).numE,
      (isTreeEdge m e = false ∨ 4 * (m + 2) - s < vCoordSum m ((tseitinGrid m).endpoints e).2) →
      levelSolve q m hq y₁ s e = levelSolve q m hq y₂ s e := by
    intro s
    induction s with
    | zero =>
      intro _ e he
      rcases he with ht | hgt
      · exact hnt e ht
      · exfalso
        have hle := vCoordSum_le ((tseitinGrid m).endpoints e).2
        omega
    | succ s ih =>
      intro hs e he
      dsimp only [levelSolve]
      have hstep := levelStep_eq_of_above_agree hq (4 * (m + 2) - s) (ih (by omega)) e
      refine hstep ?_
      rcases he with ht | hgt
      · exact Or.inl ht
      · exact Or.inr (by omega)
  funext e
  refine haux (4 * (m + 2)) (le_refl _) e ?_
  cases ht : isTreeEdge m e with
  | false => exact Or.inl rfl
  | true =>
    right
    have hv0 : ((tseitinGrid m).endpoints e).2.val ≠ 0 := (of_decide_eq_true ht).1
    have hpos := vCoordSum_pos_of_ne_zero hv0
    omega

private theorem solCount_empty_ne_zero {p q m : Nat}
    (hp : Nat.Prime p) (hq : Nat.Prime q) (hne : p ≠ q) :
    (solCountWithRoot q m ∅ (fun _ => ⟨0, hq.pos⟩) (gridVZero m) : ZMod p) ≠ 0 := by
  classical
  have hqpos : 0 < q := hq.pos
  let NonTree := {e : Fin (tseitinGrid m).numE // isTreeEdge m e = false}
  let lift : (NonTree → Fin q) → (Fin (tseitinGrid m).numE → Fin q) :=
    fun f e => if h : isTreeEdge m e = false then f ⟨e, h⟩ else ⟨0, hqpos⟩
  let proj : (Fin (tseitinGrid m).numE → Fin q) → (NonTree → Fin q) :=
    fun x e => x e.1
  have hbij : solCountWithRoot q m ∅ (fun _ => ⟨0, hqpos⟩) (gridVZero m) =
      Fintype.card (NonTree → Fin q) := by
    dsimp only [solCountWithRoot]
    rw [← Finset.card_univ]
    symm
    refine Finset.card_bij (fun f _ => solveTreeFlow q m hqpos (lift f)) ?_ ?_ ?_
    · intro f _
      simp only [Finset.mem_filter, Finset.mem_univ, Finset.notMem_empty, false_implies,
        implies_true, true_and]
      exact solveTreeFlow_validOutside hqpos (lift f)
    · intro f₁ _ f₂ _ heq
      funext ⟨e, he⟩
      have h1 : solveTreeFlow q m hqpos (lift f₁) e = f₁ ⟨e, he⟩ := by
        dsimp only [solveTreeFlow]
        rw [levelSolve_non_tree hqpos _ he]
        dsimp only [lift]
        simp only [he, ↓reduceDIte]
      have h2 : solveTreeFlow q m hqpos (lift f₂) e = f₂ ⟨e, he⟩ := by
        dsimp only [solveTreeFlow]
        rw [levelSolve_non_tree hqpos _ he]
        dsimp only [lift]
        simp only [he, ↓reduceDIte]
      rw [← h1, ← h2, heq]
    · intro x hx
      simp only [Finset.mem_filter, Finset.mem_univ, Finset.notMem_empty, false_implies,
        implies_true, true_and] at hx
      refine ⟨proj x, Finset.mem_univ _, ?_⟩
      have hleft : solveTreeFlow q m hqpos (lift (proj x)) = solveTreeFlow q m hqpos x := by
        refine solveTreeFlow_eq_of_non_tree_eq hqpos fun e he => ?_
        dsimp only [lift, proj]
        simp only [he, ↓reduceDIte]
      exact hleft.trans (solveTreeFlow_of_validOutside hqpos hx)
  rw [hbij, Fintype.card_fun, Fintype.card_fin]
  intro hzero
  have hdvd : p ∣ q ^ Fintype.card NonTree := (ZMod.natCast_eq_zero_iff _ p).mp hzero
  have hpd : p ∣ q := hp.dvd_of_dvd_pow hdvd
  rcases hq.eq_one_or_self_of_dvd p hpd with hp1 | hpq
  · exact hp.ne_one hp1
  · exact hne hpq

private def decodeTseitinVar (q m : Nat) (hq : 0 < q) (v : Fin (tseitinVarCount q m)) :
    Fin (tseitinGrid m).numE × Fin q :=
  have he : v.val / q < (tseitinGrid m).numE := by
    have hv := v.isLt
    dsimp only [tseitinVarCount] at hv
    exact Nat.div_lt_of_lt_mul (lt_of_lt_of_eq hv (Nat.mul_comm _ _))
  (⟨v.val / q, he⟩, ⟨v.val % q, Nat.mod_lt _ hq⟩)

private theorem decodeTseitinVar_tseitinVar (q m : Nat) (hq : 0 < q)
    (e : Fin (tseitinGrid m).numE) (a : Fin q) :
    decodeTseitinVar q m hq (tseitinVar q m e a) = (e, a) := by
  dsimp only [decodeTseitinVar, tseitinVar]
  exact Prod.ext (Fin.ext (div_mul_add_lt' a.isLt)) (Fin.ext (mod_mul_add_lt' a.isLt))

private theorem tseitinVar_decode (q m : Nat) (hq : 0 < q) (v : Fin (tseitinVarCount q m)) :
    tseitinVar q m (decodeTseitinVar q m hq v).1 (decodeTseitinVar q m hq v).2 = v := by
  apply Fin.ext
  dsimp only [decodeTseitinVar, tseitinVar]
  rw [Nat.mul_comm (v.val / q) q, Nat.div_add_mod]

private def tseitinSupportEdges (q m : Nat) (hq : 0 < q)
    (S : Finset (Fin (tseitinVarCount q m))) : Finset (Fin (tseitinGrid m).numE) :=
  S.image fun v => (decodeTseitinVar q m hq v).1

private theorem tseitinSupportEdges_insert (q m : Nat) (hq : 0 < q)
    (e : Fin (tseitinGrid m).numE) (a : Fin q) (S : Finset (Fin (tseitinVarCount q m))) :
    tseitinSupportEdges q m hq (insert (tseitinVar q m e a) S) =
      insert e (tseitinSupportEdges q m hq S) := by
  dsimp only [tseitinSupportEdges]
  rw [Finset.image_insert, decodeTseitinVar_tseitinVar]

private theorem mem_tseitinSupportEdges_iff (q m : Nat) (hq : 0 < q)
    (S : Finset (Fin (tseitinVarCount q m))) (e : Fin (tseitinGrid m).numE) :
    e ∈ tseitinSupportEdges q m hq S ↔ ∃ a : Fin q, tseitinVar q m e a ∈ S := by
  dsimp only [tseitinSupportEdges]
  rw [Finset.mem_image]
  constructor
  · rintro ⟨v, hvS, rfl⟩
    refine ⟨(decodeTseitinVar q m hq v).2, ?_⟩
    rwa [tseitinVar_decode]
  · rintro ⟨a, ha⟩
    exact ⟨tseitinVar q m e a, ha, congrArg Prod.fst (decodeTseitinVar_tseitinVar q m hq e a)⟩

private def tseitinHasConflict (q m : Nat) (S : Finset (Fin (tseitinVarCount q m))) : Bool :=
  decide (∃ e : Fin (tseitinGrid m).numE, ∃ a₁ a₂ : Fin q, a₁ ≠ a₂ ∧
    tseitinVar q m e a₁ ∈ S ∧ tseitinVar q m e a₂ ∈ S)

private theorem tseitinHasConflict_mono {q m : Nat} {S₁ S₂ : Finset (Fin (tseitinVarCount q m))}
    (hsub : S₁ ⊆ S₂) (hc : tseitinHasConflict q m S₁ = true) :
    tseitinHasConflict q m S₂ = true := by
  obtain ⟨e, a₁, a₂, hne, h1, h2⟩ := of_decide_eq_true hc
  exact decide_eq_true ⟨e, a₁, a₂, hne, hsub h1, hsub h2⟩

private theorem tseitinHasConflict_insert_fresh {q m : Nat} (hq : 0 < q)
    {S : Finset (Fin (tseitinVarCount q m))} (hc : tseitinHasConflict q m S = false)
    {e : Fin (tseitinGrid m).numE} (he : e ∉ tseitinSupportEdges q m hq S) (a : Fin q) :
    tseitinHasConflict q m (insert (tseitinVar q m e a) S) = false := by
  by_contra htrue
  have htr : tseitinHasConflict q m (insert (tseitinVar q m e a) S) = true :=
    Bool.eq_true_of_not_eq_false htrue
  obtain ⟨e', a₁, a₂, hne, h1, h2⟩ := of_decide_eq_true htr
  rcases Finset.mem_insert.mp h1 with h1eq | h1S <;>
    rcases Finset.mem_insert.mp h2 with h2eq | h2S
  · exact hne (tseitinVar_inj q m (h1eq.trans h2eq.symm)).2
  · have he_eq : e' = e := (tseitinVar_inj q m h1eq).1
    exact he (he_eq ▸ (mem_tseitinSupportEdges_iff q m hq S e').mpr ⟨a₂, h2S⟩)
  · have he_eq : e' = e := (tseitinVar_inj q m h2eq).1
    exact he (he_eq ▸ (mem_tseitinSupportEdges_iff q m hq S e').mpr ⟨a₁, h1S⟩)
  · have hc' : tseitinHasConflict q m S = true := decide_eq_true ⟨e', a₁, a₂, hne, h1S, h2S⟩
    rw [hc'] at hc; cases hc

private def tseitinAlpha (q m : Nat) (hq : 0 < q)
    (S : Finset (Fin (tseitinVarCount q m))) : Fin (tseitinGrid m).numE → Fin q :=
  fun e =>
    match (List.finRange q).find? (fun a => decide (tseitinVar q m e a ∈ S)) with
    | some a => a
    | none => ⟨0, hq⟩

private theorem tseitinAlpha_mem_eq {q m : Nat} (hq : 0 < q)
    {S : Finset (Fin (tseitinVarCount q m))} (hc : tseitinHasConflict q m S = false)
    {e : Fin (tseitinGrid m).numE} {a : Fin q} (hm : tseitinVar q m e a ∈ S) :
    tseitinAlpha q m hq S e = a := by
  dsimp only [tseitinAlpha]
  cases hfind : (List.finRange q).find? (fun a' => decide (tseitinVar q m e a' ∈ S)) with
  | none =>
    exact absurd (List.find?_eq_none.mp hfind a (List.mem_finRange a)) (by simp [hm])
  | some a' =>
    have ha' : decide (tseitinVar q m e a' ∈ S) = true := List.mem_of_find?_eq_some hfind |> fun _ => by
      have := List.find?_some (p := fun a' => decide (tseitinVar q m e a' ∈ S)) hfind
      exact this
    have hm' : tseitinVar q m e a' ∈ S := of_decide_eq_true ha'
    by_contra hne
    have hct : tseitinHasConflict q m S = true := decide_eq_true ⟨e, a', a, hne, hm', hm⟩
    rw [hct] at hc; cases hc

private theorem tseitinAlpha_insert_agree {q m : Nat} (hq : 0 < q)
    {S : Finset (Fin (tseitinVarCount q m))} (hc : tseitinHasConflict q m S = false)
    {e : Fin (tseitinGrid m).numE} (he : e ∉ tseitinSupportEdges q m hq S) (a : Fin q) :
    ∀ e' ∈ insert e (tseitinSupportEdges q m hq S),
      tseitinAlpha q m hq (insert (tseitinVar q m e a) S) e' =
        Function.update (tseitinAlpha q m hq S) e a e' := by
  intro e' he'
  have hc' := tseitinHasConflict_insert_fresh hq hc he a
  rcases Finset.mem_insert.mp he' with rfl | he'B
  · rw [Function.update_self]
    exact tseitinAlpha_mem_eq hq hc' (Finset.mem_insert_self _ _)
  · have hne : e' ≠ e := fun h => he (h ▸ he'B)
    rw [Function.update_of_ne hne]
    obtain ⟨a', ha'⟩ := (mem_tseitinSupportEdges_iff q m hq S e').mp he'B
    rw [tseitinAlpha_mem_eq hq hc ha']
    exact tseitinAlpha_mem_eq hq hc' (Finset.mem_insert_of_mem ha')

private noncomputable def tseitinWeight (p q m : Nat) (hq : 2 ≤ q)
    (S : Finset (Fin (tseitinVarCount q m))) : ZMod p :=
  let B := tseitinSupportEdges q m (by omega) S
  if hB : tseitinHasConflict q m S = false ∧ B.card < (m + 2) ^ 3 / 9 then
    (solCountWithRoot q m B (tseitinAlpha q m (by omega) S)
      (Classical.choose (giantComp_nonempty hB.2)) : ZMod p)
  else 0

private theorem tseitinWeight_eq_of_root {p q m : Nat} (hq : 2 ≤ q)
    {S : Finset (Fin (tseitinVarCount q m))}
    (hc : tseitinHasConflict q m S = false)
    (hcard : (tseitinSupportEdges q m (by omega) S).card < (m + 2) ^ 3 / 9)
    {r : Fin (tseitinGrid m).numV}
    (hr : r ∈ giantComp m (tseitinSupportEdges q m (by omega) S)) :
    tseitinWeight p q m hq S =
      (solCountWithRoot q m (tseitinSupportEdges q m (by omega) S)
        (tseitinAlpha q m (by omega) S) r : ZMod p) := by
  dsimp only [tseitinWeight]
  simp only [hc, hcard, and_self, ↓reduceDIte]
  have hspec := Classical.choose_spec (giantComp_nonempty hcard)
  have hmem := giantComp_mem_compOf hspec hr
  rw [solCountWithRoot_eq_of_mem_compOf hq _ _ hmem]

private theorem solCountWithRoot_congr_alpha {q m : Nat}
    {B : Finset (Fin (tseitinGrid m).numE)} {α₁ α₂ : Fin (tseitinGrid m).numE → Fin q}
    (hagree : ∀ e ∈ B, α₁ e = α₂ e) (r : Fin (tseitinGrid m).numV) :
    solCountWithRoot q m B α₁ r = solCountWithRoot q m B α₂ r := by
  classical
  dsimp only [solCountWithRoot]
  congr 1
  ext x
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  constructor <;> rintro ⟨hB, hx⟩ <;> refine ⟨fun e he => ?_, hx⟩
  · rw [← hagree e he]; exact hB e he
  · rw [hagree e he]; exact hB e he

private noncomputable def tseitinEval (p q m : Nat) (hq : 2 ≤ q) :
    MvPolynomial (Fin (tseitinVarCount q m)) (ZMod p) →ₗ[ZMod p] ZMod p where
  toFun P := ∑ m₀ ∈ P.support, P.coeff m₀ * tseitinWeight p q m hq m₀.support
  map_add' P Q := by
    have hp : P.support ⊆ P.support ∪ Q.support := Finset.subset_union_left
    have hq' : Q.support ⊆ P.support ∪ Q.support := Finset.subset_union_right
    have hpq : (P + Q).support ⊆ P.support ∪ Q.support := MvPolynomial.support_add
    rw [Finset.sum_subset hpq (fun m₀ _ hm => by rw [MvPolynomial.notMem_support_iff.mp hm, zero_mul]),
      Finset.sum_subset hp (fun m₀ _ hm => by rw [MvPolynomial.notMem_support_iff.mp hm, zero_mul]),
      Finset.sum_subset hq' (fun m₀ _ hm => by rw [MvPolynomial.notMem_support_iff.mp hm, zero_mul]),
      ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun m₀ _ => by
      have hca : (P + Q).coeff m₀ = P.coeff m₀ + Q.coeff m₀ :=
        DFunLike.congr_fun (AddMonoidAlgebra.coeff_add P Q) m₀
      rw [hca, add_mul]
  map_smul' r P := by
    dsimp only [RingHom.id_apply]
    have hsub : (r • P).support ⊆ P.support := by
      intro m₀ hm
      rw [MvPolynomial.mem_support_iff, MvPolynomial.coeff_smul, smul_eq_mul] at hm
      rw [MvPolynomial.mem_support_iff]
      exact right_ne_zero_of_mul hm
    rw [Finset.sum_subset hsub (fun m₀ _ hm => by
        rw [MvPolynomial.notMem_support_iff.mp hm, zero_mul]),
      smul_eq_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun m₀ _ => by
      rw [MvPolynomial.coeff_smul, smul_eq_mul, mul_assoc]

private theorem tseitinEval_one {p q m : Nat} (hp : 2 ≤ p) (hq : 2 ≤ q) :
    tseitinEval p q m hq 1 = tseitinWeight p q m hq ∅ := by
  have : NeZero p := ⟨by omega⟩
  have hp1 : (1 : ZMod p) ≠ 0 := by
    intro h0
    have hv := congrArg ZMod.val h0
    rw [← Nat.cast_one (R := ZMod p), ZMod.val_natCast, Nat.mod_eq_of_lt (by omega), ZMod.val_zero] at hv
    omega
  dsimp only [tseitinEval, LinearMap.coe_mk, AddHom.coe_mk]
  rw [show (1 : MvPolynomial (Fin (tseitinVarCount q m)) (ZMod p)) = MvPolynomial.monomial 0 1 from rfl,
    MvPolynomial.support_monomial]
  simp [hp1, Finsupp.support_zero]

private theorem tseitinEval_monomial {p q m : Nat} (hq : 2 ≤ q)
    (m₀ : Fin (tseitinVarCount q m) →₀ ℕ) (c : ZMod p) :
    tseitinEval p q m hq (MvPolynomial.monomial m₀ c) = c * tseitinWeight p q m hq m₀.support := by
  by_cases hc : c = 0
  · rw [hc, MvPolynomial.monomial_zero, map_zero, zero_mul]
  · dsimp only [tseitinEval]
    simp [MvPolynomial.support_monomial, hc]

private theorem tseitinEval_mul_eq_sum {p q m : Nat} (hq : 2 ≤ q)
    (g u : MvPolynomial (Fin (tseitinVarCount q m)) (ZMod p)) :
    tseitinEval p q m hq (g * u) =
      ∑ m₀ ∈ g.support, g.coeff m₀ * tseitinEval p q m hq (MvPolynomial.monomial m₀ 1 * u) := by
  conv_lhs => rw [g.as_sum, Finset.sum_mul]
  rw [map_sum]
  refine Finset.sum_congr rfl fun m₀ _ => ?_
  have hsmul : MvPolynomial.monomial m₀ (g.coeff m₀) * u =
      (g.coeff m₀) • (MvPolynomial.monomial m₀ 1 * u) := by
    rw [MvPolynomial.smul_eq_C_mul, ← mul_assoc, MvPolynomial.C_mul_monomial, mul_one]
  rw [hsmul, map_smul, smul_eq_mul]

private theorem support_add_single {V : Type*} [DecidableEq V] (m₀ : V →₀ ℕ) (v : V) :
    (m₀ + Finsupp.single v 1).support = insert v m₀.support := by
  ext w
  rw [Finsupp.mem_support_iff, Finset.mem_insert, Finsupp.mem_support_iff,
    Finsupp.add_apply, Finsupp.single_apply]
  by_cases hw : v = w
  · subst hw; simp
  · simp [hw, Ne.symm hw]

private theorem tseitinEval_mul_bool_zero {p q m : Nat} (hq : 2 ≤ q)
    (g : MvPolynomial (Fin (tseitinVarCount q m)) (ZMod p)) (v : Fin (tseitinVarCount q m)) :
    tseitinEval p q m hq (g * (MvPolynomial.X v ^ 2 - MvPolynomial.X v)) = 0 := by
  rw [tseitinEval_mul_eq_sum]
  refine Finset.sum_eq_zero fun m₀ _ => ?_
  rw [mul_sub, map_sub]
  have h1 : MvPolynomial.monomial m₀ (1 : ZMod p) * MvPolynomial.X v =
      MvPolynomial.monomial (m₀ + Finsupp.single v 1) 1 := by
    rw [MvPolynomial.X, MvPolynomial.monomial_mul_monomial, mul_one]
  have h2 : MvPolynomial.monomial m₀ (1 : ZMod p) * (MvPolynomial.X v) ^ 2 =
      MvPolynomial.monomial (m₀ + Finsupp.single v 1 + Finsupp.single v 1) 1 := by
    rw [pow_two, ← mul_assoc, h1, MvPolynomial.X, MvPolynomial.monomial_mul_monomial, mul_one]
  rw [h1, h2, tseitinEval_monomial, tseitinEval_monomial, support_add_single, support_add_single,
    Finset.insert_idem, sub_self, mul_zero]

private theorem tseitinWeight_zero_of_conflict {p q m : Nat} (hq : 2 ≤ q)
    {S : Finset (Fin (tseitinVarCount q m))} (hc : tseitinHasConflict q m S = true) :
    tseitinWeight p q m hq S = 0 := by
  dsimp only [tseitinWeight]
  split_ifs with hB
  · exact absurd hc (by simp [hB.1])
  · rfl

private theorem tseitinEval_mul_conflict_zero {p q m : Nat} (hq : 2 ≤ q)
    (g : MvPolynomial (Fin (tseitinVarCount q m)) (ZMod p))
    (e : Fin (tseitinGrid m).numE) {a₁ a₂ : Fin q} (hne : a₁ ≠ a₂) :
    tseitinEval p q m hq (g * (tseitinConflictCircuit p q m e a₁ a₂).toMvPoly) = 0 := by
  have heq : (tseitinConflictCircuit p q m e a₁ a₂).toMvPoly =
      MvPolynomial.X (tseitinVar q m e a₁) * MvPolynomial.X (tseitinVar q m e a₂) := by
    unfold AlgCircuit.toMvPoly; exact tseitinConflictCircuit_evalHom MvPolynomial.C e a₁ a₂ MvPolynomial.X
  rw [heq, tseitinEval_mul_eq_sum]
  refine Finset.sum_eq_zero fun m₀ _ => ?_
  have hmon : MvPolynomial.monomial m₀ (1 : ZMod p) *
      (MvPolynomial.X (tseitinVar q m e a₁) * MvPolynomial.X (tseitinVar q m e a₂)) =
      MvPolynomial.monomial (m₀ + Finsupp.single (tseitinVar q m e a₁) 1 +
        Finsupp.single (tseitinVar q m e a₂) 1) 1 := by
    rw [← mul_assoc]; simp only [MvPolynomial.X, MvPolynomial.monomial_mul_monomial, mul_one]
  rw [hmon, tseitinEval_monomial, one_mul, tseitinWeight_zero_of_conflict hq (by
    rw [support_add_single, support_add_single]
    exact decide_eq_true ⟨e, a₁, a₂, hne,
      Finset.mem_insert_of_mem (Finset.mem_insert_self _ _), Finset.mem_insert_self _ _⟩), mul_zero]

private theorem tseitinSupport_card_le_totalDegree {V : Type*} (m₀ : V →₀ ℕ)
    {R : Type*} [CommSemiring R] (g : MvPolynomial V R) (hm : m₀ ∈ g.support) :
    m₀.support.card ≤ g.totalDegree := by
  have h1 : m₀.support.card ≤ m₀.sum fun _ k => k := by
    rw [Finset.card_eq_sum_ones, Finsupp.sum]
    exact Finset.sum_le_sum fun v hv => Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hv)
  exact le_trans h1 (MvPolynomial.le_totalDegree hm)

private theorem tseitinEval_mul_part_zero {p q m : Nat} (hq : 2 ≤ q)
    (g : MvPolynomial (Fin (tseitinVarCount q m)) (ZMod p))
    (e : Fin (tseitinGrid m).numE) (hdeg : g.totalDegree + 1 < (m + 2) ^ 3 / 9) :
    tseitinEval p q m hq (g * (tseitinPartCircuit p q m e).toMvPoly) = 0 := by
  have htoMv : (tseitinPartCircuit p q m e).toMvPoly =
      1 - ∑ a ∈ Finset.univ, MvPolynomial.X (tseitinVar q m e a) := by
    unfold AlgCircuit.toMvPoly
    rw [evalHom_tseitinPartCircuit, ← List.sum_toFinset _ (List.nodup_finRange q)]
    have hto : (List.finRange q).toFinset = Finset.univ := by ext a; simp
    rw [hto]
  rw [htoMv, tseitinEval_mul_eq_sum]
  refine Finset.sum_eq_zero fun m₀ hm₀ => ?_
  have hmCard : m₀.support.card + 1 < (m + 2) ^ 3 / 9 :=
    lt_of_le_of_lt (Nat.add_le_add_right (tseitinSupport_card_le_totalDegree m₀ g hm₀) 1) hdeg
  have hsumEq : tseitinEval p q m hq (MvPolynomial.monomial m₀ 1 *
        ∑ a ∈ Finset.univ, MvPolynomial.X (tseitinVar q m e a)) =
      ∑ a ∈ Finset.univ, tseitinWeight p q m hq (insert (tseitinVar q m e a) m₀.support) := by
    rw [Finset.mul_sum, map_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [MvPolynomial.X, MvPolynomial.monomial_mul_monomial, one_mul, tseitinEval_monomial, one_mul,
      support_add_single]
  rw [mul_sub, mul_one, map_sub, tseitinEval_monomial, one_mul, hsumEq]
  suffices hsub : tseitinWeight p q m hq m₀.support =
      ∑ a ∈ Finset.univ, tseitinWeight p q m hq (insert (tseitinVar q m e a) m₀.support) by
    rw [hsub, sub_self, mul_zero]
  let S := m₀.support
  have hqpos : 0 < q := by omega
  by_cases hc : tseitinHasConflict q m S = true
  · rw [tseitinWeight_zero_of_conflict hq hc]
    symm
    exact Finset.sum_eq_zero fun a _ =>
      tseitinWeight_zero_of_conflict hq (tseitinHasConflict_mono (Finset.subset_insert _ S) hc)
  · have hcFalse : tseitinHasConflict q m S = false := Bool.eq_false_of_not_eq_true hc
    let B := tseitinSupportEdges q m hqpos S
    have hBcard : B.card ≤ m₀.support.card := Finset.card_image_le
    by_cases heB : e ∈ B
    · obtain ⟨a₀, ha₀⟩ := (mem_tseitinSupportEdges_iff q m hqpos S e).mp heB
      rw [Finset.sum_eq_single a₀]
      · rw [Finset.insert_eq_of_mem ha₀]
      · intro a _ hne
        exact tseitinWeight_zero_of_conflict hq (decide_eq_true
          ⟨e, a, a₀, hne, Finset.mem_insert_self _ _, Finset.mem_insert_of_mem ha₀⟩)
      · intro hmem; exact False.elim (hmem (Finset.mem_univ a₀))
    · let B' := insert e B
      have hB'card : B'.card < (m + 2) ^ 3 / 9 := by
        rw [Finset.card_insert_of_notMem heB]; exact lt_of_le_of_lt (Nat.add_le_add_right hBcard 1) hmCard
      have hBcard_lt : (tseitinSupportEdges q m hqpos S).card < (m + 2) ^ 3 / 9 := by
        change B.card < (m + 2) ^ 3 / 9; omega
      obtain ⟨r, hr'⟩ := giantComp_nonempty hB'card
      have hr : r ∈ giantComp m B := giantComp_antimono (Finset.subset_insert e B) hr'
      rw [tseitinWeight_eq_of_root hq hcFalse hBcard_lt hr,
        solCountWithRoot_partition B (tseitinAlpha q m hqpos S) r heB, Nat.cast_sum]
      refine Finset.sum_congr rfl fun a _ => ?_
      have hc' := tseitinHasConflict_insert_fresh hqpos hcFalse heB a
      have hsupp : tseitinSupportEdges q m hqpos (insert (tseitinVar q m e a) S) = B' :=
        tseitinSupportEdges_insert q m hqpos e a S
      rw [tseitinWeight_eq_of_root hq hc' (hsupp ▸ hB'card) (hsupp ▸ hr'), hsupp,
        solCountWithRoot_congr_alpha (q := q) (m := m) (B := B')
          (tseitinAlpha_insert_agree hqpos hcFalse heB a) r]

private noncomputable def prodIndicatorFinsupp (q m : Nat) :
    List (Fin (tseitinGrid m).numE × Fin q) → Fin (tseitinVarCount q m) →₀ ℕ
  | [] => 0
  | (e, a) :: rest => Finsupp.single (tseitinVar q m e a) 1 + prodIndicatorFinsupp q m rest

private theorem toMvPoly_tseitinVertexCircuit {p q m : Nat}
    (τ : List (Fin (tseitinGrid m).numE × Fin q)) :
    (tseitinVertexCircuit p q m τ).toMvPoly =
      MvPolynomial.monomial (prodIndicatorFinsupp q m τ) (1 : ZMod p) := by
  have hev : (tseitinVertexCircuit p q m τ).toMvPoly =
      (τ.map fun pa => MvPolynomial.X (tseitinVar q m pa.1 pa.2)).prod := by
    unfold AlgCircuit.toMvPoly
    exact evalHom_tseitinVertexCircuit MvPolynomial.C τ MvPolynomial.X
  rw [hev]
  clear hev
  induction τ with
  | nil => simp [prodIndicatorFinsupp]
  | cons pa rest ih =>
    rcases pa with ⟨e, a⟩
    rw [List.map_cons, List.prod_cons, ih, prodIndicatorFinsupp, MvPolynomial.X,
      MvPolynomial.monomial_mul_monomial, mul_one]

private theorem prodIndicatorFinsupp_deg_eq {q m : Nat}
    (τ : List (Fin (tseitinGrid m).numE × Fin q)) :
    (prodIndicatorFinsupp q m τ).sum (fun _ k => k) = τ.length := by
  induction τ with
  | nil => simp [prodIndicatorFinsupp]
  | cons pa rest ih =>
    rcases pa with ⟨e, a⟩
    dsimp only [prodIndicatorFinsupp, List.length_cons]
    rw [Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl), Finsupp.sum_single_index rfl, ih]
    omega

private theorem mem_prodIndicatorFinsupp_support {q m : Nat}
    {τ : List (Fin (tseitinGrid m).numE × Fin q)} {pa : Fin (tseitinGrid m).numE × Fin q}
    (hpa : pa ∈ τ) :
    tseitinVar q m pa.1 pa.2 ∈ (prodIndicatorFinsupp q m τ).support := by
  induction τ with
  | nil => cases hpa
  | cons p₀ rest ih =>
    rcases List.mem_cons.mp hpa with rfl | hrest
    · rw [prodIndicatorFinsupp, Finsupp.mem_support_iff, Finsupp.add_apply, Finsupp.single_apply]
      simp
    · rw [prodIndicatorFinsupp, Finsupp.mem_support_iff, Finsupp.add_apply]
      have hpos : 0 < prodIndicatorFinsupp q m rest (tseitinVar q m pa.1 pa.2) :=
        Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp (ih hrest))
      omega

private theorem totalDegree_tseitinVertexCircuit_eq {p q m : Nat} (hp : 2 ≤ p)
    (τ : List (Fin (tseitinGrid m).numE × Fin q)) :
    (tseitinVertexCircuit p q m τ).toMvPoly.totalDegree = τ.length ∧
      (tseitinVertexCircuit p q m τ).toMvPoly ≠ 0 := by
  have : NeZero p := ⟨by omega⟩
  have hp1 : (1 : ZMod p) ≠ 0 := by
    intro h0
    have hv := congrArg ZMod.val h0
    rw [← Nat.cast_one (R := ZMod p), ZMod.val_natCast, Nat.mod_eq_of_lt (by omega), ZMod.val_zero] at hv
    omega
  rw [toMvPoly_tseitinVertexCircuit]
  refine ⟨?_, ?_⟩
  · rw [MvPolynomial.totalDegree_monomial _ hp1, prodIndicatorFinsupp_deg_eq]
  · intro h0
    have := congrArg (fun P : MvPolynomial (Fin (tseitinVarCount q m)) (ZMod p) =>
      P.coeff (prodIndicatorFinsupp q m τ)) h0
    simp [hp1] at this

private theorem tseitinEval_mul_vertex_zero {p q m : Nat} (_hp : 2 ≤ p) (hq : 2 ≤ q)
    (g : MvPolynomial (Fin (tseitinVarCount q m)) (ZMod p))
    (v : Fin (tseitinGrid m).numV) {τ : List (Fin (tseitinGrid m).numE × Fin q)}
    (hτ : τ ∈ badVertexAssigns q m v)
    (hdeg : g.totalDegree + τ.length < (m + 2) ^ 3 / 9) :
    tseitinEval p q m hq (g * (tseitinVertexCircuit p q m τ).toMvPoly) = 0 := by
  have hqpos : 0 < q := by omega
  have hτ_all : τ ∈ allEdgeAssigns q (tseitinGrid m).numE (incEdges (tseitinGrid m) v) :=
    (List.mem_filter.mp hτ).1
  have hτ_bad : edgeAssignChargeSum q m v τ ≠ gridTseitinCharge q m v :=
    of_decide_eq_true (List.mem_filter.mp hτ).2
  have hkeys : τ.map Prod.fst = incEdges (tseitinGrid m) v :=
    allEdgeAssigns_map_fst _ hτ_all
  rw [toMvPoly_tseitinVertexCircuit, tseitinEval_mul_eq_sum]
  refine Finset.sum_eq_zero fun m₀ hm₀ => ?_
  rw [MvPolynomial.monomial_mul_monomial, one_mul, tseitinEval_monomial, one_mul]
  let m' := m₀ + prodIndicatorFinsupp q m τ
  let S' := m'.support
  suffices hw0 : tseitinWeight p q m hq S' = 0 by rw [hw0, mul_zero]
  by_cases hc : tseitinHasConflict q m S' = true
  · exact tseitinWeight_zero_of_conflict hq hc
  · have hcFalse : tseitinHasConflict q m S' = false := Bool.eq_false_of_not_eq_true hc
    let B' := tseitinSupportEdges q m hqpos S'
    have hS'card : S'.card < (m + 2) ^ 3 / 9 := by
      have h1 : S'.card ≤ m'.sum fun _ k => k := by
        rw [Finset.card_eq_sum_ones, Finsupp.sum]
        exact Finset.sum_le_sum fun u hu => Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hu)
      have h2 : m'.sum (fun _ k => k) = m₀.sum (fun _ k => k) +
          (prodIndicatorFinsupp q m τ).sum (fun _ k => k) :=
        Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl)
      have h3 := MvPolynomial.le_totalDegree hm₀
      have h4 := prodIndicatorFinsupp_deg_eq τ
      omega
    have hB'card : B'.card < (m + 2) ^ 3 / 9 := lt_of_le_of_lt Finset.card_image_le hS'card
    have hm_ge3 : 3 ≤ m + 2 := by
      by_contra hlt
      have : (m + 2) ^ 3 ≤ 2 ^ 3 := Nat.pow_le_pow_left (by omega) 3
      omega
    have hNV : (tseitinGrid m).numV = (m + 2) ^ 4 := rfl
    have hNV_ge : 81 ≤ (m + 2) ^ 4 := Nat.le_trans (by decide) (Nat.pow_le_pow_left hm_ge3 4)
    have hincB : ∀ e ∈ incEdges (tseitinGrid m) v, e ∈ B' := by
      intro e he
      obtain ⟨pa, hpa, hpeq⟩ := List.mem_map.mp (hkeys.symm ▸ he)
      have hmem1 := mem_prodIndicatorFinsupp_support (q := q) (m := m) hpa
      have hmem2 : tseitinVar q m pa.1 pa.2 ∈ S' := by
        rw [Finsupp.mem_support_iff, Finsupp.add_apply]
        have := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hmem1); omega
      exact (mem_tseitinSupportEdges_iff q m hqpos S' e).mpr ⟨pa.2, hpeq ▸ hmem2⟩
    have hnoAdj : ∀ w, adjWithout m B' v w = false := by
      intro w; by_contra htrue
      obtain ⟨e, heB, hor⟩ := of_decide_eq_true (Bool.eq_true_of_not_eq_false htrue)
      exact heB (hincB e (by dsimp only [incEdges]; refine List.mem_filter.mpr ⟨List.mem_finRange e, ?_⟩
                             rcases hor with ⟨h1, _⟩ | ⟨h1, _⟩ <;> simp [h1]))
    have hcompV : compOf m B' v = {v} := by
      have haux : ∀ k, compOfAux m B' v k = {v} := fun k => by
        induction k with
        | zero => rfl
        | succ k ih =>
          dsimp only [compOfAux]; rw [ih]; ext w
          simp only [compStep, Finset.mem_union, Finset.mem_singleton, Finset.mem_filter,
            Finset.mem_univ, true_and]
          exact ⟨by rintro (rfl | ⟨u, rfl, hadj⟩); exacts [rfl, by rw [hnoAdj w] at hadj; cases hadj], Or.inl⟩
      exact haux _
    have hvNotGiant : v ∉ giantComp m B' := by
      intro hvG; have hgt := (Finset.mem_filter.mp hvG).2
      rw [hcompV, Finset.card_singleton, hNV] at hgt; omega
    obtain ⟨r, hrG⟩ := giantComp_nonempty hB'card
    have hvr : v ≠ r := fun h => hvNotGiant (h ▸ hrG)
    rw [tseitinWeight_eq_of_root hq hcFalse hB'card hrG]
    have hsol0 : solCountWithRoot q m B' (tseitinAlpha q m hqpos S') r = 0 := by
      classical
      dsimp only [solCountWithRoot]
      rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      rintro x _ ⟨hB, hxvalid⟩
      have hbad := hxvalid v hvr
      have hmatch : ∀ pa ∈ τ, x pa.1 = pa.2 := by
        intro pa hpa
        have hmem1 := mem_prodIndicatorFinsupp_support (q := q) (m := m) hpa
        have hmem2 : tseitinVar q m pa.1 pa.2 ∈ S' := by
          rw [Finsupp.mem_support_iff, Finsupp.add_apply]
          have := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hmem1); omega
        rw [hB pa.1 ((mem_tseitinSupportEdges_iff q m hqpos S' pa.1).mpr ⟨pa.2, hmem2⟩)]
        exact tseitinAlpha_mem_eq hqpos hcFalse hmem2
      have heq_map : (incEdges (tseitinGrid m) v).map
          (fun e => gridTseitinEdgeSign q (tseitinGrid m) v e * ((x e).val : ZMod q)) =
          τ.map (fun pa => gridTseitinEdgeSign q (tseitinGrid m) v pa.1 * ((pa.2.val : Nat) : ZMod q)) := by
        rw [← hkeys, List.map_map]; exact List.map_congr_left fun pa hpa => by simp [hmatch pa hpa]
      exact hτ_bad (by dsimp only [gridTseitinVertexSum, edgeAssignChargeSum] at hbad ⊢; rwa [heq_map] at hbad)
    rw [hsol0, Nat.cast_zero]

/-- **BCEIP `Ω(m³)` Mod-`p` Nullstellensatz Lower Bound on Mod-`q` 4D Grid Tseitin:**
For distinct primes `p ≠ q`, every `NSProof (ZMod p) (gridTseitinNSAxioms p q m)`
has degree at least `(m + 2) ^ 3 / 9`. -/
theorem gridTseitinModQ_ns_degree_lower_bound {p q m : Nat}
    (hp : Nat.Prime p) (hq : Nat.Prime q) (hne : p ≠ q)
    (π : NSProof (ZMod p) (gridTseitinNSAxioms p q m)) :
    (m + 2) ^ 3 / 9 ≤ π.degree := by
  by_contra hlt
  have hdeg : π.degree < (m + 2) ^ 3 / 9 := by omega
  let axs := gridTseitinNSAxioms p q m
  have hsum := π.sum_eq_one MvPolynomial.C MvPolynomial.X
  have hsum' : ((List.finRange axs.length).map fun j =>
      sparsePolyToMvPoly (π.axPolys[j.val]'(by rw [π.axLen]; exact j.isLt)) *
        (axs[j.val]'j.isLt).toMvPoly).sum +
      ((List.finRange (tseitinVarCount q m)).map fun i =>
        sparsePolyToMvPoly (π.boolPolys i) *
          (MvPolynomial.X i ^ 2 - MvPolynomial.X i)).sum = 1 := hsum
  have heval := congrArg (tseitinEval p q m hq.two_le) hsum'
  rw [tseitinEval_one hp.two_le hq.two_le, map_add] at heval
  have haxZero : ∀ j : Fin axs.length,
      tseitinEval p q m hq.two_le
        (sparsePolyToMvPoly (π.axPolys[j.val]'(by rw [π.axLen]; exact j.isLt)) *
          (axs[j.val]'j.isLt).toMvPoly) = 0 := by
    intro j
    let g := sparsePolyToMvPoly (π.axPolys[j.val]'(by rw [π.axLen]; exact j.isLt))
    change tseitinEval p q m hq.two_le (g * (axs[j.val]'j.isLt).toMvPoly) = 0
    have hmem : axs[j.val]'j.isLt ∈ gridTseitinNSAxioms p q m := List.getElem_mem j.isLt
    dsimp only [gridTseitinNSAxioms] at hmem
    rcases List.mem_append.mp hmem with hpc | hvb
    · rcases List.mem_append.mp hpc with hpart | hconf
      · obtain ⟨e, _, he⟩ := List.mem_map.mp hpart
        have he' : tseitinPartCircuit p q m e = axs[j.val] := he
        rw [← he']
        by_cases hg0 : g = 0
        · rw [hg0, zero_mul, map_zero]
        · obtain ⟨htd, hane⟩ := totalDegree_tseitinPartCircuit_eq_one hp.two_le hq.two_le e
          have haxDeg := π.axDeg_le_degree j hg0 (by change axs[j.val].toMvPoly ≠ 0; rw [← he']; exact hane)
          change g.totalDegree + axs[j.val].toMvPoly.totalDegree ≤ π.degree at haxDeg
          rw [← he', htd] at haxDeg
          exact tseitinEval_mul_part_zero hq.two_le g e (by omega)
      · obtain ⟨e, _, h1⟩ := List.mem_flatMap.mp hconf
        obtain ⟨a₁, _, h2⟩ := List.mem_flatMap.mp h1
        obtain ⟨a₂, ha₂, h3⟩ := List.mem_map.mp h2
        rw [← h3]
        exact tseitinEval_mul_conflict_zero hq.two_le g e (of_decide_eq_true (List.mem_filter.mp ha₂).2)
    · obtain ⟨v, _, h1⟩ := List.mem_flatMap.mp hvb
      obtain ⟨τ, hτ, h2⟩ := List.mem_map.mp h1
      have h2' : tseitinVertexCircuit p q m τ = axs[j.val] := h2
      rw [← h2']
      by_cases hg0 : g = 0
      · rw [hg0, zero_mul, map_zero]
      · obtain ⟨htd, hane⟩ := totalDegree_tseitinVertexCircuit_eq hp.two_le τ
        have haxDeg := π.axDeg_le_degree j hg0 (by change axs[j.val].toMvPoly ≠ 0; rw [← h2']; exact hane)
        change g.totalDegree + axs[j.val].toMvPoly.totalDegree ≤ π.degree at haxDeg
        rw [← h2', htd] at haxDeg
        exact tseitinEval_mul_vertex_zero hp.two_le hq.two_le g v hτ (by omega)
  have hsumAx0 : tseitinEval p q m hq.two_le ((List.finRange axs.length).map fun j =>
      sparsePolyToMvPoly (π.axPolys[j.val]'(by rw [π.axLen]; exact j.isLt)) *
        (axs[j.val]'j.isLt).toMvPoly).sum = 0 := by
    rw [map_list_sum, List.map_map]
    exact List.sum_eq_zero fun x hx => let ⟨j, _, hj⟩ := List.mem_map.mp hx; hj ▸ haxZero j
  have hsumBool0 : tseitinEval p q m hq.two_le ((List.finRange (tseitinVarCount q m)).map fun i =>
      sparsePolyToMvPoly (π.boolPolys i) * (MvPolynomial.X i ^ 2 - MvPolynomial.X i)).sum = 0 := by
    rw [map_list_sum, List.map_map]
    exact List.sum_eq_zero fun x hx =>
      let ⟨i, _, hi⟩ := List.mem_map.mp hx; hi ▸ tseitinEval_mul_bool_zero hq.two_le _ i
  rw [hsumAx0, hsumBool0, add_zero] at heval
  have hw_empty : tseitinWeight p q m hq.two_le ∅ =
      (solCountWithRoot q m ∅ (fun _ => ⟨0, hq.pos⟩) (gridVZero m) : ZMod p) := by
    have hconf0 : tseitinHasConflict q m ∅ = false := by
      by_contra h; obtain ⟨_, _, _, _, h1, _⟩ := of_decide_eq_true (Bool.eq_true_of_not_eq_false h)
      exact Finset.notMem_empty _ h1
    have hsupp0 : tseitinSupportEdges q m hq.pos ∅ = ∅ := by simp [tseitinSupportEdges]
    have hcard0 : (tseitinSupportEdges q m hq.pos ∅).card < (m + 2) ^ 3 / 9 := by
      rw [hsupp0, Finset.card_empty]; omega
    have hconn0 : ∀ k (v : Fin (tseitinGrid m).numV), vCoordSum m v = k → v ∈ compOf m ∅ (gridVZero m) := by
      intro k; induction k with
      | zero =>
        intro v hv
        have hv0 : v.val = 0 := by by_contra hne0; have hpos := vCoordSum_pos_of_ne_zero hne0; omega
        exact (Fin.ext hv0 : v = gridVZero m) ▸ mem_compOf_self m ∅ (gridVZero m)
      | succ k ih =>
        intro v hv
        have hv0 : v.val ≠ 0 := by
          intro hz
          have hvc : v = vOfCoords (m + 2) ⟨0, by omega⟩ ⟨0, by omega⟩ ⟨0, by omega⟩ ⟨0, by omega⟩ :=
            Fin.ext (by simpa [vOfCoords] using hz)
          have hvs : vCoordSum m v = 0 := by simp [hvc, vCoordSum_vOfCoords]
          omega
        let ep := parentEdge m v
        have hu_sum : vCoordSum m ((tseitinGrid m).endpoints ep).1 = k := by
          have hstep := vCoordSum_endpoints ep; rw [parentEdge_snd hv0] at hstep; omega
        exact compOf_closed (ih _ hu_sum)
          (decide_eq_true ⟨ep, Finset.notMem_empty ep, Or.inl ⟨rfl, parentEdge_snd hv0⟩⟩)
    have hr0 : gridVZero m ∈ giantComp m ∅ := by
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      have hcomp0 : compOf m ∅ (gridVZero m) = Finset.univ := by
        ext v; simp only [Finset.mem_univ, iff_true]; exact hconn0 (vCoordSum m v) v rfl
      rw [hcomp0, Finset.card_univ, Fintype.card_fin]
      change 2 * (m + 2) ^ 4 / 3 < (m + 2) ^ 4
      have hNV : 0 < (m + 2) ^ 4 := by positivity
      omega
    rw [tseitinWeight_eq_of_root hq.two_le hconf0 hcard0 (by rw [hsupp0]; exact hr0), hsupp0]
    exact congrArg (Nat.cast (R := ZMod p)) (solCountWithRoot_congr_alpha (q := q) (m := m) (B := ∅)
      (α₁ := tseitinAlpha q m hq.pos ∅) (α₂ := fun _ => ⟨0, hq.pos⟩)
      (fun _ h => False.elim (Finset.notMem_empty _ h)) (gridVZero m))
  exact absurd (heval.trans hw_empty).symm (solCount_empty_ne_zero hp hq hne)

end PNP.BCEIPTFNP
