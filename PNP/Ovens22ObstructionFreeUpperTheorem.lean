/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/

import PNP.Ovens22ScannableSpaceCore

/-!
# Scannable Objects with Bounded Components — Obstruction-Free Upper Bound (Ovens 2022)

Formalization of Section 2 (`Implementation 1`, `Lemma 1`, and `Theorem 2`) from Sean Ovens,
*"The Space Complexity of Scannable Objects with Bounded Components"*, 36th International
Symposium on Distributed Computing (DISC 2022), `10.4230/LIPIcs.DISC.2022.30`.

## Main Results

- `ceilDiv` arithmetic (`le_ceilDiv_mul`, `one_le_ceilDiv`, `div_lt_ceilDiv`, `ceilDiv_le_of_le_mul`).
- Guarded process tagging (`tagPair`, `tagPair_injective`, `tagVal_bounds`, `tagIdx_lt_ceilDiv`).
- Guarded **Implementation 1** (`impl1`, requiring `2 ≤ b`, `1 ≤ n`, `1 ≤ k`, `∀ y, 0 < c y`) using
  `k + ceilDiv n (b - 1)` base objects (`k` component objects plus `ceilDiv n (b - 1)` `b`-bounded
  read/write registers).
- **Obstruction-freedom** (`impl1_obstructionFree`), **Clean Collect (`Lemma 1`,
  `lemma1_clean_collect`)**, and **Linearizability (`Theorem 2`, `theorem2_impl1_linearizable`)**.
- Explicit **`[Ovens22-E2]`** boundary refutation (`impl1_b_eq_one_refutation`) showing why
  `b ≥ 2` (`b - 1 ≥ 1`) is required by Implementation 1.
-/

namespace PNP.Ovens22ObstructionFreeUpperTheorem

open Classical
open PNP.Ovens22ScannableSpaceCore

/-! ## Section 1: Ceiling Division and Process-Tag Injectivity (`ℕ`-only) -/

section TagArith

/-- Natural-number ceiling division `⌈a / d⌉ = (a + d - 1) / d`. -/
def ceilDiv (a d : ℕ) : ℕ := (a + d - 1) / d

/-- Upper divisibility bound: `a ≤ ⌈a / d⌉ * d` whenever `0 < d`. -/
theorem le_ceilDiv_mul {a d : ℕ} (hd : 0 < d) : a ≤ ceilDiv a d * d := by
  unfold ceilDiv
  have h1 : a + d - 1 < ((a + d - 1) / d + 1) * d := by
    rw [Nat.mul_comm]
    have hdm := Nat.div_add_mod (a + d - 1) d
    have hmod := Nat.mod_lt (a + d - 1) hd
    rw [Nat.mul_add, Nat.mul_one]
    omega
  rw [Nat.add_mul, Nat.one_mul] at h1
  omega

/-- Ceiling division of a positive integer by a positive integer is at least `1`. -/
theorem one_le_ceilDiv {a d : ℕ} (ha : 1 ≤ a) (hd : 0 < d) : 1 ≤ ceilDiv a d := by
  unfold ceilDiv
  exact Nat.div_pos (by omega) hd

/-- Strict bucket index bound: `i < n` and `0 < d` implies `i / d < ⌈n / d⌉`. -/
theorem div_lt_ceilDiv {i n d : ℕ} (hi : i < n) (hd : 0 < d) : i / d < ceilDiv n d := by
  have h_le := Nat.le_trans hi (le_ceilDiv_mul (a := n) hd)
  have hm := Nat.div_add_mod i d
  have hlt := Nat.mod_lt i hd
  rw [Nat.mul_comm] at hm
  by_contra hge
  have hmul : ceilDiv n d * d ≤ (i / d) * d := Nat.mul_le_mul_right d (Nat.le_of_not_lt hge)
  omega

/-- Upper ceiling bound: `a ≤ m * d` with `0 < d` implies `⌈a / d⌉ ≤ m`. -/
theorem ceilDiv_le_of_le_mul {a d m : ℕ} (hd : 0 < d) (h : a ≤ m * d) : ceilDiv a d ≤ m := by
  unfold ceilDiv
  exact Nat.lt_succ_iff.1 (Nat.div_lt_of_lt_mul (by rw [Nat.mul_succ, Nat.mul_comm d m]; omega))

/-- Flag-register index `j_i = i / (b - 1)` assigned to process `i`. -/
def tagIdx (b i : ℕ) : ℕ := i / (b - 1)

/-- Flag value `v_i = (i % (b - 1)) + 1 ∈ {1, ..., b - 1}` assigned to process `i`. -/
def tagVal (b i : ℕ) : ℕ := i % (b - 1) + 1

/-- Combined flag-register tag `(j_i, v_i)` uniquely identifying process `i` when `2 ≤ b`. -/
def tagPair (b i : ℕ) : ℕ × ℕ := (tagIdx b i, tagVal b i)

/-- Every process tag satisfies `1 ≤ tagVal b i < b` whenever `2 ≤ b`. -/
theorem tagVal_bounds {b : ℕ} (hb : 2 ≤ b) (i : ℕ) : 1 ≤ tagVal b i ∧ tagVal b i < b := by
  unfold tagVal
  have hm := Nat.mod_lt i (by omega : 0 < b - 1)
  omega

/-- Every process `i < n` maps to a register index `tagIdx b i < ceilDiv n (b - 1)` when `2 ≤ b`. -/
theorem tagIdx_lt_ceilDiv {b i n : ℕ} (hb : 2 ≤ b) (hi : i < n) :
    tagIdx b i < ceilDiv n (b - 1) :=
  div_lt_ceilDiv hi (by omega)

/-- Injectivity of the Implementation 1 `(register, value)` tagging scheme when `2 ≤ b`. -/
theorem tagPair_injective {b : ℕ} (_hb : 2 ≤ b) {i₁ i₂ : ℕ}
    (heq : tagPair b i₁ = tagPair b i₂) : i₁ = i₂ := by
  have hj : i₁ / (b - 1) = i₂ / (b - 1) := congrArg Prod.fst heq
  have hv : i₁ % (b - 1) = i₂ % (b - 1) := Nat.succ.inj (congrArg Prod.snd heq)
  have h1 := Nat.div_add_mod i₁ (b - 1)
  have h2 := Nat.div_add_mod i₂ (b - 1)
  rw [← h1, ← h2, hj, hv]

end TagArith

/-! ## Section 2: Implementation 1 Definition and Structural Properties -/

section Impl1Def

/-- Index of component base object `y < k` inside `Fin (k + m)`. -/
def compIdx (k m : ℕ) (y : Fin k) : Fin (k + m) :=
  ⟨y.1, Nat.lt_of_lt_of_le y.2 (Nat.le_add_right k m)⟩

/-- Index of flag register `j < m` inside `Fin (k + m)`. -/
def flagIdx (k m : ℕ) (j : Fin m) : Fin (k + m) :=
  ⟨k + j.1, Nat.add_lt_add_left j.2 k⟩

private theorem compIdx_ne_flagIdx {k m : ℕ} (y : Fin k) (j : Fin m) :
    compIdx k m y ≠ flagIdx k m j := by
  intro h; have := congrArg (Fin.val : Fin (k + m) → ℕ) h
  simp only [compIdx, flagIdx] at this; omega

private theorem compIdx_inj {k m : ℕ} {y₁ y₂ : Fin k} (h : compIdx k m y₁ = compIdx k m y₂) :
    y₁ = y₂ :=
  Fin.ext (congrArg (Fin.val : Fin (k + m) → ℕ) h)

private theorem flagIdx_inj {k m : ℕ} {j₁ j₂ : Fin m} (h : flagIdx k m j₁ = flagIdx k m j₂) :
    j₁ = j₂ := by
  have hv := congrArg (Fin.val : Fin (k + m) → ℕ) h
  simp only [flagIdx] at hv; exact Fin.ext (by omega)

/-- Specification of component base object `y < k` in Implementation 1. -/
@[reducible] def compBaseObj {k : ℕ} {c : Fin k → ℕ} (O : ScannableSpec k c) (y : Fin k) : BaseObj where
  Dom := Fin (c y)
  init := ⟨0, O.c_pos y⟩
  Prim := O.Op y
  Resp := O.Resp y
  spec := O.compStep y

/-- Specification of flag register `j < m` in Implementation 1: a `b`-valued read/write register
(`none` = read, `some w` = write `w`). -/
@[reducible] def flagBaseObj (b : ℕ) (hb : 0 < b) : BaseObj where
  Dom := Fin b
  init := ⟨0, hb⟩
  Prim := Option (Fin b)
  Resp := Fin b
  spec val := fun
    | none => (val, val)
    | some w => (w, w)

/-- Combined base-object array of length `k + m` (`0..k-1` component objects, `k..k+m-1` `b`-valued
read/write flag registers). -/
def impl1Base {k : ℕ} {c : Fin k → ℕ} (O : ScannableSpec k c) (b : ℕ) (hb : 0 < b) (m : ℕ)
    (x : Fin (k + m)) : BaseObj :=
  if h : x.1 < k then compBaseObj O ⟨x.1, h⟩ else flagBaseObj b hb

private theorem impl1Base_comp {k : ℕ} {c : Fin k → ℕ} (O : ScannableSpec k c) (b : ℕ) (hb : 0 < b)
    (m : ℕ) (y : Fin k) : impl1Base O b hb m (compIdx k m y) = compBaseObj O y := by
  simp only [impl1Base, compIdx, y.2, ↓reduceDIte]

private theorem impl1Base_flag {k : ℕ} {c : Fin k → ℕ} (O : ScannableSpec k c) (b : ℕ) (hb : 0 < b)
    (m : ℕ) (j : Fin m) : impl1Base O b hb m (flagIdx k m j) = flagBaseObj b hb := by
  have hnot : ¬ (k + j.1 < k) := by omega
  simp only [impl1Base, flagIdx, hnot, ↓reduceDIte]

private theorem baseObj_init_cast {B₁ B₂ : BaseObj} (h : B₁ = B₂) :
    cast (congrArg BaseObj.Dom h) B₁.init = B₂.init := by
  subst h; rfl

private theorem baseObj_spec_cast_any {B₁ B₂ : BaseObj} (h : B₁ = B₂)
    (hD : B₁.Dom = B₂.Dom) (hP : B₂.Prim = B₁.Prim) (hR : B₁.Resp = B₂.Resp)
    (val : B₁.Dom) (op : B₂.Prim) :
    let res := B₁.spec val (cast hP op)
    cast hD res.1 = (B₂.spec (cast hD val) op).1 ∧
    cast hR res.2 = (B₂.spec (cast hD val) op).2 := by
  subst h; exact ⟨rfl, rfl⟩

/-- Local process state for **Implementation 1** (`Ovens 2022, Section 2`):
- `Apply(y, op)`: applies `op` directly on `C[y]`, then clears all `m = ceilDiv n (b - 1)` flags to `0`.
- `Scan()`: writes tag `v_p` into `F[j_p]`, collects `C[0..k-1]`, and verifies `F[j_p] == v_p`. -/
inductive Impl1Active {k : ℕ} {c : Fin k → ℕ} (O : ScannableSpec k c) (m : ℕ) :
    ScannableOp O → Type
  | applyC (y : Fin k) (op : O.Op y) : Impl1Active O m (.inl ⟨y, op⟩)
  | applyClear (y : Fin k) (op : O.Op y) (r : O.Resp y) (j : Fin m) :
      Impl1Active O m (.inl ⟨y, op⟩)
  | scanWrite : Impl1Active O m (.inr ())
  | scanCollect (idx : Fin k) (acc : Vec c) : Impl1Active O m (.inr ())
  | scanCheck (acc : Vec c) : Impl1Active O m (.inr ())

private def impl1InitActive {n k : ℕ} {c : Fin k → ℕ} (O : ScannableSpec k c) (m : ℕ) :
    (i : Fin n) → (op : ScannableOp O) → Impl1Active O m op
  | _, .inl ⟨y, op⟩ => .applyC y op
  | _, .inr () => .scanWrite

private theorem impl1_hb_pos {b : ℕ} (hb : 2 ≤ b) : 0 < b :=
  Nat.lt_of_lt_of_le (by decide) hb

private def impl1NextAct {n k : ℕ} {c : Fin k → ℕ} (O : ScannableSpec k c) (b : ℕ) (hb : 2 ≤ b)
    (i : Fin n) {op : ScannableOp O} (st : Impl1Active O (ceilDiv n (b - 1)) op) :
    Σ x : Fin (k + ceilDiv n (b - 1)), (impl1Base O b (impl1_hb_pos hb) (ceilDiv n (b - 1)) x).Prim :=
  let m := ceilDiv n (b - 1)
  match st with
  | .applyC y p =>
      ⟨compIdx k m y, cast (congrArg BaseObj.Prim (impl1Base_comp O b (impl1_hb_pos hb) m y).symm) p⟩
  | .applyClear _ _ _ j =>
      ⟨flagIdx k m j, cast (congrArg BaseObj.Prim (impl1Base_flag O b (impl1_hb_pos hb) m j).symm)
        (some ⟨0, impl1_hb_pos hb⟩)⟩
  | .scanWrite =>
      let j : Fin m := ⟨tagIdx b i.1, tagIdx_lt_ceilDiv hb i.2⟩
      let v : Fin b := ⟨tagVal b i.1, (tagVal_bounds hb i.1).2⟩
      ⟨flagIdx k m j, cast (congrArg BaseObj.Prim (impl1Base_flag O b (impl1_hb_pos hb) m j).symm)
        (some v)⟩
  | .scanCollect idx _ =>
      ⟨compIdx k m idx, cast (congrArg BaseObj.Prim (impl1Base_comp O b (impl1_hb_pos hb) m idx).symm)
        (O.readOp idx)⟩
  | .scanCheck _ =>
      let j : Fin m := ⟨tagIdx b i.1, tagIdx_lt_ceilDiv hb i.2⟩
      ⟨flagIdx k m j, cast (congrArg BaseObj.Prim (impl1Base_flag O b (impl1_hb_pos hb) m j).symm) none⟩

private def impl1NextStep {n k : ℕ} {c : Fin k → ℕ} (O : ScannableSpec k c) (b : ℕ) (hb : 2 ≤ b)
    (hn : 1 ≤ n) (hk : 1 ≤ k) (i : Fin n) {op : ScannableOp O}
    (st : Impl1Active O (ceilDiv n (b - 1)) op) :
    (impl1Base O b (impl1_hb_pos hb) (ceilDiv n (b - 1)) (impl1NextAct O b hb i st).1).Resp →
      Impl1Active O (ceilDiv n (b - 1)) op ⊕ ScannableResp O op :=
  let m := ceilDiv n (b - 1)
  match st with
  | .applyC y p => fun resp =>
      let r : O.Resp y := cast (congrArg BaseObj.Resp (impl1Base_comp O b (impl1_hb_pos hb) m y)) resp
      .inl (.applyClear y p r ⟨0, one_le_ceilDiv hn (by omega)⟩)
  | .applyClear y p r j => fun _ =>
      if hj : j.1 + 1 < m then .inl (.applyClear y p r ⟨j.1 + 1, hj⟩) else .inr r
  | .scanWrite => fun _ =>
      .inl (.scanCollect ⟨0, hk⟩ (zeroVec O.c_pos))
  | .scanCollect idx acc => fun resp =>
      let r : O.Resp idx :=
        cast (congrArg BaseObj.Resp (impl1Base_comp O b (impl1_hb_pos hb) m idx)) resp
      let acc' := Function.update acc idx (O.readDecode idx r)
      if h : idx.1 + 1 < k then .inl (.scanCollect ⟨idx.1 + 1, h⟩ acc') else .inl (.scanCheck acc')
  | .scanCheck acc => fun resp =>
      let j : Fin m := ⟨tagIdx b i.1, tagIdx_lt_ceilDiv hb i.2⟩
      let w : Fin b := cast (congrArg BaseObj.Resp (impl1Base_flag O b (impl1_hb_pos hb) m j)) resp
      if w.1 = tagVal b i.1 then .inr acc else .inl .scanWrite

/-- **Implementation 1** (`Ovens 2022, Section 2`) as a `SharedMemImpl` over `k` component objects
and `ceilDiv n (b - 1)` `b`-bounded read/write registers (`allowedOp p op := p.val = 0 ∨ op = .inr ()`). -/
@[reducible] def impl1 {n k : ℕ} {c : Fin k → ℕ} (O : ScannableSpec k c) (b : ℕ) (hb : 2 ≤ b)
    (hn : 1 ≤ n) (hk : 1 ≤ k) : SharedMemImpl n O where
  numBase := k + ceilDiv n (b - 1)
  base := impl1Base O b (impl1_hb_pos hb) (ceilDiv n (b - 1))
  ActiveState _ := Impl1Active O (ceilDiv n (b - 1))
  allowedOp p op := p.val = 0 ∨ op = .inr ()
  initActive := impl1InitActive O (ceilDiv n (b - 1))
  nextAct {i _} := impl1NextAct O b hb i
  nextStep {i _} := impl1NextStep O b hb hn hk i

/-- Number of shared base objects used by `impl1` equals `k + ceilDiv n (b - 1)`. -/
theorem impl1_numBase {n k : ℕ} {c : Fin k → ℕ} (O : ScannableSpec k c) (b : ℕ) (hb : 2 ≤ b)
    (hn : 1 ≤ n) (hk : 1 ≤ k) : (impl1 O b hb hn hk).numBase = k + ceilDiv n (b - 1) := rfl

/-- Each component base object `compIdx y` has domain size `c y`. -/
theorem impl1_base_card_comp {n k : ℕ} {c : Fin k → ℕ} (O : ScannableSpec k c) (b : ℕ)
    (hb : 2 ≤ b) (hn : 1 ≤ n) (hk : 1 ≤ k) (y : Fin k) :
    @Fintype.card ((impl1 O b hb hn hk).base (compIdx k (ceilDiv n (b - 1)) y)).Dom
      ((impl1 O b hb hn hk).base (compIdx k (ceilDiv n (b - 1)) y)).fintypeDom = c y :=
  (congrArg (fun B : BaseObj => @Fintype.card B.Dom B.fintypeDom)
    (impl1Base_comp O b (impl1_hb_pos hb) (ceilDiv n (b - 1)) y)).trans (Fintype.card_fin (c y))

/-- Each flag base object `flagIdx j` has domain size `b` (`b`-bounded). -/
theorem impl1_base_card_flag {n k : ℕ} {c : Fin k → ℕ} (O : ScannableSpec k c) (b : ℕ)
    (hb : 2 ≤ b) (hn : 1 ≤ n) (hk : 1 ≤ k) (j : Fin (ceilDiv n (b - 1))) :
    @Fintype.card ((impl1 O b hb hn hk).base (flagIdx k (ceilDiv n (b - 1)) j)).Dom
      ((impl1 O b hb hn hk).base (flagIdx k (ceilDiv n (b - 1)) j)).fintypeDom = b :=
  (congrArg (fun B : BaseObj => @Fintype.card B.Dom B.fintypeDom)
    (impl1Base_flag O b (impl1_hb_pos hb) (ceilDiv n (b - 1)) j)).trans (Fintype.card_fin b)

/-- Injectivity of the `(flagIdx, tagVal)` assignment across all `n` processes in `impl1`. -/
theorem impl1_tag_injective {n : ℕ} {b : ℕ} (hb : 2 ≤ b) (i₁ i₂ : Fin n)
    (h : tagPair b i₁.1 = tagPair b i₂.1) : i₁ = i₂ :=
  Fin.ext (tagPair_injective hb h)

/-- `impl1` satisfies `SingleUpdater`: only `p₀` invokes `Apply`. -/
theorem impl1_singleUpdater {n k : ℕ} {c : Fin k → ℕ} (O : ScannableSpec k c) (b : ℕ)
    (hb : 2 ≤ b) (hn : 1 ≤ n) (hk : 1 ≤ k) : SingleUpdater (impl1 O b hb hn hk) :=
  fun _ _ hp hall => hall.elim (fun h => absurd h hp) id

/-- `impl1` supports all `Apply` operations on process `p₀`. -/
theorem impl1_supportsAllApply {n k : ℕ} {c : Fin k → ℕ} (O : ScannableSpec k c) (b : ℕ)
    (hb : 2 ≤ b) (hn : 1 ≤ n) (hk : 1 ≤ k) : SupportsAllApply (impl1 O b hb hn hk) ⟨0, hn⟩ :=
  fun _ _ => Or.inl rfl

/-- `impl1` supports `Scan` for every process `i : Fin n`. -/
theorem impl1_supportsAllScan {n k : ℕ} {c : Fin k → ℕ} (O : ScannableSpec k c) (b : ℕ)
    (hb : 2 ≤ b) (hn : 1 ≤ n) (hk : 1 ≤ k) : SupportsAllScan (impl1 O b hb hn hk) :=
  fun _ => Or.inr rfl

/-- Read component value `y : Fin k` from configuration `C` of `impl1`. -/
def getComp {n k b : ℕ} {c : Fin k → ℕ} {O : ScannableSpec k c} {hb : 2 ≤ b} {hn : 1 ≤ n}
    {hk : 1 ≤ k} (C : Config (impl1 O b hb hn hk)) (y : Fin k) : Fin (c y) :=
  cast (congrArg BaseObj.Dom (impl1Base_comp O b (impl1_hb_pos hb) (ceilDiv n (b - 1)) y))
    (C.baseVal (compIdx k (ceilDiv n (b - 1)) y))

/-- Read flag register `j : Fin (ceilDiv n (b - 1))` from configuration `C` of `impl1`. -/
def getFlag {n k b : ℕ} {c : Fin k → ℕ} {O : ScannableSpec k c} {hb : 2 ≤ b} {hn : 1 ≤ n}
    {hk : 1 ≤ k} (C : Config (impl1 O b hb hn hk)) (j : Fin (ceilDiv n (b - 1))) : Fin b :=
  cast (congrArg BaseObj.Dom (impl1Base_flag O b (impl1_hb_pos hb) (ceilDiv n (b - 1)) j))
    (C.baseVal (flagIdx k (ceilDiv n (b - 1)) j))

private theorem getComp_init {n k b : ℕ} {c : Fin k → ℕ} {O : ScannableSpec k c} {hb : 2 ≤ b}
    {hn : 1 ≤ n} {hk : 1 ≤ k} (y : Fin k) :
    getComp (initConfig (impl1 O b hb hn hk)) y = ⟨0, O.c_pos y⟩ :=
  baseObj_init_cast (impl1Base_comp O b (impl1_hb_pos hb) (ceilDiv n (b - 1)) y)

private theorem getFlag_init {n k b : ℕ} {c : Fin k → ℕ} {O : ScannableSpec k c} {hb : 2 ≤ b}
    {hn : 1 ≤ n} {hk : 1 ≤ k} (j : Fin (ceilDiv n (b - 1))) :
    getFlag (initConfig (impl1 O b hb hn hk)) j = ⟨0, impl1_hb_pos hb⟩ :=
  baseObj_init_cast (impl1Base_flag O b (impl1_hb_pos hb) (ceilDiv n (b - 1)) j)

private theorem getComp_update_self {n k b : ℕ} {c : Fin k → ℕ} {O : ScannableSpec k c}
    {hb : 2 ≤ b} {hn : 1 ≤ n} {hk : 1 ≤ k} (C : Config (impl1 O b hb hn hk)) (y : Fin k)
    (op : O.Op y)
    {hP : (compBaseObj O y).Prim = (impl1Base O b (impl1_hb_pos hb) (ceilDiv n (b - 1))
      (compIdx k (ceilDiv n (b - 1)) y)).Prim}
    {hR : (impl1Base O b (impl1_hb_pos hb) (ceilDiv n (b - 1))
      (compIdx k (ceilDiv n (b - 1)) y)).Resp = (compBaseObj O y).Resp}
    (ps : (i : Fin n) → Option (Σ o, (impl1 O b hb hn hk).ActiveState i o)) :
    let m := ceilDiv n (b - 1)
    let x := compIdx k m y
    let res := (impl1Base O b (impl1_hb_pos hb) m x).spec (C.baseVal x) (cast hP op)
    let C' : Config (impl1 O b hb hn hk) := ⟨Function.update C.baseVal x res.1, ps⟩
    getComp C' y = (O.compStep y (getComp C y) op).1 ∧
    cast hR res.2 = (O.compStep y (getComp C y) op).2 := by
  dsimp only [getComp]
  have hf := baseObj_spec_cast_any (impl1Base_comp O b (impl1_hb_pos hb) (ceilDiv n (b - 1)) y)
    (congrArg BaseObj.Dom (impl1Base_comp O b (impl1_hb_pos hb) (ceilDiv n (b - 1)) y)) hP hR
    (C.baseVal (compIdx k (ceilDiv n (b - 1)) y)) op
  simp only [Function.update_self]; exact hf

private theorem getComp_update_ne {n k b : ℕ} {c : Fin k → ℕ} {O : ScannableSpec k c}
    {hb : 2 ≤ b} {hn : 1 ≤ n} {hk : 1 ≤ k} (C : Config (impl1 O b hb hn hk))
    {x : Fin (k + ceilDiv n (b - 1))} {v : ((impl1 O b hb hn hk).base x).Dom}
    {ps : (i : Fin n) → Option (Σ o, (impl1 O b hb hn hk).ActiveState i o)}
    (y : Fin k) (hne : compIdx k (ceilDiv n (b - 1)) y ≠ x) :
    getComp (⟨Function.update C.baseVal x v, ps⟩ : Config (impl1 O b hb hn hk)) y = getComp C y := by
  simp only [getComp, Function.update_of_ne hne]

private theorem getFlag_update_self {n k b : ℕ} {c : Fin k → ℕ} {O : ScannableSpec k c}
    {hb : 2 ≤ b} {hn : 1 ≤ n} {hk : 1 ≤ k} (C : Config (impl1 O b hb hn hk))
    (j : Fin (ceilDiv n (b - 1))) (prim0 : Option (Fin b))
    {hP : (flagBaseObj b (impl1_hb_pos hb)).Prim = (impl1Base O b (impl1_hb_pos hb)
      (ceilDiv n (b - 1)) (flagIdx k (ceilDiv n (b - 1)) j)).Prim}
    {hR : (impl1Base O b (impl1_hb_pos hb) (ceilDiv n (b - 1))
      (flagIdx k (ceilDiv n (b - 1)) j)).Resp = (flagBaseObj b (impl1_hb_pos hb)).Resp}
    (ps : (i : Fin n) → Option (Σ o, (impl1 O b hb hn hk).ActiveState i o)) :
    let m := ceilDiv n (b - 1)
    let x := flagIdx k m j
    let res := (impl1Base O b (impl1_hb_pos hb) m x).spec (C.baseVal x) (cast hP prim0)
    let C' : Config (impl1 O b hb hn hk) := ⟨Function.update C.baseVal x res.1, ps⟩
    (match prim0 with
     | none => getFlag C' j = getFlag C j ∧ cast hR res.2 = getFlag C j
     | some w => getFlag C' j = w ∧ cast hR res.2 = w) := by
  dsimp only [getFlag]
  have hf := baseObj_spec_cast_any (impl1Base_flag O b (impl1_hb_pos hb) (ceilDiv n (b - 1)) j)
    (congrArg BaseObj.Dom (impl1Base_flag O b (impl1_hb_pos hb) (ceilDiv n (b - 1)) j)) hP hR
    (C.baseVal (flagIdx k (ceilDiv n (b - 1)) j)) prim0
  cases prim0 with
  | none => simp only [Function.update_self]; exact hf
  | some w => simp only [Function.update_self]; exact hf

private theorem getFlag_update_ne {n k b : ℕ} {c : Fin k → ℕ} {O : ScannableSpec k c}
    {hb : 2 ≤ b} {hn : 1 ≤ n} {hk : 1 ≤ k} (C : Config (impl1 O b hb hn hk))
    {x : Fin (k + ceilDiv n (b - 1))} {v : ((impl1 O b hb hn hk).base x).Dom}
    {ps : (i : Fin n) → Option (Σ o, (impl1 O b hb hn hk).ActiveState i o)}
    (j : Fin (ceilDiv n (b - 1))) (hne : flagIdx k (ceilDiv n (b - 1)) j ≠ x) :
    getFlag (⟨Function.update C.baseVal x v, ps⟩ : Config (impl1 O b hb hn hk)) j = getFlag C j := by
  simp only [getFlag, Function.update_of_ne hne]

/-- Exact characterization of a single `applyC` step in `impl1`. -/
private theorem step_applyC {n k b : ℕ} {c : Fin k → ℕ} {O : ScannableSpec k c} {hb : 2 ≤ b}
    {hn : 1 ≤ n} {hk : 1 ≤ k} (C : Config (impl1 O b hb hn hk)) (p : Fin n) (y : Fin k)
    (op : O.Op y) (stf : Bool) :
    let sf := stepFromActive (impl1 O b hb hn hk) C p (.inl ⟨y, op⟩) stf (.applyC y op)
    let r := (O.compStep y (getComp C y) op).2
    sf.1.proc = p ∧ sf.1.op = .inl ⟨y, op⟩ ∧ sf.1.started = stf ∧ sf.1.finished = none ∧
    sf.1.baseIdx = compIdx k (ceilDiv n (b - 1)) y ∧
    sf.2.procState p = some ⟨.inl ⟨y, op⟩, .applyClear y op r ⟨0, one_le_ceilDiv hn (by omega)⟩⟩ ∧
    (∀ q ≠ p, sf.2.procState q = C.procState q) ∧
    getComp sf.2 y = (O.compStep y (getComp C y) op).1 ∧
    (∀ y' ≠ y, getComp sf.2 y' = getComp C y') ∧
    (∀ j, getFlag sf.2 j = getFlag C j) := by
  dsimp only [stepFromActive, impl1NextAct, impl1NextStep]
  rw [(getComp_update_self C y op (fun i => C.procState i)).2]
  refine ⟨rfl, rfl, rfl, rfl, rfl, Function.update_self ..,
    fun q hq => Function.update_of_ne hq ..,
    (getComp_update_self C y op
      (hR := congrArg BaseObj.Resp (impl1Base_comp O b (impl1_hb_pos hb) (ceilDiv n (b - 1)) y))
      _).1,
    fun y' hy' => getComp_update_ne C y' (fun e => hy' (compIdx_inj e)),
    fun j => getFlag_update_ne C j (compIdx_ne_flagIdx y j).symm⟩

/-- Exact characterization of a single `applyClear` step in `impl1`. -/
private theorem step_applyClear {n k b : ℕ} {c : Fin k → ℕ} {O : ScannableSpec k c} {hb : 2 ≤ b}
    {hn : 1 ≤ n} {hk : 1 ≤ k} (C : Config (impl1 O b hb hn hk)) (p : Fin n) (y : Fin k)
    (op : O.Op y) (r : O.Resp y) (j : Fin (ceilDiv n (b - 1))) (stf : Bool) :
    let m := ceilDiv n (b - 1)
    let sf := stepFromActive (impl1 O b hb hn hk) C p (.inl ⟨y, op⟩) stf (.applyClear y op r j)
    sf.1.proc = p ∧ sf.1.op = .inl ⟨y, op⟩ ∧ sf.1.started = stf ∧
    sf.1.baseIdx = flagIdx k m j ∧
    (⟨sf.1.baseIdx, sf.1.prim⟩ : Σ x, ((impl1 O b hb hn hk).base x).Prim) =
      ⟨flagIdx k m j, cast (congrArg BaseObj.Prim (impl1Base_flag O b (impl1_hb_pos hb) m j).symm)
        (some ⟨0, impl1_hb_pos hb⟩)⟩ ∧
    getFlag sf.2 j = ⟨0, impl1_hb_pos hb⟩ ∧
    (∀ j' ≠ j, getFlag sf.2 j' = getFlag C j') ∧
    (∀ y', getComp sf.2 y' = getComp C y') ∧
    (∀ q ≠ p, sf.2.procState q = C.procState q) ∧
    (∀ hj : j.1 + 1 < m, sf.1.finished = none ∧
      sf.2.procState p = some ⟨.inl ⟨y, op⟩, .applyClear y op r ⟨j.1 + 1, hj⟩⟩) ∧
    (¬ j.1 + 1 < m →
      (⟨sf.1.op, sf.1.finished⟩ : Σ o, Option (ScannableResp O o)) = ⟨.inl ⟨y, op⟩, some r⟩ ∧
      sf.1.finished.isSome = true ∧ sf.2.procState p = none) := by
  intro m sf
  dsimp only [sf, stepFromActive, impl1NextAct, impl1NextStep]
  by_cases hj : j.1 + 1 < m
  · have hd : (if hj' : j.1 + 1 < m then
        (Sum.inl (.applyClear y op r ⟨j.1 + 1, hj'⟩) :
          Impl1Active O m (.inl ⟨y, op⟩) ⊕ ScannableResp O (.inl ⟨y, op⟩))
      else Sum.inr r) = .inl (.applyClear y op r ⟨j.1 + 1, hj⟩) := by
      simp only [hj, ↓reduceDIte]
    rw [hd]; dsimp only
    exact ⟨rfl, rfl, rfl, rfl, rfl,
      (getFlag_update_self C j (some ⟨0, impl1_hb_pos hb⟩)
        (hR := congrArg BaseObj.Resp (impl1Base_flag O b (impl1_hb_pos hb) m j)) _).1,
      fun j' hj' => getFlag_update_ne C j' (fun e => hj' (flagIdx_inj e)),
      fun y' => getComp_update_ne C y' (compIdx_ne_flagIdx y' j),
      fun q hq => Function.update_of_ne hq ..,
      fun _ => ⟨rfl, Function.update_self ..⟩, fun h => absurd hj h⟩
  · have hd : (if hj' : j.1 + 1 < m then
        (Sum.inl (.applyClear y op r ⟨j.1 + 1, hj'⟩) :
          Impl1Active O m (.inl ⟨y, op⟩) ⊕ ScannableResp O (.inl ⟨y, op⟩))
      else Sum.inr r) = .inr r := by
      simp only [hj, ↓reduceDIte]
    rw [hd]; dsimp only
    exact ⟨rfl, rfl, rfl, rfl, rfl,
      (getFlag_update_self C j (some ⟨0, impl1_hb_pos hb⟩)
        (hR := congrArg BaseObj.Resp (impl1Base_flag O b (impl1_hb_pos hb) m j)) _).1,
      fun j' hj' => getFlag_update_ne C j' (fun e => hj' (flagIdx_inj e)),
      fun y' => getComp_update_ne C y' (compIdx_ne_flagIdx y' j),
      fun q hq => Function.update_of_ne hq ..,
      fun h => absurd h hj, fun _ => ⟨rfl, rfl, Function.update_self ..⟩⟩

/-- Exact characterization of a single `scanWrite` step in `impl1`. -/
private theorem step_scanWrite {n k b : ℕ} {c : Fin k → ℕ} {O : ScannableSpec k c} {hb : 2 ≤ b}
    {hn : 1 ≤ n} {hk : 1 ≤ k} (C : Config (impl1 O b hb hn hk)) (p : Fin n) (stf : Bool) :
    let m := ceilDiv n (b - 1)
    let j : Fin m := ⟨tagIdx b p.1, tagIdx_lt_ceilDiv hb p.2⟩
    let v : Fin b := ⟨tagVal b p.1, (tagVal_bounds hb p.1).2⟩
    let sf := stepFromActive (impl1 O b hb hn hk) C p (.inr ()) stf .scanWrite
    sf.1.proc = p ∧ sf.1.op = .inr () ∧ sf.1.started = stf ∧ sf.1.finished = none ∧
    sf.1.baseIdx = flagIdx k m j ∧
    (⟨sf.1.baseIdx, sf.1.prim⟩ : Σ x, ((impl1 O b hb hn hk).base x).Prim) =
      ⟨flagIdx k m j, cast (congrArg BaseObj.Prim (impl1Base_flag O b (impl1_hb_pos hb) m j).symm)
        (some v)⟩ ∧
    sf.2.procState p = some ⟨.inr (), .scanCollect ⟨0, hk⟩ (zeroVec O.c_pos)⟩ ∧
    getFlag sf.2 j = v ∧
    (∀ j' ≠ j, getFlag sf.2 j' = getFlag C j') ∧
    (∀ y', getComp sf.2 y' = getComp C y') ∧
    (∀ q ≠ p, sf.2.procState q = C.procState q) := by
  intro m j v sf
  dsimp only [sf, stepFromActive, impl1NextAct, impl1NextStep]
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, Function.update_self ..,
    (getFlag_update_self C j (some v)
      (hR := congrArg BaseObj.Resp (impl1Base_flag O b (impl1_hb_pos hb) m j)) _).1,
    fun j' hj' => getFlag_update_ne C j' (fun e => hj' (flagIdx_inj e)),
    fun y' => getComp_update_ne C y' (compIdx_ne_flagIdx y' j),
    fun q hq => Function.update_of_ne hq ..⟩

/-- Exact characterization of a single `scanCollect` step in `impl1`. -/
private theorem step_scanCollect {n k b : ℕ} {c : Fin k → ℕ} {O : ScannableSpec k c} {hb : 2 ≤ b}
    {hn : 1 ≤ n} {hk : 1 ≤ k} (C : Config (impl1 O b hb hn hk)) (p : Fin n) (idx : Fin k)
    (acc : Vec c) (stf : Bool) :
    let acc' := Function.update acc idx (getComp C idx)
    let sf := stepFromActive (impl1 O b hb hn hk) C p (.inr ()) stf (.scanCollect idx acc)
    sf.1.proc = p ∧ sf.1.op = .inr () ∧ sf.1.started = stf ∧ sf.1.finished = none ∧
    sf.1.baseIdx = compIdx k (ceilDiv n (b - 1)) idx ∧
    (∀ y', getComp sf.2 y' = getComp C y') ∧
    (∀ j, getFlag sf.2 j = getFlag C j) ∧
    (∀ q ≠ p, sf.2.procState q = C.procState q) ∧
    (∀ hlt : idx.1 + 1 < k,
      sf.2.procState p = some ⟨.inr (), .scanCollect ⟨idx.1 + 1, hlt⟩ acc'⟩) ∧
    (¬ idx.1 + 1 < k → sf.2.procState p = some ⟨.inr (), .scanCheck acc'⟩) := by
  intro acc' sf
  dsimp only [sf, stepFromActive, impl1NextAct, impl1NextStep]
  rw [(getComp_update_self C idx (O.readOp idx) (fun i => C.procState i)).2,
    O.readOp_resp idx (getComp C idx)]
  have hcomp_eq : ∀ {hP} ps y', getComp (⟨Function.update C.baseVal (compIdx k (ceilDiv n (b - 1)) idx)
      ((impl1Base O b (impl1_hb_pos hb) (ceilDiv n (b - 1)) (compIdx k (ceilDiv n (b - 1)) idx)).spec
        (C.baseVal (compIdx k (ceilDiv n (b - 1)) idx)) (cast hP (O.readOp idx))).1, ps⟩ :
      Config (impl1 O b hb hn hk)) y' = getComp C y' := fun ps y' => by
    by_cases hy : y' = idx
    · subst hy
      rw [(getComp_update_self C y' (O.readOp y') (hR := congrArg BaseObj.Resp
        (impl1Base_comp O b (impl1_hb_pos hb) (ceilDiv n (b - 1)) y')) ps).1]
      exact O.readOp_val y' (getComp C y')
    · exact getComp_update_ne C y' (fun e => hy (compIdx_inj e))
  by_cases hlt : idx.1 + 1 < k
  · have hd : (if h : idx.1 + 1 < k then
        (Sum.inl (.scanCollect ⟨idx.1 + 1, h⟩ (Function.update acc idx (getComp C idx))) :
          Impl1Active O (ceilDiv n (b - 1)) (.inr ()) ⊕ ScannableResp O (.inr ()))
      else Sum.inl (.scanCheck (Function.update acc idx (getComp C idx)))) =
        .inl (.scanCollect ⟨idx.1 + 1, hlt⟩ acc') := by
      simp only [hlt, ↓reduceDIte]; rfl
    rw [hd]; dsimp only
    exact ⟨rfl, rfl, rfl, rfl, rfl, hcomp_eq _,
      fun j => getFlag_update_ne C j (compIdx_ne_flagIdx idx j).symm,
      fun q hq => Function.update_of_ne hq ..,
      fun _ => Function.update_self .., fun h => absurd hlt h⟩
  · have hd : (if h : idx.1 + 1 < k then
        (Sum.inl (.scanCollect ⟨idx.1 + 1, h⟩ (Function.update acc idx (getComp C idx))) :
          Impl1Active O (ceilDiv n (b - 1)) (.inr ()) ⊕ ScannableResp O (.inr ()))
      else Sum.inl (.scanCheck (Function.update acc idx (getComp C idx)))) =
        .inl (.scanCheck acc') := by
      simp only [hlt, ↓reduceDIte]; rfl
    rw [hd]; dsimp only
    exact ⟨rfl, rfl, rfl, rfl, rfl, hcomp_eq _,
      fun j => getFlag_update_ne C j (compIdx_ne_flagIdx idx j).symm,
      fun q hq => Function.update_of_ne hq ..,
      fun h => absurd h hlt, fun _ => Function.update_self ..⟩

/-- Exact characterization of a single `scanCheck` step in `impl1`. -/
private theorem step_scanCheck {n k b : ℕ} {c : Fin k → ℕ} {O : ScannableSpec k c} {hb : 2 ≤ b}
    {hn : 1 ≤ n} {hk : 1 ≤ k} (C : Config (impl1 O b hb hn hk)) (p : Fin n) (acc : Vec c)
    (stf : Bool) :
    let m := ceilDiv n (b - 1)
    let j : Fin m := ⟨tagIdx b p.1, tagIdx_lt_ceilDiv hb p.2⟩
    let sf := stepFromActive (impl1 O b hb hn hk) C p (.inr ()) stf (.scanCheck acc)
    sf.1.proc = p ∧ sf.1.op = .inr () ∧ sf.1.started = stf ∧
    sf.1.baseIdx = flagIdx k m j ∧
    (⟨sf.1.baseIdx, sf.1.prim⟩ : Σ x, ((impl1 O b hb hn hk).base x).Prim) =
      ⟨flagIdx k m j, cast (congrArg BaseObj.Prim (impl1Base_flag O b (impl1_hb_pos hb) m j).symm)
        none⟩ ∧
    (∀ y', getComp sf.2 y' = getComp C y') ∧
    (∀ j', getFlag sf.2 j' = getFlag C j') ∧
    (∀ q ≠ p, sf.2.procState q = C.procState q) ∧
    ((getFlag C j).1 = tagVal b p.1 →
      (⟨sf.1.op, sf.1.finished⟩ : Σ o, Option (ScannableResp O o)) = ⟨.inr (), some acc⟩ ∧
      sf.1.finished.isSome = true ∧ sf.2.procState p = none) ∧
    ((getFlag C j).1 ≠ tagVal b p.1 →
      sf.1.finished = none ∧ sf.2.procState p = some ⟨.inr (), .scanWrite⟩) := by
  intro m j sf
  dsimp only [sf, stepFromActive, impl1NextAct, impl1NextStep]
  rw [(getFlag_update_self C j none (fun i => C.procState i)).2]
  have hget : ∀ {hP} ps j', getFlag (⟨Function.update C.baseVal (flagIdx k m j)
      ((impl1Base O b (impl1_hb_pos hb) m (flagIdx k m j)).spec (C.baseVal (flagIdx k m j))
        (cast hP none)).1, ps⟩ : Config (impl1 O b hb hn hk)) j' = getFlag C j' := fun {hP} ps j' => by
    by_cases hj' : j' = j
    · subst hj'
      exact (getFlag_update_self C j none (hR := congrArg BaseObj.Resp
        (impl1Base_flag O b (impl1_hb_pos hb) m j)) ps).1
    · exact getFlag_update_ne C j' (fun e => hj' (flagIdx_inj e))
  by_cases hf : (getFlag C j).1 = tagVal b p.1
  · have hd : (if (getFlag C j).1 = tagVal b p.1 then
        (Sum.inr acc : Impl1Active O m (.inr ()) ⊕ ScannableResp O (.inr ()))
      else Sum.inl .scanWrite) = .inr acc := by
      simp only [hf, ↓reduceIte]
    rw [hd]; dsimp only
    exact ⟨rfl, rfl, rfl, rfl, rfl,
      fun y' => getComp_update_ne C y' (compIdx_ne_flagIdx y' j),
      fun j' => hget _ j', fun q hq => Function.update_of_ne hq ..,
      fun _ => ⟨rfl, rfl, Function.update_self ..⟩, fun h => absurd hf h⟩
  · have hd : (if (getFlag C j).1 = tagVal b p.1 then
        (Sum.inr acc : Impl1Active O m (.inr ()) ⊕ ScannableResp O (.inr ())) else
        .inl .scanWrite) = .inl .scanWrite := by
      simp only [hf, ↓reduceIte]
    rw [hd]; dsimp only
    exact ⟨rfl, rfl, rfl, rfl, rfl,
      fun y' => getComp_update_ne C y' (compIdx_ne_flagIdx y' j),
      fun j' => hget _ j', fun q hq => Function.update_of_ne hq ..,
      fun h => absurd h hf, fun _ => ⟨rfl, Function.update_self ..⟩⟩

end Impl1Def

/-! ## Section 3: Obstruction-Freedom (`impl1_obstructionFree`) -/

section ObstructionFreedomSec

private theorem stepExec_cont_eq {n k : ℕ} {c : Fin k → ℕ} {O : ScannableSpec k c}
    (I : SharedMemImpl n O) {C : Config I} (p : Fin n) {op : ScannableOp O}
    (st : I.ActiveState p op) (hps : C.procState p = some ⟨op, st⟩) :
    stepExec I C ⟨p, none⟩ = some (stepFromActive I C p op false st) := by
  unfold stepExec; rw [hps]

private theorem runExec_tr_pos_of_ne {n k : ℕ} {c : Fin k → ℕ} {O : ScannableSpec k c}
    {I : SharedMemImpl n O} {C C' : Config I} {β : List (SchedAction (n := n) O)}
    {tr : List (StepOutcome I)} (hrun : runExec I C β = some (tr, C'))
    (hne : C'.procState ≠ C.procState) : 0 < tr.length := by
  cases β with
  | nil => simp [runExec] at hrun; exact absurd (congrArg Config.procState hrun.2.symm) hne
  | cons _ _ => rw [runExec_length hrun]; simp

private theorem cons_step_fin_iff {n k : ℕ} {c : Fin k → ℕ} {O : ScannableSpec k c}
    {I : SharedMemImpl n O} (out : StepOutcome I) (tr : List (StepOutcome I))
    (hnone : out.finished = none) (hne : 0 < tr.length)
    (htr : ∀ u (hu : u < tr.length), (tr[u]).finished.isSome ↔ u + 1 = tr.length) :
    ∀ idx (hidx : idx < (out :: tr).length),
      ((out :: tr)[idx]).finished.isSome ↔ idx + 1 = (out :: tr).length := by
  intro idx hidx; cases idx with
  | zero => simp [hnone, hne.ne']
  | succ idx' =>
      simp only [List.length_cons, Nat.succ_lt_succ_iff] at hidx
      simpa [List.getElem_cons_succ, Nat.succ_inj] using htr idx' hidx

private theorem solo_applyClear {n k b : ℕ} {c : Fin k → ℕ} (O : ScannableSpec k c) (hb : 2 ≤ b)
    (hn : 1 ≤ n) (hk : 1 ≤ k) (p : Fin n) (y : Fin k) (op : O.Op y) (r : O.Resp y) :
    ∀ (d : ℕ) (j : Fin (ceilDiv n (b - 1))) (C : Config (impl1 O b hb hn hk)),
      d = ceilDiv n (b - 1) - j.1 →
      C.procState p = some ⟨.inl ⟨y, op⟩, .applyClear y op r j⟩ →
      ∃ (β : List (SchedAction (n := n) O)) (tr : List (StepOutcome (impl1 O b hb hn hk)))
        (C' : Config (impl1 O b hb hn hk)),
        runExec (impl1 O b hb hn hk) C β = some (tr, C') ∧
        IsOnlyOn O (fun q => q = p) β ∧ (∀ out ∈ tr, out.started = false) ∧
        C'.procState p = none ∧
        (∀ idx (hidx : idx < tr.length), (tr[idx]).finished.isSome ↔ idx + 1 = tr.length)
  | 0, j, _, hd, _ => by have := j.2; exfalso; omega
  | d + 1, j, C, hd, hps => by
      have hj_lt := j.2
      have hs := stepExec_cont_eq (impl1 O b hb hn hk) p (.applyClear y op r j) hps
      let sf := stepFromActive (impl1 O b hb hn hk) C p (.inl ⟨y, op⟩) false (.applyClear y op r j)
      have hst_all := step_applyClear C p y op r j false
      by_cases hj : j.1 + 1 < ceilDiv n (b - 1)
      · obtain ⟨hfin, hps'⟩ := hst_all.2.2.2.2.2.2.2.2.2.1 hj
        have hd' : d = ceilDiv n (b - 1) - (⟨j.1 + 1, hj⟩ : Fin (ceilDiv n (b - 1))).1 := by
          dsimp only; omega
        obtain ⟨β, tr, C', hrun, honly, hst', hidle, hfin_tr⟩ :=
          solo_applyClear O hb hn hk p y op r d ⟨j.1 + 1, hj⟩ sf.2 hd' hps'
        have hlen : 0 < tr.length := runExec_tr_pos_of_ne hrun (fun heq => by
          have := congrFun heq p; rw [hidle, hps'] at this; simp at this)
        exact ⟨⟨p, none⟩ :: β, sf.1 :: tr, C',
          by dsimp only [sf] at hrun ⊢; simp [runExec, hs, hrun],
          fun a ha => (List.mem_cons.1 ha).elim (fun e => e ▸ rfl) (honly a),
          fun o ho => (List.mem_cons.1 ho).elim (fun e => e ▸ hst_all.2.2.1) (hst' o),
          hidle, cons_step_fin_iff sf.1 tr hfin hlen hfin_tr⟩
      · obtain ⟨_, hfin, hidle⟩ := hst_all.2.2.2.2.2.2.2.2.2.2 hj
        refine ⟨[⟨p, none⟩], [sf.1], sf.2, by dsimp only [sf]; simp [runExec, hs],
          fun a ha => by rw [List.mem_singleton.1 ha],
          fun o ho => by rw [List.mem_singleton.1 ho]; exact hst_all.2.2.1, hidle, ?_⟩
        intro idx hidx; have : idx = 0 := by simp at hidx; omega
        subst this; dsimp only [sf]; simp [hfin]

private theorem solo_scanCheck_true {n k b : ℕ} {c : Fin k → ℕ} (O : ScannableSpec k c) (hb : 2 ≤ b)
    (hn : 1 ≤ n) (hk : 1 ≤ k) (p : Fin n) (acc : Vec c) (C : Config (impl1 O b hb hn hk))
    (hps : C.procState p = some ⟨.inr (), .scanCheck acc⟩)
    (hflag : (getFlag C ⟨tagIdx b p.1, tagIdx_lt_ceilDiv hb p.2⟩).1 = tagVal b p.1) :
    ∃ (β : List (SchedAction (n := n) O)) (tr : List (StepOutcome (impl1 O b hb hn hk)))
      (C' : Config (impl1 O b hb hn hk)),
      runExec (impl1 O b hb hn hk) C β = some (tr, C') ∧
      IsOnlyOn O (fun q => q = p) β ∧ (∀ out ∈ tr, out.started = false) ∧
      C'.procState p = none ∧
      (∀ idx (hidx : idx < tr.length), (tr[idx]).finished.isSome ↔ idx + 1 = tr.length) := by
  have hs := stepExec_cont_eq (impl1 O b hb hn hk) p (.scanCheck acc) hps
  let sf := stepFromActive (impl1 O b hb hn hk) C p (.inr ()) false (.scanCheck acc)
  have hst := step_scanCheck C p acc false
  obtain ⟨_, hfin, hidle⟩ := hst.2.2.2.2.2.2.2.2.1 hflag
  refine ⟨[⟨p, none⟩], [sf.1], sf.2, by dsimp only [sf]; simp [runExec, hs],
    fun a ha => by rw [List.mem_singleton.1 ha],
    fun o ho => by rw [List.mem_singleton.1 ho]; exact hst.2.2.1, hidle, ?_⟩
  intro idx hidx; have : idx = 0 := by simp at hidx; omega
  subst this; dsimp only [sf]; simp [hfin]

private theorem solo_scanCollect_to_check {n k b : ℕ} {c : Fin k → ℕ} (O : ScannableSpec k c)
    (hb : 2 ≤ b) (hn : 1 ≤ n) (hk : 1 ≤ k) (p : Fin n) :
    ∀ (d : ℕ) (idx : Fin k) (acc : Vec c) (C : Config (impl1 O b hb hn hk)),
      d = k - idx.1 → C.procState p = some ⟨.inr (), .scanCollect idx acc⟩ →
      ∃ (β : List (SchedAction (n := n) O)) (tr : List (StepOutcome (impl1 O b hb hn hk)))
        (C' : Config (impl1 O b hb hn hk)) (acc' : Vec c),
        runExec (impl1 O b hb hn hk) C β = some (tr, C') ∧
        IsOnlyOn O (fun q => q = p) β ∧ (∀ out ∈ tr, out.started = false ∧ out.finished = none) ∧
        C'.procState p = some ⟨.inr (), .scanCheck acc'⟩ ∧
        ∀ j : Fin (ceilDiv n (b - 1)), getFlag C' j = getFlag C j
  | 0, idx, _, _, hd, _ => by have := idx.2; exfalso; omega
  | d + 1, idx, acc, C, hd, hps => by
      have hidx_lt := idx.2
      have hs := stepExec_cont_eq (impl1 O b hb hn hk) p (.scanCollect idx acc) hps
      let sf := stepFromActive (impl1 O b hb hn hk) C p (.inr ()) false (.scanCollect idx acc)
      have hst := step_scanCollect C p idx acc false
      by_cases hlt : idx.1 + 1 < k
      · have hps1 := hst.2.2.2.2.2.2.2.2.1 hlt
        have hd' : d = k - (⟨idx.1 + 1, hlt⟩ : Fin k).1 := by dsimp only; omega
        obtain ⟨β, tr, C', acc', hrun, honly, hst', hchk, hfl⟩ :=
          solo_scanCollect_to_check O hb hn hk p d ⟨idx.1 + 1, hlt⟩ _ sf.2 hd' hps1
        exact ⟨⟨p, none⟩ :: β, sf.1 :: tr, C', acc',
          by dsimp only [sf] at hrun ⊢; simp [runExec, hs, hrun],
          fun a ha => (List.mem_cons.1 ha).elim (fun e => e ▸ rfl) (honly a),
          fun o ho => (List.mem_cons.1 ho).elim (fun e => e ▸ ⟨hst.2.2.1, hst.2.2.2.1⟩) (hst' o),
          hchk, fun j => (hfl j).trans (hst.2.2.2.2.2.2.1 j)⟩
      · exact ⟨[⟨p, none⟩], [sf.1], sf.2, Function.update acc idx (getComp C idx),
          by dsimp only [sf]; simp [runExec, hs],
          fun a ha => by rw [List.mem_singleton.1 ha],
          fun o ho => by rw [List.mem_singleton.1 ho]; exact ⟨hst.2.2.1, hst.2.2.2.1⟩,
          hst.2.2.2.2.2.2.2.2.2 hlt, hst.2.2.2.2.2.2.1⟩

private theorem solo_scanWrite {n k b : ℕ} {c : Fin k → ℕ} (O : ScannableSpec k c) (hb : 2 ≤ b)
    (hn : 1 ≤ n) (hk : 1 ≤ k) (p : Fin n) (C : Config (impl1 O b hb hn hk))
    (hps : C.procState p = some ⟨.inr (), .scanWrite⟩) :
    ∃ (β : List (SchedAction (n := n) O)) (tr : List (StepOutcome (impl1 O b hb hn hk)))
      (C' : Config (impl1 O b hb hn hk)),
      runExec (impl1 O b hb hn hk) C β = some (tr, C') ∧
      IsOnlyOn O (fun q => q = p) β ∧ (∀ out ∈ tr, out.started = false) ∧
      C'.procState p = none ∧
      (∀ u (hu : u < tr.length), (tr[u]).finished.isSome ↔ u + 1 = tr.length) := by
  let j : Fin (ceilDiv n (b - 1)) := ⟨tagIdx b p.1, tagIdx_lt_ceilDiv hb p.2⟩
  have hs := stepExec_cont_eq (impl1 O b hb hn hk) p .scanWrite hps
  let sf := stepFromActive (impl1 O b hb hn hk) C p (.inr ()) false .scanWrite
  have hst := step_scanWrite C p false
  obtain ⟨β₁, tr₁, C₁, acc', hrun₁, honly₁, hst₁, hchk₁, hfl₁⟩ :=
    solo_scanCollect_to_check O hb hn hk p k ⟨0, hk⟩ (zeroVec O.c_pos) sf.2 (by simp) hst.2.2.2.2.2.2.1
  have hflag₁ : (getFlag C₁ j).1 = tagVal b p.1 := by rw [hfl₁ j, hst.2.2.2.2.2.2.2.1]
  obtain ⟨β₂, tr₂, C₂, hrun₂, honly₂, hst₂, hidle₂, hfin₂⟩ :=
    solo_scanCheck_true O hb hn hk p acc' C₁ hchk₁ hflag₁
  have hlen₂ : 0 < tr₂.length := runExec_tr_pos_of_ne hrun₂ (fun heq => by
    have := congrFun heq p; rw [hidle₂, hchk₁] at this; simp at this)
  have hfin_app : ∀ u (hu : u < (tr₁ ++ tr₂).length),
      ((tr₁ ++ tr₂)[u]).finished.isSome ↔ u + 1 = (tr₁ ++ tr₂).length := fun u hu => by
    by_cases hu1 : u < tr₁.length
    · rw [List.getElem_append_left hu1, (hst₁ tr₁[u] (List.getElem_mem hu1)).2]
      simp only [Option.isSome_none, Bool.false_eq_true, false_iff, List.length_append]; omega
    · have hu2 : u - tr₁.length < tr₂.length := by rw [List.length_append] at hu; omega
      rw [List.getElem_append_right (Nat.le_of_not_lt hu1), hfin₂ _ hu2, List.length_append]; omega
  exact ⟨⟨p, none⟩ :: (β₁ ++ β₂), sf.1 :: (tr₁ ++ tr₂), C₂,
    by dsimp only [sf] at hrun₁ ⊢; simp [runExec, hs, runExec_append, hrun₁, hrun₂],
    fun a ha => (List.mem_cons.1 ha).elim (fun e => e ▸ rfl)
      (fun hm => (List.mem_append.1 hm).elim (honly₁ a) (honly₂ a)),
    fun o ho => (List.mem_cons.1 ho).elim (fun e => e ▸ hst.2.2.1)
      (fun hm => (List.mem_append.1 hm).elim (fun h1 => (hst₁ o h1).1) (hst₂ o)),
    hidle₂, cons_step_fin_iff sf.1 (tr₁ ++ tr₂) hst.2.2.2.1
      (by simp [List.length_append]; omega) hfin_app⟩

private theorem solo_scanCheck {n k b : ℕ} {c : Fin k → ℕ} (O : ScannableSpec k c) (hb : 2 ≤ b)
    (hn : 1 ≤ n) (hk : 1 ≤ k) (p : Fin n) (acc : Vec c) (C : Config (impl1 O b hb hn hk))
    (hps : C.procState p = some ⟨.inr (), .scanCheck acc⟩) :
    ∃ (β : List (SchedAction (n := n) O)) (tr : List (StepOutcome (impl1 O b hb hn hk)))
      (C' : Config (impl1 O b hb hn hk)),
      runExec (impl1 O b hb hn hk) C β = some (tr, C') ∧
      IsOnlyOn O (fun q => q = p) β ∧ (∀ out ∈ tr, out.started = false) ∧
      C'.procState p = none ∧
      (∀ u (hu : u < tr.length), (tr[u]).finished.isSome ↔ u + 1 = tr.length) := by
  let j : Fin (ceilDiv n (b - 1)) := ⟨tagIdx b p.1, tagIdx_lt_ceilDiv hb p.2⟩
  by_cases hf : (getFlag C j).1 = tagVal b p.1
  · exact solo_scanCheck_true O hb hn hk p acc C hps hf
  · have hs := stepExec_cont_eq (impl1 O b hb hn hk) p (.scanCheck acc) hps
    let sf := stepFromActive (impl1 O b hb hn hk) C p (.inr ()) false (.scanCheck acc)
    have hst := step_scanCheck C p acc false
    obtain ⟨hfin, hps'⟩ := hst.2.2.2.2.2.2.2.2.2 hf
    obtain ⟨βw, trw, Cw, hrunw, honlyw, hstw, hidlew, hfinw⟩ := solo_scanWrite O hb hn hk p sf.2 hps'
    have hlen : 0 < trw.length := runExec_tr_pos_of_ne hrunw (fun heq => by
      have := congrFun heq p; rw [hidlew, hps'] at this; simp at this)
    exact ⟨⟨p, none⟩ :: βw, sf.1 :: trw, Cw,
      by dsimp only [sf] at hrunw ⊢; simp [runExec, hs, hrunw],
      fun a ha => (List.mem_cons.1 ha).elim (fun e => e ▸ rfl) (honlyw a),
      fun o ho => (List.mem_cons.1 ho).elim (fun e => e ▸ hst.2.2.1) (hstw o),
      hidlew, cons_step_fin_iff sf.1 trw hfin hlen hfinw⟩

/-- **Obstruction-Freedom (`Implementation 1`):** from any reachable configuration where process `p`
is active, `p` running alone completes its operation cleanly without starting new operations. -/
theorem impl1_obstructionFree {n k : ℕ} {c : Fin k → ℕ} (O : ScannableSpec k c) (b : ℕ)
    (hb : 2 ≤ b) (hn : 1 ≤ n) (hk : 1 ≤ k) :
    ObstructionFree (impl1 O b hb hn hk) (initConfig (impl1 O b hb hn hk)) := by
  intro C p _ hsome
  cases hps : C.procState p with
  | none => simp [hps] at hsome
  | some s =>
      rcases s with ⟨op, st⟩
      cases st with
      | applyC y p_op =>
          have hs := stepExec_cont_eq (impl1 O b hb hn hk) p (.applyC y p_op) hps
          let sf := stepFromActive (impl1 O b hb hn hk) C p (.inl ⟨y, p_op⟩) false (.applyC y p_op)
          have hst := step_applyC C p y p_op false
          obtain ⟨β, tr, C', hrun, honly, hst', hidle, hfin_tr⟩ :=
            solo_applyClear O hb hn hk p y p_op _ (ceilDiv n (b - 1)) ⟨0, one_le_ceilDiv hn (by omega)⟩
              sf.2 rfl hst.2.2.2.2.2.1
          have hlen : 0 < tr.length := runExec_tr_pos_of_ne hrun (fun heq => by
            have := congrFun heq p; rw [hidle, hst.2.2.2.2.2.1] at this; simp at this)
          exact ⟨⟨p, none⟩ :: β, sf.1 :: tr, C',
            by dsimp only [sf] at hrun ⊢; simp [runExec, hs, hrun],
            fun a ha => (List.mem_cons.1 ha).elim (fun e => e ▸ rfl) (honly a),
            fun o ho => (List.mem_cons.1 ho).elim (fun e => e ▸ hst.2.2.1) (hst' o),
            hidle, cons_step_fin_iff sf.1 tr hst.2.2.2.1 hlen hfin_tr⟩
      | applyClear y p_op r j =>
          exact solo_applyClear O hb hn hk p y p_op r (ceilDiv n (b - 1) - j.1) j C rfl hps
      | scanWrite =>
          exact solo_scanWrite O hb hn hk p C hps
      | scanCollect idx acc =>
          obtain ⟨β₁, tr₁, C₁, acc', hrun₁, honly₁, hst₁, hchk₁, _⟩ :=
            solo_scanCollect_to_check O hb hn hk p (k - idx.1) idx acc C rfl hps
          obtain ⟨β₂, tr₂, C₂, hrun₂, honly₂, hst₂, hidle₂, hfin₂⟩ :=
            solo_scanCheck O hb hn hk p acc' C₁ hchk₁
          have hlen₂ : 0 < tr₂.length := runExec_tr_pos_of_ne hrun₂ (fun heq => by
            have := congrFun heq p; rw [hidle₂, hchk₁] at this; simp at this)
          refine ⟨β₁ ++ β₂, tr₁ ++ tr₂, C₂, by simp [runExec_append, hrun₁, hrun₂],
            fun a ha => (List.mem_append.1 ha).elim (honly₁ a) (honly₂ a),
            fun o ho => (List.mem_append.1 ho).elim (fun h1 => (hst₁ o h1).1) (hst₂ o), hidle₂, ?_⟩
          intro u hu
          by_cases hu1 : u < tr₁.length
          · rw [List.getElem_append_left hu1, (hst₁ tr₁[u] (List.getElem_mem hu1)).2]
            simp only [Option.isSome_none, Bool.false_eq_true, false_iff, List.length_append]; omega
          · have hu2 : u - tr₁.length < tr₂.length := by rw [List.length_append] at hu; omega
            rw [List.getElem_append_right (Nat.le_of_not_lt hu1), hfin₂ _ hu2, List.length_append]; omega
      | scanCheck acc =>
          exact solo_scanCheck O hb hn hk p acc C hps

end ObstructionFreedomSec

/-! ## Section 4: Clean Collect (`Lemma 1`) and Linearizability (`Theorem 2`) -/

section LinearizabilitySec

private theorem runExec_append_inv {n k : ℕ} {c : Fin k → ℕ} {O : ScannableSpec k c}
    {I : SharedMemImpl n O} :
    ∀ {C₀ C : Config I} {α₁ α₂ : List (SchedAction (n := n) O)}
      {tr : List (StepOutcome I)},
      runExec I C₀ (α₁ ++ α₂) = some (tr, C) →
      ∃ tr₁ C₁ tr₂, runExec I C₀ α₁ = some (tr₁, C₁) ∧
        runExec I C₁ α₂ = some (tr₂, C) ∧ tr = tr₁ ++ tr₂
  | _, _, [], _, _, h => ⟨[], _, _, rfl, h, rfl⟩
  | C₀, C, a :: α₁, α₂, tr, h => by
      simp only [List.cons_append, runExec] at h
      cases hs : stepExec I C₀ a with
      | none => rw [hs] at h; simp at h
      | some p =>
          rcases p with ⟨out, C₁⟩; rw [hs] at h; dsimp only at h
          cases hr : runExec I C₁ (α₁ ++ α₂) with
          | none => rw [hr] at h; simp at h
          | some rc =>
              rw [hr] at h; simp only [Option.some.injEq] at h; rcases h with ⟨rfl, rfl⟩
              obtain ⟨tr₁, C₂, tr₂, h₁, h₂, htr⟩ := runExec_append_inv hr
              exact ⟨out :: tr₁, C₂, tr₂, by simp [runExec, hs, h₁], h₂, by simp [htr]⟩

private theorem take_succ_eq_append {α : Type*} :
    ∀ (l : List α) (d : ℕ) (hd : d < l.length),
      l.take (d + 1) = l.take d ++ [l[d]]
  | [], _, hd => by simp at hd
  | a :: l, 0, _ => rfl
  | a :: l, d + 1, hd => by
      simp only [List.take_succ_cons, List.cons_append, List.getElem_cons_succ]
      congr 1; exact take_succ_eq_append l d (Nat.lt_of_succ_lt_succ hd)

private theorem objValOfTrace_snoc_apply {n k : ℕ} {c : Fin k → ℕ} {O : ScannableSpec k c}
    {I : SharedMemImpl n O} (v₀ : Vec c) (tr : List (StepOutcome I)) (out : StepOutcome I)
    (hs : out.started = true) {y : Fin k} {op : O.Op y} (hop : out.op = .inl ⟨y, op⟩) :
    objValOfTrace v₀ (tr ++ [out]) =
      Function.update (objValOfTrace v₀ tr) y (O.compStep y (objValOfTrace v₀ tr y) op).1 := by
  simp only [objValOfTrace, applyHistory_append, O.applyFold_append]
  have happ : applyHistory [out] = [⟨y, op⟩] := by
    rcases out with ⟨_, op0, st0, _, _, _, _⟩; dsimp only at hs hop; subst hs; subst hop; rfl
  rw [happ]; rfl

private theorem objValOfTrace_snoc_noop {n k : ℕ} {c : Fin k → ℕ} {O : ScannableSpec k c}
    {I : SharedMemImpl n O} (v₀ : Vec c) (tr : List (StepOutcome I)) (out : StepOutcome I)
    (h : out.started = false ∨ out.op = .inr ()) :
    objValOfTrace v₀ (tr ++ [out]) = objValOfTrace v₀ tr := by
  simp only [objValOfTrace, applyHistory_append, O.applyFold_append]
  have happ : applyHistory [out] = [] := by
    rcases out with ⟨_, op0, st0, _, _, _, _⟩; dsimp only at h
    rcases h with rfl | rfl
    · cases op0 <;> rfl
    · cases st0 <;> rfl
  rw [happ]; rfl

private theorem objValOfTrace_snoc_of_not_apply {n k : ℕ} {c : Fin k → ℕ} {O : ScannableSpec k c}
    {I : SharedMemImpl n O} (v₀ : Vec c) (tr : List (StepOutcome I)) (out : StepOutcome I)
    (h : isApplyStep out = false) :
    objValOfTrace v₀ (tr ++ [out]) = objValOfTrace v₀ tr := by
  apply objValOfTrace_snoc_noop
  rcases out with ⟨_, op0, st0, _, _, _, _⟩; simp only [isApplyStep] at h
  cases st0
  · exact .inl rfl
  · cases op0 with
    | inl _ => simp at h
    | inr u => exact .inr (by cases u; rfl)

private theorem isApplyStep_elim {n k : ℕ} {c : Fin k → ℕ} {O : ScannableSpec k c}
    {I : SharedMemImpl n O} {out : StepOutcome I} (h : isApplyStep out = true) :
    out.started = true ∧ ∃ y op, out.op = .inl ⟨y, op⟩ := by
  rcases out with ⟨_, op0, st0, _, _, _, _⟩; simp only [isApplyStep] at h
  cases st0
  · simp at h
  · cases op0 with
    | inl p => exact ⟨rfl, p.1, p.2, rfl⟩
    | inr _ => simp at h

private theorem objValOfTrace_eq_of_no_apply {n k : ℕ} {c : Fin k → ℕ} {O : ScannableSpec k c}
    {I : SharedMemImpl n O} (v₀ : Vec c) (tr : List (StepOutcome I)) (a : ℕ) :
    ∀ b : ℕ, a ≤ b → b ≤ tr.length →
      (∀ u (hu : u < tr.length), a ≤ u → u < b → isApplyStep tr[u] = false) →
      objValOfTrace v₀ (tr.take b) = objValOfTrace v₀ (tr.take a)
  | 0, hab, _, _ => by have : a = 0 := (by omega); subst this; rfl
  | d + 1, hab, hbl, hno => by
      by_cases had : a = d + 1
      · subst had; rfl
      · have had' : a ≤ d := by omega
        have hdl : d < tr.length := by omega
        have hd_not : isApplyStep tr[d] = false := hno d hdl had' (Nat.lt_succ_self d)
        have ih := objValOfTrace_eq_of_no_apply v₀ tr a d had' hdl.le
          (fun u hu hau hud => hno u hu hau (by omega))
        rw [take_succ_eq_append tr d hdl,
          objValOfTrace_snoc_of_not_apply v₀ (tr.take d) tr[d] hd_not, ih]

private theorem objValOfTrace_coord_eq_of_single_apply {n k : ℕ} {c : Fin k → ℕ}
    {O : ScannableSpec k c} {I : SharedMemImpl n O} (v₀ : Vec c) (tr : List (StepOutcome I))
    (a s : ℕ) (hs : s < tr.length) {y_s : Fin k} {op_s : O.Op y_s}
    (hst : (tr[s]).started = true) (hop : (tr[s]).op = .inl ⟨y_s, op_s⟩) :
    ∀ b : ℕ, a ≤ b → b ≤ tr.length →
      (∀ u (hu : u < tr.length), a ≤ u → u < b → u ≠ s → isApplyStep tr[u] = false) →
      ∀ y : Fin k, y ≠ y_s → objValOfTrace v₀ (tr.take b) y = objValOfTrace v₀ (tr.take a) y
  | 0, hab, _, _, _, _ => by have : a = 0 := (by omega); subst this; rfl
  | d + 1, hab, hbl, hno, y, hy => by
      by_cases had : a = d + 1
      · subst had; rfl
      · have had' : a ≤ d := by omega
        have hdl : d < tr.length := by omega
        have ih := objValOfTrace_coord_eq_of_single_apply v₀ tr a s hs hst hop d had' hdl.le
          (fun u hu hau hud hus => hno u hu hau (by omega) hus) y hy
        rw [take_succ_eq_append tr d hdl]
        by_cases hds : d = s
        · subst hds
          rw [objValOfTrace_snoc_apply v₀ (tr.take d) tr[d] hst hop, Function.update_of_ne hy, ih]
        · have hd_not : isApplyStep tr[d] = false := hno d hdl had' (Nat.lt_succ_self d) hds
          rw [objValOfTrace_snoc_of_not_apply v₀ (tr.take d) tr[d] hd_not, ih]

private def writesFlagZero {n k b : ℕ} {c : Fin k → ℕ} (O : ScannableSpec k c) (hb : 2 ≤ b)
    (hn : 1 ≤ n) (hk : 1 ≤ k) (j : Fin (ceilDiv n (b - 1)))
    (out : StepOutcome (impl1 O b hb hn hk)) : Prop :=
  (⟨out.baseIdx, out.prim⟩ : Σ x, ((impl1 O b hb hn hk).base x).Prim) =
    ⟨flagIdx k (ceilDiv n (b - 1)) j,
      cast (congrArg BaseObj.Prim (impl1Base_flag O b (impl1_hb_pos hb) (ceilDiv n (b - 1)) j).symm)
        (some ⟨0, impl1_hb_pos hb⟩)⟩

private theorem not_writesFlagZero_of_comp {n k b : ℕ} {c : Fin k → ℕ} {O : ScannableSpec k c}
    {hb : 2 ≤ b} {hn : 1 ≤ n} {hk : 1 ≤ k} {out : StepOutcome (impl1 O b hb hn hk)}
    {y : Fin k} (hidx : out.baseIdx = compIdx k (ceilDiv n (b - 1)) y)
    (j : Fin (ceilDiv n (b - 1))) : ¬ writesFlagZero O hb hn hk j out := by
  intro hw; have h1 := congrArg Sigma.fst hw; dsimp only at h1; rw [hidx] at h1
  exact compIdx_ne_flagIdx y j h1

private theorem writesFlagZero_inj {n k b : ℕ} {c : Fin k → ℕ} {O : ScannableSpec k c}
    {hb : 2 ≤ b} {hn : 1 ≤ n} {hk : 1 ≤ k} {out : StepOutcome (impl1 O b hb hn hk)}
    {j₁ j₂ : Fin (ceilDiv n (b - 1))} (h₁ : writesFlagZero O hb hn hk j₁ out)
    (h₂ : writesFlagZero O hb hn hk j₂ out) : j₁ = j₂ :=
  flagIdx_inj (congrArg Sigma.fst (h₁.symm.trans h₂))

private theorem not_writesFlagZero_of_scanWrite {n k b : ℕ} {c : Fin k → ℕ} {O : ScannableSpec k c}
    {hb : 2 ≤ b} {hn : 1 ≤ n} {hk : 1 ≤ k} {out : StepOutcome (impl1 O b hb hn hk)}
    {j' : Fin (ceilDiv n (b - 1))} {v : Fin b} (hv : 1 ≤ v.1)
    (hprim : (⟨out.baseIdx, out.prim⟩ : Σ x, ((impl1 O b hb hn hk).base x).Prim) =
      ⟨flagIdx k (ceilDiv n (b - 1)) j',
        cast (congrArg BaseObj.Prim
          (impl1Base_flag O b (impl1_hb_pos hb) (ceilDiv n (b - 1)) j').symm) (some v)⟩)
    (j : Fin (ceilDiv n (b - 1))) : ¬ writesFlagZero O hb hn hk j out := by
  intro hw
  have heq := hprim.symm.trans hw
  have hj : j' = j := flagIdx_inj (congrArg Sigma.fst heq)
  subst hj
  have hsnd : HEq
      (cast (congrArg BaseObj.Prim
        (impl1Base_flag O b (impl1_hb_pos hb) (ceilDiv n (b - 1)) j').symm) (some v))
      (cast (congrArg BaseObj.Prim
        (impl1Base_flag O b (impl1_hb_pos hb) (ceilDiv n (b - 1)) j').symm)
        (some (⟨0, impl1_hb_pos hb⟩ : Fin b))) :=
    (Sigma.ext_iff.1 heq).2
  have hcast : HEq (some v : Option (Fin b)) (some (⟨0, impl1_hb_pos hb⟩ : Fin b)) :=
    (cast_heq _ (some v)).symm.trans (hsnd.trans (cast_heq _ (some (⟨0, impl1_hb_pos hb⟩ : Fin b))))
  have hval := congrArg Fin.val (Option.some.inj (eq_of_heq hcast))
  dsimp only at hval; omega

private theorem not_writesFlagZero_of_scanCheck {n k b : ℕ} {c : Fin k → ℕ} {O : ScannableSpec k c}
    {hb : 2 ≤ b} {hn : 1 ≤ n} {hk : 1 ≤ k} {out : StepOutcome (impl1 O b hb hn hk)}
    {j' : Fin (ceilDiv n (b - 1))}
    (hprim : (⟨out.baseIdx, out.prim⟩ : Σ x, ((impl1 O b hb hn hk).base x).Prim) =
      ⟨flagIdx k (ceilDiv n (b - 1)) j',
        cast (congrArg BaseObj.Prim
          (impl1Base_flag O b (impl1_hb_pos hb) (ceilDiv n (b - 1)) j').symm) none⟩)
    (j : Fin (ceilDiv n (b - 1))) : ¬ writesFlagZero O hb hn hk j out := by
  intro hw
  have heq := hprim.symm.trans hw
  have hj : j' = j := flagIdx_inj (congrArg Sigma.fst heq)
  subst hj
  have hsnd := (Sigma.ext_iff.1 heq).2
  have hcast : HEq (none : Option (Fin b)) (some (⟨0, impl1_hb_pos hb⟩ : Fin b)) :=
    (cast_heq _ (none : Option (Fin b))).symm.trans
      (hsnd.trans (cast_heq _ (some (⟨0, impl1_hb_pos hb⟩ : Fin b))))
  cases (eq_of_heq hcast)

private def P0StateInv {n k b : ℕ} {c : Fin k → ℕ} (O : ScannableSpec k c) (hb : 2 ≤ b)
    (hn : 1 ≤ n) (hk : 1 ≤ k) (tr : List (StepOutcome (impl1 O b hb hn hk)))
    (C : Config (impl1 O b hb hn hk)) : Prop :=
  match C.procState ⟨0, hn⟩ with
  | some ⟨.inl ⟨y, op⟩, .applyClear _ _ r j₀⟩ =>
      ∃ s_cur, ∃ (hsc : s_cur < tr.length), ∃ (heq : (tr[s_cur]).op = .inl ⟨y, op⟩),
        isApplyStep tr[s_cur] = true ∧
        (tr[s_cur]).proc = ⟨0, hn⟩ ∧
        (∀ u (hu : u < tr.length), s_cur < u → (tr[u]).proc = ⟨0, hn⟩ →
          (tr[u]).started = false ∧ (tr[u]).finished = none) ∧
        r = (O.compStep y (objValOfTrace (zeroVec O.c_pos) (tr.take s_cur) y) op).2 ∧
        (∀ j : Fin (ceilDiv n (b - 1)), j.1 < j₀.1 →
          ∃ w, ∃ (hw : w < tr.length), s_cur < w ∧ writesFlagZero O hb hn hk j tr[w])
  | _ =>
      ∀ s (hs : s < tr.length), isApplyStep tr[s] = true →
        ∀ j : Fin (ceilDiv n (b - 1)),
          ∃ w, ∃ (hw : w < tr.length), s < w ∧ writesFlagZero O hb hn hk j tr[w]

private def ScanProcInv {n k b : ℕ} {c : Fin k → ℕ} (O : ScannableSpec k c) (hb : 2 ≤ b)
    (hn : 1 ≤ n) (hk : 1 ≤ k) (tr : List (StepOutcome (impl1 O b hb hn hk)))
    (C : Config (impl1 O b hb hn hk)) (p : Fin n) : Prop :=
  match C.procState p with
  | none => True
  | some ⟨.inl _, _⟩ => True
  | some ⟨.inr (), st⟩ =>
      match st with
      | .scanWrite =>
          ∃ s_inv, ∃ (hs : s_inv < tr.length),
            (tr[s_inv]).started = true ∧ (tr[s_inv]).op = .inr () ∧ (tr[s_inv]).proc = p ∧
            (∀ u (hu : u < tr.length), s_inv < u → (tr[u]).proc = p →
              (tr[u]).started = false ∧ (tr[u]).finished = none)
      | .scanCollect idx acc =>
          ∃ s_inv, ∃ (hs : s_inv < tr.length), ∃ t₁, ∃ (ht₁ : t₁ < tr.length),
            s_inv ≤ t₁ ∧
            (tr[s_inv]).started = true ∧ (tr[s_inv]).op = .inr () ∧ (tr[s_inv]).proc = p ∧
            (∀ u (hu : u < tr.length), s_inv < u → (tr[u]).proc = p →
              (tr[u]).started = false ∧ (tr[u]).finished = none) ∧
            (tr[t₁]).op = .inr () ∧
            ((getFlag C ⟨tagIdx b p.1, tagIdx_lt_ceilDiv hb p.2⟩).1 = tagVal b p.1 →
              ∀ w (hw : w < tr.length), t₁ < w →
                ¬ writesFlagZero O hb hn hk ⟨tagIdx b p.1, tagIdx_lt_ceilDiv hb p.2⟩ tr[w]) ∧
            (∀ y : Fin k, y.1 < idx.1 →
              ∃ r_y, ∃ (hr : r_y < tr.length), t₁ < r_y ∧
                acc y = objValOfTrace (zeroVec O.c_pos) (tr.take r_y) y)
      | .scanCheck acc =>
          ∃ s_inv, ∃ (hs : s_inv < tr.length), ∃ t₁, ∃ (ht₁ : t₁ < tr.length),
            s_inv ≤ t₁ ∧
            (tr[s_inv]).started = true ∧ (tr[s_inv]).op = .inr () ∧ (tr[s_inv]).proc = p ∧
            (∀ u (hu : u < tr.length), s_inv < u → (tr[u]).proc = p →
              (tr[u]).started = false ∧ (tr[u]).finished = none) ∧
            (tr[t₁]).op = .inr () ∧
            ((getFlag C ⟨tagIdx b p.1, tagIdx_lt_ceilDiv hb p.2⟩).1 = tagVal b p.1 →
              ∀ w (hw : w < tr.length), t₁ < w →
                ¬ writesFlagZero O hb hn hk ⟨tagIdx b p.1, tagIdx_lt_ceilDiv hb p.2⟩ tr[w]) ∧
            (∀ y : Fin k,
              ∃ r_y, ∃ (hr : r_y < tr.length), t₁ < r_y ∧
                acc y = objValOfTrace (zeroVec O.c_pos) (tr.take r_y) y)

private structure Impl1Inv {n k b : ℕ} {c : Fin k → ℕ} (O : ScannableSpec k c) (hb : 2 ≤ b)
    (hn : 1 ≤ n) (hk : 1 ≤ k) (tr : List (StepOutcome (impl1 O b hb hn hk)))
    (C : Config (impl1 O b hb hn hk)) : Prop where
  compVal : ∀ y : Fin k, getComp C y = objValOfTrace (zeroVec O.c_pos) tr y
  applyP0 : ∀ s (hs : s < tr.length), isApplyStep tr[s] = true → (tr[s]).proc = ⟨0, hn⟩
  procInlOnlyP0 : ∀ p y op st, C.procState p = some ⟨.inl ⟨y, op⟩, st⟩ →
    p = ⟨0, hn⟩ ∧ ∃ r j, st = .applyClear y op r j
  applySep : ∀ s₁ s₂ (hs₁ : s₁ < tr.length) (hs₂ : s₂ < tr.length), s₁ < s₂ →
    isApplyStep tr[s₁] = true → isApplyStep tr[s₂] = true →
    ∀ j : Fin (ceilDiv n (b - 1)),
      ∃ w, ∃ (hw : w < tr.length), s₁ < w ∧ w < s₂ ∧ writesFlagZero O hb hn hk j tr[w]
  applyCompResp : ∀ (s e : Fin tr.length) (r : ScannableResp O (tr[s]).op),
    CompleteAt tr s e r → ∀ (y : Fin k) (op : O.Op y) (h : (tr[s]).op = .inl ⟨y, op⟩),
      cast (congrArg (ScannableResp O) h) r =
        (O.compStep y (objValOfTrace (zeroVec O.c_pos) (tr.take s.1) y) op).2
  p0StateInv : P0StateInv O hb hn hk tr C
  scanActive : ∀ p : Fin n, ScanProcInv O hb hn hk tr C p
  scanStartNotFin : ∀ s (hs : s < tr.length),
    (tr[s]).started = true → (tr[s]).op = .inr () → (tr[s]).finished = none
  scanDone : ∀ (s e : Fin tr.length) (r : ScannableResp O (tr[s]).op)
      (h : (tr[s]).op = .inr ()), CompleteAt tr s e r →
      ∃ t₁, ∃ (ht₁ : t₁ < tr.length), ∃ cut, ∃ (hcut : cut < tr.length),
        s.1 ≤ t₁ ∧ t₁ < e.1 ∧ (tr[t₁]).op = .inr () ∧
        (∀ s₁ s₂ (hs₁ : s₁ < tr.length) (hs₂ : s₂ < tr.length),
          t₁ < s₁ → s₁ < s₂ → s₂ < e.1 →
          isApplyStep tr[s₁] = true → isApplyStep tr[s₂] = true → False) ∧
        s.1 ≤ cut ∧ cut ≤ e.1 ∧ (tr[cut]).op = .inr () ∧
        cast (congrArg (ScannableResp O) h) r = objValOfTrace (zeroVec O.c_pos) (tr.take cut)

private theorem clean_collect_cut {n k : ℕ} {c : Fin k → ℕ} {O : ScannableSpec k c}
    {I : SharedMemImpl n O} (v₀ : Vec c) (tr : List (StepOutcome I))
    (t₁ e : ℕ) (ht₁ : t₁ < tr.length) (he : e < tr.length) (hle : t₁ < e)
    (ht₁_op : (tr[t₁]).op = .inr ()) (he_op : (tr[e]).op = .inr ()) (acc : Vec c)
    (hno2 : ∀ s₁ s₂ (hs₁ : s₁ < tr.length) (hs₂ : s₂ < tr.length),
      t₁ < s₁ → s₁ < s₂ → s₂ < e →
      isApplyStep tr[s₁] = true → isApplyStep tr[s₂] = true → False)
    (hcol : ∀ y : Fin k, ∃ r_y, ∃ (_hr : r_y < tr.length), t₁ < r_y ∧ r_y < e ∧
      acc y = objValOfTrace v₀ (tr.take r_y) y) :
    ∃ cut, ∃ (hcut : cut < tr.length), t₁ ≤ cut ∧ cut ≤ e ∧ (tr[cut]).op = .inr () ∧
      acc = objValOfTrace v₀ (tr.take cut) := by
  by_cases hex : ∃ s, ∃ (hs : s < tr.length), t₁ < s ∧ s < e ∧ isApplyStep tr[s] = true
  · obtain ⟨s, hs, hts, hse, happ⟩ := hex
    obtain ⟨hst, y_s, op_s, hop⟩ := isApplyStep_elim happ
    have huniq : ∀ u (hu : u < tr.length), t₁ ≤ u → u < e → u ≠ s → isApplyStep tr[u] = false := by
      intro u hu htu hue hus
      cases Bool.dichotomy (isApplyStep tr[u]) with
      | inl hf => exact hf
      | inr ht =>
          exfalso
          by_cases hut : u = t₁
          · subst hut; obtain ⟨_, _, _, huop⟩ := isApplyStep_elim ht
            rw [ht₁_op] at huop; cases huop
          · have htu' : t₁ < u := by omega
            cases Nat.lt_or_gt_of_ne hus with
            | inl hus' => exact hno2 u s hu hs htu' hus' hse ht happ
            | inr hsu' => exact hno2 s u hs hu hts hsu' hue happ ht
    obtain ⟨r_ys, hrys, htr_ys, hre_ys, hacc_ys⟩ := hcol y_s
    by_cases hrs : r_ys ≤ s
    · refine ⟨t₁, ht₁, le_rfl, hle.le, ht₁_op, funext fun y => ?_⟩
      by_cases hy : y = y_s
      · subst hy; rw [hacc_ys]
        exact congrFun (objValOfTrace_eq_of_no_apply v₀ tr t₁ r_ys htr_ys.le (by omega)
          (fun u hu htu hur => huniq u hu htu (by omega) (by omega))) y
      · obtain ⟨r_y, hry, htr_y, _, hacc_y⟩ := hcol y
        rw [hacc_y]
        exact objValOfTrace_coord_eq_of_single_apply v₀ tr t₁ s hs hst hop r_y htr_y.le
          (by omega) (fun u hu htu hur hus => huniq u hu htu (by omega) hus) y hy
    · refine ⟨e, he, hle.le, le_rfl, he_op, funext fun y => ?_⟩
      by_cases hy : y = y_s
      · subst hy; rw [hacc_ys]
        exact congrFun (objValOfTrace_eq_of_no_apply v₀ tr r_ys e hre_ys.le he.le
          (fun u hu hru hue => huniq u hu (by omega) hue (by omega))).symm y
      · obtain ⟨r_y, hry, _, hre_y, hacc_y⟩ := hcol y
        rw [hacc_y]
        exact (objValOfTrace_coord_eq_of_single_apply v₀ tr r_y s hs hst hop e hre_y.le he.le
          (fun u hu hru hue hus => huniq u hu (by omega) hue hus) y hy).symm
  · refine ⟨t₁, ht₁, le_rfl, hle.le, ht₁_op, funext fun y => ?_⟩
    obtain ⟨r_y, hry, htr_y, _, hacc_y⟩ := hcol y
    rw [hacc_y]
    exact congrFun (objValOfTrace_eq_of_no_apply v₀ tr t₁ r_y htr_y.le hry.le fun u hu htu hur => by
      cases Bool.dichotomy (isApplyStep tr[u]) with
      | inl hf => exact hf
      | inr ht =>
          exfalso
          by_cases hut : u = t₁
          · subst hut; obtain ⟨_, _, _, huop⟩ := isApplyStep_elim ht
            rw [ht₁_op] at huop; cases huop
          · exact hex ⟨u, hu, by omega, by omega, ht⟩) y

private theorem finished_some_of_eq {n k : ℕ} {c : Fin k → ℕ} {O : ScannableSpec k c}
    {I : SharedMemImpl n O} {x y : StepOutcome I} (h : x = y)
    {rx : ScannableResp O x.op} {ry : ScannableResp O y.op} (heq : HEq rx ry)
    (hx : x.finished = some rx) : y.finished = some ry := by
  subst h; cases eq_of_heq heq; exact hx

private theorem finished_none_of_eq {n k : ℕ} {c : Fin k → ℕ} {O : ScannableSpec k c}
    {I : SharedMemImpl n O} {x y : StepOutcome I} (h : x = y) (hx : x.finished = none) :
    y.finished = none := by
  subst h; exact hx

private theorem completeAt_snoc_lt {n k : ℕ} {c : Fin k → ℕ} {O : ScannableSpec k c}
    {I : SharedMemImpl n O} {tr : List (StepOutcome I)} {out : StepOutcome I}
    {s e : Fin (tr ++ [out]).length} {r : ScannableResp O ((tr ++ [out])[s]).op}
    (hc : CompleteAt (tr ++ [out]) s e r) (he : e.1 < tr.length) :
    ∃ (hs' : s.1 < tr.length), ∃ (r' : ScannableResp O (tr[(⟨s.1, hs'⟩ : Fin tr.length)]).op),
      CompleteAt tr ⟨s.1, hs'⟩ ⟨e.1, he⟩ r' ∧ HEq r' r := by
  have hs' : s.1 < tr.length := Nat.lt_of_le_of_lt hc.2.1 he
  have hseq : (tr ++ [out])[s] = tr[(⟨s.1, hs'⟩ : Fin tr.length)] := List.getElem_append_left hs'
  have heeq : (tr ++ [out])[e] = tr[(⟨e.1, he⟩ : Fin tr.length)] := List.getElem_append_left he
  let r' : ScannableResp O (tr[(⟨s.1, hs'⟩ : Fin tr.length)]).op :=
    cast (congrArg (fun x => ScannableResp O x.op) hseq) r
  have hrheq : HEq r' r := cast_heq _ r
  rcases hc with ⟨hst, hle, heop, hproc, hfin, hmid⟩
  refine ⟨hs', r', ⟨by simpa [hseq] using hst, hle, by rw [← hseq, ← heeq]; exact heop,
    by simpa [hseq, heeq] using hproc, ?_, fun u hu1 hu2 hupr => ?_⟩, hrheq⟩
  · refine finished_some_of_eq heeq ?_ hfin
    have hrec : ∀ {a b : ScannableOp O} (h : a = b) (x : ScannableResp O a),
        (h ▸ x) ≍ x := fun h x => by subst h; rfl
    exact (hrec _ r).trans (hrheq.symm.trans (hrec _ r').symm)
  · have hu' : u.1 < (tr ++ [out]).length := by simp; omega
    have hueq : (tr ++ [out])[(⟨u.1, hu'⟩ : Fin (tr ++ [out]).length)] = tr[u] :=
      List.getElem_append_left u.2
    have hm := hmid ⟨u.1, hu'⟩ hu1 hu2 (by rw [hueq, hseq]; exact hupr)
    exact ⟨finished_none_of_eq hueq hm.1, by simpa [hueq] using hm.2⟩

private theorem cast_resp_eq_of_heq {k : ℕ} {c : Fin k → ℕ} {O : ScannableSpec k c}
    {op₁ op₂ op₀ : ScannableOp O} {r₁ : ScannableResp O op₁} {r₂ : ScannableResp O op₂}
    (hheq : HEq r₁ r₂) (h₁ : op₁ = op₀) (h₂ : op₂ = op₀) :
    cast (congrArg (ScannableResp O) h₁) r₁ = cast (congrArg (ScannableResp O) h₂) r₂ := by
  subst h₁; subst h₂; exact eq_of_heq hheq

private theorem impl1Inv_nil {n k b : ℕ} {c : Fin k → ℕ} (O : ScannableSpec k c) (hb : 2 ≤ b)
    (hn : 1 ≤ n) (hk : 1 ≤ k) : Impl1Inv O hb hn hk [] (initConfig (impl1 O b hb hn hk)) where
  compVal y := by simp [objValOfTrace, ScannableSpec.applyFold, applyHistory, getComp_init, zeroVec]
  applyP0 _ hs := by simp at hs
  procInlOnlyP0 _ _ _ _ h := by simp [initConfig] at h
  applySep _ _ hs := by simp at hs
  applyCompResp s := Fin.elim0 s
  p0StateInv := by simp only [P0StateInv, initConfig]; intro _ hs; simp at hs
  scanActive p := by simp [ScanProcInv, initConfig]
  scanStartNotFin _ hs := by simp at hs
  scanDone s := Fin.elim0 s

private theorem sigma_finished_eq {k : ℕ} {c : Fin k → ℕ} {O : ScannableSpec k c}
    {op_e op_s op_0 : ScannableOp O} {fin_e : Option (ScannableResp O op_e)}
    {r_s : ScannableResp O op_s} {r_0 : ScannableResp O op_0}
    (hsig : (⟨op_e, fin_e⟩ : Σ o, Option (ScannableResp O o)) = ⟨op_0, some r_0⟩)
    (heq : op_e = op_s) (hfin : fin_e = some (heq ▸ r_s)) (hs0 : op_s = op_0) :
    cast (congrArg (ScannableResp O) hs0) r_s = r_0 := by
  subst heq; subst hs0
  have hs : fin_e = some r_0 := eq_of_heq (Sigma.ext_iff.1 hsig).2
  rw [hfin] at hs; exact Option.some.inj hs

private theorem impl1Inv_step {n k b : ℕ} {c : Fin k → ℕ} (O : ScannableSpec k c) (hb : 2 ≤ b)
    (hn : 1 ≤ n) (hk : 1 ≤ k) {tr : List (StepOutcome (impl1 O b hb hn hk))}
    {C C' : Config (impl1 O b hb hn hk)} {act : SchedAction (n := n) O}
    {out : StepOutcome (impl1 O b hb hn hk)} (hinv : Impl1Inv O hb hn hk tr C)
    (hstep : stepExec (impl1 O b hb hn hk) C act = some (out, C')) :
    Impl1Inv O hb hn hk (tr ++ [out]) C' := by
  let I := impl1 O b hb hn hk
  let m := ceilDiv n (b - 1)
  let p₀ : Fin n := ⟨0, hn⟩
  let v₀ := zeroVec O.c_pos
  have htake_lt : ∀ s (hs : s < tr.length), (tr ++ [out]).take s = tr.take s :=
    fun s hs => List.take_append_of_le_length hs.le
  have hget_lt : ∀ s (hs : s < tr.length),
      (tr ++ [out])[s]'(by simp; omega) = tr[s] := fun s hs => List.getElem_append_left hs
  have hget_last : (tr ++ [out])[tr.length]'(by simp) = out := by simp
  have htake_all : (tr ++ [out]).take tr.length = tr := by simp
  have preserve_applyP0 : (isApplyStep out = true → out.proc = p₀) →
      ∀ s (hs : s < (tr ++ [out]).length), isApplyStep (tr ++ [out])[s] = true →
        ((tr ++ [out])[s]).proc = p₀ := by
    intro h s hs happ
    by_cases hsl : s < tr.length
    · rw [hget_lt _ hsl] at happ ⊢; exact hinv.applyP0 s hsl happ
    · have : s = tr.length := by simp at hs; omega
      subst this; rw [hget_last] at happ ⊢; exact h happ
  have preserve_applySep_nonapp : isApplyStep out = false →
      ∀ s₁ s₂ (hs₁ : s₁ < (tr ++ [out]).length) (hs₂ : s₂ < (tr ++ [out]).length), s₁ < s₂ →
        isApplyStep (tr ++ [out])[s₁] = true → isApplyStep (tr ++ [out])[s₂] = true →
        ∀ j : Fin m, ∃ w, ∃ (hw : w < (tr ++ [out]).length), s₁ < w ∧ w < s₂ ∧
          writesFlagZero O hb hn hk j (tr ++ [out])[w] := by
    intro hnot s₁ s₂ hs₁ hs₂ h12 ha₁ ha₂ j
    by_cases hs₂l : s₂ < tr.length
    · have hs₁l : s₁ < tr.length := lt_trans h12 hs₂l
      rw [hget_lt _ hs₁l] at ha₁; rw [hget_lt _ hs₂l] at ha₂
      obtain ⟨w, hw, hsw1, hsw2, hww⟩ := hinv.applySep s₁ s₂ hs₁l hs₂l h12 ha₁ ha₂ j
      exact ⟨w, by simp; omega, hsw1, hsw2, by rwa [hget_lt _ hw]⟩
    · have : s₂ = tr.length := by simp at hs₂; omega
      subst this; rw [hget_last] at ha₂; rw [ha₂] at hnot; cases hnot
  have preserve_applyCompResp_of_not_fin_inl : (out.finished.isSome = true → out.op = .inr ()) →
      ∀ (s e : Fin (tr ++ [out]).length) (r : ScannableResp O ((tr ++ [out])[s]).op),
        CompleteAt (tr ++ [out]) s e r → ∀ (y : Fin k) (op : O.Op y)
          (h : ((tr ++ [out])[s]).op = .inl ⟨y, op⟩),
          cast (congrArg (ScannableResp O) h) r =
            (O.compStep y (objValOfTrace v₀ ((tr ++ [out]).take s.1) y) op).2 := by
    intro hnot s e r hc y op h
    by_cases hel : e.1 < tr.length
    · obtain ⟨hs', r', hc', hrheq⟩ := completeAt_snoc_lt hc hel
      have hseq : (tr ++ [out])[s] = tr[(⟨s.1, hs'⟩ : Fin tr.length)] := List.getElem_append_left hs'
      have h' : (tr[(⟨s.1, hs'⟩ : Fin tr.length)]).op = .inl ⟨y, op⟩ := by rw [← hseq]; exact h
      have h1 := hinv.applyCompResp ⟨s.1, hs'⟩ ⟨e.1, hel⟩ r' hc' y op h'
      rw [cast_resp_eq_of_heq hrheq h' h] at h1
      rw [htake_lt _ hs']; exact h1
    · have he_last : e.1 = tr.length := by have := e.2; simp at this; omega
      rcases hc with ⟨_, _, heop, _, hfin, _⟩
      have he_eq : (tr ++ [out])[e] = out := by simp [he_last]
      have hfin_out : out.finished.isSome = true := by
        have := congrArg (fun x : StepOutcome I => x.finished.isSome) he_eq
        rw [← this, hfin]; rfl
      have hop_out : out.op = .inr () := hnot hfin_out
      have hcontr : (tr ++ [out])[e].op = .inr () := by rw [he_eq]; exact hop_out
      rw [heop, h] at hcontr; cases hcontr
  have preserve_scanDone_of_not_fin_scan :
      (out.finished.isSome = true → out.op = .inr () → False) →
      ∀ (s e : Fin (tr ++ [out]).length) (r : ScannableResp O ((tr ++ [out])[s]).op)
        (h : ((tr ++ [out])[s]).op = .inr ()), CompleteAt (tr ++ [out]) s e r →
        ∃ t₁, ∃ (ht₁ : t₁ < (tr ++ [out]).length), ∃ cut, ∃ (hcut : cut < (tr ++ [out]).length),
          s.1 ≤ t₁ ∧ t₁ < e.1 ∧ ((tr ++ [out])[t₁]).op = .inr () ∧
          (∀ s₁ s₂ (hs₁ : s₁ < (tr ++ [out]).length) (hs₂ : s₂ < (tr ++ [out]).length),
            t₁ < s₁ → s₁ < s₂ → s₂ < e.1 →
            isApplyStep (tr ++ [out])[s₁] = true → isApplyStep (tr ++ [out])[s₂] = true → False) ∧
          s.1 ≤ cut ∧ cut ≤ e.1 ∧ ((tr ++ [out])[cut]).op = .inr () ∧
          cast (congrArg (ScannableResp O) h) r = objValOfTrace v₀ ((tr ++ [out]).take cut) := by
    intro hnot s e r h hc
    by_cases hel : e.1 < tr.length
    · obtain ⟨hs', r', hc', hrheq⟩ := completeAt_snoc_lt hc hel
      have hseq : (tr ++ [out])[s] = tr[(⟨s.1, hs'⟩ : Fin tr.length)] := List.getElem_append_left hs'
      have h' : (tr[(⟨s.1, hs'⟩ : Fin tr.length)]).op = .inr () := by rw [← hseq]; exact h
      obtain ⟨t₁, ht₁, cut, hcut, hst, hte, htop, hno2, hsc, hce, hcop, hreq⟩ :=
        hinv.scanDone ⟨s.1, hs'⟩ ⟨e.1, hel⟩ r' h' hc'
      refine ⟨t₁, by simp; omega, cut, by simp; omega, hst, hte, by rwa [hget_lt _ ht₁],
        fun s₁ s₂ hs₁ hs₂ hts h12 h2e ha₁ ha₂ => ?_, hsc, hce, by rwa [hget_lt _ hcut], ?_⟩
      · have hs₂l : s₂ < tr.length := lt_trans h2e hel
        have hs₁l : s₁ < tr.length := lt_trans h12 hs₂l
        exact hno2 s₁ s₂ hs₁l hs₂l hts h12 h2e (by rwa [← hget_lt _ hs₁l]) (by rwa [← hget_lt _ hs₂l])
      · rw [htake_lt _ hcut, ← hreq]; exact cast_resp_eq_of_heq hrheq.symm h h'
    · exfalso
      have he_last : e.1 = tr.length := by have := e.2; simp at this; omega
      have he_eq : (tr ++ [out])[e] = out := by
        simp [he_last]
      rcases hc with ⟨_, _, heop, _, hfin, _⟩
      have hop_out : out.op = .inr () := by rw [← he_eq, heop]; exact h
      have hfin_out : out.finished.isSome = true := by
        have := congrArg (fun x : StepOutcome I => x.finished.isSome) he_eq
        rw [← this, hfin]; rfl
      exact hnot hfin_out hop_out
  have preserve_scanStartNotFin : (out.started = true → out.op = .inr () → out.finished = none) →
      ∀ s (hs : s < (tr ++ [out]).length), ((tr ++ [out])[s]).started = true →
        ((tr ++ [out])[s]).op = .inr () → ((tr ++ [out])[s]).finished = none := by
    intro h s hs hst hop
    by_cases hsl : s < tr.length
    · rw [hget_lt _ hsl] at hst hop ⊢; exact hinv.scanStartNotFin s hsl hst hop
    · have : s = tr.length := by simp at hs; omega
      subst this; rw [hget_last] at hst hop ⊢; exact h hst hop
  have preserve_p0_other : isApplyStep out = false → C'.procState p₀ = C.procState p₀ →
      out.proc ≠ p₀ → P0StateInv O hb hn hk (tr ++ [out]) C' := by
    intro hnotapp hC'0 hout_proc
    have hp0 := hinv.p0StateInv
    unfold P0StateInv at hp0 ⊢
    dsimp only [p₀] at hC'0; rw [hC'0]
    rcases hst0 : C.procState p₀ with _ | ⟨op0, st0⟩
    · dsimp only [p₀] at hst0; rw [hst0] at hp0; intro s hs happ j
      by_cases hsl : s < tr.length
      · obtain ⟨w, hw, hsw, hww⟩ := hp0 s hsl (by simpa [hget_lt _ hsl] using happ) j
        exact ⟨w, by simp; omega, hsw, by rwa [hget_lt _ hw]⟩
      · have : s = tr.length := by simp at hs; omega
        subst this; simp [hget_last] at happ; rw [happ] at hnotapp; cases hnotapp
    · cases op0 with
      | inl p_inl =>
          rcases p_inl with ⟨y, op⟩
          obtain ⟨_, r, j₀, rfl⟩ := hinv.procInlOnlyP0 p₀ y op st0 hst0
          dsimp only [p₀] at hst0; rw [hst0] at hp0
          obtain ⟨s_cur, hsc, heq, happ, hpr, huniq, hr, hclr⟩ := hp0
          refine ⟨s_cur, by simp; omega, by rwa [hget_lt _ hsc], by rwa [hget_lt _ hsc],
            by rwa [hget_lt _ hsc], fun u hu hsu hu0 => ?_, by rwa [htake_lt _ hsc], fun j hj => ?_⟩
          · by_cases hul : u < tr.length
            · have hm := huniq u hul hsu (by simpa [hget_lt _ hul] using hu0)
              exact ⟨by simpa [hget_lt _ hul] using hm.1,
                finished_none_of_eq (hget_lt u hul).symm hm.2⟩
            · have : u = tr.length := by simp at hu; omega
              subst this; rw [hget_last] at hu0; exact absurd hu0 hout_proc
          · obtain ⟨w, hw, hsw, hww⟩ := hclr j hj
            exact ⟨w, by simp; omega, hsw, by rwa [hget_lt _ hw]⟩
      | inr u =>
          cases u; dsimp only [p₀] at hst0; rw [hst0] at hp0; intro s hs happ j
          by_cases hsl : s < tr.length
          · obtain ⟨w, hw, hsw, hww⟩ := hp0 s hsl (by simpa [hget_lt _ hsl] using happ) j
            exact ⟨w, by simp; omega, hsw, by rwa [hget_lt _ hw]⟩
          · have : s = tr.length := by simp at hs; omega
            subst this; simp [hget_last] at happ; rw [happ] at hnotapp; cases hnotapp
  have preserve_p0_not_inl : isApplyStep out = false →
      (∀ y op st, C'.procState p₀ = some ⟨.inl ⟨y, op⟩, st⟩ → False) →
      (∀ y op st, C.procState p₀ = some ⟨.inl ⟨y, op⟩, st⟩ → False) →
      P0StateInv O hb hn hk (tr ++ [out]) C' := by
    intro hnotapp hC'not hCnot
    have hp0 := hinv.p0StateInv
    unfold P0StateInv at hp0 ⊢
    have hC_unfold : ∀ s (hs : s < tr.length), isApplyStep tr[s] = true →
        ∀ j : Fin m, ∃ w, ∃ (hw : w < tr.length), s < w ∧ writesFlagZero O hb hn hk j tr[w] := by
      rcases hst0 : C.procState p₀ with _ | ⟨op0, st0⟩
      · dsimp only [p₀] at hst0; rw [hst0] at hp0; exact hp0
      · cases op0 with
        | inl p_inl => exact absurd hst0 (hCnot p_inl.1 p_inl.2 st0)
        | inr u => cases u; dsimp only [p₀] at hst0; rw [hst0] at hp0; exact hp0
    have hgoal : ∀ s (hs : s < (tr ++ [out]).length), isApplyStep (tr ++ [out])[s] = true →
        ∀ j : Fin m, ∃ w, ∃ (hw : w < (tr ++ [out]).length), s < w ∧
          writesFlagZero O hb hn hk j (tr ++ [out])[w] := by
      intro s hs happ j
      by_cases hsl : s < tr.length
      · obtain ⟨w, hw, hsw, hww⟩ := hC_unfold s hsl (by simpa [hget_lt _ hsl] using happ) j
        exact ⟨w, by simp; omega, hsw, by rwa [hget_lt _ hw]⟩
      · have : s = tr.length := by simp at hs; omega
        subst this; simp [hget_last] at happ; rw [happ] at hnotapp; cases hnotapp
    rcases hst0' : C'.procState p₀ with _ | ⟨op0', st0'⟩
    · dsimp only; exact hgoal
    · cases op0' with
      | inl p_inl => exact absurd hst0' (hC'not p_inl.1 p_inl.2 st0')
      | inr u => cases u; dsimp only; exact hgoal
  have preserve_scan_other : ∀ (p q : Fin n) (hq : q ≠ p)
      (hC'q : C'.procState q = C.procState q) (hout_proc : out.proc = p)
      (hflag_eq : ∀ j : Fin m, getFlag C' j = getFlag C j ∨
        (j = ⟨tagIdx b q.1, tagIdx_lt_ceilDiv hb q.2⟩ →
          (getFlag C' j).1 ≠ tagVal b q.1))
      (hnw : writesFlagZero O hb hn hk ⟨tagIdx b q.1, tagIdx_lt_ceilDiv hb q.2⟩ out →
        (getFlag C' ⟨tagIdx b q.1, tagIdx_lt_ceilDiv hb q.2⟩).1 ≠ tagVal b q.1),
      ScanProcInv O hb hn hk (tr ++ [out]) C' q := by
    intro p q hq hC'q hout_proc hflag_eq hnw
    have hinv_q := hinv.scanActive q
    unfold ScanProcInv at hinv_q ⊢
    rw [hC'q]
    rcases hst_q : C.procState q with _ | ⟨op_q, st_q⟩
    · trivial
    · cases op_q with
      | inl _ => simp only [hst_q] at hinv_q ⊢
      | inr u =>
          cases u; cases st_q with
          | scanWrite =>
              simp only [hst_q] at hinv_q ⊢
              obtain ⟨s_inv, hs, hst, hop, hpr, huniq⟩ := hinv_q
              refine ⟨s_inv, by simp; omega, by rwa [hget_lt _ hs],
                by rwa [hget_lt _ hs], by rwa [hget_lt _ hs], fun u hu hsu huq => ?_⟩
              by_cases hul : u < tr.length
              · have hm := huniq u hul hsu (by simpa [hget_lt _ hul] using huq)
                exact ⟨by simpa [hget_lt _ hul] using hm.1,
                  finished_none_of_eq (hget_lt u hul).symm hm.2⟩
              · have : u = tr.length := by simp at hu; omega
                subst this; simp [hget_last, hout_proc] at huq; exact absurd huq.symm hq
          | scanCollect idx acc =>
              simp only [hst_q] at hinv_q ⊢
              obtain ⟨s_inv, hs, t₁, ht₁, hsle, hst, hop, hpr, huniq, ht₁op, hfl, hcol⟩ := hinv_q
              refine ⟨s_inv, by simp; omega, t₁, by simp; omega, hsle,
                by rwa [hget_lt _ hs], by rwa [hget_lt _ hs], by rwa [hget_lt _ hs],
                fun u hu hsu huq => ?_, by rwa [hget_lt _ ht₁], fun hfe w hw htw hw0 => ?_,
                fun y hy => ?_⟩
              · by_cases hul : u < tr.length
                · have hm := huniq u hul hsu (by simpa [hget_lt _ hul] using huq)
                  exact ⟨by simpa [hget_lt _ hul] using hm.1,
                    finished_none_of_eq (hget_lt u hul).symm hm.2⟩
                · have : u = tr.length := by simp at hu; omega
                  subst this; simp [hget_last, hout_proc] at huq; exact absurd huq.symm hq
              · by_cases hwl : w < tr.length
                · have hfe0 : (getFlag C ⟨tagIdx b q.1, tagIdx_lt_ceilDiv hb q.2⟩).1 = tagVal b q.1 := by
                    rcases hflag_eq ⟨tagIdx b q.1, tagIdx_lt_ceilDiv hb q.2⟩ with h0 | h0
                    · rw [← h0]; exact hfe
                    · exact absurd hfe (h0 rfl)
                  rw [hget_lt _ hwl] at hw0
                  exact hfl hfe0 w hwl htw hw0
                · have : w = tr.length := by simp at hw; omega
                  subst this; rw [hget_last] at hw0; exact absurd hfe (hnw hw0)
              · obtain ⟨r_y, hr, htr, hacc⟩ := hcol y hy
                exact ⟨r_y, by simp; omega, htr, by rwa [htake_lt _ hr]⟩
          | scanCheck acc =>
              simp only [hst_q] at hinv_q ⊢
              obtain ⟨s_inv, hs, t₁, ht₁, hsle, hst, hop, hpr, huniq, ht₁op, hfl, hcol⟩ := hinv_q
              refine ⟨s_inv, by simp; omega, t₁, by simp; omega, hsle,
                by rwa [hget_lt _ hs], by rwa [hget_lt _ hs], by rwa [hget_lt _ hs],
                fun u hu hsu huq => ?_, by rwa [hget_lt _ ht₁], fun hfe w hw htw hw0 => ?_,
                fun y => ?_⟩
              · by_cases hul : u < tr.length
                · have hm := huniq u hul hsu (by simpa [hget_lt _ hul] using huq)
                  exact ⟨by simpa [hget_lt _ hul] using hm.1,
                    finished_none_of_eq (hget_lt u hul).symm hm.2⟩
                · have : u = tr.length := by simp at hu; omega
                  subst this; simp [hget_last, hout_proc] at huq; exact absurd huq.symm hq
              · by_cases hwl : w < tr.length
                · have hfe0 : (getFlag C ⟨tagIdx b q.1, tagIdx_lt_ceilDiv hb q.2⟩).1 = tagVal b q.1 := by
                    rcases hflag_eq ⟨tagIdx b q.1, tagIdx_lt_ceilDiv hb q.2⟩ with h0 | h0
                    · rw [← h0]; exact hfe
                    · exact absurd hfe (h0 rfl)
                  rw [hget_lt _ hwl] at hw0
                  exact hfl hfe0 w hwl htw hw0
                · have : w = tr.length := by simp at hw; omega
                  subst this; rw [hget_last] at hw0; exact absurd hfe (hnw hw0)
              · obtain ⟨r_y, hr, htr, hacc⟩ := hcol y
                exact ⟨r_y, by simp; omega, htr, by rwa [htake_lt _ hr]⟩
  rcases act with ⟨p, op?⟩
  rcases stepExec_some hstep with ⟨op, hallow, hnone, _, hsf⟩ | ⟨op, st, hsome, _, hsf⟩
  · have hout_eq : (stepFromActive I C p op true (I.initActive p op)).1 = out := congrArg Prod.fst hsf
    have hC'_eq : (stepFromActive I C p op true (I.initActive p op)).2 = C' := congrArg Prod.snd hsf
    cases op with
    | inl p_inl =>
        rcases p_inl with ⟨y, op_y⟩
        have hp0_val : p.1 = 0 := by
          dsimp only [I] at hallow
          rcases hallow with h0 | h0; exact h0; cases h0
        have hp0 : p = p₀ := Fin.ext hp0_val
        subst hp0
        have hst := step_applyC C p₀ y op_y true
        have hout_op : out.op = .inl ⟨y, op_y⟩ := by rw [← hout_eq]; exact hst.2.1
        have hout_st : out.started = true := by rw [← hout_eq]; exact hst.2.2.1
        have hout_proc : out.proc = p₀ := by rw [← hout_eq]; exact hst.1
        have hout_fin : out.finished = none := by rw [← hout_eq]; exact hst.2.2.2.1
        have hout_idx : out.baseIdx = compIdx k m y := by rw [← hout_eq]; exact hst.2.2.2.2.1
        have hC'_p0 : C'.procState p₀ = some ⟨.inl ⟨y, op_y⟩,
            .applyClear y op_y (O.compStep y (getComp C y) op_y).2
              ⟨0, one_le_ceilDiv hn (by omega)⟩⟩ := by
          rw [← hC'_eq]; exact hst.2.2.2.2.2.1
        have hC'_other : ∀ q ≠ p₀, C'.procState q = C.procState q := by
          intro q hq; rw [← hC'_eq]; exact hst.2.2.2.2.2.2.1 q hq
        have hC'_comp_y : getComp C' y = (O.compStep y (getComp C y) op_y).1 := by
          rw [← hC'_eq]; exact hst.2.2.2.2.2.2.2.1
        have hC'_comp_ne : ∀ y' ≠ y, getComp C' y' = getComp C y' := by
          intro y' hy'; rw [← hC'_eq]; exact hst.2.2.2.2.2.2.2.2.1 y' hy'
        have hC'_flag : ∀ j : Fin m, getFlag C' j = getFlag C j := by
          intro j; rw [← hC'_eq]; exact hst.2.2.2.2.2.2.2.2.2 j
        refine ⟨fun y' => ?_, preserve_applyP0 (fun _ => hout_proc), ?_, ?_,
          preserve_applyCompResp_of_not_fin_inl (fun hf => by simp [hout_fin] at hf), ?_, ?_,
          preserve_scanStartNotFin (fun _ hop => by rw [hout_op] at hop; cases hop),
          preserve_scanDone_of_not_fin_scan (fun hf => by simp [hout_fin] at hf)⟩
        · rw [objValOfTrace_snoc_apply v₀ tr out hout_st hout_op]
          by_cases hy : y' = y
          · subst hy; rw [hC'_comp_y, Function.update_self, hinv.compVal y']
          · rw [hC'_comp_ne y' hy, Function.update_of_ne hy, hinv.compVal y']
        · intro q yq opq stq hq
          by_cases hqp : q = p₀
          · subst hqp; rw [hC'_p0] at hq; simp only [Option.some.injEq] at hq
            have h1 : (⟨Sum.inl ⟨y, op_y⟩, Impl1Active.applyClear y op_y
                (O.compStep y (getComp C y) op_y).2 ⟨0, one_le_ceilDiv hn (by omega)⟩⟩ :
                Σ o, Impl1Active O m o) = ⟨.inl ⟨yq, opq⟩, stq⟩ := hq
            rcases h1 with ⟨⟨⟩⟩; exact ⟨rfl, _, _, rfl⟩
          · rw [hC'_other q hqp] at hq; exact hinv.procInlOnlyP0 q yq opq stq hq
        · intro s₁ s₂ hs₁ hs₂ h12 ha₁ ha₂ j
          have hs₁l : s₁ < tr.length := by simp at hs₂; omega
          by_cases hs₂l : s₂ < tr.length
          · rw [hget_lt _ hs₁l] at ha₁; rw [hget_lt _ hs₂l] at ha₂
            obtain ⟨w, hw, hsw1, hsw2, hww⟩ := hinv.applySep s₁ s₂ hs₁l hs₂l h12 ha₁ ha₂ j
            exact ⟨w, by simp; omega, hsw1, hsw2, by rwa [hget_lt _ hw]⟩
          · have : s₂ = tr.length := by simp at hs₂; omega
            subst this
            have hp0inv := hinv.p0StateInv
            unfold P0StateInv at hp0inv; dsimp only [p₀] at hnone; rw [hnone] at hp0inv
            obtain ⟨w, hw, hsw, hww⟩ := hp0inv s₁ hs₁l (by simpa [hget_lt _ hs₁l] using ha₁) j
            exact ⟨w, by simp; omega, hsw, hw, by rwa [hget_lt _ hw]⟩
        · unfold P0StateInv; dsimp only [p₀] at hC'_p0 ⊢; rw [hC'_p0]
          refine ⟨tr.length, by simp, by simp [hget_last, hout_op],
            by simp [hget_last, isApplyStep, hout_st, hout_op], by simp [hget_last, hout_proc]; rfl,
            fun u hu hsu _ => by simp at hu; omega, ?_, fun j hj => by simp at hj⟩
          rw [htake_all, hinv.compVal y]
        · intro q
          by_cases hqp : q = p₀
          · subst hqp; unfold ScanProcInv; rw [hC'_p0]; trivial
          · exact preserve_scan_other p₀ q hqp (hC'_other q hqp) hout_proc
              (fun j => .inl (hC'_flag j)) (fun hw => absurd hw (not_writesFlagZero_of_comp hout_idx _))
    | inr u =>
        cases u
        have hst := step_scanWrite C p true
        have hout_proc : out.proc = p := by rw [← hout_eq]; exact hst.1
        have hout_op : out.op = .inr () := by rw [← hout_eq]; exact hst.2.1
        have hout_st : out.started = true := by rw [← hout_eq]; exact hst.2.2.1
        have hout_fin : out.finished = none := by rw [← hout_eq]; exact hst.2.2.2.1
        have hout_prim := hout_eq ▸ hst.2.2.2.2.2.1
        have hC'_p : C'.procState p = some ⟨.inr (), .scanCollect ⟨0, hk⟩ v₀⟩ := by
          rw [← hC'_eq]; exact hst.2.2.2.2.2.2.1
        have hC'_fl_eq : getFlag C' ⟨tagIdx b p.1, tagIdx_lt_ceilDiv hb p.2⟩ =
            ⟨tagVal b p.1, (tagVal_bounds hb p.1).2⟩ := by
          rw [← hC'_eq]; exact hst.2.2.2.2.2.2.2.1
        have hC'_fl_ne : ∀ j ≠ ⟨tagIdx b p.1, tagIdx_lt_ceilDiv hb p.2⟩,
            getFlag C' j = getFlag C j := by
          intro j hj; rw [← hC'_eq]; exact hst.2.2.2.2.2.2.2.2.1 j hj
        have hC'_comp : ∀ y', getComp C' y' = getComp C y' := by
          intro y'; rw [← hC'_eq]; exact hst.2.2.2.2.2.2.2.2.2.1 y'
        have hC'_other : ∀ q ≠ p, C'.procState q = C.procState q := by
          intro q hq; rw [← hC'_eq]; exact hst.2.2.2.2.2.2.2.2.2.2 q hq
        have hnotapp : isApplyStep out = false := by simp [isApplyStep, hout_op]
        refine ⟨fun y => by rw [hC'_comp y, objValOfTrace_snoc_of_not_apply v₀ tr out hnotapp, hinv.compVal y],
          preserve_applyP0 (fun ha => by rw [ha] at hnotapp; cases hnotapp), ?_,
          preserve_applySep_nonapp hnotapp,
          preserve_applyCompResp_of_not_fin_inl (fun hf => by simp [hout_fin] at hf), ?_, ?_,
          preserve_scanStartNotFin (fun _ _ => hout_fin),
          preserve_scanDone_of_not_fin_scan (fun hf => by simp [hout_fin] at hf)⟩
        · intro q yq opq stq hq
          by_cases hqp : q = p
          · subst hqp; rw [hC'_p] at hq; simp at hq
          · rw [hC'_other q hqp] at hq; exact hinv.procInlOnlyP0 q yq opq stq hq
        · by_cases hpp : p = p₀
          · subst hpp
            exact preserve_p0_not_inl hnotapp
              (fun y op st h => by rw [hC'_p] at h; simp at h)
              (fun y op st h => by rw [hnone] at h; simp at h)
          · exact preserve_p0_other hnotapp (hC'_other p₀ (Ne.symm hpp)) (by rw [hout_proc]; exact hpp)
        · intro q
          by_cases hqp : q = p
          · subst hqp; unfold ScanProcInv; rw [hC'_p]
            refine ⟨tr.length, by simp, tr.length, by simp, le_rfl,
              by simp [hget_last, hout_st], by simp [hget_last, hout_op], by simp [hget_last, hout_proc],
              fun u hu hsu => by simp at hu; omega, by simp [hget_last, hout_op],
              fun _ w hw htw => by simp at hw; omega, fun y hy => by simp at hy⟩
          · refine preserve_scan_other p q hqp (hC'_other q hqp) hout_proc (fun j => ?_) (fun hw => ?_)
            · by_cases hj : j = ⟨tagIdx b p.1, tagIdx_lt_ceilDiv hb p.2⟩
              · right; intro hjq; subst hj; rw [hC'_fl_eq]; dsimp only
                intro heq; apply hqp; apply Fin.ext
                exact tagPair_injective hb (Prod.ext (by
                  have := congrArg Fin.val hjq.symm; dsimp only at this; exact this) heq.symm)
              · exact .inl (hC'_fl_ne j hj)
            · exact absurd hw (not_writesFlagZero_of_scanWrite (tagVal_bounds hb p.1).1 hout_prim _)
  · have hout_eq : (stepFromActive I C p op false st).1 = out := congrArg Prod.fst hsf
    have hC'_eq : (stepFromActive I C p op false st).2 = C' := congrArg Prod.snd hsf
    cases op with
    | inl p_inl =>
        rcases p_inl with ⟨y, op_y⟩
        obtain ⟨hp0, r, j₀, rfl⟩ := hinv.procInlOnlyP0 p y op_y st hsome
        subst hp0
        have hst := step_applyClear C p₀ y op_y r j₀ false
        have hout_proc : out.proc = p₀ := by rw [← hout_eq]; exact hst.1
        have hout_op : out.op = .inl ⟨y, op_y⟩ := by rw [← hout_eq]; exact hst.2.1
        have hout_st : out.started = false := by rw [← hout_eq]; exact hst.2.2.1
        have hout_prim := hout_eq ▸ hst.2.2.2.2.1
        have hC'_fl_eq : getFlag C' j₀ = ⟨0, impl1_hb_pos hb⟩ := by rw [← hC'_eq]; exact hst.2.2.2.2.2.1
        have hC'_fl_ne : ∀ j ≠ j₀, getFlag C' j = getFlag C j := by
          intro j hj; rw [← hC'_eq]; exact hst.2.2.2.2.2.2.1 j hj
        have hC'_comp : ∀ y', getComp C' y' = getComp C y' := by
          intro y'; rw [← hC'_eq]; exact hst.2.2.2.2.2.2.2.1 y'
        have hC'_other : ∀ q ≠ p₀, C'.procState q = C.procState q := by
          intro q hq; rw [← hC'_eq]; exact hst.2.2.2.2.2.2.2.2.1 q hq
        have hnotapp : isApplyStep out = false := by simp [isApplyStep, hout_st]
        have hp0inv := hinv.p0StateInv
        unfold P0StateInv at hp0inv; dsimp only [p₀] at hsome; rw [hsome] at hp0inv
        obtain ⟨s_cur, hsc, heq_cur, happ_cur, hpr_cur, huniq_cur, hr_cur, hclr_cur⟩ := hp0inv
        have hout_w0 : writesFlagZero O hb hn hk j₀ out := hout_prim
        have hscan_all : ∀ q, ScanProcInv O hb hn hk (tr ++ [out]) C' q := by
          intro q
          by_cases hqp : q = p₀
          · subst hqp; unfold ScanProcInv
            by_cases hj : j₀.1 + 1 < m
            · obtain ⟨_, hps'⟩ := hst.2.2.2.2.2.2.2.2.2.1 hj
              dsimp only [p₀] at hps' ⊢; rw [← hC'_eq, hps']; trivial
            · obtain ⟨_, _, hps'⟩ := hst.2.2.2.2.2.2.2.2.2.2 hj
              dsimp only [p₀] at hps' ⊢; rw [← hC'_eq, hps']; trivial
          · refine preserve_scan_other p₀ q hqp (hC'_other q hqp) hout_proc (fun j => ?_) (fun hw => ?_)
            · by_cases hj : j = j₀
              · right; intro hjq; subst hj; rw [hC'_fl_eq]; dsimp only
                have := (tagVal_bounds hb q.1).1; omega
              · exact .inl (hC'_fl_ne j hj)
            · have hj_eq := writesFlagZero_inj hw hout_w0; rw [hj_eq, hC'_fl_eq]; dsimp only
              have := (tagVal_bounds hb q.1).1; omega
        refine ⟨fun y' => by rw [hC'_comp y', objValOfTrace_snoc_of_not_apply v₀ tr out hnotapp, hinv.compVal y'],
          preserve_applyP0 (fun ha => by rw [ha] at hnotapp; cases hnotapp), ?_,
          preserve_applySep_nonapp hnotapp, ?_, ?_, hscan_all,
          preserve_scanStartNotFin (fun _ hop => by rw [hout_op] at hop; cases hop),
          preserve_scanDone_of_not_fin_scan (fun _ hop => by rw [hout_op] at hop; cases hop)⟩
        · intro q yq opq stq hq
          by_cases hqp : q = p₀
          · subst hqp
            by_cases hj : j₀.1 + 1 < m
            · obtain ⟨_, hps'⟩ := hst.2.2.2.2.2.2.2.2.2.1 hj
              dsimp only [p₀] at hps' hq; rw [← hC'_eq, hps'] at hq
              simp only [Option.some.injEq] at hq
              have h1 : (⟨Sum.inl ⟨y, op_y⟩, Impl1Active.applyClear y op_y r ⟨j₀.1 + 1, hj⟩⟩ :
                  Σ o, Impl1Active O m o) = ⟨.inl ⟨yq, opq⟩, stq⟩ := hq
              rcases h1 with ⟨⟨⟩⟩; exact ⟨rfl, _, _, rfl⟩
            · obtain ⟨_, _, hps'⟩ := hst.2.2.2.2.2.2.2.2.2.2 hj
              dsimp only [p₀] at hps' hq; rw [← hC'_eq, hps'] at hq; simp at hq
          · rw [hC'_other q hqp] at hq; exact hinv.procInlOnlyP0 q yq opq stq hq
        · by_cases hj : j₀.1 + 1 < m
          · obtain ⟨hfin_none, _⟩ := hst.2.2.2.2.2.2.2.2.2.1 hj
            exact preserve_applyCompResp_of_not_fin_inl (fun hf => by rw [← hout_eq, hfin_none] at hf; simp at hf)
          · obtain ⟨hsig, _, _⟩ := hst.2.2.2.2.2.2.2.2.2.2 hj
            intro s e r_fin hc ys ops hs_op
            by_cases hel : e.1 < tr.length
            · obtain ⟨hs', r', hc', hrheq⟩ := completeAt_snoc_lt hc hel
              have hseq : (tr ++ [out])[s] = tr[(⟨s.1, hs'⟩ : Fin tr.length)] :=
                List.getElem_append_left hs'
              have h' : (tr[(⟨s.1, hs'⟩ : Fin tr.length)]).op = .inl ⟨ys, ops⟩ := by
                rw [← hseq]; exact hs_op
              have h1 := hinv.applyCompResp ⟨s.1, hs'⟩ ⟨e.1, hel⟩ r' hc' ys ops h'
              rw [cast_resp_eq_of_heq hrheq h' hs_op] at h1
              rw [htake_lt _ hs']; exact h1
            · have he_last : e.1 = tr.length := by have := e.2; simp at this; omega
              have he_eq : (tr ++ [out])[e] = out := by
                simp only [Fin.getElem_fin, he_last]; exact hget_last
              have hsl : s.1 < tr.length := by
                rcases hc with ⟨hst_s, _⟩
                by_contra hns; have hs_last : s.1 = tr.length := by have := s.2; simp at this; omega
                have hseq : (tr ++ [out])[s] = out := by
                  simp only [Fin.getElem_fin, hs_last]; exact hget_last
                rw [hseq, hout_st] at hst_s; simp at hst_s
              rcases hc with ⟨hst_s, _, heop, hproc, hfin, hmid⟩
              have hspr : (tr[s.1]'hsl).proc = p₀ := by
                have := hproc
                simp only [Fin.getElem_fin, he_eq, hout_proc, hget_lt _ hsl] at this
                exact this.symm
              have hs_eq_cur : s.1 = s_cur := by
                rcases Nat.lt_trichotomy s.1 s_cur with hlt | rfl | hgt
                · have hsc' : s_cur < (tr ++ [out]).length := by simp; omega
                  have hmid_cur := hmid ⟨s_cur, hsc'⟩ (Fin.lt_def.2 hlt)
                    (Fin.lt_def.2 (by show s_cur < e.1; rw [he_last]; exact hsc))
                    (by
                      have h1 : (tr ++ [out])[(⟨s_cur, hsc'⟩ : Fin _)] = tr[s_cur]'hsc :=
                        hget_lt _ hsc
                      have h2 : (tr ++ [out])[s] = tr[s.1]'hsl := hget_lt _ hsl
                      rw [h1, h2, hpr_cur, hspr])
                  simp only [Fin.getElem_fin, hget_lt _ hsc] at hmid_cur
                  have hst_cur := (isApplyStep_elim happ_cur).1
                  rw [hmid_cur.2] at hst_cur; cases hst_cur
                · rfl
                · have hu := huniq_cur s.1 hsl hgt hspr
                  simp only [Fin.getElem_fin, hget_lt _ hsl] at hst_s
                  rw [hu.1] at hst_s; cases hst_s
              have hs_op' : (tr[s_cur]'hsc).op = .inl ⟨ys, ops⟩ := by
                have := hs_op; simp only [Fin.getElem_fin, hget_lt _ hsl] at this
                simpa [hs_eq_cur] using this
              have hyop : (⟨ys, ops⟩ : Σ y', O.Op y') = ⟨y, op_y⟩ := by
                have := hs_op'.symm.trans heq_cur; exact Sum.inl.inj this
              have heop_out : out.op = (tr ++ [out])[s].op :=
                (congrArg StepOutcome.op he_eq.symm).trans heop
              have hf_eq : ∀ {x y : StepOutcome I} {op_s : ScannableOp O}
                  {r_0 : ScannableResp O op_s}, x = y → (hxop : op_s = x.op) →
                  (hyop : op_s = y.op) → x.finished = some (hxop ▸ r_0) →
                  y.finished = some (hyop ▸ r_0) := by
                intro _ _ _ _ hxy _ _ hxf; subst hxy; exact hxf
              have hfin_out : out.finished = some (heop_out.symm ▸ r_fin) :=
                hf_eq he_eq heop.symm heop_out.symm hfin
              have hsig_out : (⟨out.op, out.finished⟩ : Σ o, Option (ScannableResp O o)) =
                  ⟨.inl ⟨y, op_y⟩, some r⟩ := by rw [← hout_eq]; exact hsig
              rcases hyop with ⟨rfl⟩
              have hr_eq := sigma_finished_eq hsig_out heop_out hfin_out hs_op
              refine (hr_eq.trans hr_cur).trans ?_
              rw [htake_lt _ hsl, hs_eq_cur]
        · unfold P0StateInv
          by_cases hj : j₀.1 + 1 < m
          · obtain ⟨_, hps'⟩ := hst.2.2.2.2.2.2.2.2.2.1 hj
            dsimp only [p₀] at hps' ⊢; rw [← hC'_eq, hps']
            refine ⟨s_cur, by simp; omega, by rwa [hget_lt _ hsc], by rwa [hget_lt _ hsc],
              by rwa [hget_lt _ hsc], fun u hu hsu hu0 => ?_, by rwa [htake_lt _ hsc], fun j hj' => ?_⟩
            · by_cases hul : u < tr.length
              · have hm := huniq_cur u hul hsu (by
                  have := congrArg StepOutcome.proc (hget_lt u hul)
                  exact this.symm.trans hu0)
                exact ⟨by simpa [hget_lt _ hul] using hm.1,
                  finished_none_of_eq (hget_lt u hul).symm hm.2⟩
              · have : u = tr.length := by simp at hu; omega
                subst this; rw [hget_last]
                have hout_eq' : (stepFromActive I C p₀ (.inl ⟨y, op_y⟩) false
                    (.applyClear y op_y r j₀)).1 = out := hout_eq
                exact ⟨hout_st, finished_none_of_eq hout_eq'
                  (hst.2.2.2.2.2.2.2.2.2.1 hj).1⟩
            · by_cases hjj₀ : j.1 < j₀.1
              · obtain ⟨w, hw, hsw, hww⟩ := hclr_cur j hjj₀
                exact ⟨w, by simp; omega, hsw, by rwa [hget_lt _ hw]⟩
              · dsimp only at hj'
                have : j = j₀ := Fin.ext (by omega)
                subst this; exact ⟨tr.length, by simp, hsc, by rwa [hget_last]⟩
          · obtain ⟨_, _, hps'⟩ := hst.2.2.2.2.2.2.2.2.2.2 hj
            dsimp only [p₀] at hps' ⊢; rw [← hC'_eq, hps']
            intro s hs happ j
            have hsl : s < tr.length := by
              by_contra hns; have hs_last : s = tr.length := by simp at hs; omega
              subst hs_last; simp [hget_last, hnotapp] at happ
            rw [hget_lt _ hsl] at happ
            have hspr := hinv.applyP0 s hsl happ
            rcases Nat.lt_trichotomy s s_cur with hlt | rfl | hgt
            · obtain ⟨w, hw, hsw1, hsw2, hww⟩ := hinv.applySep s s_cur hsl hsc hlt happ happ_cur j
              exact ⟨w, by simp; omega, hsw1, by rwa [hget_lt _ hw]⟩
            · by_cases hjlt : j.1 < j₀.1
              · obtain ⟨w, hw, hsw, hww⟩ := hclr_cur j hjlt
                exact ⟨w, by simp; omega, hsw, by rwa [hget_lt _ hw]⟩
              · have : j = j₀ := Fin.ext (by omega)
                subst this; exact ⟨tr.length, by simp, hsl, by rwa [hget_last]⟩
            · exfalso; have hst_s := (isApplyStep_elim happ).1
              rw [(huniq_cur s hsl hgt hspr).1] at hst_s; cases hst_s
    | inr u =>
        cases u; cases st with
        | scanWrite =>
            have hst := step_scanWrite C p false
            have hout_proc : out.proc = p := by rw [← hout_eq]; exact hst.1
            have hout_op : out.op = .inr () := by rw [← hout_eq]; exact hst.2.1
            have hout_st : out.started = false := by rw [← hout_eq]; exact hst.2.2.1
            have hout_fin : out.finished = none := by rw [← hout_eq]; exact hst.2.2.2.1
            have hout_prim := hout_eq ▸ hst.2.2.2.2.2.1
            have hC'_p : C'.procState p = some ⟨.inr (), .scanCollect ⟨0, hk⟩ v₀⟩ := by
              rw [← hC'_eq]; exact hst.2.2.2.2.2.2.1
            have hC'_fl_eq : getFlag C' ⟨tagIdx b p.1, tagIdx_lt_ceilDiv hb p.2⟩ =
                ⟨tagVal b p.1, (tagVal_bounds hb p.1).2⟩ := by
              rw [← hC'_eq]; exact hst.2.2.2.2.2.2.2.1
            have hC'_fl_ne : ∀ j ≠ ⟨tagIdx b p.1, tagIdx_lt_ceilDiv hb p.2⟩,
                getFlag C' j = getFlag C j := by
              intro j hj; rw [← hC'_eq]; exact hst.2.2.2.2.2.2.2.2.1 j hj
            have hC'_comp : ∀ y', getComp C' y' = getComp C y' := by
              intro y'; rw [← hC'_eq]; exact hst.2.2.2.2.2.2.2.2.2.1 y'
            have hC'_other : ∀ q ≠ p, C'.procState q = C.procState q := by
              intro q hq; rw [← hC'_eq]; exact hst.2.2.2.2.2.2.2.2.2.2 q hq
            have hnotapp : isApplyStep out = false := by simp [isApplyStep, hout_st]
            have hinv_p := hinv.scanActive p
            unfold ScanProcInv at hinv_p; simp only [hsome] at hinv_p
            obtain ⟨s_inv, hs_inv, hsinv_st, hsinv_op, hsinv_pr, hsinv_uniq⟩ := hinv_p
            refine ⟨fun y => by rw [hC'_comp y, objValOfTrace_snoc_of_not_apply v₀ tr out hnotapp, hinv.compVal y],
              preserve_applyP0 (fun ha => by rw [ha] at hnotapp; cases hnotapp), ?_,
              preserve_applySep_nonapp hnotapp,
              preserve_applyCompResp_of_not_fin_inl (fun hf => by simp [hout_fin] at hf), ?_, ?_,
              preserve_scanStartNotFin (fun _ _ => hout_fin),
              preserve_scanDone_of_not_fin_scan (fun hf => by simp [hout_fin] at hf)⟩
            · intro q yq opq stq hq
              by_cases hqp : q = p
              · subst hqp; rw [hC'_p] at hq; simp at hq
              · rw [hC'_other q hqp] at hq; exact hinv.procInlOnlyP0 q yq opq stq hq
            · by_cases hpp : p = p₀
              · subst hpp
                exact preserve_p0_not_inl hnotapp
                  (fun y op st h => by rw [hC'_p] at h; simp at h)
                  (fun y op st h => by rw [hsome] at h; simp at h)
              · exact preserve_p0_other hnotapp (hC'_other p₀ (Ne.symm hpp)) (by rw [hout_proc]; exact hpp)
            · intro q
              by_cases hqp : q = p
              · subst hqp; unfold ScanProcInv; rw [hC'_p]
                refine ⟨s_inv, by simp; omega, tr.length, by simp, hs_inv.le,
                  by rwa [hget_lt _ hs_inv], by rwa [hget_lt _ hs_inv], by rwa [hget_lt _ hs_inv],
                  fun u hu hsu huq => ?_, by simp [hget_last, hout_op],
                  fun _ w hw htw => by simp at hw; omega, fun y hy => by simp at hy⟩
                by_cases hul : u < tr.length
                · have hm := hsinv_uniq u hul hsu (by simpa [hget_lt _ hul] using huq)
                  exact ⟨by simpa [hget_lt _ hul] using hm.1,
                    finished_none_of_eq (hget_lt u hul).symm hm.2⟩
                · have : u = tr.length := by simp at hu; omega
                  subst this; rw [hget_last]; exact ⟨hout_st, hout_fin⟩
              · refine preserve_scan_other p q hqp (hC'_other q hqp) hout_proc (fun j => ?_) (fun hw => ?_)
                · by_cases hj : j = ⟨tagIdx b p.1, tagIdx_lt_ceilDiv hb p.2⟩
                  · right; intro hjq; subst hj; rw [hC'_fl_eq]; dsimp only
                    intro heq; apply hqp; apply Fin.ext
                    exact tagPair_injective hb (Prod.ext (by
                      have := congrArg Fin.val hjq.symm; dsimp only at this; exact this) heq.symm)
                  · exact .inl (hC'_fl_ne j hj)
                · exact absurd hw (not_writesFlagZero_of_scanWrite (tagVal_bounds hb p.1).1 hout_prim _)
        | scanCollect idx acc =>
            have hst := step_scanCollect C p idx acc false
            have hout_proc : out.proc = p := by rw [← hout_eq]; exact hst.1
            have hout_op : out.op = .inr () := by rw [← hout_eq]; exact hst.2.1
            have hout_st : out.started = false := by rw [← hout_eq]; exact hst.2.2.1
            have hout_fin : out.finished = none := by rw [← hout_eq]; exact hst.2.2.2.1
            have hout_idx : out.baseIdx = compIdx k m idx := by rw [← hout_eq]; exact hst.2.2.2.2.1
            have hC'_comp : ∀ y', getComp C' y' = getComp C y' := by
              intro y'; rw [← hC'_eq]; exact hst.2.2.2.2.2.1 y'
            have hC'_fl : ∀ j, getFlag C' j = getFlag C j := by
              intro j; rw [← hC'_eq]; exact hst.2.2.2.2.2.2.1 j
            have hC'_other : ∀ q ≠ p, C'.procState q = C.procState q := by
              intro q hq; rw [← hC'_eq]; exact hst.2.2.2.2.2.2.2.1 q hq
            have hnotapp : isApplyStep out = false := by simp [isApplyStep, hout_st]
            have hinv_p := hinv.scanActive p
            unfold ScanProcInv at hinv_p; simp only [hsome] at hinv_p
            obtain ⟨s_inv, hs_inv, t₁, ht₁, hsle, hsinv_st, hsinv_op, hsinv_pr, hsinv_uniq,
              ht₁_op, hfl, hcol⟩ := hinv_p
            have hscan_p : ScanProcInv O hb hn hk (tr ++ [out]) C' p := by
              unfold ScanProcInv
              by_cases hlt : idx.1 + 1 < k
              · have hps1 := hst.2.2.2.2.2.2.2.2.1 hlt
                rw [← hC'_eq, hps1]
                refine ⟨s_inv, by simp; omega, t₁, by simp; omega, hsle,
                  by rwa [hget_lt _ hs_inv], by rwa [hget_lt _ hs_inv], by rwa [hget_lt _ hs_inv],
                  fun u hu hsu huq => ?_, by rwa [hget_lt _ ht₁], fun hfe w hw htw hw0 => ?_,
                  fun y hy => ?_⟩
                · by_cases hul : u < tr.length
                  · have hm := hsinv_uniq u hul hsu (by simpa [hget_lt _ hul] using huq)
                    exact ⟨by simpa [hget_lt _ hul] using hm.1,
                      finished_none_of_eq (hget_lt u hul).symm hm.2⟩
                  · have : u = tr.length := by simp at hu; omega
                    subst this; rw [hget_last]; exact ⟨hout_st, hout_fin⟩
                · by_cases hwl : w < tr.length
                  · rw [hC'_eq] at hfe; rw [hC'_fl] at hfe
                    rw [hget_lt _ hwl] at hw0; exact hfl hfe w hwl htw hw0
                  · have : w = tr.length := by simp at hw; omega
                    subst this; rw [hget_last] at hw0
                    exact absurd hw0 (not_writesFlagZero_of_comp hout_idx _)
                · by_cases hyi : y = idx
                  · subst hyi; refine ⟨tr.length, by simp, ht₁, ?_⟩
                    rw [Function.update_self, htake_all, hinv.compVal y]
                  · dsimp only at hy
                    obtain ⟨r_y, hr, htr, hacc⟩ := hcol y (by have := Fin.val_ne_of_ne hyi; omega)
                    refine ⟨r_y, by simp; omega, htr, ?_⟩
                    rw [Function.update_of_ne hyi, htake_lt _ hr, hacc]
              · have hps1 := hst.2.2.2.2.2.2.2.2.2 hlt
                rw [← hC'_eq, hps1]
                refine ⟨s_inv, by simp; omega, t₁, by simp; omega, hsle,
                  by rwa [hget_lt _ hs_inv], by rwa [hget_lt _ hs_inv], by rwa [hget_lt _ hs_inv],
                  fun u hu hsu huq => ?_, by rwa [hget_lt _ ht₁], fun hfe w hw htw hw0 => ?_,
                  fun y => ?_⟩
                · by_cases hul : u < tr.length
                  · have hm := hsinv_uniq u hul hsu (by simpa [hget_lt _ hul] using huq)
                    exact ⟨by simpa [hget_lt _ hul] using hm.1,
                      finished_none_of_eq (hget_lt u hul).symm hm.2⟩
                  · have : u = tr.length := by simp at hu; omega
                    subst this; rw [hget_last]; exact ⟨hout_st, hout_fin⟩
                · by_cases hwl : w < tr.length
                  · rw [hC'_eq] at hfe; rw [hC'_fl] at hfe
                    rw [hget_lt _ hwl] at hw0; exact hfl hfe w hwl htw hw0
                  · have : w = tr.length := by simp at hw; omega
                    subst this; rw [hget_last] at hw0
                    exact absurd hw0 (not_writesFlagZero_of_comp hout_idx _)
                · by_cases hyi : y = idx
                  · subst hyi; refine ⟨tr.length, by simp, ht₁, ?_⟩
                    rw [Function.update_self, htake_all, hinv.compVal y]
                  · have hy_lt : y.1 < idx.1 := by have := y.2; have := Fin.val_ne_of_ne hyi; omega
                    obtain ⟨r_y, hr, htr, hacc⟩ := hcol y hy_lt
                    refine ⟨r_y, by simp; omega, htr, ?_⟩
                    rw [Function.update_of_ne hyi, htake_lt _ hr, hacc]
            refine ⟨fun y => by rw [hC'_comp y, objValOfTrace_snoc_of_not_apply v₀ tr out hnotapp, hinv.compVal y],
              preserve_applyP0 (fun ha => by rw [ha] at hnotapp; cases hnotapp), ?_,
              preserve_applySep_nonapp hnotapp,
              preserve_applyCompResp_of_not_fin_inl (fun hf => by simp [hout_fin] at hf), ?_, ?_,
              preserve_scanStartNotFin (fun _ _ => hout_fin),
              preserve_scanDone_of_not_fin_scan (fun hf => by simp [hout_fin] at hf)⟩
            · intro q yq opq stq hq
              by_cases hqp : q = p
              · subst hqp
                by_cases hlt : idx.1 + 1 < k
                · rw [← hC'_eq, hst.2.2.2.2.2.2.2.2.1 hlt] at hq; simp at hq
                · rw [← hC'_eq, hst.2.2.2.2.2.2.2.2.2 hlt] at hq; simp at hq
              · rw [hC'_other q hqp] at hq; exact hinv.procInlOnlyP0 q yq opq stq hq
            · by_cases hpp : p = p₀
              · subst hpp
                exact preserve_p0_not_inl hnotapp
                  (fun y op st h => by
                    by_cases hlt : idx.1 + 1 < k
                    · rw [← hC'_eq, hst.2.2.2.2.2.2.2.2.1 hlt] at h; simp at h
                    · rw [← hC'_eq, hst.2.2.2.2.2.2.2.2.2 hlt] at h; simp at h)
                  (fun y op st h => by rw [hsome] at h; simp at h)
              · exact preserve_p0_other hnotapp (hC'_other p₀ (Ne.symm hpp)) (by rw [hout_proc]; exact hpp)
            · intro q
              by_cases hqp : q = p
              · subst hqp; exact hscan_p
              · exact preserve_scan_other p q hqp (hC'_other q hqp) hout_proc
                  (fun j => .inl (hC'_fl j))
                  (fun hw => absurd hw (not_writesFlagZero_of_comp hout_idx _))
        | scanCheck acc =>
            have hst := step_scanCheck C p acc false
            have hout_proc : out.proc = p := by rw [← hout_eq]; exact hst.1
            have hout_op : out.op = .inr () := by rw [← hout_eq]; exact hst.2.1
            have hout_st : out.started = false := by rw [← hout_eq]; exact hst.2.2.1
            have hout_prim := hout_eq ▸ hst.2.2.2.2.1
            have hC'_comp : ∀ y', getComp C' y' = getComp C y' := by
              intro y'; rw [← hC'_eq]; exact hst.2.2.2.2.2.1 y'
            have hC'_fl : ∀ j, getFlag C' j = getFlag C j := by
              intro j; rw [← hC'_eq]; exact hst.2.2.2.2.2.2.1 j
            have hC'_other : ∀ q ≠ p, C'.procState q = C.procState q := by
              intro q hq; rw [← hC'_eq]; exact hst.2.2.2.2.2.2.2.1 q hq
            have hnotapp : isApplyStep out = false := by simp [isApplyStep, hout_st]
            have hinv_p := hinv.scanActive p
            unfold ScanProcInv at hinv_p; simp only [hsome] at hinv_p
            obtain ⟨s_inv, hs_inv, t₁, ht₁, hsle, hsinv_st, hsinv_op, hsinv_pr, hsinv_uniq,
              ht₁_op, hfl, hcol⟩ := hinv_p
            refine ⟨fun y => by rw [hC'_comp y, objValOfTrace_snoc_of_not_apply v₀ tr out hnotapp, hinv.compVal y],
              preserve_applyP0 (fun ha => by rw [ha] at hnotapp; cases hnotapp), ?_,
              preserve_applySep_nonapp hnotapp,
              preserve_applyCompResp_of_not_fin_inl (fun _ => hout_op), ?_, ?_,
              preserve_scanStartNotFin (fun hst' => by rw [hout_st] at hst'; cases hst'), ?_⟩
            · intro q yq opq stq hq
              by_cases hqp : q = p
              · subst q
                by_cases hf : (getFlag C ⟨tagIdx b p.1, tagIdx_lt_ceilDiv hb p.2⟩).1 = tagVal b p.1
                · rw [← hC'_eq, (hst.2.2.2.2.2.2.2.2.1 hf).2.2] at hq
                  simp at hq
                · rw [← hC'_eq, (hst.2.2.2.2.2.2.2.2.2 hf).2] at hq
                  simp at hq
              · rw [hC'_other q hqp] at hq; exact hinv.procInlOnlyP0 q yq opq stq hq
            · by_cases hpp : p = p₀
              · subst hpp
                exact preserve_p0_not_inl hnotapp
                  (fun y op st h => by
                    by_cases hf : (getFlag C ⟨tagIdx b p₀.1, tagIdx_lt_ceilDiv hb p₀.2⟩).1 = tagVal b p₀.1
                    · dsimp only [p₀] at h ⊢; rw [← hC'_eq, (hst.2.2.2.2.2.2.2.2.1 hf).2.2] at h
                      simp at h
                    · dsimp only [p₀] at h ⊢; rw [← hC'_eq, (hst.2.2.2.2.2.2.2.2.2 hf).2] at h
                      simp at h)
                  (fun y op st h => by rw [hsome] at h; simp at h)
              · exact preserve_p0_other hnotapp (hC'_other p₀ (Ne.symm hpp)) (by rw [hout_proc]; exact hpp)
            · intro q
              by_cases hqp : q = p
              · subst q; unfold ScanProcInv
                by_cases hf : (getFlag C ⟨tagIdx b p.1, tagIdx_lt_ceilDiv hb p.2⟩).1 = tagVal b p.1
                · rw [← hC'_eq, (hst.2.2.2.2.2.2.2.2.1 hf).2.2]
                  trivial
                · rw [← hC'_eq, (hst.2.2.2.2.2.2.2.2.2 hf).2]
                  refine ⟨s_inv, by simp; omega, by rwa [hget_lt _ hs_inv],
                    by rwa [hget_lt _ hs_inv], by rwa [hget_lt _ hs_inv], fun u hu hsu huq => ?_⟩
                  by_cases hul : u < tr.length
                  · have hm := hsinv_uniq u hul hsu (by simpa [hget_lt _ hul] using huq)
                    exact ⟨by simpa [hget_lt _ hul] using hm.1,
                      finished_none_of_eq (hget_lt u hul).symm hm.2⟩
                  · have : u = tr.length := by simp at hu; omega
                    subst this; rw [hget_last]
                    exact ⟨hout_st, finished_none_of_eq hout_eq
                      (hst.2.2.2.2.2.2.2.2.2 hf).1⟩
              · exact preserve_scan_other p q hqp (hC'_other q hqp) hout_proc
                  (fun j => .inl (hC'_fl j))
                  (fun hw => absurd hw (not_writesFlagZero_of_scanCheck hout_prim _))
            · by_cases hf : (getFlag C ⟨tagIdx b p.1, tagIdx_lt_ceilDiv hb p.2⟩).1 = tagVal b p.1
              · obtain ⟨hsig, _, _⟩ := hst.2.2.2.2.2.2.2.2.1 hf
                intro s e r_fin h_sop hc
                by_cases hel : e.1 < tr.length
                · obtain ⟨hs', r', hc', hrheq⟩ := completeAt_snoc_lt hc hel
                  have hseq : (tr ++ [out])[s] = tr[s.1]'hs' := List.getElem_append_left hs'
                  have h' : (tr[s.1]'hs').op = .inr () := by rw [← hseq]; exact h_sop
                  obtain ⟨t₁', ht₁', cut, hcut, hst', hte', htop', hno2', hsc', hce', hcop', hreq'⟩ :=
                    hinv.scanDone ⟨s.1, hs'⟩ ⟨e.1, hel⟩ r' h' hc'
                  refine ⟨t₁', by simp; omega, cut, by simp; omega, hst', hte', by rwa [hget_lt _ ht₁'],
                    fun s₁ s₂ hs₁ hs₂ hts h12 h2e ha₁ ha₂ => ?_, hsc', hce', by rwa [hget_lt _ hcut], ?_⟩
                  · have hs₂l : s₂ < tr.length := lt_trans h2e hel
                    have hs₁l : s₁ < tr.length := lt_trans h12 hs₂l
                    exact hno2' s₁ s₂ hs₁l hs₂l hts h12 h2e
                      (by rwa [← hget_lt _ hs₁l]) (by rwa [← hget_lt _ hs₂l])
                  · rw [htake_lt _ hcut, ← hreq']; exact cast_resp_eq_of_heq hrheq.symm h_sop h'
                · have he_last : e.1 = tr.length := by have := e.2; simp at this; omega
                  have he_eq : (tr ++ [out])[e] = out := by
                    simp only [Fin.getElem_fin, he_last]; exact hget_last
                  have hsl : s.1 < tr.length := by
                    rcases hc with ⟨hst_s, _⟩
                    by_contra hns; have hs_last : s.1 = tr.length := by have := s.2; simp at this; omega
                    have hseq : (tr ++ [out])[s] = out := by
                      simp only [Fin.getElem_fin, hs_last]; exact hget_last
                    rw [hseq, hout_st] at hst_s; simp at hst_s
                  rcases hc with ⟨hst_s, _, heop, hproc, hfin, hmid⟩
                  have hspr : (tr[s.1]'hsl).proc = p := by
                    have := hproc
                    simp only [Fin.getElem_fin, he_eq, hout_proc, hget_lt _ hsl] at this
                    exact this.symm
                  have hs_eq_inv : s.1 = s_inv := by
                    rcases Nat.lt_trichotomy s.1 s_inv with hlt | rfl | hgt
                    · have hsi' : s_inv < (tr ++ [out]).length := by simp; omega
                      have hmid_inv := hmid ⟨s_inv, hsi'⟩ (Fin.lt_def.2 hlt)
                        (Fin.lt_def.2 (by show s_inv < e.1; rw [he_last]; exact hs_inv))
                        (by
                          have h1 : (tr ++ [out])[(⟨s_inv, hsi'⟩ : Fin _)] = tr[s_inv]'hs_inv :=
                            hget_lt _ hs_inv
                          have h2 : (tr ++ [out])[s] = tr[s.1]'hsl := hget_lt _ hsl
                          rw [h1, h2, hsinv_pr, hspr])
                      simp only [Fin.getElem_fin, hget_lt _ hs_inv, hsinv_st] at hmid_inv
                      cases hmid_inv.2
                    · rfl
                    · have hu := hsinv_uniq s.1 hsl hgt hspr
                      simp only [Fin.getElem_fin, hget_lt _ hsl] at hst_s
                      rw [hu.1] at hst_s; cases hst_s
                  have hno2 : ∀ s₁ s₂ (hs₁ : s₁ < (tr ++ [out]).length) (hs₂ : s₂ < (tr ++ [out]).length),
                      t₁ < s₁ → s₁ < s₂ → s₂ < e.1 →
                      isApplyStep (tr ++ [out])[s₁] = true →
                      isApplyStep (tr ++ [out])[s₂] = true → False := by
                    intro s₁ s₂ hs₁ hs₂ hts h12 h2e ha₁ ha₂
                    have hs₂l : s₂ < tr.length := by omega
                    have hs₁l : s₁ < tr.length := lt_trans h12 hs₂l
                    rw [hget_lt _ hs₁l] at ha₁; rw [hget_lt _ hs₂l] at ha₂
                    obtain ⟨w, hw, hsw1, hsw2, hww⟩ :=
                      hinv.applySep s₁ s₂ hs₁l hs₂l h12 ha₁ ha₂ ⟨tagIdx b p.1, tagIdx_lt_ceilDiv hb p.2⟩
                    exact hfl hf w hw (lt_trans hts hsw1) hww
                  have hcol' : ∀ y : Fin k, ∃ r_y, ∃ (hr : r_y < (tr ++ [out]).length),
                      t₁ < r_y ∧ r_y < e.1 ∧ acc y = objValOfTrace v₀ ((tr ++ [out]).take r_y) y := by
                    intro y; obtain ⟨r_y, hr, htr, hacc⟩ := hcol y
                    exact ⟨r_y, by simp; omega, htr, by omega, by rwa [htake_lt _ hr]⟩
                  obtain ⟨cut, hcut, htc, hce, hcop, hacc_eq⟩ := clean_collect_cut v₀ (tr ++ [out])
                    t₁ e.1 (by simp; omega) e.2 (by omega) (by rwa [hget_lt _ ht₁])
                    (by have : (tr ++ [out])[e.1]'e.2 = out := he_eq; rw [this]; exact hout_op)
                    acc hno2 hcol'
                  have heop_out : out.op = (tr ++ [out])[s].op :=
                    (congrArg StepOutcome.op he_eq.symm).trans heop
                  have hf_eq : ∀ {x y : StepOutcome I} {op_s : ScannableOp O}
                      {r_0 : ScannableResp O op_s}, x = y → (hxop : op_s = x.op) →
                      (hyop : op_s = y.op) → x.finished = some (hxop ▸ r_0) →
                      y.finished = some (hyop ▸ r_0) := by
                    intro _ _ _ _ hxy _ _ hxf; subst hxy; exact hxf
                  have hfin_out : out.finished = some (heop_out.symm ▸ r_fin) :=
                    hf_eq he_eq heop.symm heop_out.symm hfin
                  have hsig_out : (⟨out.op, out.finished⟩ : Σ o, Option (ScannableResp O o)) =
                      ⟨.inr (), some acc⟩ := by rw [← hout_eq]; exact hsig
                  have hr_eq := sigma_finished_eq hsig_out heop_out hfin_out h_sop
                  exact ⟨t₁, by simp; omega, cut, hcut, by omega, by omega, by rwa [hget_lt _ ht₁],
                    hno2, by omega, hce, hcop, hr_eq.trans hacc_eq⟩
              · obtain ⟨hfin_none, _⟩ := hst.2.2.2.2.2.2.2.2.2 hf
                exact preserve_scanDone_of_not_fin_scan (fun hfin => by
                  rw [← hout_eq, hfin_none] at hfin; simp at hfin)

private theorem impl1Inv_of_runExec {n k b : ℕ} {c : Fin k → ℕ} (O : ScannableSpec k c) (hb : 2 ≤ b)
    (hn : 1 ≤ n) (hk : 1 ≤ k) {α : List (SchedAction (n := n) O)}
    {tr : List (StepOutcome (impl1 O b hb hn hk))} {C : Config (impl1 O b hb hn hk)}
    (hrun : runExec (impl1 O b hb hn hk) (initConfig (impl1 O b hb hn hk)) α = some (tr, C)) :
    Impl1Inv O hb hn hk tr C := by
  induction α using List.reverseRecOn generalizing tr C with
  | nil =>
      simp only [runExec, Option.some.injEq] at hrun; rcases hrun with ⟨rfl, rfl⟩
      exact impl1Inv_nil O hb hn hk
  | append_singleton α act ih =>
      obtain ⟨tr₁, C₁, tr₂, hrun₁, hrun₂, rfl⟩ := runExec_append_inv hrun
      simp only [runExec] at hrun₂
      cases hst : stepExec (impl1 O b hb hn hk) C₁ act with
      | none => rw [hst] at hrun₂; simp at hrun₂
      | some p =>
          rcases p with ⟨out, C'⟩; rw [hst] at hrun₂; simp only [Option.some.injEq] at hrun₂
          rcases hrun₂ with ⟨rfl, rfl⟩
          simpa using impl1Inv_step O hb hn hk (ih hrun₁) hst

/-- **Lemma 1 (Clean Collect, `Ovens 2022, Section 2`):** Any completed `Scan` started at `s` and
completing at `e` in `impl1` possesses a `scanWrite` timestamp `t₁ ∈ [s, e)` with at most one
`Apply` invocation strictly between `t₁` and `e`, hence returns the exact `ScannableSpec` state
at a clean linearization point `cut ∈ [s, e]` with `(tr[cut]).op = .inr ()`. -/
theorem lemma1_clean_collect {n k b : ℕ} {c : Fin k → ℕ} (O : ScannableSpec k c) (hb : 2 ≤ b)
    (hn : 1 ≤ n) (hk : 1 ≤ k) {α : List (SchedAction (n := n) O)}
    {tr : List (StepOutcome (impl1 O b hb hn hk))} {C : Config (impl1 O b hb hn hk)}
    (hrun : runExec (impl1 O b hb hn hk) (initConfig (impl1 O b hb hn hk)) α = some (tr, C))
    {s e : Fin tr.length} {r : ScannableResp O (tr[s]).op} (h : (tr[s]).op = .inr ())
    (hc : CompleteAt tr s e r) :
    ∃ t₁, ∃ (ht₁ : t₁ < tr.length), ∃ cut, ∃ (hcut : cut < tr.length),
      s.1 ≤ t₁ ∧ t₁ < e.1 ∧ (tr[t₁]).op = .inr () ∧
      (∀ s₁ s₂ (hs₁ : s₁ < tr.length) (hs₂ : s₂ < tr.length),
        t₁ < s₁ → s₁ < s₂ → s₂ < e.1 →
        isApplyStep tr[s₁] = true → isApplyStep tr[s₂] = true → False) ∧
      s.1 ≤ cut ∧ cut ≤ e.1 ∧ (tr[cut]).op = .inr () ∧
      cast (congrArg (ScannableResp O) h) r = objValOfTrace (zeroVec O.c_pos) (tr.take cut) :=
  (impl1Inv_of_runExec O hb hn hk hrun).scanDone s e r h hc

private structure LinEntry {n k : ℕ} {c : Fin k → ℕ} {O : ScannableSpec k c}
    {I : SharedMemImpl n O} (tr : List (StepOutcome I)) where
  item : LinItem tr
  cut : ℕ
  hcut : cut < tr.length
  key : ℕ
  isApp : Bool

private def insertEntry {n k : ℕ} {c : Fin k → ℕ} {O : ScannableSpec k c}
    {I : SharedMemImpl n O} {tr : List (StepOutcome I)} (e : LinEntry tr) :
    List (LinEntry tr) → List (LinEntry tr)
  | [] => [e]
  | x :: xs => if e.key ≤ x.key then e :: x :: xs else x :: insertEntry e xs

private def sortEntries {n k : ℕ} {c : Fin k → ℕ} {O : ScannableSpec k c}
    {I : SharedMemImpl n O} {tr : List (StepOutcome I)} :
    List (LinEntry tr) → List (LinEntry tr)
  | [] => []
  | x :: xs => insertEntry x (sortEntries xs)

private theorem insertEntry_perm {n k : ℕ} {c : Fin k → ℕ} {O : ScannableSpec k c}
    {I : SharedMemImpl n O} {tr : List (StepOutcome I)} (e : LinEntry tr) :
    ∀ l : List (LinEntry tr), List.Perm (insertEntry e l) (e :: l)
  | [] => List.Perm.refl _
  | x :: xs => by
      dsimp only [insertEntry]; split_ifs
      · exact List.Perm.refl _
      · exact (List.Perm.cons x (insertEntry_perm e xs)).trans (List.Perm.swap e x xs)

private theorem sortEntries_perm {n k : ℕ} {c : Fin k → ℕ} {O : ScannableSpec k c}
    {I : SharedMemImpl n O} {tr : List (StepOutcome I)} :
    ∀ l : List (LinEntry tr), List.Perm (sortEntries l) l
  | [] => List.Perm.refl _
  | x :: xs => (insertEntry_perm x (sortEntries xs)).trans (List.Perm.cons x (sortEntries_perm xs))

private theorem pairwise_le_insertEntry {n k : ℕ} {c : Fin k → ℕ} {O : ScannableSpec k c}
    {I : SharedMemImpl n O} {tr : List (StepOutcome I)} (e : LinEntry tr) :
    ∀ {l : List (LinEntry tr)}, l.Pairwise (fun a b => a.key ≤ b.key) →
      (insertEntry e l).Pairwise (fun a b => a.key ≤ b.key)
  | [], _ => List.pairwise_singleton _ _
  | x :: xs, hl => by
      dsimp only [insertEntry]; split_ifs with h
      · exact List.pairwise_cons.2 ⟨fun y hy => by
          rcases List.mem_cons.1 hy with rfl | hy'
          · exact h
          · exact le_trans h ((List.pairwise_cons.1 hl).1 y hy'), hl⟩
      · refine List.pairwise_cons.2 ⟨fun y hy => ?_,
          pairwise_le_insertEntry e (List.pairwise_cons.1 hl).2⟩
        rcases List.mem_cons.1 ((insertEntry_perm e xs).mem_iff.1 hy) with hy_eq | hy'
        · rw [hy_eq]; omega
        · exact (List.pairwise_cons.1 hl).1 y hy'

private theorem pairwise_le_sortEntries {n k : ℕ} {c : Fin k → ℕ} {O : ScannableSpec k c}
    {I : SharedMemImpl n O} {tr : List (StepOutcome I)} :
    ∀ l : List (LinEntry tr), (sortEntries l).Pairwise (fun a b => a.key ≤ b.key)
  | [] => List.Pairwise.nil
  | x :: xs => pairwise_le_insertEntry x (pairwise_le_sortEntries xs)

private theorem eq_of_pairwise_lt_of_mem_iff {α : Type*} (f : α → ℕ) :
    ∀ {l₁ l₂ : List α},
      l₁.Pairwise (fun a b => f a < f b) → l₂.Pairwise (fun a b => f a < f b) →
      (∀ x, x ∈ l₁ ↔ x ∈ l₂) → l₁ = l₂
  | [], [], _, _, _ => rfl
  | [], b :: _, _, _, h => by cases (h b).2 List.mem_cons_self
  | a :: _, [], _, _, h => by cases (h a).1 List.mem_cons_self
  | a :: l₁, b :: l₂, h₁, h₂, hmem => by
      have hab : a = b := by
        by_contra hne
        have hba : b ∈ a :: l₁ := (hmem b).2 List.mem_cons_self
        have hab' : a ∈ b :: l₂ := (hmem a).1 List.mem_cons_self
        have hlt1 : f a < f b := by
          rcases List.mem_cons.1 hba with heq | hmem1
          · exact absurd heq.symm hne
          · exact (List.pairwise_cons.1 h₁).1 b hmem1
        have hlt2 : f b < f a := by
          rcases List.mem_cons.1 hab' with heq | hmem2
          · exact absurd heq hne
          · exact (List.pairwise_cons.1 h₂).1 a hmem2
        omega
      subst hab
      congr 1
      refine eq_of_pairwise_lt_of_mem_iff f (List.pairwise_cons.1 h₁).2 (List.pairwise_cons.1 h₂).2 ?_
      intro x; constructor
      · intro hx
        have hne : x ≠ a := by
          intro hxa; subst hxa
          exact Nat.lt_irrefl _ ((List.pairwise_cons.1 h₁).1 x hx)
        rcases List.mem_cons.1 ((hmem x).1 (List.mem_cons_of_mem _ hx)) with hxa | hx2
        · exact absurd hxa hne
        · exact hx2
      · intro hx
        have hne : x ≠ a := by
          intro hxa; subst hxa
          exact Nat.lt_irrefl _ ((List.pairwise_cons.1 h₂).1 x hx)
        rcases List.mem_cons.1 ((hmem x).2 (List.mem_cons_of_mem _ hx)) with hxa | hx1
        · exact absurd hxa hne
        · exact hx1

private theorem applyHistory_take_eq_filterMap {n k : ℕ} {c : Fin k → ℕ} {O : ScannableSpec k c}
    {I : SharedMemImpl n O} :
    ∀ (tr : List (StepOutcome I)) (t : ℕ),
      applyHistory (tr.take t) =
        ((List.finRange tr.length).filter (fun s => decide (s.1 < t) && isApplyStep tr[s])).filterMap
          (fun s => stepApplyOp? tr[s])
  | [], t => by simp [applyHistory]
  | out :: tr, 0 => by
      simp only [List.take_zero, applyHistory, List.length_cons, List.finRange_succ]
      have hnil : (0 :: List.map Fin.succ (List.finRange tr.length)).filter
          (fun s : Fin (tr.length + 1) => decide (s.1 < 0) && isApplyStep (out :: tr)[s]) = [] := by
        rw [List.filter_eq_nil_iff]; intro s _; simp
      rw [hnil]; rfl
  | out :: tr, t + 1 => by
      simp only [List.take_succ_cons, List.length_cons, List.finRange_succ, List.filter_cons,
        Fin.val_zero, Nat.zero_lt_succ, decide_true, Bool.true_and, List.filter_map]
      have hget_succ : ∀ s : Fin tr.length, (out :: tr)[Fin.succ s] = tr[s] := fun _ => rfl
      have hfil : ((List.finRange tr.length).filter ((fun s : Fin (tr.length + 1) =>
          decide (s.1 < t + 1) && isApplyStep (out :: tr)[s]) ∘ Fin.succ)) =
          (List.finRange tr.length).filter (fun s => decide (s.1 < t) && isApplyStep tr[s]) := by
        congr 1; funext s
        simp only [Function.comp_def, Fin.val_succ, Nat.succ_lt_succ_iff, hget_succ]
      have hget0 : (out :: tr)[(0 : Fin (tr.length + 1))] = out := rfl
      rw [hfil, hget0]
      cases hap : isApplyStep out with
      | true =>
          obtain ⟨hst, y, op, hop⟩ := isApplyStep_elim hap
          have h_app : applyHistory (out :: tr.take t) = ⟨y, op⟩ :: applyHistory (tr.take t) := by
            rcases out with ⟨_, op0, st0, _, _, _, _⟩; dsimp only at hst hop
            subst hst; subst hop; rfl
          have h_step : stepApplyOp? out = some ⟨y, op⟩ := by
            rcases out with ⟨_, op0, st0, _, _, _, _⟩; dsimp only at hst hop
            subst hst; subst hop; rfl
          simp only [ite_true, h_app, List.filterMap_cons, hget0, h_step, List.filterMap_map]
          simp only [Function.comp_def, hget_succ]
          congr 1; exact applyHistory_take_eq_filterMap tr t
      | false =>
          have h_app : applyHistory (out :: tr.take t) = applyHistory (tr.take t) := by
            rcases out with ⟨_, op0, st0, _, _, _, _⟩; simp only [isApplyStep] at hap
            cases st0
            · rfl
            · cases op0 with
              | inl _ => simp at hap
              | inr _ => rfl
          simp only [Bool.false_eq_true, ite_false, h_app, List.filterMap_map]
          simpa [Function.comp_def, hget_succ] using applyHistory_take_eq_filterMap tr t

private theorem upper_linApplyOps_cons {n k : ℕ} {c : Fin k → ℕ} {O : ScannableSpec k c}
    {I : SharedMemImpl n O} {tr : List (StepOutcome I)} (item : LinItem tr)
    (rest : List (LinItem tr)) :
    linApplyOps (item :: rest) =
      match (tr[item.idx]).op with
      | .inl p => p :: linApplyOps rest
      | .inr _ => linApplyOps rest := by
  simp only [linApplyOps, List.filterMap_cons]
  cases (tr[item.idx]).op <;> rfl

private theorem linSeqValid_of_pointwise {n k : ℕ} {c : Fin k → ℕ} (O : ScannableSpec k c)
    {I : SharedMemImpl n O} {tr : List (StepOutcome I)} :
    ∀ (v : Vec c) (items : List (LinItem tr)),
      (∀ q : Fin items.length, items[q].resp =
        (O.seqStep (O.applyFold v (linApplyOps (items.take q.1))) (tr[items[q].idx]).op).2) →
      LinSeqValid v items
  | _, [], _ => trivial
  | v, item :: rest, h => by
      refine ⟨?_, linSeqValid_of_pointwise O (O.seqStep v (tr[item.idx]).op).1 rest (fun q => ?_)⟩
      · have h0 := h ⟨0, by simp⟩
        change item.resp = (O.seqStep v (tr[item.idx]).op).2 at h0
        exact h0
      · have hq := h ⟨q.1 + 1, Nat.succ_lt_succ q.2⟩
        dsimp only at hq
        rw [List.take_succ_cons, upper_linApplyOps_cons] at hq
        cases hop : (tr[item.idx]).op with
        | inl p => rw [hop] at hq; exact hq
        | inr u => cases u; rw [hop] at hq; exact hq

private theorem map_sublist_of_filterMap {α β : Type*} (f : α → Option β) (g : β → α)
    (hinv : ∀ a b, f a = some b → g b = a) : ∀ l : List α, ((l.filterMap f).map g).Sublist l
  | [] => List.Sublist.slnil
  | a :: l => by
      cases hf : f a with
      | none => simp only [List.filterMap_cons, hf]; exact List.Sublist.cons _ (map_sublist_of_filterMap f g hinv l)
      | some b =>
          simp only [List.filterMap_cons, hf, List.map_cons, hinv a b hf]
          exact List.Sublist.cons_cons _ (map_sublist_of_filterMap f g hinv l)

private theorem key_lt_of_cut_lt {c₁ r₁ c₂ r₂ M : ℕ} (hc : c₁ < c₂) (hr : r₁ < M) :
    c₁ * M + r₁ < c₂ * M + r₂ := by
  have h1 : (c₁ + 1) * M ≤ c₂ * M := Nat.mul_le_mul_right M hc
  rw [Nat.succ_mul] at h1; omega

private theorem pairwise_lt_finRange :
    ∀ n : ℕ, (List.finRange n).Pairwise (fun a b : Fin n => a.1 < b.1)
  | 0 => List.Pairwise.nil
  | n + 1 => by
      rw [List.finRange_succ, List.pairwise_cons]
      refine ⟨fun b hb => ?_, List.pairwise_map.2 ?_⟩
      · obtain ⟨b', _, rfl⟩ := List.mem_map.1 hb; simp
      · exact (pairwise_lt_finRange n).imp (fun h => Nat.succ_lt_succ h)

private theorem linApplyOps_entries {n k : ℕ} {c : Fin k → ℕ} {O : ScannableSpec k c}
    {I : SharedMemImpl n O} {tr : List (StepOutcome I)} :
    ∀ l : List (LinEntry tr),
      (∀ e ∈ l, (tr[e.item.idx]).started = true ∧ (e.isApp = true ↔ isApplyStep tr[e.item.idx] = true)) →
      linApplyOps (l.map LinEntry.item) =
        ((l.filter LinEntry.isApp).map (fun e => e.item.idx)).filterMap (fun u => stepApplyOp? tr[u])
  | [], _ => rfl
  | e :: l, h => by
      have he := h e List.mem_cons_self
      have ih := linApplyOps_entries l (fun x hx => h x (List.mem_cons_of_mem _ hx))
      rw [List.map_cons, upper_linApplyOps_cons, List.filter_cons]
      cases hop : (tr[e.item.idx]).op with
      | inl p =>
          have happ : isApplyStep tr[e.item.idx] = true := by
            rcases htr : tr[e.item.idx] with ⟨_, op0, st0, _, _, _, _⟩
            have hst := he.1; rw [htr] at hst hop; dsimp only at hst hop
            simp [isApplyStep, hst, hop]
          have hstep : stepApplyOp? tr[e.item.idx] = some p := by
            rcases htr : tr[e.item.idx] with ⟨_, op0, st0, _, _, _, _⟩
            have hst := he.1; rw [htr] at hst hop; dsimp only at hst hop
            simp [stepApplyOp?, hst, hop]
          have his : e.isApp = true := he.2.2 happ
          have hstep' : stepApplyOp? tr[e.item.idx.1] = some p := hstep
          simp [his, hstep', ih]
      | inr u =>
          cases u
          have hnapp : e.isApp = false := by
            cases hia : e.isApp
            · rfl
            · exfalso; obtain ⟨_, _, _, hop2⟩ := isApplyStep_elim (he.2.1 hia)
              rw [hop] at hop2; cases hop2
          simp [hnapp, ih]

private theorem eq_seqStep_inr {k : ℕ} {c : Fin k → ℕ} (O : ScannableSpec k c)
    (v : Vec c) {op₀ : ScannableOp O} (r : ScannableResp O op₀) (hop : op₀ = .inr ())
    (hr : cast (congrArg (ScannableResp O) hop) r = v) :
    r = (O.seqStep v op₀).2 := by
  subst hop; exact hr

private theorem eq_seqStep_inl {k : ℕ} {c : Fin k → ℕ} (O : ScannableSpec k c)
    (v : Vec c) {op₀ : ScannableOp O} (r : ScannableResp O op₀)
    {y : Fin k} {op : O.Op y} (hop : op₀ = .inl ⟨y, op⟩)
    (hr : cast (congrArg (ScannableResp O) hop) r = (O.compStep y (v y) op).2) :
    r = (O.seqStep v op₀).2 := by
  subst hop; exact hr

private def LinBuildEntrySpec {n k : ℕ} {c : Fin k → ℕ} (O : ScannableSpec k c) (v₀ : Vec c)
    {I : SharedMemImpl n O} (tr : List (StepOutcome I)) (s : Fin tr.length) (ent : LinEntry tr) :
    Prop :=
  ent.item.idx = s ∧ (tr[s]).started = true ∧ s.1 ≤ ent.cut ∧
  (ent.isApp = true ↔ isApplyStep tr[s] = true) ∧
  ent.cut * (tr.length + 1) ≤ ent.key ∧ ent.key < (ent.cut + 1) * (tr.length + 1) ∧
  (ent.isApp = true → ent.cut = s.1 ∧ ent.key = s.1 * (tr.length + 1) ∧
    ∃ y, ∃ op, ∃ (h : (tr[ent.item.idx]).op = .inl ⟨y, op⟩),
      cast (congrArg (ScannableResp O) h) ent.item.resp =
        (O.compStep y (objValOfTrace v₀ (tr.take s.1) y) op).2) ∧
  (ent.isApp = false → ∃ (hop : (tr[ent.item.idx]).op = .inr ()), ∃ (e : Fin tr.length),
    CompleteAt tr ent.item.idx e ent.item.resp ∧ ent.cut ≤ e.1 ∧
    (tr[ent.cut]'ent.hcut).op = .inr () ∧ ent.key = ent.cut * (tr.length + 1) + s.1 + 1 ∧
    cast (congrArg (ScannableResp O) hop) ent.item.resp = objValOfTrace v₀ (tr.take ent.cut))

private noncomputable def linBuildEntry {n k b : ℕ} {c : Fin k → ℕ} (O : ScannableSpec k c)
    {hb : 2 ≤ b} {hn : 1 ≤ n} {hk : 1 ≤ k} {tr : List (StepOutcome (impl1 O b hb hn hk))}
    {C : Config (impl1 O b hb hn hk)} (hinv : Impl1Inv O hb hn hk tr C)
    (s : Fin tr.length) : Option (LinEntry tr) := by
  classical
  let v₀ := zeroVec O.c_pos
  exact if (tr[s]).started then
    match hop : (tr[s]).op with
    | .inl ⟨y, op⟩ =>
        let r0 := (O.compStep y (objValOfTrace v₀ (tr.take s.1) y) op).2
        some ⟨⟨s, cast (congrArg (ScannableResp O) hop.symm) r0⟩, s.1, s.2,
          s.1 * (tr.length + 1), true⟩
    | .inr () =>
        if hcomp : ∃ (e : Fin tr.length) (r : ScannableResp O (tr[s]).op),
            CompleteAt tr s e r then
          let e := Classical.choose hcomp
          let r := Classical.choose (Classical.choose_spec hcomp)
          let hc := Classical.choose_spec (Classical.choose_spec hcomp)
          let cut := Classical.choose (Classical.choose_spec
            (Classical.choose_spec (hinv.scanDone s e r hop hc)))
          let hcut := Classical.choose (Classical.choose_spec (Classical.choose_spec
            (Classical.choose_spec (hinv.scanDone s e r hop hc))))
          some ⟨⟨s, r⟩, cut, hcut, cut * (tr.length + 1) + s.1 + 1, false⟩
        else none
  else none

private theorem linBuildEntry_idx {n k b : ℕ} {c : Fin k → ℕ} (O : ScannableSpec k c)
    {hb : 2 ≤ b} {hn : 1 ≤ n} {hk : 1 ≤ k} {tr : List (StepOutcome (impl1 O b hb hn hk))}
    {C : Config (impl1 O b hb hn hk)} (hinv : Impl1Inv O hb hn hk tr C)
    (s : Fin tr.length) (ent : LinEntry tr) (h : linBuildEntry O hinv s = some ent) :
    ent.item.idx = s := by
  classical
  dsimp only [linBuildEntry] at h
  split at h
  · split at h
    · simp only [Option.some.injEq] at h; subst h; rfl
    · split at h
      · simp only [Option.some.injEq] at h; subst h; rfl
      · simp at h
  · simp at h

private theorem linBuildEntry_spec {n k b : ℕ} {c : Fin k → ℕ} (O : ScannableSpec k c)
    {hb : 2 ≤ b} {hn : 1 ≤ n} {hk : 1 ≤ k} {tr : List (StepOutcome (impl1 O b hb hn hk))}
    {C : Config (impl1 O b hb hn hk)} (hinv : Impl1Inv O hb hn hk tr C)
    (s : Fin tr.length) (ent : LinEntry tr) (h : linBuildEntry O hinv s = some ent) :
    LinBuildEntrySpec O (zeroVec O.c_pos) tr s ent := by
  classical
  dsimp only [linBuildEntry] at h
  unfold LinBuildEntrySpec
  split at h
  · rename_i hst
    split at h
    · rename_i y op hop
      simp only [Option.some.injEq] at h; subst h
      refine ⟨rfl, hst, le_rfl, ⟨fun _ => by
        rcases htr : tr[s] with ⟨_, op0, st0, _, _, _, _⟩
        rw [htr] at hst hop; dsimp only at hst hop
        simp [isApplyStep, hst, hop], fun _ => rfl⟩,
        le_rfl, by dsimp only; rw [Nat.succ_mul]; omega,
        fun _ => ⟨rfl, rfl, y, op, hop,
          by dsimp only; exact eq_of_heq ((cast_heq _ _).trans (cast_heq _ _))⟩,
        fun hf => by simp at hf⟩
    · rename_i hop
      split at h
      · rename_i hcomp
        simp only [Option.some.injEq] at h; subst h
        let hs := hinv.scanDone s (Classical.choose hcomp)
          (Classical.choose (Classical.choose_spec hcomp)) hop
          (Classical.choose_spec (Classical.choose_spec hcomp))
        have hspec := Classical.choose_spec (Classical.choose_spec
          (Classical.choose_spec (Classical.choose_spec hs)))
        refine ⟨rfl, hst, hspec.2.2.2.2.1, ⟨fun hf => by simp at hf, fun ha => by
          obtain ⟨_, _, _, hop2⟩ := isApplyStep_elim ha; rw [hop] at hop2; cases hop2⟩,
          by dsimp only; omega, by have := s.2; dsimp only; rw [Nat.succ_mul]; omega,
          fun hf => by simp at hf, fun _ => ⟨hop, Classical.choose hcomp,
            Classical.choose_spec (Classical.choose_spec hcomp), hspec.2.2.2.2.2.1,
            hspec.2.2.2.2.2.2.1, rfl, hspec.2.2.2.2.2.2.2⟩⟩
      · simp at h
  · simp at h

private theorem impl1_scan_completeAt_unique {n k b : ℕ} {c : Fin k → ℕ}
    {O : ScannableSpec k c} {hb : 2 ≤ b} {hn : 1 ≤ n} {hk : 1 ≤ k}
    {tr : List (StepOutcome (impl1 O b hb hn hk))} {C : Config (impl1 O b hb hn hk)}
    (hinv : Impl1Inv O hb hn hk tr C) (s e₁ e₂ : Fin tr.length)
    (r₁ r₂ : ScannableResp O (tr[s]).op) (hop : (tr[s]).op = .inr ())
    (hc₁ : CompleteAt tr s e₁ r₁) (hc₂ : CompleteAt tr s e₂ r₂) : e₁ = e₂ := by
  have hne1 : s.1 < e₁.1 := by
    rcases lt_or_eq_of_le hc₁.2.1 with h | h
    · exact h
    · exfalso
      have heq1 : e₁ = s := Fin.ext h.symm
      subst e₁
      have hnone := hinv.scanStartNotFin s.1 s.2 hc₁.1 hop
      have htr_none : (tr[s]).finished = none := hnone
      rw [hc₁.2.2.2.2.1] at htr_none; cases htr_none
  have hne2 : s.1 < e₂.1 := by
    rcases lt_or_eq_of_le hc₂.2.1 with h | h
    · exact h
    · exfalso
      have heq2 : e₂ = s := Fin.ext h.symm
      subst e₂
      have hnone := hinv.scanStartNotFin s.1 s.2 hc₂.1 hop
      have htr_none : (tr[s]).finished = none := hnone
      rw [hc₂.2.2.2.2.1] at htr_none; cases htr_none
  rcases Nat.lt_trichotomy e₁.1 e₂.1 with h12 | h12 | h21
  · exfalso
    have hmid := hc₂.2.2.2.2.2 e₁ hne1 h12 hc₁.2.2.2.1
    rw [hc₁.2.2.2.2.1] at hmid; cases hmid.1
  · exact Fin.ext h12
  · exfalso
    have hmid := hc₁.2.2.2.2.2 e₂ hne2 h21 hc₂.2.2.2.1
    rw [hc₂.2.2.2.2.1] at hmid; cases hmid.1

private theorem impl1_seqValid {n k : ℕ} {c : Fin k → ℕ} (O : ScannableSpec k c) (v₀ : Vec c)
    {I : SharedMemImpl n O} {tr : List (StepOutcome I)}
    (sorted : List (LinEntry tr)) (items : List (LinItem tr))
    (hitems : items = sorted.map LinEntry.item)
    (hnodup_sorted_idx : (sorted.map (fun e => e.item.idx)).Nodup)
    (hpw_lt : sorted.Pairwise (fun a b => a.key < b.key))
    (buildEntry : Fin tr.length → Option (LinEntry tr))
    (hmem_sorted : ∀ e, e ∈ sorted ↔ ∃ s, buildEntry s = some e)
    (hbuild_spec : ∀ s ent, buildEntry s = some ent → LinBuildEntrySpec O v₀ tr s ent)
    (hbuild_app : ∀ (u : Fin tr.length), (tr[u]).started = true →
      (∃ y op, (tr[u]).op = .inl ⟨y, op⟩) → ∃ e_u, buildEntry u = some e_u) :
    LinSeqValid v₀ items := by
  apply linSeqValid_of_pointwise O v₀ items
  intro q
  have hlen_items : items.length = sorted.length := by rw [hitems, List.length_map]
  have hq_s : q.1 < sorted.length := Nat.lt_of_lt_of_eq q.2 hlen_items
  let ent := sorted[q.1]'hq_s
  obtain ⟨s, hs⟩ := (hmem_sorted ent).1 (List.getElem_mem _)
  have hsp := hbuild_spec s ent hs
  have hmem_sp : ∀ e ∈ sorted, (tr[e.item.idx]).started = true ∧
      (e.isApp = true ↔ isApplyStep tr[e.item.idx] = true) := by
    intro e he
    obtain ⟨se, hse⟩ := (hmem_sorted e).1 he
    have hesp := hbuild_spec se e hse
    have h1 := congrArg (fun u : Fin tr.length => tr[u].started) hesp.1
    have h2 := congrArg (fun u : Fin tr.length => isApplyStep tr[u]) hesp.1
    exact ⟨h1.trans hesp.2.1, by rw [h2]; exact hesp.2.2.2.1⟩
  let lhs_list := (((sorted.take q.1).filter LinEntry.isApp).map (fun e => e.item.idx))
  let rhs_list := (List.finRange tr.length).filter
    (fun u => decide (u.1 < ent.cut) && isApplyStep tr[u])
  have hpw_lhs : lhs_list.Pairwise (fun a b : Fin tr.length => a.1 < b.1) := by
    have hpw_take : ((sorted.take q.1).filter LinEntry.isApp).Pairwise
        (fun a b => a.key < b.key) :=
      hpw_lt.sublist (List.filter_sublist.trans (List.take_sublist q.1 sorted))
    refine List.pairwise_map.2 (hpw_take.imp_of_mem (fun {a b} ha hb hab => ?_))
    have ha' := List.mem_filter.1 ha
    have hb' := List.mem_filter.1 hb
    obtain ⟨sa, hsa⟩ := (hmem_sorted a).1 (List.mem_of_mem_take ha'.1)
    obtain ⟨sb, hsb⟩ := (hmem_sorted b).1 (List.mem_of_mem_take hb'.1)
    have hasp := hbuild_spec sa a hsa
    have hbsp := hbuild_spec sb b hsb
    have hka := (hasp.2.2.2.2.2.2.1 ha'.2).2.1
    have hkb := (hbsp.2.2.2.2.2.2.1 hb'.2).2.1
    rw [hka, hkb] at hab
    rw [hasp.1, hbsp.1]
    by_contra hle; have hmul := Nat.mul_le_mul_right (tr.length + 1) (Nat.le_of_not_lt hle)
    omega
  have hpw_rhs : rhs_list.Pairwise (fun a b : Fin tr.length => a.1 < b.1) :=
    (pairwise_lt_finRange tr.length).filter _
  have hlhs_eq_rhs : lhs_list = rhs_list := by
    apply eq_of_pairwise_lt_of_mem_iff Fin.val hpw_lhs hpw_rhs
    intro u; constructor
    · intro hu
      obtain ⟨e, he_fil, rfl⟩ := List.mem_map.1 hu
      obtain ⟨he_take, he_app⟩ := List.mem_filter.1 he_fil
      obtain ⟨i, hi_take, hei⟩ := List.mem_iff_getElem.1 he_take
      have hi_lt : i < q.1 := by
        have := List.length_take_le q.1 sorted; omega
      have hi_s : i < sorted.length := lt_trans hi_lt hq_s
      have hei' : sorted[i]'hi_s = e := by rw [← hei, List.getElem_take]
      have hkey_lt : e.key < ent.key := by
        rw [← hei']; exact (List.pairwise_iff_getElem.1 hpw_lt) i q.1 hi_s hq_s hi_lt
      obtain ⟨su, hsu⟩ := (hmem_sorted e).1 (by rw [← hei']; exact List.getElem_mem _)
      have husp := hbuild_spec su e hsu
      have he_k := (husp.2.2.2.2.2.2.1 he_app).2.1
      have he_is : isApplyStep tr[e.item.idx] = true :=
        (hmem_sp e (by rw [← hei']; exact List.getElem_mem _)).2.1 he_app
      have hlt_cut : e.item.idx.1 < ent.cut := by
        have hbound : e.item.idx.1 * (tr.length + 1) < (ent.cut + 1) * (tr.length + 1) := by
          rw [husp.1, ← he_k]; exact lt_trans hkey_lt hsp.2.2.2.2.2.1
        have hle_cut : e.item.idx.1 ≤ ent.cut := by
          by_contra hgt
          exact absurd (lt_of_lt_of_le hbound
            (Nat.mul_le_mul_right (tr.length + 1) (Nat.lt_of_not_le hgt))) (lt_irrefl _)
        rcases lt_or_eq_of_le hle_cut with hlt | heq
        · exact hlt
        · exfalso
          cases hia_ent : ent.isApp
          · obtain ⟨_, _, _, _, hop_ent, _, _⟩ := hsp.2.2.2.2.2.2.2 hia_ent
            obtain ⟨_, _, _, hop_e⟩ := isApplyStep_elim he_is
            have htr_op : (tr[e.item.idx]).op = (tr[ent.cut]'ent.hcut).op := by
              simp only [Fin.getElem_fin]; congr 2
            rw [htr_op, hop_ent] at hop_e; cases hop_e
          · have hc_ent := (hsp.2.2.2.2.2.2.1 hia_ent).1
            have hidx_eq : e.item.idx = ent.item.idx := Fin.ext (by rw [heq, hc_ent, hsp.1])
            have hnodup := hnodup_sorted_idx
            have := (List.pairwise_iff_getElem.1 (List.nodup_iff_pairwise_ne.1 hnodup)) i q.1
              (by simpa using hi_s) (by simpa using hq_s) hi_lt
            simp [hei', ent, hidx_eq] at this
      simp only [rhs_list, List.mem_filter, List.mem_finRange, Bool.and_eq_true,
        decide_eq_true_eq, true_and]
      exact ⟨hlt_cut, he_is⟩
    · intro hu
      simp only [rhs_list, List.mem_filter, List.mem_finRange, Bool.and_eq_true,
        decide_eq_true_eq, true_and] at hu
      obtain ⟨hut, huapp⟩ := hu
      obtain ⟨hst_u, yu, opu, hopu⟩ := isApplyStep_elim huapp
      obtain ⟨e_u, hbu⟩ := hbuild_app u hst_u ⟨yu, opu, hopu⟩
      have heu_mem : e_u ∈ sorted := (hmem_sorted e_u).2 ⟨u, hbu⟩
      have heusp := hbuild_spec u e_u hbu
      have heu_app : e_u.isApp = true := heusp.2.2.2.1.2 huapp
      have heu_k : e_u.key = u.1 * (tr.length + 1) := (heusp.2.2.2.2.2.2.1 heu_app).2.1
      have hkey_lt : e_u.key < ent.key := by
        have hmul : (u.1 + 1) * (tr.length + 1) ≤ ent.cut * (tr.length + 1) :=
          Nat.mul_le_mul_right _ hut
        have h1 : u.1 * (tr.length + 1) < (u.1 + 1) * (tr.length + 1) := by
          rw [Nat.succ_mul]; omega
        rw [heu_k]; exact lt_of_lt_of_le (lt_of_lt_of_le h1 hmul) hsp.2.2.2.2.1
      obtain ⟨j, hj, hej⟩ := List.mem_iff_getElem.1 heu_mem
      have hjq : j < q.1 := by
        rcases Nat.lt_trichotomy j q.1 with hlt | rfl | hgt
        · exact hlt
        · have heu_eq : e_u = ent := hej.symm
          rw [heu_eq] at hkey_lt; exact absurd hkey_lt (lt_irrefl _)
        · exfalso; have hrev := (List.pairwise_iff_getElem.1 hpw_lt) q.1 j hq_s hj hgt
          have hj_eq : sorted[j]'hj = e_u := hej
          have hq_eq : sorted[q.1]'hq_s = ent := rfl
          rw [hj_eq, hq_eq] at hrev
          exact absurd (lt_trans hkey_lt hrev) (lt_irrefl _)
      refine List.mem_map.2 ⟨e_u, List.mem_filter.2 ⟨?_, heu_app⟩, heusp.1⟩
      exact List.mem_iff_getElem.2 ⟨j, by rw [List.length_take]; omega,
        by simp [List.getElem_take, hej]⟩
  have hops : linApplyOps (items.take q.1) = applyHistory (tr.take ent.cut) := by
    have hmap_take : items.take q.1 = (sorted.take q.1).map LinEntry.item :=
      (congrArg (List.take q.1) hitems).trans List.map_take.symm
    rw [hmap_take, linApplyOps_entries (sorted.take q.1)
      (fun e he => hmem_sp e (List.mem_of_mem_take he))]
    change lhs_list.filterMap (fun u => stepApplyOp? tr[u]) = _
    rw [hlhs_eq_rhs, applyHistory_take_eq_filterMap]
  have hfold : O.applyFold v₀ (linApplyOps (items.take q.1)) =
      objValOfTrace v₀ (tr.take ent.cut) :=
    congrArg (O.applyFold v₀) hops
  have hit_eq : items[q.1]'q.2 = ent.item := by
    have h1 : items[q.1]'q.2 =
        (sorted.map LinEntry.item)[q.1]'(by rw [List.length_map]; exact hq_s) := by
      simp only [hitems]
    exact h1.trans (List.getElem_map _)
  have hidx_eq : (items[q.1]'q.2).idx = ent.item.idx := congrArg LinItem.idx hit_eq
  have hit_heq : ∀ {a b : LinItem tr}, a = b → a.resp ≍ b.resp := fun h => by subst h; rfl
  rw [hfold]
  cases hia : ent.isApp
  · obtain ⟨hop, _, _, _, _, _, hscan_r⟩ := hsp.2.2.2.2.2.2.2 hia
    have hopq : (tr[(items[q.1]'q.2).idx]).op = .inr () :=
      (congrArg (fun u : Fin tr.length => tr[u].op) hidx_eq).trans hop
    have hresp_eq : cast (congrArg (ScannableResp O) hopq) (items[q.1]'q.2).resp =
        cast (congrArg (ScannableResp O) hop) ent.item.resp :=
      eq_of_heq (((cast_heq _ _).trans (hit_heq hit_eq)).trans (cast_heq _ _).symm)
    exact eq_seqStep_inr O _ _ hopq (hresp_eq.trans hscan_r)
  · obtain ⟨hcut_s, _, y, op, hop, happ_r⟩ := hsp.2.2.2.2.2.2.1 hia
    have hopq : (tr[(items[q.1]'q.2).idx]).op = .inl ⟨y, op⟩ :=
      (congrArg (fun u : Fin tr.length => tr[u].op) hidx_eq).trans hop
    rw [← hcut_s] at happ_r
    have hresp_eq : cast (congrArg (ScannableResp O) hopq) (items[q.1]'q.2).resp =
        cast (congrArg (ScannableResp O) hop) ent.item.resp :=
      eq_of_heq (((cast_heq _ _).trans (hit_heq hit_eq)).trans (cast_heq _ _).symm)
    exact eq_seqStep_inl O _ _ hopq (hresp_eq.trans happ_r)

/-- **Theorem 2 (`Ovens 2022`):** `Implementation 1` (`impl1`) is linearizable starting from
`initConfig` and `zeroVec O.c_pos` for all `2 ≤ b`, `1 ≤ n`, `1 ≤ k`. -/
theorem theorem2_impl1_linearizable {n k : ℕ} {c : Fin k → ℕ} (O : ScannableSpec k c) (b : ℕ)
    (hb : 2 ≤ b) (hn : 1 ≤ n) (hk : 1 ≤ k) :
    LinearizableFrom (impl1 O b hb hn hk) (initConfig (impl1 O b hb hn hk)) (zeroVec O.c_pos) := by
  classical
  intro α tr C hrun
  let v₀ := zeroVec O.c_pos
  have hinv := impl1Inv_of_runExec O hb hn hk hrun
  let buildEntry := linBuildEntry O hinv
  have hbuild_idx := linBuildEntry_idx O hinv
  have hbuild_spec := linBuildEntry_spec O hinv
  have hscan_e_uniq := impl1_scan_completeAt_unique hinv
  let raw := (List.finRange tr.length).filterMap buildEntry
  obtain ⟨sorted, hsorted⟩ : ∃ s : List (LinEntry tr), s = sortEntries raw := ⟨_, rfl⟩
  obtain ⟨items, hitems⟩ : ∃ it : List (LinItem tr), it = sorted.map LinEntry.item := ⟨_, rfl⟩
  have hnodup_raw : (raw.map (fun e => e.item.idx)).Nodup :=
    (List.nodup_finRange tr.length).sublist (map_sublist_of_filterMap buildEntry _ hbuild_idx _)
  have hnodup_sorted_idx : (sorted.map (fun e => e.item.idx)).Nodup := by
    rw [hsorted]
    exact ((sortEntries_perm raw).map (fun e => e.item.idx)).nodup_iff.2 hnodup_raw
  have hmem_sorted : ∀ e, e ∈ sorted ↔ ∃ s, buildEntry s = some e := by
    intro e; rw [hsorted, (sortEntries_perm raw).mem_iff, List.mem_filterMap]
    exact ⟨fun ⟨s, _, hs⟩ => ⟨s, hs⟩, fun ⟨s, hs⟩ => ⟨s, List.mem_finRange s, hs⟩⟩
  have hpw_le : sorted.Pairwise (fun a b => a.key ≤ b.key) := by
    rw [hsorted]; exact pairwise_le_sortEntries raw
  have hkey_ne : ∀ {a b : LinEntry tr}, a ∈ sorted → b ∈ sorted → a.item.idx ≠ b.item.idx →
      a.key ≠ b.key := by
    intro a b ha hb hne
    obtain ⟨sa, hsa⟩ := (hmem_sorted a).1 ha
    obtain ⟨sb, hsb⟩ := (hmem_sorted b).1 hb
    have hsa_sp := hbuild_spec sa a hsa
    have hsb_sp := hbuild_spec sb b hsb
    have hsne : sa ≠ sb := by rwa [← hsa_sp.1, ← hsb_sp.1]
    have hkey_lt : ∀ {c₁ c₂ r₁ r₂ : ℕ}, c₁ < c₂ → r₁ < tr.length + 1 →
        c₁ * (tr.length + 1) + r₁ < c₂ * (tr.length + 1) + r₂ := by
      intro c₁ c₂ r₁ r₂ hlt hr
      have h1 : c₁ * (tr.length + 1) + r₁ < (c₁ + 1) * (tr.length + 1) := by
        rw [Nat.succ_mul]; omega
      have h2 : (c₁ + 1) * (tr.length + 1) ≤ c₂ * (tr.length + 1) :=
        Nat.mul_le_mul_right _ hlt
      omega
    cases hia : a.isApp <;> cases hib : b.isApp
    · obtain ⟨_, _, _, _, _, ha_k, _⟩ := hsa_sp.2.2.2.2.2.2.2 hia
      obtain ⟨_, _, _, _, _, hb_k, _⟩ := hsb_sp.2.2.2.2.2.2.2 hib
      rw [ha_k, hb_k]; intro hkeq
      rcases Nat.lt_trichotomy a.cut b.cut with hlt | heq | hgt
      · have := hkey_lt (r₁ := sa.1 + 1) (r₂ := sb.1 + 1) hlt (Nat.succ_lt_succ sa.2)
        omega
      · rw [heq] at hkeq; apply hsne; exact Fin.ext (by omega)
      · have := hkey_lt (r₁ := sb.1 + 1) (r₂ := sa.1 + 1) hgt (Nat.succ_lt_succ sb.2)
        omega
    · obtain ⟨_, _, _, _, ha_op, ha_k, _⟩ := hsa_sp.2.2.2.2.2.2.2 hia
      obtain ⟨hb_c, hb_k, y, op, hb_op, _⟩ := hsb_sp.2.2.2.2.2.2.1 hib
      rw [ha_k, hb_k]; intro hkeq
      rcases Nat.lt_trichotomy a.cut sb.1 with hlt | heq | hgt
      · have := hkey_lt (r₁ := sa.1 + 1) (r₂ := 0) hlt (Nat.succ_lt_succ sa.2)
        omega
      · have hop_eq : (tr[a.cut]'a.hcut).op = (tr[b.item.idx]).op := by
          simp only [Fin.getElem_fin]; congr 2; exact heq.trans (congrArg Fin.val hsb_sp.1.symm)
        rw [hop_eq, hb_op] at ha_op; cases ha_op
      · have := hkey_lt (r₁ := 0) (r₂ := sa.1 + 1) hgt (Nat.zero_lt_succ tr.length)
        omega
    · obtain ⟨ha_c, ha_k, y, op, ha_op, _⟩ := hsa_sp.2.2.2.2.2.2.1 hia
      obtain ⟨_, _, _, _, hb_op, hb_k, _⟩ := hsb_sp.2.2.2.2.2.2.2 hib
      rw [ha_k, hb_k]; intro hkeq
      rcases Nat.lt_trichotomy sa.1 b.cut with hlt | heq | hgt
      · have := hkey_lt (r₁ := 0) (r₂ := sb.1 + 1) hlt (Nat.zero_lt_succ tr.length)
        omega
      · have hop_eq : (tr[b.cut]'b.hcut).op = (tr[a.item.idx]).op := by
          simp only [Fin.getElem_fin]; congr 2; exact heq.symm.trans (congrArg Fin.val hsa_sp.1.symm)
        rw [hop_eq, ha_op] at hb_op; cases hb_op
      · have := hkey_lt (r₁ := sb.1 + 1) (r₂ := 0) hgt (Nat.succ_lt_succ sb.2)
        omega
    · obtain ⟨_, ha_k, _⟩ := hsa_sp.2.2.2.2.2.2.1 hia
      obtain ⟨_, hb_k, _⟩ := hsb_sp.2.2.2.2.2.2.1 hib
      rw [ha_k, hb_k]; intro hkeq
      apply hsne; apply Fin.ext
      rcases Nat.lt_trichotomy sa.1 sb.1 with hlt | heq | hgt
      · have := hkey_lt (r₁ := 0) (r₂ := 0) hlt (Nat.zero_lt_succ tr.length); omega
      · exact heq
      · have := hkey_lt (r₁ := 0) (r₂ := 0) hgt (Nat.zero_lt_succ tr.length); omega
  have hpw_lt : sorted.Pairwise (fun a b => a.key < b.key) := by
    have hsub : ∀ {l : List (LinEntry tr)},
        l.Pairwise (fun a b => a.key ≤ b.key) →
        (l.map (fun e => e.item.idx)).Nodup →
        (∀ a ∈ l, ∀ b ∈ l, a.item.idx ≠ b.item.idx → a.key ≠ b.key) →
        l.Pairwise (fun a b => a.key < b.key) := by
      intro l hl hnd hkne
      induction l with
      | nil => exact List.Pairwise.nil
      | cons x xs ih =>
          rw [List.pairwise_cons] at hl ⊢
          rw [List.map_cons, List.nodup_cons] at hnd
          refine ⟨fun y hy => ?_, ih hl.2 hnd.2 (fun a ha b hb =>
            hkne a (List.mem_cons_of_mem _ ha) b (List.mem_cons_of_mem _ hb))⟩
          have hne_idx : x.item.idx ≠ y.item.idx := fun heq =>
            hnd.1 (heq ▸ List.mem_map.2 ⟨y, hy, rfl⟩)
          exact lt_of_le_of_ne (hl.1 y hy)
            (hkne x List.mem_cons_self y (List.mem_cons_of_mem _ hy) hne_idx)
    exact hsub hpw_le hnodup_sorted_idx (fun a ha b hb => hkey_ne ha hb)
  have hnodup_items : (items.map LinItem.idx).Nodup := by
    simpa [hitems, List.map_map, Function.comp_def] using hnodup_sorted_idx
  refine ⟨⟨items, ?_, hnodup_items, ?_, ?_, ?_⟩⟩
  · intro it hit
    rw [hitems] at hit
    obtain ⟨ent, hent, rfl⟩ := List.mem_map.1 hit
    obtain ⟨s, hs⟩ := (hmem_sorted ent).1 hent
    have hsp := hbuild_spec s ent hs
    exact (congrArg (fun u : Fin tr.length => tr[u].started) hsp.1).trans hsp.2.1
  · intro s e r hc
    rcases hop : (tr[s]).op with ⟨y, op⟩ | u
    · obtain ⟨ent, hent, hitem⟩ : ∃ ent, buildEntry s = some ent ∧ ent.item = ⟨s, r⟩ := by
        dsimp only [buildEntry, linBuildEntry]; simp only [hc.1, ite_true]
        split
        · rename_i y' op' hop'
          have hyop : (⟨y', op'⟩ : Σ y, O.Op y) = ⟨y, op⟩ := Sum.inl.inj (hop'.symm.trans hop)
          rcases hyop with ⟨rfl⟩
          refine ⟨_, rfl, ?_⟩
          dsimp only; congr 1
          have h1 := hinv.applyCompResp s e r hc y op hop
          rw [← h1]
          exact eq_of_heq ((cast_heq _ _).trans (cast_heq _ _))
        · rename_i hop'; rw [hop] at hop'; cases hop'
      rw [hitems]
      exact List.mem_map.2 ⟨ent, (hmem_sorted ent).2 ⟨s, hent⟩, hitem⟩
    · cases u
      have hcomp : ∃ (e' : Fin tr.length) (r' : ScannableResp O (tr[s]).op), CompleteAt tr s e' r' := ⟨e, r, hc⟩
      let e₀ := Classical.choose hcomp
      let r₀ := Classical.choose (Classical.choose_spec hcomp)
      have heq_e : e₀ = e :=
        hscan_e_uniq s e₀ e r₀ r hop (Classical.choose_spec (Classical.choose_spec hcomp)) hc
      have h_r : r₀ = r := by
        have h1 : CompleteAt tr s e₀ r₀ := Classical.choose_spec (Classical.choose_spec hcomp)
        rcases h1 with ⟨_, _, heop1, _, hfin1, _⟩
        rcases hc with ⟨_, _, heop2, _, hfin2, _⟩
        have htre : tr[e₀] = tr[e] := congrArg (fun u : Fin tr.length => tr[u]) heq_e
        have hf_eq : ∀ {x y : StepOutcome (impl1 O b hb hn hk)} {op_s : ScannableOp O}
            {r_1 : ScannableResp O op_s}, x = y → (hxop : op_s = x.op) →
            (hyop : op_s = y.op) → x.finished = some (hxop ▸ r_1) →
            y.finished = some (hyop ▸ r_1) := by
          intro _ _ _ _ hxy _ _ hxf; subst hxy; exact hxf
        have hfin1' : tr[e].finished = some (heop2.symm ▸ r₀) :=
          hf_eq htre heop1.symm heop2.symm hfin1
        have hsome := hfin1'.symm.trans hfin2
        have hinj := Option.some.inj hsome
        have hrec : ∀ {a b : ScannableOp O} (h : a = b) (x : ScannableResp O a),
            (h ▸ x) ≍ x := fun h x => by subst h; rfl
        exact eq_of_heq ((hrec _ r₀).symm.trans (by rw [hinj]; exact hrec _ r))
      obtain ⟨ent, hent, hitem⟩ : ∃ ent, buildEntry s = some ent ∧ ent.item = ⟨s, r⟩ := by
        dsimp only [buildEntry, linBuildEntry]; simp only [hc.1, ite_true]
        split
        · rename_i hop'; rw [hop] at hop'; cases hop'
        · rename_i hop'; simp only [hcomp, dite_true]
          exact ⟨_, rfl, by dsimp only; exact congrArg (LinItem.mk s) h_r⟩
      rw [hitems]
      exact List.mem_map.2 ⟨ent, (hmem_sorted ent).2 ⟨s, hent⟩, hitem⟩
  · intro s₁ e₁ r₁ it₂ hc₁ hit₂ hlt
    have hent₁ : ∃ ent₁ ∈ sorted, ent₁.item.idx = s₁ ∧ ent₁.cut ≤ e₁.1 ∧
        ent₁.key < (ent₁.cut + 1) * (tr.length + 1) := by
      rcases hop : (tr[s₁]).op with ⟨y, op⟩ | u
      · have ⟨ent, hsome⟩ : ∃ ent, buildEntry s₁ = some ent := by
          dsimp only [buildEntry, linBuildEntry]; simp only [hc₁.1, ite_true]
          split
          · exact ⟨_, rfl⟩
          · rename_i hop'; rw [hop] at hop'; cases hop'
        have hsp := hbuild_spec s₁ ent hsome
        have hia : ent.isApp = true := by
          dsimp only [buildEntry, linBuildEntry] at hsome; simp only [hc₁.1, ite_true] at hsome
          split at hsome
          · simp only [Option.some.injEq] at hsome; rw [← hsome]
          · rename_i hop'; rw [hop] at hop'; cases hop'
        exact ⟨ent, (hmem_sorted ent).2 ⟨s₁, hsome⟩, hsp.1,
          by rw [(hsp.2.2.2.2.2.2.1 hia).1]; exact hc₁.2.1, hsp.2.2.2.2.2.1⟩
      · cases u
        have hcomp : ∃ e' r', CompleteAt tr s₁ e' r' := ⟨e₁, r₁, hc₁⟩
        have ⟨ent, hsome⟩ : ∃ ent, buildEntry s₁ = some ent := by
          dsimp only [buildEntry, linBuildEntry]; simp only [hc₁.1, ite_true]
          split
          · rename_i hop'; rw [hop] at hop'; cases hop'
          · simp only [hcomp, dite_true]; exact ⟨_, rfl⟩
        have hsp := hbuild_spec s₁ ent hsome
        have happ_f : ent.isApp = false := by
          dsimp only [buildEntry, linBuildEntry] at hsome; simp only [hc₁.1, ite_true] at hsome
          split at hsome
          · rename_i hop'; rw [hop] at hop'; cases hop'
          · simp only [hcomp, dite_true, Option.some.injEq] at hsome; rw [← hsome]
        obtain ⟨_, e', hc', hce', _⟩ := hsp.2.2.2.2.2.2.2 happ_f
        have hcast_ca : ∀ {u v : Fin tr.length} (h : u = v) {e0 : Fin tr.length}
            {r0 : ScannableResp O tr[u].op}, CompleteAt tr u e0 r0 →
            CompleteAt tr v e0 (cast (congrArg (fun w : Fin tr.length => ScannableResp O tr[w].op) h) r0) :=
          fun h _ => by subst h; exact id
        have hc'' := hcast_ca hsp.1 hc'
        have heq := hscan_e_uniq s₁ e' e₁ _ r₁ hop hc'' hc₁
        exact ⟨ent, (hmem_sorted ent).2 ⟨s₁, hsome⟩, hsp.1, by omega, hsp.2.2.2.2.2.1⟩
    obtain ⟨ent₁, hent₁_mem, hent₁_idx, hent₁_le, hent₁_key⟩ := hent₁
    rw [hitems] at hit₂
    obtain ⟨ent₂, hent₂_mem, rfl⟩ := List.mem_map.1 hit₂
    obtain ⟨s₂, hs₂⟩ := (hmem_sorted ent₂).1 hent₂_mem
    have hsp₂ := hbuild_spec s₂ ent₂ hs₂
    have hent₂_ge : ent₂.item.idx.1 ≤ ent₂.cut := by rw [hsp₂.1]; exact hsp₂.2.2.1
    have hcut_lt : ent₁.cut < ent₂.cut := by omega
    have hkey_lt : ent₁.key < ent₂.key := by
      have h1 : (ent₁.cut + 1) * (tr.length + 1) ≤ ent₂.cut * (tr.length + 1) :=
        Nat.mul_le_mul_right _ hcut_lt
      exact lt_of_lt_of_le (lt_of_lt_of_le hent₁_key h1) hsp₂.2.2.2.2.1
    obtain ⟨i, hi, hsi⟩ := List.mem_iff_getElem.1 hent₁_mem
    obtain ⟨j, hj, hsj⟩ := List.mem_iff_getElem.1 hent₂_mem
    have hij : i < j := by
      rcases Nat.lt_trichotomy i j with h | rfl | h
      · exact h
      · rw [hsi] at hsj; rw [hsj] at hkey_lt; exact absurd hkey_lt (lt_irrefl _)
      · have hrev := (List.pairwise_iff_getElem.1 hpw_lt) j i hj hi h
        rw [hsj, hsi] at hrev; exact absurd (lt_trans hkey_lt hrev) (lt_irrefl _)
    refine ⟨⟨i, by rw [hitems, List.length_map]; exact hi⟩,
      ⟨j, by rw [hitems, List.length_map]; exact hj⟩, hij,
      by simp only [hitems, Fin.getElem_fin, List.getElem_map]; rw [hsi, hent₁_idx],
      by simp only [hitems, Fin.getElem_fin, List.getElem_map]; rw [hsj]⟩
  · exact impl1_seqValid O v₀ sorted items hitems hnodup_sorted_idx hpw_lt buildEntry
      hmem_sorted hbuild_spec (fun u hst ⟨yu, opu, hopu⟩ => by
        dsimp only [buildEntry, linBuildEntry]
        simp only [hst, ite_true]
        split
        · exact ⟨_, rfl⟩
        · rename_i hop'; rw [hopu] at hop'; cases hop')

end LinearizabilitySec

/-! ## Section 5: `[Ovens22-E2]` Boundary Refutation (`b = 1`) -/

section RefutationE2

/-- **`[Ovens22-E2]` Boundary Witness (`b = 1`):** When `b = 1`, `b - 1 = 0`, the nonzero process
tag set `{v : ℕ | 1 ≤ v ∧ v < b}` is empty, `tagIdx 1` collapses distinct processes `0 ≠ 1` onto
register `0`, and `tagVal 1 0 = 1` exceeds `Fin 1`. Hence the guard `2 ≤ b` is necessary. -/
theorem impl1_b_eq_one_refutation :
    (1 - 1 = 0) ∧
    (∀ v : ℕ, ¬(1 ≤ v ∧ v < 1)) ∧
    (tagIdx 1 0 = tagIdx 1 1 ∧ ¬ (tagVal 1 0 < 1)) ∧
    Fintype.card (Fin 1) = 1 :=
  ⟨rfl, fun _ h => by omega, ⟨rfl, by simp [tagVal]⟩, Fintype.card_fin 1⟩

end RefutationE2

end PNP.Ovens22ObstructionFreeUpperTheorem
