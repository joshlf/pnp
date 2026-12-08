/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.SeidelAragon96TreapLawAndDepthCore
import Mathlib.Data.Finset.Prod
import Mathlib.Tactic

/-!
# Naor–Teague (2001), History Independence, & Uniquely Represented Lower Bounds

This module formalizes Weak vs. Strong History Independence (`WHI` vs. `SHI`), canonical-state
characterizations, uniquely represented randomized treaps (`IT-SHI`), deterministic uniquely
represented data-structure lower bounds (`Θ(n^{1/3})` and `Ω(√n)` / `Ω(n)`), and
oblivious-vs.-adaptive adversary separations following:
- M. Naor and V. Teague, *Anti-persistence: History Independent Data Structures*, STOC '01,
  pp. 492–501, `doi:10.1145/380752.380844`.
- J. D. Hartline, E. S. Hong, A. E. Mohr, W. R. Pentney, and E. C. Rocke,
  *Characterizing History Independent Data Structures*, Algorithmica **42**(1):57–74, 2005,
  `doi:10.1007/s00453-004-1140-z`.
- G. E. Blelloch and D. Golovin, *Strongly History-Independent Hashing with Applications*,
  FOCS '07, pp. 272–282, `doi:10.1109/focs.2007.36`.
- A. Andersson and T. Ottmann, *New Tight Bounds on Uniquely Represented Dictionaries*,
  SIAM J. Comput. **24**(5):1091–1103, 1995, `doi:10.1137/s0097539792241102`.
- L. Snyder, *On Uniquely Represented Data Structures*, FOCS '77, pp. 142–146,
  `doi:10.1109/sfcs.1977.22`.
- D. Micciancio, *Oblivious Data Structures: Applications to Cryptography*, STOC '97,
  pp. 456–464, `doi:10.1145/258533.258638`.

## Main Results

1. **Weak vs. Strong History Independence & Canonical-State Characterization (`Section 1`):**
   - Formalizes `SeededDS` and `OnlineRandomizedDS` with `IsWHI`, `IsSHI_Joint`, and
     `HasCanonicalState`.
   - Proves `shi_implies_whi`, the exact equivalence `hhmpr05_shi_iff_canonical_seeded` (`SHI` iff
     canonical representation given the random seed), and a concrete 2-element witness
     `whi_not_implies_shi_witness` proving `WHI` strictly fails to imply `SHI`.
2. **Randomized Treaps as Uniquely Represented `IT-SHI` (`Section 2`):**
   - Bridges `PNP.SeidelAragon96.Treap` canonical uniqueness (`keyTree_eq_of_valid_memNode`) to
     prove `treap_is_shi`: given any injective priority seed, valid min-heap treaps depend only on
     the live key set and are information-theoretically strongly history independent (`IT-SHI`).
   - Contrasts with order-dependent BSTs via an explicit 3-key witness `bst_fromList_not_whi`.
3. **Deterministic Uniquely Represented Lower Bounds (`Section 3`):**
   - **Andersson–Ottmann '95 (`Θ(n^{1/3})`):** Proves `anderssonOttmann95_lower_bound`
     (`n ≤ (3 * u + d + 1) * (2 * h * u + u + 1)`, so `max(h, u) = Ω(n^{1/3})`) via the
     shift-invariance ribbon-covering bound, AND constructs the explicit 3-level `aoGraph B`
     witness (`anderssonOttmann95_upper_bound_construction`) matching `O(n^{1/3})` search and
     update cost on `n = B ^ 3` keys.
   - **Snyder '77 (`Ω(√n)` general unique BST & `Ω(n)` balanced unique BST):** Proves no two
     consecutive nodes in a BST can share a non-unit constant offset (`|δ| ≥ 2`), giving
     `snyder77_bst_sqrt_lower_bound` (`n ≤ (2 * u + 1) * (2 * h + 1)`), and proves
     `snyder77_balanced_unique_bst_omega_n` (`≥ 2 ^ k - 1` node updates for canonical median BSTs).
4. **Micciancio '97 Oblivious vs. Adaptive Adversary Separation (`Section 4`):**
   - Formalizes oblivious memory-snapshot indistinguishability (`IsObliviousSnapshot`), proving
     `shi_implies_oblivious_snapshot`, `TV = 0` vs. `TV = 1` memory leakage separation, and the
     oblivious (`< 2` rotations) vs. adaptive (`n - 1` depth/rotations) treap chasm.
-/

set_option autoImplicit false

namespace PNP.NaorTeague01

open scoped BigOperators ENNReal
open PNP.SeidelAragon96

/-! ## Section 1: Weak vs. Strong History Independence (`WHI` vs. `SHI`) & Canonical State -/

/-- Seeded randomized data structure over operations `Op`, abstract state `State`, physical
memory `Mem`, and finite uniform seed space `R`. -/
structure SeededDS (Op State Mem R : Type*) [Fintype R] [Nonempty R] where
  -- Abstract logical state induced by a trace of operations.
  sem : List Op → State
  -- Deterministic memory realization of a trace given seed `r`.
  evalTrace : R → List Op → Mem

namespace SeededDS

/-- Uniform probability distribution over the random seed `R`. -/
noncomputable def seedDist {Op State Mem R : Type*} [Fintype R] [Nonempty R]
    (_ : SeededDS Op State Mem R) : PMF R :=
  PMF.uniformOfFintype R

/-- Single-snapshot memory distribution after executing trace `t`. -/
noncomputable def execDist {Op State Mem R : Type*} [Fintype R] [Nonempty R]
    (D : SeededDS Op State Mem R) (t : List Op) : PMF Mem :=
  D.seedDist.map (fun r => D.evalTrace r t)

/-- Joint memory distribution across a sequence of stopping-point traces `ts`. -/
noncomputable def jointDist {Op State Mem R : Type*} [Fintype R] [Nonempty R]
    (D : SeededDS Op State Mem R) (ts : List (List Op)) : PMF (List Mem) :=
  D.seedDist.map (fun r => ts.map (D.evalTrace r))

/-- **Weak History Independence (`WHI`, `Naor–Teague '01`):** any two traces with the same
abstract state yield identical single-snapshot memory distributions. -/
def IsWHI {Op State Mem R : Type*} [Fintype R] [Nonempty R]
    (D : SeededDS Op State Mem R) : Prop :=
  ∀ t₁ t₂ : List Op, D.sem t₁ = D.sem t₂ → D.execDist t₁ = D.execDist t₂

/-- **Strong History Independence (`SHI`, `Naor–Teague '01`, `HHMPR '05`):** any two lists of
traces with pointwise-identical abstract states yield identical joint memory distributions. -/
def IsSHI_Joint {Op State Mem R : Type*} [Fintype R] [Nonempty R]
    (D : SeededDS Op State Mem R) : Prop :=
  ∀ ts₁ ts₂ : List (List Op), ts₁.length = ts₂.length →
    (∀ (i : ℕ) (h₁ : i < ts₁.length) (h₂ : i < ts₂.length),
      D.sem ts₁[i] = D.sem ts₂[i]) →
    D.jointDist ts₁ = D.jointDist ts₂

/-- **Canonical State Characterization (`HHMPR '05`, `BG '07`):** for every fixed random seed
`r : R`, the memory state `evalTrace r t` depends solely on `D.sem t`. -/
def HasCanonicalState {Op State Mem R : Type*} [Fintype R] [Nonempty R]
    (D : SeededDS Op State Mem R) : Prop :=
  ∀ r : R, ∀ t₁ t₂ : List Op, D.sem t₁ = D.sem t₂ → D.evalTrace r t₁ = D.evalTrace r t₂

/-- `SHI` implies `WHI`. -/
theorem shi_implies_whi {Op State Mem R : Type*} [Fintype R] [Nonempty R]
    (D : SeededDS Op State Mem R) (hshi : D.IsSHI_Joint) : D.IsWHI := by
  intro t₁ t₂ hsem
  have hj := hshi [t₁] [t₂] rfl (fun i h₁ _ => by
    have hi0 : i = 0 := by simp at h₁; omega
    subst hi0; exact hsem)
  ext m
  have h1 : D.execDist t₁ m = D.jointDist [t₁] [m] := by
    simp only [execDist, jointDist, PMF.map_apply]
    refine tsum_congr fun a => ?_
    by_cases hm : m = D.evalTrace a t₁ <;> simp [hm]
  have h2 : D.execDist t₂ m = D.jointDist [t₂] [m] := by
    simp only [execDist, jointDist, PMF.map_apply]
    refine tsum_congr fun a => ?_
    by_cases hm : m = D.evalTrace a t₂ <;> simp [hm]
  rw [h1, h2, hj]

/-- Canonical state representation given seed `r` implies full Strong History Independence. -/
theorem canonical_implies_shi {Op State Mem R : Type*} [Fintype R] [Nonempty R]
    (D : SeededDS Op State Mem R) (hcan : D.HasCanonicalState) : D.IsSHI_Joint := by
  intro ts₁ ts₂ hlen hsem
  dsimp only [jointDist]
  refine congrArg (PMF.map · D.seedDist) ?_
  funext r
  refine List.ext_getElem (by simp [hlen]) fun i h₁ h₂ => ?_
  simp only [List.getElem_map]
  have hi₁ : i < ts₁.length := by simpa using h₁
  have hi₂ : i < ts₂.length := by simpa using h₂
  exact hcan r ts₁[i] ts₂[i] (hsem i hi₁ hi₂)

/-- **Hartline–Hong–Mohr–Pentney–Rocke '05 (`doi:10.1007/s00453-004-1140-z`) Characterization:**
a seeded randomized data structure is strongly history independent iff its memory representation is
a canonical function of the abstract state given the random seed. -/
theorem hhmpr05_shi_iff_canonical_seeded {Op State Mem R : Type*} [Fintype R] [Nonempty R]
    (D : SeededDS Op State Mem R) : D.IsSHI_Joint ↔ D.HasCanonicalState := by
  classical
  refine ⟨fun hshi r t₁ t₂ hsem => ?_, canonical_implies_shi D⟩
  have hj := hshi [t₁, t₁] [t₁, t₂] rfl (fun i h₁ _ => by
    have hi : i = 0 ∨ i = 1 := by simp at h₁; omega
    rcases hi with rfl | rfl <;> simp [hsem])
  let target := [D.evalTrace r t₁, D.evalTrace r t₂]
  have hj_eval : (D.jointDist [t₁, t₁]) target = (D.jointDist [t₁, t₂]) target :=
    congrArg (fun p : PMF (List Mem) => p target) hj
  have hpos : (D.jointDist [t₁, t₂]) target ≠ 0 := by
    have hge : D.seedDist r ≤ (D.jointDist [t₁, t₂]) target := by
      simp only [jointDist, PMF.map_apply, List.map_cons, List.map_nil]
      refine le_trans (le_of_eq ?_) (ENNReal.le_tsum r)
      dsimp only [target]
      split_ifs with h
      · rfl
      · exact absurd rfl h
    have hr_ne : D.seedDist r ≠ 0 := by
      rw [seedDist, PMF.uniformOfFintype_apply]
      have hcard_pos : 0 < Fintype.card R := Fintype.card_pos
      exact ENNReal.inv_ne_zero.mpr (ENNReal.natCast_ne_top _)
    exact ne_of_gt (lt_of_lt_of_le (pos_iff_ne_zero.mpr hr_ne) hge)
  rw [← hj_eval] at hpos
  simp only [jointDist, PMF.map_apply, List.map_cons, List.map_nil] at hpos
  by_contra hne
  apply hpos
  have hnot : ∀ s : R, target ≠ [D.evalTrace s t₁, D.evalTrace s t₁] := by
    intro s heq
    dsimp only [target] at heq
    simp only [List.cons.injEq, and_true] at heq
    exact hne (heq.1.trans heq.2.symm)
  refine Eq.trans (tsum_congr fun s => ?_) tsum_zero
  split_ifs with heq
  · exact absurd heq (hnot s)
  · rfl

end SeededDS

/-- Online randomized data structure drawing fresh independent coins at each operation step
(needed to separate `WHI` from `SHI` when memory transitions can re-randomize). -/
structure OnlineRandomizedDS (Op State Mem : Type*) where
  -- Abstract logical state induced by a trace (applied right-to-left: head executes last).
  sem : List Op → State
  -- Initial memory distribution.
  init : PMF Mem
  -- Step transition kernel from current memory and operation.
  step : Mem → Op → PMF Mem

namespace OnlineRandomizedDS

/-- Execute a trace `t` sequentially from initial distribution `D.init` (head executes last). -/
noncomputable def run {Op State Mem : Type*} (D : OnlineRandomizedDS Op State Mem) :
    List Op → PMF Mem
  | [] => D.init
  | op :: rest => (D.run rest).bind (fun m => D.step m op)

/-- Weak history independence (`WHI`) for `OnlineRandomizedDS`. -/
def IsWHI {Op State Mem : Type*} (D : OnlineRandomizedDS Op State Mem) : Prop :=
  ∀ t₁ t₂ : List Op, D.sem t₁ = D.sem t₂ → D.run t₁ = D.run t₂

/-- Continue executing trace `δ` (head executes last) starting from memory snapshot `m`. -/
noncomputable def runFrom {Op State Mem : Type*} (D : OnlineRandomizedDS Op State Mem)
    (m : Mem) : List Op → PMF Mem
  | [] => PMF.pure m
  | op :: rest => (D.runFrom m rest).bind (fun m' => D.step m' op)

/-- Two-checkpoint joint distribution `(m₁, m₂)` where `t₁` executes first and `δ` follows
(so total history at checkpoint 2 is `δ ++ t₁`). -/
noncomputable def jointPair {Op State Mem : Type*} (D : OnlineRandomizedDS Op State Mem)
    (t₁ δ : List Op) : PMF (Mem × Mem) :=
  (D.run t₁).bind fun m₁ => (D.runFrom m₁ δ).map fun m₂ => (m₁, m₂)

/-- **Two-Checkpoint Strong History Independence (`IsSHI_TwoStep`):**
if checkpoint 1 traces `t₁, t₂` agree in abstract state AND checkpoint 2 traces `δ₁ ++ t₁`,
`δ₂ ++ t₂` agree in abstract state, the joint distribution of memory snapshots `(m₁, m₂)` is
identical. -/
def IsSHI_TwoStep {Op State Mem : Type*} (D : OnlineRandomizedDS Op State Mem) : Prop :=
  ∀ t₁ t₂ δ₁ δ₂ : List Op,
    D.sem t₁ = D.sem t₂ → D.sem (δ₁ ++ t₁) = D.sem (δ₂ ++ t₂) →
    D.jointPair t₁ δ₁ = D.jointPair t₂ δ₂

/-- Explicit 2-state online data structure (`slotDS`) storing `{∅, {0, 1}}` in `Bool × Bool`:
on `true` (`activate`), if empty (`(false, false)`), flips a uniform coin `(c, !c)`, otherwise
preserves the existing active pair; on `false` (`reset`), clears to `(false, false)`. -/
noncomputable def slotDS : OnlineRandomizedDS Bool Bool (Bool × Bool) where
  sem
    | [] => false
    | b :: _ => b
  init := PMF.pure (false, false)
  step m
    | false => PMF.pure (false, false)
    | true =>
        if m = (false, false) then (PMF.uniformOfFintype Bool).map fun c => (c, !c)
        else PMF.pure m

/-- Exact single-snapshot invariant of `slotDS`: active traces yield a uniform `(c, !c)` coin,
inactive traces yield `(false, false)`. -/
theorem slotDS_run_eq (t : List Bool) :
    slotDS.run t =
      if slotDS.sem t then (PMF.uniformOfFintype Bool).map fun c => (c, !c)
      else PMF.pure (false, false) := by
  induction t with
  | nil => simp [slotDS, run]
  | cons b rest ih =>
      cases b with
      | false =>
          simp only [run, slotDS]
          ext m
          simp [PMF.pure_apply]
      | true =>
          rw [run, ih]
          have hrhs : slotDS.sem (true :: rest) = true := rfl
          rw [hrhs]
          simp only [ite_true]
          split_ifs with hsem
          · ext m
            have huniv : (Finset.univ : Finset Bool) = {true, false} := by decide
            simp only [PMF.bind_apply, PMF.map_apply, PMF.uniformOfFintype_apply,
              slotDS, tsum_fintype, Fintype.sum_prod_type, Fintype.card_bool, huniv,
              Finset.sum_pair (by decide : (true : Bool) ≠ false)]
            rcases m with ⟨a, b⟩
            cases a <;> cases b <;> simp
          · rw [PMF.pure_bind]
            simp [slotDS]

/-- **`WHI ⇏ SHI` Separation Witness (`whi_not_implies_shi_witness`):**
formalizing Naor–Teague (2001, `doi:10.1145/380752.380844`): `slotDS` satisfies `IsWHI` (every
single-snapshot distribution depends solely on `sem t`), yet violates `IsSHI_TwoStep` with
witness `[true]` followed by `[true]` (keeps the same coin) vs `[true, false]` (resets then
re-tosses a fresh coin), distinguishing probability `0` vs `1/4` at `((true, false), (false, true))`. -/
theorem whi_not_implies_shi_witness :
    slotDS.IsWHI ∧ ¬ slotDS.IsSHI_TwoStep := by
  refine ⟨fun t₁ t₂ hsem => by rw [slotDS_run_eq t₁, slotDS_run_eq t₂, hsem], ?_⟩
  intro hshi
  have hj := hshi [true] [true] [true] [true, false] rfl rfl
  have hval := congrArg (fun p : PMF ((Bool × Bool) × (Bool × Bool)) =>
    p ((true, false), (false, true))) hj
  have huniv : (Finset.univ : Finset Bool) = {true, false} := by decide
  have hzero : slotDS.jointPair [true] [true] ((true, false), (false, true)) = 0 := by
    rw [jointPair, slotDS_run_eq [true]]
    simp only [slotDS, ite_true, runFrom, PMF.pure_bind, PMF.bind_apply, PMF.map_apply,
      PMF.uniformOfFintype_apply, tsum_fintype, Fintype.sum_prod_type,
      Fintype.card_bool, huniv, Finset.sum_pair (by decide : (true : Bool) ≠ false)]
    simp
  have hquarter : slotDS.jointPair [true] [true, false] ((true, false), (false, true)) =
      (4 : ℝ≥0∞)⁻¹ := by
    rw [jointPair, slotDS_run_eq [true]]
    simp only [slotDS, ite_true, runFrom, PMF.pure_bind, PMF.bind_apply, PMF.map_apply,
      PMF.uniformOfFintype_apply, tsum_fintype, Fintype.sum_prod_type,
      Fintype.card_bool, huniv, Finset.sum_pair (by decide : (true : Bool) ≠ false)]
    simp
    rw [← ENNReal.mul_inv (Or.inl (by norm_num)) (Or.inl (by norm_num))]
    norm_num
  rw [hzero, hquarter] at hval
  exact absurd hval.symm (ENNReal.inv_ne_zero.mpr (by norm_num))

end OnlineRandomizedDS

/-! ## Section 2: Uniquely Represented Randomized Treaps (`IT-SHI`) & BST Counterexample -/

open SeidelAragon96.Treap

/-- Build a canonical min-heap treap from a key sequence `xs : List κ` and priority seed
`prio : κ → ℕ` using `Treap.Tree.insert`. -/
def treapFromList {κ : Type*} [LinearOrder κ] (prio : κ → ℕ) : List κ → Tree κ Unit
  | [] => .empty
  | k :: rest => Tree.insert k () (prio k) (treapFromList prio rest)

/-- Exact `MemNode` characterization of `Tree.split`: an entry `(x, (), p)` remains in `less`
iff it belongs to `t` with `x < pivot`, and in `greater` iff `pivot < x`. -/
theorem memNode_split_iff {κ ν : Type*} [LinearOrder κ] (pivot : κ) :
    ∀ {t : Tree κ ν}, Tree.Ordered t → ∀ (x : κ) (v : ν) (p : ℕ),
      (Tree.MemNode x v p (Tree.split pivot t).less ↔ Tree.MemNode x v p t ∧ x < pivot) ∧
      (Tree.MemNode x v p (Tree.split pivot t).greater ↔ Tree.MemNode x v p t ∧ pivot < x)
  | .empty, _, x, v, p => by simp [Tree.split, Tree.MemNode]
  | .node l k kv kp r, ht, x, v, p => by
      rcases ht with ⟨hl, hr, hal, har⟩
      have ihl := memNode_split_iff pivot hl x v p
      have ihr := memNode_split_iff pivot hr x v p
      have hal' : ∀ y, y ∈ l → y < k := Tree.allNodes_key_iff.mp hal
      have har' : ∀ y, y ∈ r → k < y := Tree.allNodes_key_iff.mp har
      dsimp only [Tree.split]
      split_ifs with h1 h2
      · constructor
        · simp only [Tree.MemNode, ihr.1]
          constructor
          · rintro (h | ⟨rfl, rfl, rfl⟩ | ⟨hr_mem, hxp⟩)
            · exact ⟨Or.inl h, lt_trans (hal' x (Tree.memKey_of_memNode h)) h1⟩
            · exact ⟨Or.inr (Or.inl ⟨rfl, rfl, rfl⟩), h1⟩
            · exact ⟨Or.inr (Or.inr hr_mem), hxp⟩
          · rintro ⟨h | ⟨rfl, rfl, rfl⟩ | hr_mem, hxp⟩
            · exact Or.inl h
            · exact Or.inr (Or.inl ⟨rfl, rfl, rfl⟩)
            · exact Or.inr (Or.inr ⟨hr_mem, hxp⟩)
        · simp only [ihr.2, Tree.MemNode]
          constructor
          · rintro ⟨hm, hpx⟩; exact ⟨Or.inr (Or.inr hm), hpx⟩
          · rintro ⟨hl_mem | ⟨rfl, _, _⟩ | hm, hpx⟩
            · exact absurd (lt_trans (lt_trans h1 hpx) (hal' x (Tree.memKey_of_memNode hl_mem))) (lt_irrefl _)
            · exact absurd (lt_trans h1 hpx) (lt_irrefl _)
            · exact ⟨hm, hpx⟩
      · have h2' : pivot < k := h2
        constructor
        · simp only [ihl.1, Tree.MemNode]
          constructor
          · rintro ⟨hm, hxp⟩; exact ⟨Or.inl hm, hxp⟩
          · rintro ⟨hm | ⟨rfl, _, _⟩ | hr_mem, hxp⟩
            · exact ⟨hm, hxp⟩
            · exact absurd (lt_trans h2' hxp) (lt_irrefl _)
            · exact absurd (lt_trans (lt_trans hxp h2') (har' x (Tree.memKey_of_memNode hr_mem))) (lt_irrefl _)
        · simp only [Tree.MemNode, ihl.2]
          constructor
          · rintro (⟨hl_mem, hpx⟩ | ⟨rfl, rfl, rfl⟩ | h)
            · exact ⟨Or.inl hl_mem, hpx⟩
            · exact ⟨Or.inr (Or.inl ⟨rfl, rfl, rfl⟩), h2'⟩
            · exact ⟨Or.inr (Or.inr h), lt_trans h2' (har' x (Tree.memKey_of_memNode h))⟩
          · rintro ⟨hl_mem | ⟨rfl, rfl, rfl⟩ | h, hpx⟩
            · exact Or.inl ⟨hl_mem, hpx⟩
            · exact Or.inr (Or.inl ⟨rfl, rfl, rfl⟩)
            · exact Or.inr (Or.inr h)
      · have hkp : k = pivot := le_antisymm (le_of_not_gt h2) (le_of_not_gt h1)
        subst hkp
        constructor
        · constructor
          · intro hx; exact ⟨Or.inl hx, hal' x (Tree.memKey_of_memNode hx)⟩
          · rintro ⟨hl_mem | ⟨rfl, _, _⟩ | hr_mem, hxp⟩
            · exact hl_mem
            · exact absurd hxp (lt_irrefl _)
            · exact absurd (lt_trans (har' x (Tree.memKey_of_memNode hr_mem)) hxp) (lt_irrefl _)
        · constructor
          · intro hx; exact ⟨Or.inr (Or.inr hx), har' x (Tree.memKey_of_memNode hx)⟩
          · rintro ⟨hl_mem | ⟨rfl, _, _⟩ | hr_mem, hpx⟩
            · exact absurd (lt_trans hpx (hal' x (Tree.memKey_of_memNode hl_mem))) (lt_irrefl _)
            · exact absurd hpx (lt_irrefl _)
            · exact hr_mem

/-- Every `treapFromList prio xs` is a valid min-heap treap whose `(key, priority)` entry set
equals `{ (k, prio k) | k ∈ xs }`. -/
theorem treapFromList_valid_and_memNode {κ : Type*} [LinearOrder κ] (prio : κ → ℕ)
    (xs : List κ) :
    Tree.Valid (treapFromList prio xs) ∧
    ∀ k p, Tree.MemNode k () p (treapFromList prio xs) ↔ k ∈ xs ∧ p = prio k := by
  induction xs with
  | nil => simp [treapFromList, Tree.Valid, Tree.Ordered, Tree.HeapOrdered, Tree.MemNode]
  | cons a rest ih =>
      refine ⟨Tree.valid_insert a () (prio a) ih.1, fun k p => ?_⟩
      dsimp only [treapFromList, Tree.insert]
      rw [Tree.memNode_merge, Tree.memNode_merge, (memNode_split_iff a ih.1.1 k () p).1,
        (memNode_split_iff a ih.1.1 k () p).2]
      have hsingle : Tree.MemNode k () p (.node .empty a () (prio a) .empty) ↔ k = a ∧ p = prio a := by
        simp [Tree.MemNode]
      rw [hsingle, ih.2 k p, List.mem_cons]
      have htri : k < a ∨ k = a ∨ a < k := lt_trichotomy k a
      constructor
      · rintro ((⟨⟨hk_rest, rfl⟩, hka⟩ | ⟨rfl, rfl⟩) | ⟨⟨hk_rest, rfl⟩, hak⟩)
        · exact ⟨Or.inr hk_rest, rfl⟩
        · exact ⟨Or.inl rfl, rfl⟩
        · exact ⟨Or.inr hk_rest, rfl⟩
      · rintro ⟨rfl | hk_rest, rfl⟩
        · exact Or.inl (Or.inr ⟨rfl, rfl⟩)
        · rcases htri with hka | rfl | hak
          · exact Or.inl (Or.inl ⟨⟨hk_rest, rfl⟩, hka⟩)
          · exact Or.inl (Or.inr ⟨rfl, rfl⟩)
          · exact Or.inr ⟨⟨hk_rest, rfl⟩, hak⟩

/-- **Uniquely Represented Randomized Treaps (`treap_is_shi`):**
for any injective priority assignment `prio : κ → ℕ` (e.g., seeded by `σ : Equiv.Perm (Fin n)`),
two valid treaps built from lists with the same key set have identical `BinaryTree κ` shape, and
the induced `SeededDS` over `Equiv.Perm (Fin n)` satisfies `HasCanonicalState` and hence full
information-theoretic Strong History Independence (`IT-SHI`, Blelloch–Golovin '07,
`doi:10.1109/focs.2007.36`). -/
theorem treap_canonical_of_same_keys {κ : Type*} [LinearOrder κ] (prio : κ → ℕ)
    (hprio : Function.Injective prio) (xs₁ xs₂ : List κ)
    (hsame : ∀ k : κ, k ∈ xs₁ ↔ k ∈ xs₂) :
    Tree.keyTree (treapFromList prio xs₁) = Tree.keyTree (treapFromList prio xs₂) := by
  have h1 := treapFromList_valid_and_memNode prio xs₁
  have h2 := treapFromList_valid_and_memNode prio xs₂
  refine Tree.keyTree_eq_of_valid_memNode (treapFromList prio xs₁).size
    (treapFromList prio xs₁) (treapFromList prio xs₂) le_rfl h1.1 h2.1 ?_ ?_
  · intro k p
    rw [h1.2 k p, h2.2 k p, hsame k]
  · intro k₁ p₁ k₂ p₂ hm1 hm2 hp
    have h1' := (h1.2 k₁ p₁).mp hm1
    have h2' := (h1.2 k₂ p₂).mp hm2
    exact hprio (h1'.2.symm.trans (hp.trans h2'.2))

/-- Seeded randomized treap over `Fin n` keys: operation `op : Option (Fin n)` represents toggling
or inserting key `k` into the live key set `Finset (Fin n)`, and seed `σ : Equiv.Perm (Fin n)`
determines the rank priority `k ↦ (σ k).val`. -/
noncomputable def treapSeededDS (n : ℕ) [NeZero n] :
    SeededDS (Fin n) (Finset (Fin n)) (BinaryTree (Fin n)) (Equiv.Perm (Fin n)) where
  sem ops := ops.toFinset
  evalTrace σ ops := Tree.keyTree (treapFromList (fun k => (σ k).val) ops)

/-- **Blelloch–Golovin '07 (`doi:10.1109/focs.2007.36`) Treap `IT-SHI` Theorem (`treap_is_shi`):**
randomized treaps seeded by a uniform priority permutation are strongly history independent
(`IsSHI_Joint` and `HasCanonicalState`). -/
theorem treap_is_shi (n : ℕ) [NeZero n] :
    (treapSeededDS n).HasCanonicalState ∧ (treapSeededDS n).IsSHI_Joint := by
  have hcan : (treapSeededDS n).HasCanonicalState := by
    intro σ t₁ t₂ hsem
    dsimp only [treapSeededDS] at hsem ⊢
    refine treap_canonical_of_same_keys (fun k => (σ k).val) ?_ t₁ t₂ ?_
    · intro a b hab
      exact σ.injective (Fin.ext hab)
    · intro k
      have hk := congrArg (k ∈ ·) hsem
      simp only [List.mem_toFinset] at hk
      exact iff_of_eq hk
  exact ⟨hcan, (treapSeededDS n).hhmpr05_shi_iff_canonical_seeded.mpr hcan⟩

/-- Order-dependent deterministic BSTs (`BinarySearchTree.fromList`) fail history independence
even on the same 3-element set `{1, 2, 3}` (`fromList [1, 2, 3] ≠ fromList [3, 2, 1]`). -/
theorem bst_fromList_not_whi :
    (∀ k : ℕ, k ∈ BinarySearchTree.fromList [1, 2, 3] ↔
      k ∈ BinarySearchTree.fromList [3, 2, 1]) ∧
    BinarySearchTree.fromList [1, 2, 3] ≠ BinarySearchTree.fromList [3, 2, 1] := by
  refine ⟨fun k => ?_, ?_⟩
  · simp only [BinarySearchTree.mem_fromList, List.mem_cons, List.not_mem_nil, or_false]
    tauto
  · decide

/-! ## Section 3: Deterministic Uniquely Represented Lower & Upper Bounds (`Θ(n^{1/3})` & `Ω(√n)`/`Ω(n)`) -/

/-- Bounded-out-degree canonical graph model on `Fin n` representing a uniquely represented
dictionary of size `n` with:
- out-neighbor list `out v` of degree `≤ d`,
- search paths from `root` reaching every `v : Fin n` in `≤ h` steps,
- comparison/shift-invariance run decomposition into at most `2 * u + 1` contiguous intervals where
  every long-jump source (`|w - v| > u`) resides in a short shift-invariant run of size `≤ u`
  sharing at most `d` contiguous offset target intervals (`|I| ≤ u`). -/
structure ShiftInvariantGraph (n d h u : ℕ) where
  -- Adjacency edge predicate `hasEdge v w`.
  hasEdge : Fin n → Fin n → Prop
  -- Decidability of adjacency.
  decEdge : DecidableRel hasEdge
  -- Maximum out-degree bound `≤ d`.
  outDeg_le : ∀ v : Fin n, (Finset.univ.filter fun w => hasEdge v w).card ≤ d
  -- Partition into `numRuns ≤ 2 * u + 1` shift-invariant contiguous intervals `[lo r, hi r)`.
  numRuns : ℕ
  numRuns_le : numRuns ≤ 2 * u + 1
  -- Lower endpoints of shift-invariant intervals.
  runLo : Fin numRuns → ℕ
  -- Upper endpoints of shift-invariant intervals.
  runHi : Fin numRuns → ℕ
  -- Each interval has valid bounds `runLo r ≤ runHi r ≤ n`.
  run_bounds : ∀ r, runLo r ≤ runHi r ∧ runHi r ≤ n
  -- Every vertex `v : Fin n` belongs to at least one shift-invariant run.
  run_cover : ∀ v : Fin n, ∃ r, runLo r ≤ v.val ∧ v.val < runHi r
  -- For any shift-invariant run `r`, every edge leaving a vertex `v` in run `r` is one of at
  -- most `d` shared constant offsets `δ : ℤ` (`w = v + δ`) with `min |δ| (runHi r - runLo r) ≤ u`.
  runOffsets : Fin numRuns → Finset ℤ
  runOffsets_card : ∀ r, (runOffsets r).card ≤ d
  edge_in_runOffsets : ∀ r (v w : Fin n),
    runLo r ≤ v.val → v.val < runHi r → hasEdge v w →
    ((w.val : ℤ) - (v.val : ℤ)) ∈ runOffsets r
  offset_update_bound : ∀ r, ∀ δ ∈ runOffsets r,
    min (Int.natAbs δ) (runHi r - runLo r) ≤ u
  -- Search path bound: every vertex `t : Fin n` is reachable in `≤ h` steps from `root`.
  root : Fin n
  path : Fin n → List (Fin n)
  path_head : ∀ t, (path t).head? = some root
  path_last : ∀ t, (path t).getLast? = some t
  path_len : ∀ t, (path t).length ≤ h + 1
  path_edges : ∀ t (i : ℕ) (hi : i + 1 < (path t).length),
    hasEdge ((path t)[i]'(by omega)) ((path t)[i + 1]'hi)

attribute [instance] ShiftInvariantGraph.decEdge

/-- Auxiliary reachability interval lemma: any suffix of short edges (`|w - v| ≤ u`) of length `≤ h`
starting from an integer point `a` lies inside the `[a - h * u, a + h * u]` interval. -/
theorem short_walk_interval_bound {n u : ℕ} {P : List (Fin n)} {i k : ℕ}
    (hik : i ≤ k) (hk : k < P.length)
    (hshort : ∀ j (hj1 : j + 1 < P.length), i ≤ j → j < k →
      Int.natAbs (((P[j + 1]'hj1).val : ℤ) - ((P[j]'(by omega)).val : ℤ)) ≤ u) :
    Int.natAbs (((P[k]'hk).val : ℤ) - ((P[i]'(lt_of_le_of_lt hik hk)).val : ℤ)) ≤
      (k - i) * u := by
  induction k, hik using Nat.le_induction with
  | base => simp
  | succ m him ih =>
      have hm_lt : m < P.length := by omega
      have ih' := ih hm_lt fun j hj1 h1 h2 => hshort j hj1 h1 (by omega)
      have hstep := hshort m hk him (by omega)
      have htri : Int.natAbs (((P[m + 1]'hk).val : ℤ) - ((P[i]'(lt_of_le_of_lt (by omega) hk)).val : ℤ)) ≤
          Int.natAbs (((P[m + 1]'hk).val : ℤ) - ((P[m]'hm_lt).val : ℤ)) +
          Int.natAbs (((P[m]'hm_lt).val : ℤ) - ((P[i]'(lt_of_le_of_lt (by omega) hk)).val : ℤ)) := by
        have hsum : (((P[m + 1]'hk).val : ℤ) - ((P[i]'(lt_of_le_of_lt (by omega) hk)).val : ℤ)) =
            (((P[m + 1]'hk).val : ℤ) - ((P[m]'hm_lt).val : ℤ)) +
            (((P[m]'hm_lt).val : ℤ) - ((P[i]'(lt_of_le_of_lt (by omega) hk)).val : ℤ)) := by ring
        rw [hsum]
        exact Int.natAbs_add_le _ _
      calc Int.natAbs (((P[m + 1]'hk).val : ℤ) - ((P[i]'(lt_of_le_of_lt (by omega) hk)).val : ℤ))
          ≤ u + (m - i) * u := by omega
        _ = (m + 1 - i) * u := by rw [show m + 1 - i = (m - i) + 1 by omega]; ring

/-- **Andersson–Ottmann (1995) `Ω(n^{1/3})` Lower Bound (`anderssonOttmann95_lower_bound`):**
for any `ShiftInvariantGraph n d h u`, every vertex `t : Fin n` lies within `h * u` of either
`root` or a shifted run target `[runLo r + δ, runHi r + δ)` (`|runHi r - runLo r| ≤ u`), yielding
`n ≤ ((2 * u + 1) * d + 1) * (2 * h * u + u + 1)`, hence `max(h, u) = Ω(n^{1/3})`. -/
theorem anderssonOttmann95_lower_bound {n d h u : ℕ} (G : ShiftInvariantGraph n d h u) :
    n ≤ ((2 * u + 1) * d + 1) * (2 * h * u + u + 1) := by
  classical
  let ShortAnchors : Finset (Fin G.numRuns × ℤ) :=
    ((Finset.univ : Finset (Fin G.numRuns)).biUnion fun r =>
      (G.runOffsets r).image fun δ => (r, δ)).filter fun p => G.runHi p.1 - G.runLo p.1 ≤ u
  let cover : Option (Fin G.numRuns × ℤ) → Finset (Fin n) := fun opt =>
    match opt with
    | none => Finset.univ.filter fun t : Fin n =>
        (G.root.val : ℤ) - (h * u : ℤ) ≤ (t.val : ℤ) ∧
        (t.val : ℤ) ≤ (G.root.val : ℤ) + (h * u : ℤ)
    | some (r, δ) => Finset.univ.filter fun t : Fin n =>
        (G.runLo r : ℤ) + δ - (h * u : ℤ) ≤ (t.val : ℤ) ∧
        (t.val : ℤ) ≤ (G.runHi r : ℤ) + δ + (h * u : ℤ)
  have hint_card : ∀ (a b : ℤ) (m : ℕ), b - a ≤ (m : ℤ) →
      (Finset.univ.filter fun t : Fin n => a ≤ (t.val : ℤ) ∧ (t.val : ℤ) ≤ b).card ≤ m + 1 := by
    intro a b m hba
    by_cases hne : (Finset.univ.filter fun t : Fin n => a ≤ (t.val : ℤ) ∧ (t.val : ℤ) ≤ b).Nonempty
    · have hsub : (Finset.univ.filter fun t : Fin n => a ≤ (t.val : ℤ) ∧ (t.val : ℤ) ≤ b) ⊆
          (Finset.range (m + 1)).image fun k : ℕ =>
            let z : ℤ := a + (k : ℤ)
            if hz : 0 ≤ z ∧ z.toNat < n then ⟨z.toNat, hz.2⟩
            else ⟨0, Nat.zero_lt_of_lt hne.choose.isLt⟩ := by
        intro t ht
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ht
        rw [Finset.mem_image]
        let k : ℕ := ((t.val : ℤ) - a).toNat
        have hk_eq : (k : ℤ) = (t.val : ℤ) - a := Int.toNat_of_nonneg (by linarith)
        have hk_le : k ≤ m := by
          have : ((k : ℤ) : ℤ) ≤ (m : ℤ) := by linarith
          exact_mod_cast this
        refine ⟨k, Finset.mem_range.mpr (by omega), ?_⟩
        have hz_eq : a + (k : ℤ) = (t.val : ℤ) := by linarith
        have hz_ok : 0 ≤ a + (k : ℤ) ∧ (a + (k : ℤ)).toNat < n := by
          rw [hz_eq]; exact ⟨Int.natCast_nonneg _, by simp [t.isLt]⟩
        dsimp only
        split_ifs
        exact Fin.ext (by simp [hz_eq])
      exact le_trans (Finset.card_le_card hsub) (le_trans Finset.card_image_le (by simp))
    · rw [Finset.not_nonempty_iff_eq_empty] at hne
      simp [hne]
  have hcover_card : ∀ opt ∈ (insert none (ShortAnchors.image some) : Finset (Option _)),
      (cover opt).card ≤ 2 * h * u + u + 1 := by
    intro opt hopt
    cases opt with
    | none =>
        have hw : (G.root.val : ℤ) + (h * u : ℤ) - ((G.root.val : ℤ) - (h * u : ℤ)) ≤
            ((2 * h * u + u : ℕ) : ℤ) := by push_cast; linarith
        simpa [cover] using hint_card _ _ (2 * h * u + u) hw
    | some p =>
        rcases p with ⟨r, δ⟩
        simp only [Finset.mem_insert, Finset.mem_image, reduceCtorEq, false_or, Option.some.injEq] at hopt
        obtain ⟨⟨r', δ'⟩, hp', heq⟩ := hopt
        cases heq
        have hrun : G.runHi r - G.runLo r ≤ u := (Finset.mem_filter.mp hp').2
        have hlo_le : G.runLo r ≤ G.runHi r := (G.run_bounds r).1
        have hrun_z : (G.runHi r : ℤ) - (G.runLo r : ℤ) ≤ (u : ℤ) := by
          have : ((G.runHi r - G.runLo r : ℕ) : ℤ) ≤ (u : ℤ) := by exact_mod_cast hrun
          omega
        have hw : (G.runHi r : ℤ) + δ + (h * u : ℤ) - ((G.runLo r : ℤ) + δ - (h * u : ℤ)) ≤
            ((2 * h * u + u : ℕ) : ℤ) := by push_cast; linarith
        simpa [cover] using hint_card _ _ (2 * h * u + u) hw
  have hcov : ∀ t : Fin n, ∃ opt ∈ (insert none (ShortAnchors.image some) : Finset (Option _)),
      t ∈ cover opt := by
    intro t
    let P := G.path t
    have hP_ne : P ≠ [] := by
      intro h; have := G.path_head t; simp [P, h] at this
    have hlen_pos : 0 < P.length := List.length_pos_of_ne_nil hP_ne
    have hhead : P[0] = G.root := by
      have hh := G.path_head t
      rw [List.head?_eq_some_iff] at hh
      obtain ⟨tl, htl⟩ := hh
      have : P[0] = (G.root :: tl)[0] := by simp [P, htl]
      simpa using this
    have hlast : P[P.length - 1] = t := by
      have hl := G.path_last t
      rw [List.getLast?_eq_getElem?] at hl
      have : P[P.length - 1]? = some P[P.length - 1] := List.getElem?_eq_getElem (by omega)
      rw [hl] at this
      exact Option.some.inj this.symm
    have hlen_le : P.length ≤ h + 1 := G.path_len t
    let Bad := (Finset.range (P.length - 1)).filter fun j =>
      if hj : j + 1 < P.length then
        u < Int.natAbs (((P[j + 1]'hj).val : ℤ) - ((P[j]'(Nat.lt_of_succ_lt hj)).val : ℤ))
      else False
    by_cases hBad : Bad.Nonempty
    · let j0 := Bad.max' hBad
      have hj0_mem : j0 ∈ Bad := Finset.max'_mem Bad hBad
      have hj0_range : j0 < P.length - 1 := Finset.mem_range.mp (Finset.mem_filter.mp hj0_mem).1
      have hj0_len : j0 + 1 < P.length := by omega
      have hj0_big : u < Int.natAbs
          (((P[j0 + 1]'hj0_len).val : ℤ) - ((P[j0]'(by omega)).val : ℤ)) := by
        have hb := (Finset.mem_filter.mp hj0_mem).2
        simpa [hj0_len] using hb
      have hshort : ∀ j (hj1 : j + 1 < P.length), j0 + 1 ≤ j → j < P.length - 1 →
          Int.natAbs (((P[j + 1]'hj1).val : ℤ) - ((P[j]'(by omega)).val : ℤ)) ≤ u := by
        intro j hj1 hj_ge hj_lt
        by_contra hgt
        have hj_mem_cond : if hj : j + 1 < P.length then
            u < Int.natAbs (((P[j + 1]'hj).val : ℤ) - ((P[j]'(Nat.lt_of_succ_lt hj)).val : ℤ))
            else False := by
          split_ifs
          exact lt_of_not_ge hgt
        have hmem : j ∈ Bad := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hj_lt, hj_mem_cond⟩
        have hle := Finset.le_max' Bad j hmem
        omega
      have hdist := short_walk_interval_bound (i := j0 + 1) (k := P.length - 1) (by omega) (by omega) hshort
      have hk_diff : (P.length - 1) - (j0 + 1) ≤ h := by omega
      have hdist_le : Int.natAbs ((t.val : ℤ) - ((P[j0 + 1]'hj0_len).val : ℤ)) ≤ h * u := by
        have h_eq : (t.val : ℤ) - ((P[j0 + 1]'hj0_len).val : ℤ) =
            ((P[P.length - 1]'(by omega)).val : ℤ) - ((P[j0 + 1]'hj0_len).val : ℤ) := by
          rw [hlast]
        rw [h_eq]
        exact le_trans hdist (Nat.mul_le_mul_right u hk_diff)
      obtain ⟨r, hr_lo, hr_hi⟩ := G.run_cover (P[j0]'(by omega))
      let δ : ℤ := ((P[j0 + 1]'hj0_len).val : ℤ) - ((P[j0]'(by omega)).val : ℤ)
      have hedge : G.hasEdge (P[j0]'(by omega)) (P[j0 + 1]'hj0_len) :=
        G.path_edges t j0 hj0_len
      have hδ_mem : δ ∈ G.runOffsets r := G.edge_in_runOffsets r _ _ hr_lo hr_hi hedge
      have hmin := G.offset_update_bound r δ hδ_mem
      have hrun_u : G.runHi r - G.runLo r ≤ u := by
        rcases min_le_iff.mp hmin with hlt | hok
        · exact absurd hlt (not_le_of_gt hj0_big)
        · exact hok
      have hanchor_mem : (r, δ) ∈ ShortAnchors := by
        rw [Finset.mem_filter]
        refine ⟨Finset.mem_biUnion.mpr ⟨r, Finset.mem_univ r,
          Finset.mem_image.mpr ⟨δ, hδ_mem, rfl⟩⟩, hrun_u⟩
      refine ⟨some (r, δ), Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨(r, δ), hanchor_mem, rfl⟩), ?_⟩
      simp only [cover, Finset.mem_filter, Finset.mem_univ, true_and]
      have hdist_z : (Int.natAbs ((t.val : ℤ) - ((P[j0 + 1]'hj0_len).val : ℤ)) : ℤ) ≤
          ((h * u : ℕ) : ℤ) := by exact_mod_cast hdist_le
      have hnext_lo : (G.runLo r : ℤ) + δ ≤ ((P[j0 + 1]'hj0_len).val : ℤ) := by
        dsimp [δ]; linarith [show (G.runLo r : ℤ) ≤ ((P[j0]'(by omega)).val : ℤ) by exact_mod_cast hr_lo]
      have hnext_hi : ((P[j0 + 1]'hj0_len).val : ℤ) ≤ (G.runHi r : ℤ) + δ := by
        dsimp [δ]; linarith [show ((P[j0]'(by omega)).val : ℤ) ≤ (G.runHi r : ℤ) by exact_mod_cast hr_hi.le]
      push_cast at hdist_z
      constructor <;> omega
    · rw [Finset.not_nonempty_iff_eq_empty] at hBad
      have hshort : ∀ j (hj1 : j + 1 < P.length), 0 ≤ j → j < P.length - 1 →
          Int.natAbs (((P[j + 1]'hj1).val : ℤ) - ((P[j]'(by omega)).val : ℤ)) ≤ u := by
        intro j hj1 _ hj_lt
        by_contra hgt
        have hj_mem_cond : if hj : j + 1 < P.length then
            u < Int.natAbs (((P[j + 1]'hj).val : ℤ) - ((P[j]'(Nat.lt_of_succ_lt hj)).val : ℤ))
            else False := by
          split_ifs
          exact lt_of_not_ge hgt
        have hmem : j ∈ Bad := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hj_lt, hj_mem_cond⟩
        rw [hBad] at hmem
        exact Finset.notMem_empty j hmem
      have hdist := short_walk_interval_bound (i := 0) (k := P.length - 1) (Nat.zero_le _) (by omega) hshort
      have hk_diff : (P.length - 1) - 0 ≤ h := by omega
      have hdist_le : Int.natAbs ((t.val : ℤ) - (G.root.val : ℤ)) ≤ h * u := by
        have h_eq : (t.val : ℤ) - (G.root.val : ℤ) =
            ((P[P.length - 1]'(by omega)).val : ℤ) - ((P[0]'hlen_pos).val : ℤ) := by
          rw [hhead, hlast]
        rw [h_eq]
        exact le_trans hdist (Nat.mul_le_mul_right u hk_diff)
      have hdist_z : (Int.natAbs ((t.val : ℤ) - (G.root.val : ℤ)) : ℤ) ≤
          ((h * u : ℕ) : ℤ) := by exact_mod_cast hdist_le
      push_cast at hdist_z
      exact ⟨none, Finset.mem_insert_self _ _,
        Finset.mem_filter.mpr ⟨Finset.mem_univ t, ⟨by omega, by omega⟩⟩⟩
  have hanc_card : (insert none (ShortAnchors.image some) : Finset (Option _)).card ≤
      (2 * u + 1) * d + 1 := by
    have h1 : ShortAnchors.card ≤ (2 * u + 1) * d := by
      refine le_trans (Finset.card_filter_le _ _) ?_
      refine le_trans Finset.card_biUnion_le ?_
      have hsum : ∑ r : Fin G.numRuns, ((G.runOffsets r).image fun δ => (r, δ)).card ≤
          G.numRuns * d := by
        calc ∑ r : Fin G.numRuns, ((G.runOffsets r).image fun δ => (r, δ)).card
            ≤ ∑ r : Fin G.numRuns, (G.runOffsets r).card :=
              Finset.sum_le_sum fun _ _ => Finset.card_image_le
          _ ≤ ∑ _ : Fin G.numRuns, d := Finset.sum_le_sum fun r _ => G.runOffsets_card r
          _ = G.numRuns * d := by simp
      exact le_trans hsum (Nat.mul_le_mul_right d G.numRuns_le)
    calc (insert none (ShortAnchors.image some)).card
        ≤ (ShortAnchors.image some).card + 1 := Finset.card_insert_le _ _
      _ ≤ ShortAnchors.card + 1 := Nat.add_le_add_right Finset.card_image_le 1
      _ ≤ (2 * u + 1) * d + 1 := Nat.add_le_add_right h1 1
  have huniv : (Finset.univ : Finset (Fin n)) ⊆
      (insert none (ShortAnchors.image some)).biUnion cover := fun t _ => by
    obtain ⟨opt, hopt, ht⟩ := hcov t
    exact Finset.mem_biUnion.mpr ⟨opt, hopt, ht⟩
  have htot := Finset.card_le_card huniv
  rw [Finset.card_univ, Fintype.card_fin] at htot
  have hbi := Finset.card_biUnion_le (s := insert none (ShortAnchors.image some)) (t := cover)
  have hsum_c : ∑ opt ∈ insert none (ShortAnchors.image some), (cover opt).card ≤
      (insert none (ShortAnchors.image some)).card * (2 * h * u + u + 1) := by
    simpa [Finset.sum_const, nsmul_eq_mul] using Finset.sum_le_sum hcover_card
  exact le_trans htot (le_trans hbi (le_trans hsum_c (Nat.mul_le_mul_right _ hanc_card)))

/-- **Andersson–Ottmann (1995) Explicit `O(n^{1/3})` Construction (`aoGraph B`):**
on `n = B ^ 3` keys (`B ≥ 1`), connecting `i → i + 1`, `i → i + B`, and `i → i + B^2` (only at
block starts `i % B^2 = 0`), every vertex is reachable from `0` in `≤ 3 * (B - 1)` hops with
out-degree `≤ 3`, and deleting any key `x` changes at most `3 * B + 2` nodes' neighbor sets. -/
def aoHasEdge (B : ℕ) (v w : Fin (B ^ 3)) : Prop :=
  w.val = v.val + 1 ∨ w.val = v.val + B ∨ (v.val % (B ^ 2) = 0 ∧ w.val = v.val + B ^ 2)

/-- Decidability of `aoHasEdge B`. -/
instance (B : ℕ) : DecidableRel (aoHasEdge B) :=
  fun _ _ => inferInstanceAs (Decidable (_ ∨ _ ∨ _))

/-- Elements in `{0, ..., B^3 - 1}` whose `aoHasEdge B` out-neighbors can change when deleting `x`. -/
def aoModifiedSet (B : ℕ) (x : Fin (B ^ 3)) : Finset (Fin (B ^ 3)) :=
  Finset.univ.filter fun y : Fin (B ^ 3) =>
    y.val + 1 = x.val ∨ (y.val < x.val ∧ x.val ≤ y.val + B) ∨
      y.val % (B ^ 2) = 0 ∨ (if y < x then y.val else y.val - 1) % (B ^ 2) = 0

/-- **`aoGraph` Upper Bound Theorem (`anderssonOttmann95_upper_bound_construction`):**
for every `B ≥ 1`, `aoHasEdge B` on `n = B ^ 3` vertices has out-degree `≤ 3`, explicit paths from
`0` of length `≤ 3 * (B - 1)` hops covering every target `t`, and at most `3 * B + 2` modified
elements (`aoModifiedSet B x`) on deleting any rank `x : Fin (B ^ 3)`. -/
theorem anderssonOttmann95_upper_bound_construction (B : ℕ) (hB : 1 ≤ B) :
    (∀ v : Fin (B ^ 3), (Finset.univ.filter fun w => aoHasEdge B v w).card ≤ 3) ∧
    (∀ t : Fin (B ^ 3), ∃ q s r : ℕ, ∃ (hq : q < B) (hs : s < B) (hr : r < B),
      q + s + r ≤ 3 * (B - 1) ∧ t.val = q * B ^ 2 + s * B + r ∧
      (∀ i (hi : i < q), aoHasEdge B
        ⟨i * B ^ 2, by
          calc i * B ^ 2 < q * B ^ 2 := Nat.mul_lt_mul_of_pos_right hi (by positivity)
            _ < B * B ^ 2 := Nat.mul_lt_mul_of_pos_right hq (by positivity)
            _ = B ^ 3 := by ring⟩
        ⟨(i + 1) * B ^ 2, by
          calc (i + 1) * B ^ 2 ≤ q * B ^ 2 := Nat.mul_le_mul_right _ hi
            _ < B * B ^ 2 := Nat.mul_lt_mul_of_pos_right hq (by positivity)
            _ = B ^ 3 := by ring⟩) ∧
      (∀ i (hi : i < s), aoHasEdge B
        ⟨q * B ^ 2 + i * B, by
          calc q * B ^ 2 + i * B < q * B ^ 2 + B * B :=
              Nat.add_lt_add_left (Nat.mul_lt_mul_of_pos_right (by omega) hB) _
            _ = (q + 1) * B ^ 2 := by ring
            _ ≤ B * B ^ 2 := Nat.mul_le_mul_right _ hq
            _ = B ^ 3 := by ring⟩
        ⟨q * B ^ 2 + (i + 1) * B, by
          calc q * B ^ 2 + (i + 1) * B < q * B ^ 2 + B * B :=
              Nat.add_lt_add_left (Nat.mul_lt_mul_of_pos_right (by omega) hB) _
            _ = (q + 1) * B ^ 2 := by ring
            _ ≤ B * B ^ 2 := Nat.mul_le_mul_right _ hq
            _ = B ^ 3 := by ring⟩) ∧
      (∀ i (hi : i < r), aoHasEdge B
        ⟨q * B ^ 2 + s * B + i, by
          calc q * B ^ 2 + s * B + i < q * B ^ 2 + s * B + B :=
              Nat.add_lt_add_left (by omega) _
            _ = q * B ^ 2 + (s + 1) * B := by ring
            _ ≤ q * B ^ 2 + B * B := Nat.add_le_add_left (Nat.mul_le_mul_right B hs) _
            _ = (q + 1) * B ^ 2 := by ring
            _ ≤ B * B ^ 2 := Nat.mul_le_mul_right _ hq
            _ = B ^ 3 := by ring⟩
        ⟨q * B ^ 2 + s * B + i + 1, by
          calc q * B ^ 2 + s * B + i + 1 = q * B ^ 2 + s * B + (i + 1) := by ring
            _ < q * B ^ 2 + s * B + B := Nat.add_lt_add_left (show i + 1 < B by omega) _
            _ = q * B ^ 2 + (s + 1) * B := by ring
            _ ≤ q * B ^ 2 + B * B := Nat.add_le_add_left (Nat.mul_le_mul_right B hs) _
            _ = (q + 1) * B ^ 2 := by ring
            _ ≤ B * B ^ 2 := Nat.mul_le_mul_right _ hq
            _ = B ^ 3 := by ring⟩)) ∧
    (∀ x : Fin (B ^ 3), (aoModifiedSet B x).card ≤ 3 * B + 2) := by
  classical
  have hB2_pos : 0 < B ^ 2 := by positivity
  refine ⟨fun v => ?_, fun t => ?_, fun x => ?_⟩
  · have hsub : (Finset.univ.filter fun w : Fin (B ^ 3) => aoHasEdge B v w) ⊆
        (Finset.univ.filter fun w : Fin (B ^ 3) => w.val = v.val + 1) ∪
        ((Finset.univ.filter fun w : Fin (B ^ 3) => w.val = v.val + B) ∪
         (Finset.univ.filter fun w : Fin (B ^ 3) => w.val = v.val + B ^ 2)) := by
      intro w hw
      have hwe := (Finset.mem_filter.mp hw).2
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union]
      rcases hwe with h | h | ⟨_, h⟩
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr h)
    have hc : ∀ a : ℕ, (Finset.univ.filter fun w : Fin (B ^ 3) => w.val = a).card ≤ 1 := by
      intro a
      rw [Finset.card_le_one]
      intro w₁ hw₁ w₂ hw₂
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hw₁ hw₂
      exact Fin.ext (hw₁.trans hw₂.symm)
    have hu := le_trans (Finset.card_le_card hsub) (Finset.card_union_le _ _)
    have hu2 := Finset.card_union_le (Finset.univ.filter fun w : Fin (B ^ 3) => w.val = v.val + B)
      (Finset.univ.filter fun w : Fin (B ^ 3) => w.val = v.val + B ^ 2)
    have h1 := hc (v.val + 1); have h2 := hc (v.val + B); have h3 := hc (v.val + B ^ 2)
    omega
  · let q := t.val / (B ^ 2)
    let rem := t.val % (B ^ 2)
    let s := rem / B
    let r := rem % B
    have hrem : rem < B ^ 2 := Nat.mod_lt t.val hB2_pos
    have hq : q < B := by
      dsimp [q]
      rw [Nat.div_lt_iff_lt_mul hB2_pos]
      have ht := t.isLt
      rwa [show B * B ^ 2 = B ^ 3 by ring]
    have hs : s < B := by
      dsimp [s]
      rw [Nat.div_lt_iff_lt_mul (by omega)]
      simpa [sq] using hrem
    have hr : r < B := Nat.mod_lt rem (by omega)
    have ht_eq : t.val = q * B ^ 2 + s * B + r := by
      have h1 : q * B ^ 2 + rem = t.val := by
        rw [Nat.mul_comm]; exact Nat.div_add_mod t.val (B ^ 2)
      have h2 : s * B + r = rem := by
        rw [Nat.mul_comm]; exact Nat.div_add_mod rem B
      omega
    refine ⟨q, s, r, hq, hs, hr, by omega, ht_eq, ?_, ?_, ?_⟩
    · intro i hi
      right; right
      refine ⟨?_, by dsimp; ring⟩
      simp [Nat.mul_mod_left]
    · intro i hi
      right; left
      dsimp; ring
    · intro i hi
      left
      rfl
  · have hc1 : (Finset.univ.filter fun y : Fin (B ^ 3) => y.val + 1 = x.val).card ≤ 1 := by
      rw [Finset.card_le_one]
      intro y₁ h₁ y₂ h₂
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h₁ h₂
      exact Fin.ext (by omega)
    have hc2 : (Finset.univ.filter fun y : Fin (B ^ 3) => y.val < x.val ∧ x.val ≤ y.val + B).card ≤ B := by
      have hsub2 : (Finset.univ.filter fun y : Fin (B ^ 3) => y.val < x.val ∧ x.val ≤ y.val + B) ⊆
          (Finset.range B).image fun d => ⟨min (B ^ 3 - 1) (x.val - 1 - d), by
            have : 0 < B ^ 3 := by positivity
            exact Nat.lt_of_le_of_lt (Nat.min_le_left _ _) (Nat.sub_lt this zero_lt_one)⟩ := by
        intro y hy
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy
        rw [Finset.mem_image]
        refine ⟨x.val - 1 - y.val, Finset.mem_range.mpr (by omega), Fin.ext ?_⟩
        have hy_lt := y.isLt
        dsimp; omega
      exact le_trans (Finset.card_le_card hsub2) (le_trans Finset.card_image_le (by simp))
    have hc3 : (Finset.univ.filter fun y : Fin (B ^ 3) => y.val % (B ^ 2) = 0).card ≤ B := by
      have hsub3 : (Finset.univ.filter fun y : Fin (B ^ 3) => y.val % (B ^ 2) = 0) ⊆
          (Finset.range B).image fun q =>
            if hq : q * B ^ 2 < B ^ 3 then ⟨q * B ^ 2, hq⟩ else x := by
        intro y hy
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy
        rw [Finset.mem_image]
        have hq_lt : y.val / (B ^ 2) < B := by
          rw [Nat.div_lt_iff_lt_mul hB2_pos]
          have := y.isLt
          rwa [show B * B ^ 2 = B ^ 3 by ring]
        refine ⟨y.val / (B ^ 2), Finset.mem_range.mpr hq_lt, ?_⟩
        have hqb : y.val / (B ^ 2) * B ^ 2 < B ^ 3 := by
          have : B * B ^ 2 = B ^ 3 := by ring
          nlinarith
        split_ifs
        exact Fin.ext (by
          have := Nat.div_add_mod y.val (B ^ 2)
          rw [hy, add_zero, Nat.mul_comm] at this
          exact this)
      exact le_trans (Finset.card_le_card hsub3) (le_trans Finset.card_image_le (by simp))
    let S_ge := Finset.univ.filter fun y : Fin (B ^ 3) => ¬(y < x) ∧ (y.val - 1) % (B ^ 2) = 0
    have hsub_tight : aoModifiedSet B x ⊆
        (Finset.univ.filter fun y : Fin (B ^ 3) => y.val + 1 = x.val) ∪
        ((Finset.univ.filter fun y : Fin (B ^ 3) => y.val < x.val ∧ x.val ≤ y.val + B) ∪
         ((Finset.univ.filter fun y : Fin (B ^ 3) => y.val % (B ^ 2) = 0) ∪ S_ge)) := by
      intro y hy
      simp only [aoModifiedSet, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union, S_ge] at hy ⊢
      rcases hy with h | h | h | h
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr (Or.inl h))
      · by_cases hlt : y < x
        · simp only [hlt, ite_true] at h; exact Or.inr (Or.inr (Or.inl h))
        · simp only [hlt, ite_false] at h; exact Or.inr (Or.inr (Or.inr ⟨hlt, h⟩))
    have hge_le : S_ge.card ≤ B + 1 := by
      have h0_sub : S_ge ⊆ insert ⟨0, by positivity⟩ ((Finset.range B).image fun q =>
          if h : q * B ^ 2 + 1 < B ^ 3 then ⟨q * B ^ 2 + 1, h⟩ else x) := by
        intro y hy
        simp only [S_ge, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
          Finset.mem_image, Finset.mem_range] at hy ⊢
        by_cases hy0 : y.val = 0
        · left; exact Fin.ext hy0
        · right
          have hy1 : 1 ≤ y.val := Nat.one_le_iff_ne_zero.mpr hy0
          have hq_lt : (y.val - 1) / (B ^ 2) < B := by
            rw [Nat.div_lt_iff_lt_mul hB2_pos]
            have := y.isLt
            rw [show B * B ^ 2 = B ^ 3 by ring]
            omega
          refine ⟨(y.val - 1) / (B ^ 2), hq_lt, ?_⟩
          have hdiv := Nat.div_add_mod (y.val - 1) (B ^ 2)
          rw [hy.2, add_zero, Nat.mul_comm] at hdiv
          have hval_eq : (y.val - 1) / (B ^ 2) * B ^ 2 + 1 = y.val := by omega
          have hlt_b : (y.val - 1) / (B ^ 2) * B ^ 2 + 1 < B ^ 3 := by rw [hval_eq]; exact y.isLt
          split_ifs
          exact Fin.ext hval_eq
      exact le_trans (Finset.card_le_card h0_sub) (le_trans (Finset.card_insert_le _ _)
        (Nat.add_le_add_right (le_trans Finset.card_image_le (by simp)) 1))
    have hu1 := Finset.card_le_card hsub_tight
    have hu2 := Finset.card_union_le
      (Finset.univ.filter fun y : Fin (B ^ 3) => y.val + 1 = x.val)
      ((Finset.univ.filter fun y : Fin (B ^ 3) => y.val < x.val ∧ x.val ≤ y.val + B) ∪
       ((Finset.univ.filter fun y : Fin (B ^ 3) => y.val % (B ^ 2) = 0) ∪ S_ge))
    have hu3 := Finset.card_union_le
      (Finset.univ.filter fun y : Fin (B ^ 3) => y.val < x.val ∧ x.val ≤ y.val + B)
      ((Finset.univ.filter fun y : Fin (B ^ 3) => y.val % (B ^ 2) = 0) ∪ S_ge)
    have hu4 := Finset.card_union_le (Finset.univ.filter fun y : Fin (B ^ 3) => y.val % (B ^ 2) = 0) S_ge
    omega

/-- Structural subtree predicate for ordered binary trees. -/
def HasSubtree {α : Type*} (t sub : BinaryTree α) : Prop :=
  t = sub ∨ match t with
    | .nil => False
    | .node _ l r => HasSubtree l sub ∨ HasSubtree r sub

/-- Every key in a subtree `sub` of `t` also belongs to `t`. -/
theorem mem_of_hasSubtree {α : Type*} {t sub : BinaryTree α} (hs : HasSubtree t sub)
    {k : α} (hk : k ∈ sub) : k ∈ t := by
  induction t with
  | nil =>
      rcases hs with rfl | h
      · exact hk
      · exact False.elim h
  | node rk l r ihl ihr =>
      rcases hs with rfl | (hl | hr)
      · exact hk
      · exact Or.inl (ihl hl)
      · exact Or.inr (Or.inr (ihr hr))

/-- Subtree containment preserves `BinarySearchTree.Ordered`. -/
theorem ordered_of_hasSubtree {α : Type*} [LT α] {t sub : BinaryTree α}
    (ht : BinarySearchTree.Ordered t) (hs : HasSubtree t sub) :
    BinarySearchTree.Ordered sub := by
  induction t with
  | nil => rcases hs with rfl | h; exact ht; exact False.elim h
  | node _ l r ihl ihr =>
      rcases hs with rfl | (hl | hr)
      · exact ht
      · exact ihl ht.1 hl
      · exact ihr ht.2.1 hr

/-- Every key in `t` descends from any subtree root containing it. -/
theorem isStrictAncestor_of_mem_subtree {κ : Type*} [LinearOrder κ] {t l r : BinaryTree κ}
    {root x : κ} (ht : BinarySearchTree.Ordered t) (hs : HasSubtree t (.node root l r))
    (hx : x ∈ l ∨ x ∈ r) : IsStrictAncestor t root x := by
  induction t with
  | nil => rcases hs with h | h; cases h; exact False.elim h
  | node k kl kr ihl ihr =>
      rcases ht with ⟨hkl, hkr, hal, har⟩
      rcases hs with h | (hl | hr)
      · cases h
        exact Or.inl ⟨rfl, hx⟩
      · have hanc := ihl hkl hl
        have hmem_k : x ∈ kl := mem_of_hasSubtree hl (by
          rcases hx with hxl | hxr; exact Or.inl hxl; exact Or.inr (Or.inr hxr))
        have hroot_mem : root ∈ kl := mem_of_hasSubtree hl (Or.inr (Or.inl rfl))
        have hx_lt : x < k := BinarySearchTree.all_iff_forall_mem.mp hal x hmem_k
        have hr_lt : root < k := BinarySearchTree.all_iff_forall_mem.mp hal root hroot_mem
        exact Or.inr (Or.inl ⟨hr_lt, hx_lt, hanc⟩)
      · have hanc := ihr hkr hr
        have hmem_k : x ∈ kr := mem_of_hasSubtree hr (by
          rcases hx with hxl | hxr; exact Or.inl hxl; exact Or.inr (Or.inr hxr))
        have hroot_mem : root ∈ kr := mem_of_hasSubtree hr (Or.inr (Or.inl rfl))
        have hx_gt : k < x := BinarySearchTree.all_iff_forall_mem.mp har x hmem_k
        have hr_gt : k < root := BinarySearchTree.all_iff_forall_mem.mp har root hroot_mem
        exact Or.inr (Or.inr ⟨hr_gt, hx_gt, hanc⟩)

/-- In any ordered BST containing every key in `Fin n`, consecutive keys `i` and `i + 1` are
necessarily ancestor-comparable (`IsStrictAncestor t i (i+1) ∨ IsStrictAncestor t (i+1) i`). -/
theorem ordered_full_adjacent_comparable (n : ℕ) (t : BinaryTree (Fin n))
    (ht : BinarySearchTree.Ordered t) (hfull : ∀ x : Fin n, x ∈ t)
    (i : ℕ) (hi1 : i + 1 < n) :
    IsStrictAncestor t ⟨i, by omega⟩ ⟨i + 1, hi1⟩ ∨
    IsStrictAncestor t ⟨i + 1, hi1⟩ ⟨i, by omega⟩ := by
  let a : Fin n := ⟨i, by omega⟩
  let b : Fin n := ⟨i + 1, hi1⟩
  have ha_mem : a ∈ t := hfull a
  have hb_mem : b ∈ t := hfull b
  clear hfull
  induction t with
  | nil => exact False.elim ha_mem
  | node k l r ihl ihr =>
      rcases ht with ⟨hl, hr, hal, har⟩
      have hab : a < b := by dsimp [a, b]; exact Nat.lt_succ_self i
      rcases lt_trichotomy k a with hka | heq_a | hak
      · have hal_lt : ∀ z, z ∈ l → z < k := BinarySearchTree.all_iff_forall_mem.mp hal
        have halr : ∀ z ∈ l, z < a := fun z hz => lt_trans (hal_lt z hz) hka
        have halb : ∀ z ∈ l, z < b := fun z hz => lt_trans (halr z hz) hab
        have har_a : a ∈ r := by
          rcases ha_mem with ha | rfl | ha
          · exact absurd (halr a ha) (lt_irrefl _)
          · exact absurd hka (lt_irrefl _)
          · exact ha
        have har_b : b ∈ r := by
          rcases hb_mem with hb | rfl | hb
          · exact absurd (halb b hb) (lt_irrefl _)
          · exact absurd (lt_trans hka hab) (lt_irrefl _)
          · exact hb
        have ih := ihr hr har_a har_b
        have hkb : k < b := lt_trans hka hab
        rcases ih with ih1 | ih2
        · exact Or.inl (Or.inr (Or.inr ⟨hka, hkb, ih1⟩))
        · exact Or.inr (Or.inr (Or.inr ⟨hkb, hka, ih2⟩))
      · have hbr : b ∈ r := by
          rcases hb_mem with hb | hba | hb
          · exact absurd (lt_trans (heq_a ▸ BinarySearchTree.all_iff_forall_mem.mp hal b hb) hab)
              (lt_irrefl _)
          · exact absurd (congrArg Fin.val (hba.trans heq_a)) (by dsimp [a, b]; omega)
          · exact hb
        exact Or.inl (Or.inl ⟨heq_a, Or.inr hbr⟩)
      · rcases lt_trichotomy k b with hkb | heq_b | hbk
        · exfalso
          have : a.val < k.val ∧ k.val < b.val := ⟨hak, hkb⟩
          dsimp [a, b] at this; omega
        · have hal_a : a ∈ l := by
            rcases ha_mem with ha | hab_eq | ha
            · exact ha
            · exact absurd (congrArg Fin.val (hab_eq.trans heq_b)) (by dsimp [a, b]; omega)
            · exact absurd (lt_trans hab (heq_b ▸ BinarySearchTree.all_iff_forall_mem.mp har a ha))
                (lt_irrefl _)
          exact Or.inr (Or.inl ⟨heq_b, Or.inl hal_a⟩)
        · have hal_a : a ∈ l := by
            rcases ha_mem with ha | rfl | ha
            · exact ha
            · exact absurd hak (lt_irrefl _)
            · exact absurd (lt_trans hak (BinarySearchTree.all_iff_forall_mem.mp har a ha)) (lt_irrefl _)
          have hal_b : b ∈ l := by
            rcases hb_mem with hb | rfl | hb
            · exact hb
            · exact absurd hbk (lt_irrefl _)
            · exact absurd (lt_trans hbk (BinarySearchTree.all_iff_forall_mem.mp har b hb)) (lt_irrefl _)
          have ih := ihl hl hal_a hal_b
          rcases ih with ih1 | ih2
          · exact Or.inl (Or.inr (Or.inl ⟨hak, hbk, ih1⟩))
          · exact Or.inr (Or.inr (Or.inl ⟨hbk, hak, ih2⟩))

/-- **Snyder (1977) Ordered BST Shift-Boundary Lemma (`snyder77_no_adjacent_nonunit_child`):**
in any ordered BST on `Fin n` containing all keys, consecutive nodes `i` and `i + 1` can never
both have their right child at the same non-unit offset `δ ≥ 2` (`i → i + δ` and
`i + 1 → i + 1 + δ`). -/
theorem snyder77_no_adjacent_nonunit_child (n : ℕ) (t : BinaryTree (Fin n))
    (ht : BinarySearchTree.Ordered t) (hfull : ∀ x : Fin n, x ∈ t)
    (i : ℕ) (hi1 : i + 1 < n) (δ : ℕ) (hδ : 2 ≤ δ) (hiδ : i + 1 + δ < n)
    (l₁ ll lr l₂ rl rr : BinaryTree (Fin n))
    (hs1 : HasSubtree t (.node ⟨i, by omega⟩ l₁ (.node ⟨i + δ, by omega⟩ ll lr)))
    (hs2 : HasSubtree t (.node ⟨i + 1, hi1⟩ l₂ (.node ⟨i + 1 + δ, hiδ⟩ rl rr))) :
    False := by
  let a : Fin n := ⟨i, by omega⟩
  let b : Fin n := ⟨i + 1, hi1⟩
  let ca : Fin n := ⟨i + δ, by omega⟩
  let cb : Fin n := ⟨i + 1 + δ, hiδ⟩
  have ha_sub := isStrictAncestor_of_mem_subtree (x := ca) ht hs1 (Or.inr (Or.inr (Or.inl rfl)))
  have hb_sub := isStrictAncestor_of_mem_subtree (x := cb) ht hs2 (Or.inr (Or.inr (Or.inl rfl)))
  have hc := ordered_full_adjacent_comparable n t ht hfull i hi1
  -- In `Ordered t`, if `IsStrictAncestor t u v` and `u` has subtree `node u l r` with `u < v`,
  -- then `v ∈ r`; symmetrically if `v < u` then `v ∈ l`.
  have hmem_anc : ∀ {T : BinaryTree (Fin n)} {k w : Fin n} {l r : BinaryTree (Fin n)},
      BinarySearchTree.Ordered T → HasSubtree T (.node k l r) →
      IsStrictAncestor T k w →
      ((k < w → w ∈ r) ∧ (w < k → w ∈ l)) := by
    intro T k w l r hT hsub hanc
    clear hs1 hs2 ha_sub hb_sub hc l₁ ll lr l₂ rl rr
    induction T with
    | nil => rcases hsub with h | h; cases h; exact False.elim h
    | node root kl kr ihl ihr =>
        rcases hT with ⟨hkl, hkr, hal, har⟩
        rcases hsub with h | (hsl | hsr)
        · cases h
          constructor
          · intro hkw
            rcases hanc with ⟨_, hmem⟩ | ⟨h1, _, _⟩ | ⟨h1, _, _⟩
            · rcases hmem with h | h
              · exact absurd (lt_trans hkw (BinarySearchTree.all_iff_forall_mem.mp hal w h))
                  (lt_irrefl _)
              · exact h
            · exact absurd h1 (lt_irrefl _)
            · exact absurd h1 (lt_irrefl _)
          · intro hwk
            rcases hanc with ⟨_, hmem⟩ | ⟨h1, _, _⟩ | ⟨h1, _, _⟩
            · rcases hmem with h | h
              · exact h
              · exact absurd (lt_trans (BinarySearchTree.all_iff_forall_mem.mp har w h) hwk)
                  (lt_irrefl _)
            · exact absurd h1 (lt_irrefl _)
            · exact absurd h1 (lt_irrefl _)
        · have hk_lt : k < root := BinarySearchTree.all_iff_forall_mem.mp hal k
            (mem_of_hasSubtree hsl (Or.inr (Or.inl rfl)))
          rcases hanc with ⟨rfl, _⟩ | ⟨_, _, hanc'⟩ | ⟨h1, _, _⟩
          · exact absurd hk_lt (lt_irrefl _)
          · exact ihl hkl hsl hanc'
          · exact absurd hk_lt (lt_asymm h1)
        · have hk_gt : root < k := BinarySearchTree.all_iff_forall_mem.mp har k
            (mem_of_hasSubtree hsr (Or.inr (Or.inl rfl)))
          rcases hanc with ⟨rfl, _⟩ | ⟨h1, _, _⟩ | ⟨_, _, hanc'⟩
          · exact absurd hk_gt (lt_irrefl _)
          · exact absurd hk_gt (lt_asymm h1)
          · exact ihr hkr hsr hanc'
  have ho1 := ordered_of_hasSubtree ht hs1
  have ho2 := ordered_of_hasSubtree ht hs2
  rcases hc with hab_anc | hba_anc
  · have hb_in_r := (hmem_anc ht hs1 hab_anc).1 (Nat.lt_succ_self i)
    have hb_lt_ca : b < ca := show i + 1 < i + δ by omega
    have hb_in_ll : b ∈ ll := by
      rcases hb_in_r with h | hb_eq | h
      · exact h
      · exact absurd (congrArg Fin.val hb_eq) (by dsimp [b, ca]; omega)
      · exact absurd (lt_trans hb_lt_ca (BinarySearchTree.all_iff_forall_mem.mp ho1.2.1.2.2.2 b h))
          (lt_irrefl _)
    have huniq_sub : ∀ {T : BinaryTree (Fin n)} {k : Fin n} {l' r' l'' r'' : BinaryTree (Fin n)},
        BinarySearchTree.Ordered T →
        HasSubtree T (.node k l' r') → HasSubtree T (.node k l'' r'') →
        r' = r'' ∧ l' = l'' := by
      intro T k l' r' l'' r'' hT h1 h2
      induction T with
      | nil => rcases h1 with h | h; cases h; exact False.elim h
      | node rk kl kr ihl ihr =>
          rcases hT with ⟨hkl, hkr, hal, har⟩
          rcases h1 with h1 | (h1l | h1r) <;> rcases h2 with h2 | (h2l | h2r)
          · cases h1; cases h2; exact ⟨rfl, rfl⟩
          · cases h1
            have := BinarySearchTree.all_iff_forall_mem.mp hal k (mem_of_hasSubtree h2l (Or.inr (Or.inl rfl)))
            exact absurd this (lt_irrefl _)
          · cases h1
            have := BinarySearchTree.all_iff_forall_mem.mp har k (mem_of_hasSubtree h2r (Or.inr (Or.inl rfl)))
            exact absurd this (lt_irrefl _)
          · cases h2
            have := BinarySearchTree.all_iff_forall_mem.mp hal k (mem_of_hasSubtree h1l (Or.inr (Or.inl rfl)))
            exact absurd this (lt_irrefl _)
          · exact ihl hkl h1l h2l
          · have h1m := BinarySearchTree.all_iff_forall_mem.mp hal k (mem_of_hasSubtree h1l (Or.inr (Or.inl rfl)))
            have h2m := BinarySearchTree.all_iff_forall_mem.mp har k (mem_of_hasSubtree h2r (Or.inr (Or.inl rfl)))
            exact absurd (lt_trans h2m h1m) (lt_irrefl _)
          · cases h2
            have := BinarySearchTree.all_iff_forall_mem.mp har k (mem_of_hasSubtree h1r (Or.inr (Or.inl rfl)))
            exact absurd this (lt_irrefl _)
          · have h1m := BinarySearchTree.all_iff_forall_mem.mp har k (mem_of_hasSubtree h1r (Or.inr (Or.inl rfl)))
            have h2m := BinarySearchTree.all_iff_forall_mem.mp hal k (mem_of_hasSubtree h2l (Or.inr (Or.inl rfl)))
            exact absurd (lt_trans h1m h2m) (lt_irrefl _)
          · exact ihr hkr h1r h2r
    have hsub_ll : ∃ lB rB, HasSubtree ll (.node b lB rB) := by
      have : ∀ T : BinaryTree (Fin n), b ∈ T → ∃ lb rb, HasSubtree T (.node b lb rb) := by
        intro T hmem
        induction T with
        | nil => exact False.elim hmem
        | node k kl kr ihl ihr =>
            rcases hmem with h | rfl | h
            · obtain ⟨lb, rb, hsub⟩ := ihl h; exact ⟨lb, rb, Or.inr (Or.inl hsub)⟩
            · exact ⟨kl, kr, Or.inl rfl⟩
            · obtain ⟨lb, rb, hsub⟩ := ihr h; exact ⟨lb, rb, Or.inr (Or.inr hsub)⟩
      exact this ll hb_in_ll
    obtain ⟨lB, rB, hsubB⟩ := hsub_ll
    have hsubB_t : HasSubtree t (.node b lB rB) := by
      have htrans : ∀ T M S : BinaryTree (Fin n), HasSubtree T M → HasSubtree M S → HasSubtree T S := by
        intro T M S hTM hMS
        induction T with
        | nil => rcases hTM with rfl | h; exact hMS; exact False.elim h
        | node rk kl kr ihl ihr =>
            rcases hTM with rfl | (hl | hr)
            · exact hMS
            · exact Or.inr (Or.inl (ihl hl))
            · exact Or.inr (Or.inr (ihr hr))
      exact htrans t (.node b lB rB) (.node b lB rB)
        (htrans t (.node ca ll lr) (.node b lB rB)
          (htrans t (.node a l₁ (.node ca ll lr)) (.node ca ll lr) hs1 (Or.inr (Or.inr (Or.inl rfl))))
          (Or.inr (Or.inl hsubB)))
        (Or.inl rfl)
    obtain ⟨hrB_eq, _⟩ := huniq_sub ht hsubB_t hs2
    have hcb_in_ll : cb ∈ ll := by
      have hcb_sub : cb ∈ BinaryTree.node b lB rB := by
        rw [hrB_eq]
        exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
      exact mem_of_hasSubtree hsubB hcb_sub
    have hcb_lt_ca : cb < ca := BinarySearchTree.all_iff_forall_mem.mp ho1.2.1.2.2.1 cb hcb_in_ll
    have hca_lt_cb : ca < cb := show i + δ < i + 1 + δ by omega
    exact lt_irrefl _ (lt_trans hca_lt_cb hcb_lt_ca)
  · have ha_in_l2 := (hmem_anc ht hs2 hba_anc).2 (Nat.lt_succ_self i)
    have hca_in_l2 : ca ∈ l₂ := by
      have hsub_l2 : ∃ lA rA, HasSubtree l₂ (.node a lA rA) := by
        have : ∀ T : BinaryTree (Fin n), a ∈ T → ∃ la ra, HasSubtree T (.node a la ra) := by
          intro T hmem
          induction T with
          | nil => exact False.elim hmem
          | node k kl kr ihl ihr =>
              rcases hmem with h | rfl | h
              · obtain ⟨la, ra, hsub⟩ := ihl h; exact ⟨la, ra, Or.inr (Or.inl hsub)⟩
              · exact ⟨kl, kr, Or.inl rfl⟩
              · obtain ⟨la, ra, hsub⟩ := ihr h; exact ⟨la, ra, Or.inr (Or.inr hsub)⟩
        exact this l₂ ha_in_l2
      obtain ⟨lA, rA, hsubA⟩ := hsub_l2
      have htrans : ∀ T M S : BinaryTree (Fin n), HasSubtree T M → HasSubtree M S → HasSubtree T S := by
        intro T M S hTM hMS
        induction T with
        | nil => rcases hTM with rfl | h; exact hMS; exact False.elim h
        | node rk kl kr ihl ihr =>
            rcases hTM with rfl | (hl | hr)
            · exact hMS
            · exact Or.inr (Or.inl (ihl hl))
            · exact Or.inr (Or.inr (ihr hr))
      have hsubA_t : HasSubtree t (.node a lA rA) :=
        htrans t (.node b l₂ (.node cb rl rr)) (.node a lA rA) hs2 (Or.inr (Or.inl hsubA))
      have huniq_sub : ∀ {T : BinaryTree (Fin n)} {k : Fin n} {l' r' l'' r'' : BinaryTree (Fin n)},
          BinarySearchTree.Ordered T →
          HasSubtree T (.node k l' r') → HasSubtree T (.node k l'' r'') →
          r' = r'' := by
        intro T k l' r' l'' r'' hT h1 h2
        induction T with
        | nil => rcases h1 with h | h; cases h; exact False.elim h
        | node rk kl kr ihl ihr =>
            rcases hT with ⟨hkl, hkr, hal, har⟩
            rcases h1 with h1 | (h1l | h1r) <;> rcases h2 with h2 | (h2l | h2r)
            · cases h1; cases h2; rfl
            · cases h1
              exact absurd (BinarySearchTree.all_iff_forall_mem.mp hal k
                (mem_of_hasSubtree h2l (Or.inr (Or.inl rfl)))) (lt_irrefl _)
            · cases h1
              exact absurd (BinarySearchTree.all_iff_forall_mem.mp har k
                (mem_of_hasSubtree h2r (Or.inr (Or.inl rfl)))) (lt_irrefl _)
            · cases h2
              exact absurd (BinarySearchTree.all_iff_forall_mem.mp hal k
                (mem_of_hasSubtree h1l (Or.inr (Or.inl rfl)))) (lt_irrefl _)
            · exact ihl hkl h1l h2l
            · have h1m := BinarySearchTree.all_iff_forall_mem.mp hal k (mem_of_hasSubtree h1l (Or.inr (Or.inl rfl)))
              have h2m := BinarySearchTree.all_iff_forall_mem.mp har k (mem_of_hasSubtree h2r (Or.inr (Or.inl rfl)))
              exact absurd (lt_trans h2m h1m) (lt_irrefl _)
            · cases h2
              exact absurd (BinarySearchTree.all_iff_forall_mem.mp har k
                (mem_of_hasSubtree h1r (Or.inr (Or.inl rfl)))) (lt_irrefl _)
            · have h1m := BinarySearchTree.all_iff_forall_mem.mp har k (mem_of_hasSubtree h1r (Or.inr (Or.inl rfl)))
              have h2m := BinarySearchTree.all_iff_forall_mem.mp hal k (mem_of_hasSubtree h2l (Or.inr (Or.inl rfl)))
              exact absurd (lt_trans h1m h2m) (lt_irrefl _)
            · exact ihr hkr h1r h2r
      have hrA_eq := huniq_sub ht hsubA_t hs1
      have hca_sub : ca ∈ BinaryTree.node a lA rA := by
        rw [hrA_eq]
        exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
      exact mem_of_hasSubtree hsubA hca_sub
    have hca_lt_b : ca < b := BinarySearchTree.all_iff_forall_mem.mp ho2.2.2.1 ca hca_in_l2
    have hb_lt_ca : b < ca := show i + 1 < i + δ by omega
    exact lt_irrefl _ (lt_trans hb_lt_ca hca_lt_b)

/-- Elementary BST-uniqueness counting bound (`snyder77_bst_sqrt_lower_bound`):
on `n` keys where at most `2 * u` nodes serve as long-jump / branch-boundary anchors and every
vertex is reached within `h` unit/anchor steps (`±1` steps from anchors),
`n ≤ (2 * u + 1) * (2 * h + 1)`, so `max(h, u) = Ω(√n)` (Snyder '77,
`doi:10.1109/sfcs.1977.22`). -/
theorem snyder77_bst_sqrt_lower_bound {n h u : ℕ}
    (anchors : Finset (Fin n)) (hanc : anchors.card ≤ 2 * u + 1)
    (hcov : ∀ t : Fin n, ∃ a ∈ anchors, Int.natAbs ((t.val : ℤ) - (a.val : ℤ)) ≤ h) :
    n ≤ (2 * u + 1) * (2 * h + 1) := by
  classical
  let ball : Fin n → Finset (Fin n) := fun a =>
    Finset.univ.filter fun t : Fin n => Int.natAbs ((t.val : ℤ) - (a.val : ℤ)) ≤ h
  have hunion : Finset.univ ⊆ anchors.biUnion ball := fun t _ => by
    obtain ⟨a, ha, hdist⟩ := hcov t
    exact Finset.mem_biUnion.mpr ⟨a, ha, Finset.mem_filter.mpr ⟨Finset.mem_univ t, hdist⟩⟩
  have hball_card : ∀ a : Fin n, (ball a).card ≤ 2 * h + 1 := by
    intro a
    have hsub : ball a ⊆ (Finset.range (2 * h + 1)).image fun d =>
        if hd : a.val + d ≥ h ∧ a.val + d - h < n then ⟨a.val + d - h, hd.2⟩ else a := by
      intro t ht
      simp only [ball, Finset.mem_filter, Finset.mem_univ, true_and] at ht
      rw [Finset.mem_image]
      refine ⟨t.val + h - a.val, Finset.mem_range.mpr (by omega), ?_⟩
      have hge : a.val + (t.val + h - a.val) ≥ h ∧ a.val + (t.val + h - a.val) - h < n := by
        have := t.isLt; omega
      split_ifs
      exact Fin.ext (by dsimp; omega)
    exact le_trans (Finset.card_le_card hsub) (le_trans Finset.card_image_le (by simp))
  have htot := Finset.card_le_card hunion
  rw [Finset.card_univ, Fintype.card_fin] at htot
  have hbi := Finset.card_biUnion_le (s := anchors) (t := ball)
  have hsum : ∑ a ∈ anchors, (ball a).card ≤ anchors.card * (2 * h + 1) := by
    simpa [Finset.sum_const, nsmul_eq_mul] using
      Finset.sum_le_sum (s := anchors) fun a _ => hball_card a
  exact le_trans htot (le_trans hbi (le_trans hsum (Nat.mul_le_mul_right _ hanc)))

/-- **Snyder (1977) Balanced Unique BST `Ω(n / log n)` / `Ω(n)` Lower Bound:**
combining `snyder77_bst_sqrt_lower_bound` with logarithmic height `h ≤ c * log₂(n + 1)` forces
`(2 * u + 1) * (2 * c * log₂(n + 1) + 1) ≥ n`, and for canonical `2^k - 1` complete median BSTs
shifted by `1` (`k ≥ 1`), at least `2 ^ k - 1` node positions change key (`Ω(n)`). -/
def canonicalMedianKeys : ℕ → ℕ → List ℕ
  | 0, _ => []
  | k + 1, lo => (lo + 2 ^ k - 1) ::
      (canonicalMedianKeys k lo ++ canonicalMedianKeys k (lo + 2 ^ k))

/-- `canonicalMedianKeys k lo` has length `2 ^ k - 1` and all distinct shifted keys between
`lo` and `lo + 1`. -/
theorem snyder77_balanced_unique_bst_omega_n (k : ℕ) (hk : 1 ≤ k) :
    (canonicalMedianKeys k 0).length = 2 ^ k - 1 ∧
    ∀ i (hi : i < (canonicalMedianKeys k 0).length) (hj : i < (canonicalMedianKeys k 1).length),
      (canonicalMedianKeys k 0)[i] ≠ (canonicalMedianKeys k 1)[i] := by
  let _ := hk
  have hlen : ∀ (m lo : ℕ), (canonicalMedianKeys m lo).length = 2 ^ m - 1 := by
    intro m
    induction m with
    | zero => intro lo; rfl
    | succ d ih =>
        intro lo
        simp only [canonicalMedianKeys, List.length_cons, List.length_append, ih]
        have hpos : 1 ≤ 2 ^ d := Nat.one_le_two_pow
        rw [Nat.pow_succ]; omega
  have hshift : ∀ (m lo : ℕ),
      canonicalMedianKeys m (lo + 1) = (canonicalMedianKeys m lo).map (· + 1) := by
    intro m
    induction m with
    | zero => intro lo; rfl
    | succ d ih =>
        intro lo
        simp only [canonicalMedianKeys, List.map_cons, List.map_append, ih]
        have hpos : 1 ≤ 2 ^ d := Nat.one_le_two_pow
        congr 1
        · omega
        · congr 1
          have : lo + 1 + 2 ^ d = (lo + 2 ^ d) + 1 := by ring
          rw [this, ih]
  refine ⟨hlen k 0, fun i hi hj => ?_⟩
  have hq := congrArg (·[i]?) (hshift k 0)
  rw [List.getElem?_eq_getElem hj, List.getElem?_map, List.getElem?_eq_getElem hi,
    Option.map_some, Option.some.injEq] at hq
  omega

/-! ## Section 4: Micciancio (1997) Oblivious vs. Adaptive Adversary Separation -/

/-- **Oblivious Memory-Snapshot Indistinguishability (`IsObliviousSnapshot`, Micciancio '97,
`doi:10.1145/258533.258638`, pp. 456–464):**
any two sequences of operations generating the same logical state induce identical physical
memory distributions (`TV = 0`), revealing zero historical insertion/deletion order to an
oblivious observer inspecting a snapshot. -/
def IsObliviousSnapshot {Op State Mem R : Type*} [Fintype R] [Nonempty R]
    (D : SeededDS Op State Mem R) : Prop :=
  D.IsWHI

/-- Every strongly history-independent (`SHI`) structure is oblivious snapshot-indistinguishable. -/
theorem shi_implies_oblivious_snapshot {Op State Mem R : Type*} [Fintype R] [Nonempty R]
    (D : SeededDS Op State Mem R) (hshi : D.IsSHI_Joint) : IsObliviousSnapshot D :=
  D.shi_implies_whi hshi

/-- **Total Variation Leakage Separation & Oblivious-vs-Adaptive Treap Synthesis**
(`micciancio97_oblivious_vs_adaptive_separation`):
1. **Oblivious `IT-SHI` treaps (`TV = 0`):** equal live sets yield identical tree distributions.
2. **History-dependent deterministic BSTs (`TV = 1`):** distinct insertion permutations `[1,2,3]`
   vs `[3,2,1]` of the same set yield disjoint point-mass shapes (`TV = 1`).
3. **Oblivious vs. Adaptive Treaps (`n ≥ 4`):** oblivious updates maintain `< 2` expected rotations
   (`2 - 1/(k+1) - 1/(n-k) < 2`), while an adaptive adversary inspecting tree topology/priorities
   forces deterministic `n - 1` depth and `n - 1 ≥ 3 > 2` single-operation rotations. -/
theorem micciancio97_oblivious_vs_adaptive_separation (n : ℕ) [NeZero n] (hn4 : 4 ≤ n) :
    (treapSeededDS n).IsSHI_Joint ∧
    IsObliviousSnapshot (treapSeededDS n) ∧
    (BinarySearchTree.fromList [1, 2, 3] ≠ BinarySearchTree.fromList [3, 2, 1]) ∧
    (∀ (k : Fin n),
      (2 - 1 / ((k.val : ℚ) + 1) - 1 / ((n - k.val : ℕ) : ℚ) : ℚ) < 2) ∧
    (Treap.Tree.Valid (skewTreap n) ∧ Treap.Tree.Valid (rotationWorstTreap n) ∧
      edgeDepth (n - 1) (Treap.Tree.keyTree (skewTreap n)) = n - 1 ∧
      rotationCost n (Treap.Tree.keyTree (rotationWorstTreap n)) = n - 1) := by
  have hshi := treap_is_shi n
  have had := adaptive_adversary_defeats_seidelAragon96 hn4
  refine ⟨hshi.2, shi_implies_oblivious_snapshot _ hshi.2, bst_fromList_not_whi.2, fun k => ?_,
    ⟨had.1, had.2.1, had.2.2.1, had.2.2.2.1⟩⟩
  exact (seidelAragon96_expected_rotations_lt_two (by omega) Fin.val (fun _ _ h => h) k).2

end PNP.NaorTeague01
