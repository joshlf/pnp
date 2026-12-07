/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.Rack78VectorAddSysCore
import PNP.Rack78CoveringInductionCore
import Mathlib.Data.Fin.Basic
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Nat.Log
import Mathlib.Data.Nat.Size
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Rackoff (1978) `EXPSPACE` Decision Procedures for VAS Coverability and Boundedness

This module completes the complexity-theoretic heart of Charles Rackoff, *The covering and
boundedness problems for vector addition systems*, *Theoretical Computer Science* 6(2):223–231
(1978), `doi:10.1016/0304-3975(78)90036-1`:

1. **Computable Bounded-Box Savitch Reachability Engine (`savitchReach`, `savitchReach_iff`):**
   enumerates all bounded-box markings `BoxConfig k B := Fin k → Fin (B + 1)` computably via
   `enumBoxConfigs`, defines computable single-step adjacency `vasBoxEdge`, and implements
   Savitch's recursive midpoint-splitting reachability checker `savitchReach` with exact graph-walk
   equivalence and explicit stack-frame bit accounting `savitchStackBits`.
2. **Flagship Theorem 1 — VAS Coverability is in `EXPSPACE` (`rack78_coverability_in_expspace`):**
   combines `rack78_cover_short_path_bound` with `savitchReach` into a computable deterministic
   decider `vasCoverSavitch` satisfying `vasCoverSavitch Wlist v₀ t = true ↔ Covers Wlist.toFinset v₀ t`,
   running in `nondetCoverSpaceBits ≤ 6 * (k + 1) * 2 ^ (4 * k * log₂ (k + 2)) * (size (V₀ + R + M + 2) + 1)`
   nondeterministic bits and `coverSpaceBits ≤ 48 * k * 2 ^ (8 * k * log₂ (k + 2)) * (size (V₀ + R + M + 2) + 1) ^ 2`
   deterministic Savitch bits (`EXPSPACE` in dimension `k` and binary input size).
3. **Flagship Theorem 2 — VAS Boundedness is in `EXPSPACE` (`rack78_boundedness_in_expspace`):**
   combines `rack78_unbounded_short_witness` with `savitchReach` into a computable deterministic
   decider `vasBoundedSavitch` satisfying `vasBoundedSavitch Wlist v₀ = true ↔ IsBounded Wlist.toFinset v₀`,
   running in
   `nondetBoundSpaceBits ≤ 12 * (k + 1) * 2 ^ (8 * (k + 1) * log₂ (k + 2)) * (size (V₀ + R + k + 2) + 1)`
   nondeterministic bits and
   `boundSpaceBits ≤ 96 * k * 2 ^ (16 * (k + 1) * log₂ (k + 2)) * (size (V₀ + R + k + 2) + 1) ^ 2`
   deterministic Savitch bits.
4. **Flagship Theorem 3 — Exponential Shortest-Path Separation & Concrete Petri-Net Witnesses
   (`rack78_self_covering_pump_separation`):**
   constructs an explicit `2k`-dimensional unit-step binary-counter VAS (`binaryCounterW k`,
   `R ≤ 1`, `M ≤ 1`) that is bounded and covers its all-ones target while every valid covering path
   has exact length `≥ 2 ^ k - 1`, together with concrete 2D token-conserving (bounded) and
   self-covering pump (unbounded) Petri-net witnesses.

## Honest Scope Notes

- **Computational model:** `vasCoverSavitch` and `vasBoundedSavitch` are total computable
  deterministic Savitch algorithms with explicit stack-frame bit-space accounting (`coverSpaceBits`,
  `boundSpaceBits`) and nondeterministic register-space accounting (`nondetCoverSpaceBits`,
  `nondetBoundSpaceBits`). Compiling these functional Savitch algorithms into single-tape Turing
  machine transition tables is the standard unformalized step.
- **Companion lower bounds & reachability:** Lipton's (1976) `2^{Ω(√n)}`-space lower bound for VAS
  coverability and Mayr (1981) / Czerwiński–Orlikowski (2021) Ackermann-completeness of exact VAS
  reachability are distinct results outside Rackoff's (1978) `EXPSPACE` upper bounds.
-/

namespace PNP.Rack78EXPSPACEComplexityTheorem

open PNP.Rack78VectorAddSysCore
open PNP.Rack78CoveringInductionCore

/-! ## Section 1: Computable Bounded-Box Configuration Space & Savitch Engine -/

/-- Bounded-box VAS configuration: a `k`-dimensional vector whose coordinates lie in `{0, ..., B}`. -/
abbrev BoxConfig (k B : ℕ) := Fin k → Fin (B + 1)

/-- Embed a bounded-box configuration into `NatVec k`. -/
def boxToNatVec {k B : ℕ} (c : BoxConfig k B) : NatVec k :=
  fun j => (c j).val

/-- Embed a `NatVec k` bounded by `B` into `BoxConfig k B`. -/
def natVecToBox {k B : ℕ} (v : NatVec k) (hv : ∀ j, v j ≤ B) : BoxConfig k B :=
  fun j => ⟨v j, Nat.lt_succ_of_le (hv j)⟩

/-- Recovering `boxToNatVec` after `natVecToBox` is the identity. -/
@[simp] theorem boxToNatVec_natVecToBox {k B : ℕ} (v : NatVec k) (hv : ∀ j, v j ≤ B) :
    boxToNatVec (natVecToBox v hv) = v := by
  funext j; rfl

/-- `boxToNatVec` is injective. -/
theorem boxToNatVec_injective {k B : ℕ} : Function.Injective (boxToNatVec (k := k) (B := B)) := by
  intro u v huv
  funext j
  exact Fin.ext (congrFun huv j)

/-- Computable complete enumeration of all bounded-box configurations `BoxConfig k B`. -/
def enumBoxConfigs : (k B : ℕ) → List (BoxConfig k B)
  | 0, _ => [Fin.elim0]
  | k + 1, B =>
      (List.finRange (B + 1)).flatMap fun x =>
        (enumBoxConfigs k B).map fun f => Fin.cons x f

/-- Completeness of `enumBoxConfigs`: every `c : BoxConfig k B` belongs to `enumBoxConfigs k B`. -/
theorem mem_enumBoxConfigs {k B : ℕ} (c : BoxConfig k B) : c ∈ enumBoxConfigs k B := by
  induction k with
  | zero =>
      simp only [enumBoxConfigs, List.mem_singleton]
      funext j
      exact Fin.elim0 j
  | succ k ih =>
      simp only [enumBoxConfigs, List.mem_flatMap, List.mem_map]
      refine ⟨c 0, List.mem_finRange _, fun i => c i.succ, ih _, ?_⟩
      funext j
      exact Fin.cases rfl (fun _ => rfl) j

/-- Computable single-transition check `u + w = v` inside `BoxConfig k B`. -/
def vasBoxStepOk {k B : ℕ} (u : BoxConfig k B) (w : IntVec k) (v : BoxConfig k B) : Bool :=
  (List.finRange k).all fun j => decide (((u j).val : ℤ) + w j = ((v j).val : ℤ))

/-- `vasBoxStepOk u w v = true` iff `∀ j, (boxToNatVec v j : ℤ) = (boxToNatVec u j : ℤ) + w j`. -/
theorem vasBoxStepOk_iff {k B : ℕ} (u : BoxConfig k B) (w : IntVec k) (v : BoxConfig k B) :
    vasBoxStepOk u w v = true ↔
      ∀ j : Fin k, (boxToNatVec v j : ℤ) = (boxToNatVec u j : ℤ) + w j := by
  simp only [vasBoxStepOk, List.all_eq_true, List.mem_finRange, decide_eq_true_eq, true_imp_iff,
    boxToNatVec]
  exact ⟨fun h j => (h j).symm, fun h j => (h j).symm⟩

/-- Computable adjacency relation on `BoxConfig k B` induced by a transition list `Wlist`. -/
def vasBoxEdge {k B : ℕ} (Wlist : List (IntVec k)) (u v : BoxConfig k B) : Bool :=
  Wlist.any fun w => vasBoxStepOk u w v

/-- `vasBoxEdge Wlist u v = true` iff some transition `w ∈ Wlist.toFinset` steps `u` to `v`. -/
theorem vasBoxEdge_iff {k B : ℕ} (Wlist : List (IntVec k)) (u v : BoxConfig k B) :
    vasBoxEdge Wlist u v = true ↔
      ∃ w : IntVec k, ValidStep Wlist.toFinset (boxToNatVec u) w (boxToNatVec v) := by
  simp only [vasBoxEdge, List.any_eq_true, ValidStep, List.mem_toFinset, vasBoxStepOk_iff]

/-- Graph walk of exact length `n` in a Boolean-edge directed graph. -/
inductive BoxWalk {α : Type*} (edge : α → α → Bool) : ℕ → α → α → Prop
  -- Zero-length reflexive walk.
  | zero (u : α) : BoxWalk edge 0 u u
  -- One directed edge followed by a walk of length `n`.
  | step {n : ℕ} {u w v : α} : edge u w = true → BoxWalk edge n w v → BoxWalk edge (n + 1) u v

/-- Concatenation of graph walks adds lengths. -/
theorem boxWalk_trans {α : Type*} {edge : α → α → Bool} {m n : ℕ} {u w v : α}
    (h1 : BoxWalk edge m u w) (h2 : BoxWalk edge n w v) : BoxWalk edge (m + n) u v := by
  induction h1 with
  | zero _ => simpa using h2
  | step he _ ih =>
      rw [Nat.succ_add]
      exact BoxWalk.step he (ih h2)

/-- Splitting a graph walk of length `a + b` at intermediate step `a`. -/
theorem boxWalk_split_at {α : Type*} {edge : α → α → Bool} :
    ∀ {a b : ℕ} {u v : α}, BoxWalk edge (a + b) u v →
      ∃ w : α, BoxWalk edge a u w ∧ BoxWalk edge b w v
  | 0, _, u, _, h => ⟨u, BoxWalk.zero u, by simpa using h⟩
  | a + 1, b, u, v, h => by
      rw [Nat.succ_add] at h
      cases h with
      | step he hrest =>
          obtain ⟨w, hw1, hw2⟩ := boxWalk_split_at hrest
          exact ⟨w, BoxWalk.step he hw1, hw2⟩

/-- Computable Savitch recursive midpoint-splitting reachability checker of depth `d`
(checks existence of a walk of length `≤ 2 ^ d`). -/
def savitchReach {α : Type*} [DecidableEq α] (enum : List α) (edge : α → α → Bool) :
    ℕ → α → α → Bool
  | 0, u, v => decide (u = v) || edge u v
  | d + 1, u, v =>
      enum.any fun mid => savitchReach enum edge d u mid && savitchReach enum edge d mid v

/-- Exact correctness of `savitchReach`: `savitchReach enum edge d u v = true` iff there exists
a `BoxWalk` from `u` to `v` of length `≤ 2 ^ d`. -/
theorem savitchReach_iff {α : Type*} [DecidableEq α] {enum : List α}
    (henum : ∀ x : α, x ∈ enum) (edge : α → α → Bool) :
    ∀ (d : ℕ) (u v : α),
      savitchReach enum edge d u v = true ↔ ∃ m ≤ 2 ^ d, BoxWalk edge m u v
  | 0, u, v => by
      simp only [savitchReach, Bool.or_eq_true, decide_eq_true_eq, pow_zero]
      constructor
      · rintro (rfl | he)
        · exact ⟨0, Nat.zero_le 1, BoxWalk.zero u⟩
        · exact ⟨1, le_refl 1, BoxWalk.step he (BoxWalk.zero v)⟩
      · rintro ⟨m, hm, hw⟩
        cases hw with
        | zero _ => exact Or.inl rfl
        | step he hw' =>
            cases hw' with
            | zero _ => exact Or.inr he
            | step _ _ => omega
  | d + 1, u, v => by
      simp only [savitchReach, List.any_eq_true, Bool.and_eq_true]
      constructor
      · rintro ⟨mid, _, h1, h2⟩
        obtain ⟨m₁, hm₁, hw₁⟩ := (savitchReach_iff henum edge d u mid).mp h1
        obtain ⟨m₂, hm₂, hw₂⟩ := (savitchReach_iff henum edge d mid v).mp h2
        refine ⟨m₁ + m₂, ?_, boxWalk_trans hw₁ hw₂⟩
        rw [Nat.pow_succ]; omega
      · rintro ⟨m, hm, hw⟩
        by_cases hle : m ≤ 2 ^ d
        · refine ⟨v, henum v, (savitchReach_iff henum edge d u v).mpr ⟨m, hle, hw⟩,
            (savitchReach_iff henum edge d v v).mpr ⟨0, Nat.zero_le _, BoxWalk.zero v⟩⟩
        · have hgt : 2 ^ d < m := Nat.lt_of_not_ge hle
          have hsum : m = 2 ^ d + (m - 2 ^ d) := by omega
          obtain ⟨mid, hw₁, hw₂⟩ := boxWalk_split_at (hsum ▸ hw)
          have hm₂ : m - 2 ^ d ≤ 2 ^ d := by rw [Nat.pow_succ] at hm; omega
          exact ⟨mid, henum mid,
            (savitchReach_iff henum edge d u mid).mpr ⟨2 ^ d, le_refl _, hw₁⟩,
            (savitchReach_iff henum edge d mid v).mpr ⟨m - 2 ^ d, hm₂, hw₂⟩⟩

/-- Bit-size of one bounded-box configuration `BoxConfig k B`: `k` binary integers of width
`Nat.size B + 1`. -/
def boxConfigBits (k B : ℕ) : ℕ :=
  k * (Nat.size B + 1)

/-- Explicit deterministic stack-frame bit accounting for `savitchReach` at recursion depth `d`:
`d + 1` active frames, each storing three `BoxConfig k B` vectors `(u, v, mid)`. -/
def savitchStackBits (k B d : ℕ) : ℕ :=
  (d + 1) * (3 * boxConfigBits k B)

/-- Every `BoxWalk (vasBoxEdge Wlist) m u v` lifts to a `ValidFrom Wlist.toFinset` path of
length `m` from `boxToNatVec u` to `boxToNatVec v`. -/
theorem boxWalk_to_validFrom {k B : ℕ} (Wlist : List (IntVec k)) :
    ∀ {m : ℕ} {u v : BoxConfig k B}, BoxWalk (vasBoxEdge Wlist) m u v →
      ∃ p : List (IntVec k), p.length = m ∧ ValidFrom Wlist.toFinset (boxToNatVec u) p ∧
        execInt (toIntVec (boxToNatVec u)) p = toIntVec (boxToNatVec v)
  | 0, u, _, BoxWalk.zero _ => ⟨[], rfl, trivial, rfl⟩
  | _ + 1, u, v, @BoxWalk.step _ _ _ _ mid _ he hrest => by
      obtain ⟨w, hwW, hstep⟩ := (vasBoxEdge_iff Wlist u mid).mp he
      obtain ⟨p, hplen, hpval, hpend⟩ := boxWalk_to_validFrom Wlist hrest
      refine ⟨w :: p, by simp [hplen], ⟨hwW, boxToNatVec mid, hstep, hpval⟩, ?_⟩
      have h1 : vecAdd (toIntVec (boxToNatVec u)) w = toIntVec (boxToNatVec mid) := by
        funext j
        exact (hstep j).symm
      rw [execInt_cons, h1, hpend]

/-- Every `ValidFrom Wlist.toFinset v₀ p` path whose intermediate states stay `≤ B` projects to
a `BoxWalk (vasBoxEdge Wlist)` of length `p.length`. -/
theorem validFrom_to_boxWalk {k B : ℕ} (Wlist : List (IntVec k)) :
    ∀ (p : List (IntVec k)) (v₀ : NatVec k) (hv₀ : ∀ j, v₀ j ≤ B),
      ValidFrom Wlist.toFinset v₀ p →
      (∀ r ≤ p.length, ∀ j : Fin k, execInt (toIntVec v₀) (p.take r) j ≤ (B : ℤ)) →
      ∃ v_end : BoxConfig k B,
        toIntVec (boxToNatVec v_end) = execInt (toIntVec v₀) p ∧
        BoxWalk (vasBoxEdge Wlist) p.length (natVecToBox v₀ hv₀) v_end
  | [], v₀, hv₀, _, _ => ⟨natVecToBox v₀ hv₀, by simp, BoxWalk.zero _⟩
  | w :: p, v₀, hv₀, hval, hbd => by
      obtain ⟨hwW, v₁, hstep, hpval⟩ := hval
      have hv₁_eq : toIntVec v₁ = vecAdd (toIntVec v₀) w := by
        funext j; exact hstep j
      have hv₁_le : ∀ j, v₁ j ≤ B := by
        intro j
        have h1 := hbd 1 (Nat.succ_le_succ (Nat.zero_le _)) j
        simp only [List.take_succ_cons, List.take_zero, execInt_cons, execInt_nil] at h1
        have h2 := congrFun hv₁_eq j
        exact Int.ofNat_le.mp (by rw [← toIntVec_apply, h2]; exact h1)
      have hpbd : ∀ r ≤ p.length, ∀ j : Fin k, execInt (toIntVec v₁) (p.take r) j ≤ (B : ℤ) := by
        intro r hr j
        have h1 := hbd (r + 1) (Nat.succ_le_succ hr) j
        simp only [List.take_succ_cons, execInt_cons] at h1
        rwa [hv₁_eq]
      obtain ⟨v_end, hvend, hwalk⟩ := validFrom_to_boxWalk Wlist p v₁ hv₁_le hpval hpbd
      have hedge : vasBoxEdge Wlist (natVecToBox v₀ hv₀) (natVecToBox v₁ hv₁_le) = true := by
        rw [vasBoxEdge_iff]
        refine ⟨w, hwW, ?_⟩
        simpa [boxToNatVec_natVecToBox] using hstep
      refine ⟨v_end, ?_, BoxWalk.step hedge hwalk⟩
      rw [execInt_cons, ← hv₁_eq, hvend]

/-- Computable maximum absolute transition entry over a transition list `Wlist`. -/
def listMaxStep {k : ℕ} (Wlist : List (IntVec k)) : ℕ :=
  Wlist.foldl (fun acc w => max acc ((List.finRange k).foldl (fun a j => max a (w j).natAbs) 0)) 0

/-- Helper: `List.foldl max` equals `Finset.sup` on a finite list. -/
private theorem foldl_max_eq_sup {α : Type*} [DecidableEq α] (f : α → ℕ) :
    ∀ (l : List α) (a : ℕ),
      l.foldl (fun acc x => max acc (f x)) a = max a (l.toFinset.sup f)
  | [], a => by simp
  | x :: xs, a => by
      simp only [List.foldl_cons, List.toFinset_cons, Finset.sup_insert, foldl_max_eq_sup f xs]
      exact max_assoc a (f x) (xs.toFinset.sup f)

/-- `listMaxStep Wlist` coincides exactly with `maxStep Wlist.toFinset`. -/
theorem listMaxStep_eq_maxStep {k : ℕ} (Wlist : List (IntVec k)) :
    listMaxStep Wlist = maxStep Wlist.toFinset := by
  have hvec : ∀ w : IntVec k,
      (List.finRange k).foldl (fun a j => max a (w j).natAbs) 0 = vecAbsMax w := by
    intro w
    rw [foldl_max_eq_sup (fun j => (w j).natAbs) (List.finRange k) 0, Nat.zero_max]
    have hfin : (List.finRange k).toFinset = Finset.univ := by
      ext j; simp
    rw [hfin]; rfl
  have hfold : ∀ (l : List (IntVec k)) (a : ℕ),
      l.foldl (fun acc w => max acc ((List.finRange k).foldl (fun b j => max b (w j).natAbs) 0)) a =
        l.foldl (fun acc w => max acc (vecAbsMax w)) a := by
    intro l
    induction l with
    | nil => intro a; rfl
    | cons w ws ih =>
        intro a
        simp only [List.foldl_cons, hvec w]
        exact ih _
  dsimp only [listMaxStep]
  rw [hfold, foldl_max_eq_sup vecAbsMax Wlist 0, Nat.zero_max]
  rfl

/-- Computable maximum coordinate of a `NatVec k`. -/
def listMaxEntry {k : ℕ} (v : NatVec k) : ℕ :=
  (List.finRange k).foldl (fun a j => max a (v j)) 0

/-- `listMaxEntry v` coincides exactly with `maxEntry v`. -/
theorem listMaxEntry_eq_maxEntry {k : ℕ} (v : NatVec k) :
    listMaxEntry v = maxEntry v := by
  dsimp only [listMaxEntry]
  rw [foldl_max_eq_sup v (List.finRange k) 0, Nat.zero_max]
  have hfin : (List.finRange k).toFinset = Finset.univ := by
    ext j; simp
  rw [hfin]; rfl

/-- Elementary binary-length bound for powers: `Nat.size (a ^ b) ≤ b * Nat.size a + 1`. -/
private theorem size_pow_le_aux (a b : ℕ) : Nat.size (a ^ b) ≤ b * Nat.size a + 1 := by
  cases b with
  | zero => simp
  | succ b =>
      refine le_trans (Nat.size_le.mpr ?_) (Nat.le_succ _)
      calc a ^ (b + 1) < (2 ^ Nat.size a) ^ (b + 1) :=
            Nat.pow_lt_pow_left (Nat.lt_size_self a) (Nat.succ_ne_zero b)
        _ = 2 ^ ((b + 1) * Nat.size a) := by rw [← Nat.pow_mul, Nat.mul_comm]

/-- Any prefix of a valid path of length `≤ L` from `v₀` stays bounded by `maxEntry v₀ + R * L`. -/
private theorem validFrom_prefix_coord_le {k : ℕ} {W : Finset (IntVec k)} {R L : ℕ}
    (hR : maxStep W ≤ R) {v₀ : NatVec k} {p : List (IntVec k)}
    (hval : ValidFrom W v₀ p) (hlen : p.length ≤ L) :
    ∀ r ≤ p.length, ∀ j : Fin k,
      execInt (toIntVec v₀) (p.take r) j ≤ ((maxEntry v₀ + R * L : ℕ) : ℤ) := by
  intro r hr j
  have hvalS := (validOn_univ_iff_validFrom v₀ p).mpr hval
  have hmem_take : ∀ w ∈ p.take r, w ∈ W := fun w hw =>
    mem_W_of_validOn hvalS (List.mem_of_mem_take hw)
  have hup := (execInt_step_bounds hR (toIntVec v₀) hmem_take j).2
  have hv₀_le : (v₀ j : ℤ) ≤ (maxEntry v₀ : ℤ) := Int.ofNat_le.mpr (le_maxEntry v₀ j)
  have htk_le : ((p.take r).length : ℤ) ≤ (L : ℤ) := by
    have h1 : (p.take r).length ≤ p.length := by rw [List.length_take]; exact Nat.min_le_right _ _
    exact Int.ofNat_le.mpr (le_trans h1 hlen)
  have hmul : (R : ℤ) * ((p.take r).length : ℤ) ≤ (R : ℤ) * (L : ℤ) :=
    mul_le_mul_of_nonneg_left htk_le (Int.natCast_nonneg R)
  simp only [toIntVec_apply] at hup
  push_cast
  linarith

/-! ## Section 2: Flagship Theorem 1 — VAS Coverability in `EXPSPACE` -/

/-- Computable Rackoff step-length bound for coverability of `t` in `(Wlist, v₀)`. -/
def coverStepBound {k : ℕ} (Wlist : List (IntVec k)) (t : NatVec k) : ℕ :=
  rackoffBound (max 1 (listMaxStep Wlist)) (listMaxEntry t) k

/-- Computable Rackoff coordinate bound along short covering paths. -/
def coverCoordBound {k : ℕ} (Wlist : List (IntVec k)) (v₀ t : NatVec k) : ℕ :=
  listMaxEntry v₀ + max 1 (listMaxStep Wlist) * coverStepBound Wlist t

/-- Computable Savitch recursion depth `Nat.size (coverStepBound Wlist t)`. -/
def coverSavitchDepth {k : ℕ} (Wlist : List (IntVec k)) (t : NatVec k) : ℕ :=
  Nat.size (coverStepBound Wlist t)

/-- Computable deterministic Savitch decider for VAS coverability (`Covers Wlist.toFinset v₀ t`). -/
def vasCoverSavitch {k : ℕ} (Wlist : List (IntVec k)) (v₀ t : NatVec k) : Bool :=
  let B := coverCoordBound Wlist v₀ t
  let d := coverSavitchDepth Wlist t
  let enum := enumBoxConfigs k B
  let u₀ : BoxConfig k B := natVecToBox v₀ (fun j => by
    have h1 : v₀ j ≤ listMaxEntry v₀ := by rw [listMaxEntry_eq_maxEntry]; exact le_maxEntry v₀ j
    exact le_trans h1 (Nat.le_add_right _ _))
  enum.any fun u =>
    (List.finRange k).all (fun j => decide (t j ≤ (u j).val)) &&
      savitchReach enum (vasBoxEdge Wlist) d u₀ u

/-- Deterministic Savitch work-tape bit count of `vasCoverSavitch`. -/
def coverSpaceBits {k : ℕ} (Wlist : List (IntVec k)) (v₀ t : NatVec k) : ℕ :=
  savitchStackBits k (coverCoordBound Wlist v₀ t) (coverSavitchDepth Wlist t)

/-- Nondeterministic counter-register bit count for Rackoff's coverability search (one bounded-box
configuration plus one binary step counter up to `coverStepBound`). -/
def nondetCoverSpaceBits {k : ℕ} (Wlist : List (IntVec k)) (v₀ t : NatVec k) : ℕ :=
  boxConfigBits k (coverCoordBound Wlist v₀ t) + coverSavitchDepth Wlist t + 1

/-- Exact correctness of `vasCoverSavitch`: `vasCoverSavitch Wlist v₀ t = true` iff
`Covers Wlist.toFinset v₀ t`. -/
theorem vasCoverSavitch_iff {k : ℕ} (Wlist : List (IntVec k)) (v₀ t : NatVec k) :
    vasCoverSavitch Wlist v₀ t = true ↔ Covers Wlist.toFinset v₀ t := by
  dsimp only [vasCoverSavitch]
  simp only [List.any_eq_true, Bool.and_eq_true, List.all_eq_true, List.mem_finRange,
    decide_eq_true_eq, true_imp_iff]
  constructor
  · rintro ⟨u, _, hcov_u, hreach⟩
    obtain ⟨m, _, hwalk⟩ :=
      (savitchReach_iff (mem_enumBoxConfigs (k := k) (B := coverCoordBound Wlist v₀ t))
        (vasBoxEdge Wlist) (coverSavitchDepth Wlist t) _ u).mp hreach
    obtain ⟨p, _, hpval, hpend⟩ := boxWalk_to_validFrom Wlist hwalk
    rw [boxToNatVec_natVecToBox] at hpval hpend
    refine ⟨boxToNatVec u, ⟨p, hpval, hpend.symm⟩, fun j => hcov_u j⟩
  · intro hcov
    obtain ⟨p, hplen, _, _, hpval, hpcov⟩ :=
      (rack78_cover_short_path_bound Wlist.toFinset v₀ t).mp hcov
    have hL_eq : rackoffBound (max 1 (maxStep Wlist.toFinset)) (maxEntry t) k =
        coverStepBound Wlist t := by
      simp only [coverStepBound, listMaxStep_eq_maxStep, listMaxEntry_eq_maxEntry]
    have hplen' : p.length ≤ coverStepBound Wlist t := hL_eq ▸ hplen
    have hB_eq : maxEntry v₀ + max 1 (maxStep Wlist.toFinset) * coverStepBound Wlist t =
        coverCoordBound Wlist v₀ t := by
      simp only [coverCoordBound, listMaxEntry_eq_maxEntry, listMaxStep_eq_maxStep]
    have hbd_p : ∀ r ≤ p.length, ∀ j : Fin k,
        execInt (toIntVec v₀) (p.take r) j ≤ (coverCoordBound Wlist v₀ t : ℤ) := by
      rw [← hB_eq]
      exact validFrom_prefix_coord_le (le_max_right 1 _) hpval hplen'
    have hv₀_le : ∀ j, v₀ j ≤ coverCoordBound Wlist v₀ t := fun j => by
      have h1 : v₀ j ≤ listMaxEntry v₀ := by rw [listMaxEntry_eq_maxEntry]; exact le_maxEntry v₀ j
      exact le_trans h1 (Nat.le_add_right _ _)
    obtain ⟨v_end, hvend, hwalk⟩ := validFrom_to_boxWalk Wlist p v₀ hv₀_le hpval hbd_p
    refine ⟨v_end, mem_enumBoxConfigs v_end, fun j => ?_, ?_⟩
    · have hc := hpcov j (Finset.mem_univ j)
      have he := congrFun hvend j
      simp only [toIntVec_apply, boxToNatVec] at hc he
      exact Int.ofNat_le.mp (he ▸ hc)
    · rw [savitchReach_iff (mem_enumBoxConfigs (k := k) (B := coverCoordBound Wlist v₀ t))]
      refine ⟨p.length, ?_, hwalk⟩
      exact le_trans hplen' (le_of_lt (Nat.lt_size_self (coverStepBound Wlist t)))

/-- **Flagship Theorem 1 (`rack78_coverability_in_expspace`):**
For every `k`-dimensional VAS `(Wlist, v₀)` (`1 ≤ k`) and target `t` with parameters
`R = max 1 (maxStep Wlist.toFinset)`, `M = maxEntry t`, `V₀ = maxEntry v₀`:
1. The computable deterministic Savitch decider `vasCoverSavitch Wlist v₀ t` decides
   `Covers Wlist.toFinset v₀ t` exactly;
2. The nondeterministic counter-register space `nondetCoverSpaceBits` is bounded by
   `6 * (k + 1) * 2 ^ (4 * k * log₂ (k + 2)) * (Nat.size (V₀ + R + M + 2) + 1)`;
3. The deterministic Savitch work-tape space `coverSpaceBits` is bounded by
   `48 * k * 2 ^ (8 * k * log₂ (k + 2)) * (Nat.size (V₀ + R + M + 2) + 1) ^ 2` (`EXPSPACE`). -/
theorem rack78_coverability_in_expspace {k : ℕ} (hk : 1 ≤ k) (Wlist : List (IntVec k))
    (v₀ t : NatVec k) :
    let R := max 1 (maxStep Wlist.toFinset)
    let M := maxEntry t
    let V₀ := maxEntry v₀
    let E := 2 ^ (4 * k * Nat.log 2 (k + 2))
    let S := Nat.size (V₀ + R + M + 2) + 1
    (vasCoverSavitch Wlist v₀ t = true ↔ Covers Wlist.toFinset v₀ t) ∧
    nondetCoverSpaceBits Wlist v₀ t ≤ 6 * (k + 1) * E * S ∧
    coverSpaceBits Wlist v₀ t ≤ 48 * k * (E ^ 2) * (S ^ 2) := by
  intro R M V₀ E S
  have hiff := vasCoverSavitch_iff Wlist v₀ t
  have hE1 : 1 ≤ E := Nat.one_le_pow _ _ (by omega)
  have hS1 : 1 ≤ S := by omega
  have hA_le : R + M + 2 ≤ V₀ + R + M + 2 := by omega
  have hL_le : coverStepBound Wlist t ≤ (V₀ + R + M + 2) ^ E := by
    have h1 : coverStepBound Wlist t = rackoffBound R M k := by
      simp only [coverStepBound, R, M, listMaxStep_eq_maxStep, listMaxEntry_eq_maxEntry]
    rw [h1]
    exact le_trans (rackoffBound_le_doubly_exp R M k) (Nat.pow_le_pow_left hA_le E)
  have hB_le : coverCoordBound Wlist v₀ t ≤ (V₀ + R + M + 2) ^ (E + 2) := by
    have h1 : coverCoordBound Wlist v₀ t = V₀ + R * coverStepBound Wlist t := by
      simp only [coverCoordBound, V₀, R, listMaxEntry_eq_maxEntry, listMaxStep_eq_maxStep]
    rw [h1]
    have hbase : 2 ≤ V₀ + R + M + 2 := by omega
    have hpow1 : 1 ≤ (V₀ + R + M + 2) ^ E := Nat.one_le_pow _ _ (by omega)
    calc V₀ + R * coverStepBound Wlist t
        ≤ V₀ * (V₀ + R + M + 2) ^ E + R * (V₀ + R + M + 2) ^ E :=
          Nat.add_le_add (Nat.le_mul_of_pos_right V₀ hpow1) (Nat.mul_le_mul_left R hL_le)
      _ = (V₀ + R) * (V₀ + R + M + 2) ^ E := by ring
      _ ≤ (V₀ + R + M + 2) * (V₀ + R + M + 2) ^ E := Nat.mul_le_mul_right _ (by omega)
      _ = (V₀ + R + M + 2) ^ (E + 1) := by rw [Nat.pow_succ']
      _ ≤ (V₀ + R + M + 2) ^ (E + 2) := Nat.pow_le_pow_right (by omega) (by omega)
  have hszL : coverSavitchDepth Wlist t ≤ E * S := by
    calc coverSavitchDepth Wlist t
        = Nat.size (coverStepBound Wlist t) := rfl
      _ ≤ Nat.size ((V₀ + R + M + 2) ^ E) := Nat.size_le_size hL_le
      _ ≤ E * Nat.size (V₀ + R + M + 2) + 1 := size_pow_le_aux _ _
      _ ≤ E * S := by
          have : E * S = E * Nat.size (V₀ + R + M + 2) + E := by dsimp only [S]; ring
          omega
  have hszB : Nat.size (coverCoordBound Wlist v₀ t) + 1 ≤ 4 * E * S := by
    have h1 : Nat.size (coverCoordBound Wlist v₀ t) ≤ (E + 2) * Nat.size (V₀ + R + M + 2) + 1 :=
      le_trans (Nat.size_le_size hB_le) (size_pow_le_aux _ _)
    have h2 : (E + 2) * Nat.size (V₀ + R + M + 2) + 2 ≤ (E + 2) * S := by
      have : (E + 2) * S = (E + 2) * Nat.size (V₀ + R + M + 2) + (E + 2) := by
        dsimp only [S]; ring
      omega
    have h3 : (E + 2) * S ≤ 4 * E * S := Nat.mul_le_mul_right S (by omega)
    omega
  have hnd : nondetCoverSpaceBits Wlist v₀ t ≤ 6 * (k + 1) * E * S := by
    dsimp only [nondetCoverSpaceBits, boxConfigBits]
    have h1 : k * (Nat.size (coverCoordBound Wlist v₀ t) + 1) ≤ k * (4 * E * S) :=
      Nat.mul_le_mul_left k hszB
    have h2 : coverSavitchDepth Wlist t + 1 ≤ 2 * E * S := by
      have : 1 ≤ E * S := Nat.mul_pos hE1 hS1
      nlinarith
    have h3 : k * (4 * E * S) + 2 * E * S ≤ 6 * (k + 1) * E * S := by
      nlinarith
    omega
  have hdet : coverSpaceBits Wlist v₀ t ≤ 48 * k * (E ^ 2) * (S ^ 2) := by
    dsimp only [coverSpaceBits, savitchStackBits, boxConfigBits]
    have hd1 : coverSavitchDepth Wlist t + 1 ≤ 2 * E * S := by
      have : 1 ≤ E * S := Nat.mul_pos hE1 hS1
      nlinarith
    have hb1 : 3 * (k * (Nat.size (coverCoordBound Wlist v₀ t) + 1)) ≤ 12 * k * E * S := by
      calc 3 * (k * (Nat.size (coverCoordBound Wlist v₀ t) + 1))
          ≤ 3 * (k * (4 * E * S)) := Nat.mul_le_mul_left 3 (Nat.mul_le_mul_left k hszB)
        _ = 12 * k * E * S := by ring
    calc (coverSavitchDepth Wlist t + 1) * (3 * (k * (Nat.size (coverCoordBound Wlist v₀ t) + 1)))
        ≤ (2 * E * S) * (12 * k * E * S) := Nat.mul_le_mul hd1 hb1
      _ = 24 * (k * (E ^ 2) * (S ^ 2)) := by ring
      _ ≤ 48 * (k * (E ^ 2) * (S ^ 2)) := Nat.mul_le_mul_right _ (by omega)
      _ = 48 * k * (E ^ 2) * (S ^ 2) := by ring
  exact ⟨hiff, hnd, hdet⟩

/-! ## Section 3: Flagship Theorem 2 — VAS Boundedness in `EXPSPACE` -/

/-- Computable Rackoff self-covering witness length bound for VAS boundedness. -/
def boundStepBound {k : ℕ} (Wlist : List (IntVec k)) : ℕ :=
  rackoffSelfCoverBound k (max 1 (listMaxStep Wlist)) k

/-- Computable Rackoff coordinate bound along short self-covering witnesses. -/
def boundCoordBound {k : ℕ} (Wlist : List (IntVec k)) (v₀ : NatVec k) : ℕ :=
  listMaxEntry v₀ + max 1 (listMaxStep Wlist) * boundStepBound Wlist

/-- Computable Savitch recursion depth `Nat.size (boundStepBound Wlist)`. -/
def boundSavitchDepth {k : ℕ} (Wlist : List (IntVec k)) : ℕ :=
  Nat.size (boundStepBound Wlist)

/-- Computable deterministic Savitch decider for VAS unboundedness (`¬ IsBounded Wlist.toFinset v₀`). -/
def vasUnboundedSavitch {k : ℕ} (Wlist : List (IntVec k)) (v₀ : NatVec k) : Bool :=
  if k = 0 then false
  else
    let B := boundCoordBound Wlist v₀
    let d := boundSavitchDepth Wlist
    let enum := enumBoxConfigs k B
    let edge := vasBoxEdge Wlist
    let u₀ : BoxConfig k B := natVecToBox v₀ (fun j => by
      have h1 : v₀ j ≤ listMaxEntry v₀ := by rw [listMaxEntry_eq_maxEntry]; exact le_maxEntry v₀ j
      exact le_trans h1 (Nat.le_add_right _ _))
    enum.any fun u =>
      savitchReach enum edge d u₀ u &&
        enum.any fun u₁ =>
          edge u u₁ &&
            enum.any fun u' =>
              (List.finRange k).all (fun j => decide ((u j).val ≤ (u' j).val)) &&
              (List.finRange k).any (fun j => decide ((u j).val < (u' j).val)) &&
              savitchReach enum edge d u₁ u'

/-- Computable deterministic Savitch decider for VAS boundedness (`IsBounded Wlist.toFinset v₀`). -/
def vasBoundedSavitch {k : ℕ} (Wlist : List (IntVec k)) (v₀ : NatVec k) : Bool :=
  !vasUnboundedSavitch Wlist v₀

/-- Deterministic Savitch work-tape bit count of `vasBoundedSavitch` (3 outer loop configurations
`(u, u₁, u')` plus the Savitch recursion stack). -/
def boundSpaceBits {k : ℕ} (Wlist : List (IntVec k)) (v₀ : NatVec k) : ℕ :=
  3 * boxConfigBits k (boundCoordBound Wlist v₀) +
    savitchStackBits k (boundCoordBound Wlist v₀) (boundSavitchDepth Wlist)

/-- Nondeterministic register bit count for Rackoff's boundedness search (storing `u`, the current
configuration, and the step counter up to `boundStepBound`). -/
def nondetBoundSpaceBits {k : ℕ} (Wlist : List (IntVec k)) (v₀ : NatVec k) : ℕ :=
  2 * boxConfigBits k (boundCoordBound Wlist v₀) + boundSavitchDepth Wlist + 1

/-- Exact correctness of `vasUnboundedSavitch`: `vasUnboundedSavitch Wlist v₀ = true` iff
`¬ IsBounded Wlist.toFinset v₀`. -/
theorem vasUnboundedSavitch_iff {k : ℕ} (Wlist : List (IntVec k)) (v₀ : NatVec k) :
    vasUnboundedSavitch Wlist v₀ = true ↔ ¬ IsBounded Wlist.toFinset v₀ := by
  by_cases hk0 : k = 0
  · subst hk0
    simp only [vasUnboundedSavitch, ↓reduceIte, Bool.false_eq_true, false_iff, not_not]
    exact Set.toFinite (Reachable Wlist.toFinset v₀)
  · have hk1 : 1 ≤ k := Nat.pos_of_ne_zero hk0
    simp only [vasUnboundedSavitch, hk0, ↓reduceIte, List.any_eq_true, Bool.and_eq_true,
      List.all_eq_true, List.mem_finRange, decide_eq_true_eq, true_imp_iff]
    constructor
    · rintro ⟨u, _, hreach1, u₁, _, hedge, u', _, ⟨⟨hle, j_pos, _, hjlt⟩, hreach2⟩⟩
      obtain ⟨m₁, _, hwalk1⟩ :=
        (savitchReach_iff (mem_enumBoxConfigs (k := k) (B := boundCoordBound Wlist v₀))
          (vasBoxEdge Wlist) (boundSavitchDepth Wlist) _ u).mp hreach1
      obtain ⟨m₂, _, hwalk2⟩ :=
        (savitchReach_iff (mem_enumBoxConfigs (k := k) (B := boundCoordBound Wlist v₀))
          (vasBoxEdge Wlist) (boundSavitchDepth Wlist) u₁ u').mp hreach2
      obtain ⟨p₁, _, hp₁val, hp₁end⟩ := boxWalk_to_validFrom Wlist hwalk1
      rw [boxToNatVec_natVecToBox] at hp₁val hp₁end
      obtain ⟨w, hwW, hstep⟩ := (vasBoxEdge_iff Wlist u u₁).mp hedge
      obtain ⟨p₂', _, hp₂'val, hp₂'end⟩ := boxWalk_to_validFrom Wlist hwalk2
      have hp₂val : ValidFrom Wlist.toFinset (boxToNatVec u) (w :: p₂') :=
        ⟨hwW, boxToNatVec u₁, hstep, hp₂'val⟩
      have hv12 : ValidFrom Wlist.toFinset v₀ (p₁ ++ w :: p₂') :=
        validFrom_append_iff.mpr ⟨boxToNatVec u, hp₁val, hp₁end.symm, hp₂val⟩
      have hend2 : execInt (toIntVec v₀) (p₁ ++ w :: p₂') = toIntVec (boxToNatVec u') := by
        rw [execInt_append, hp₁end, execInt_cons]
        have hwu : vecAdd (toIntVec (boxToNatVec u)) w = toIntVec (boxToNatVec u₁) := by
          funext j; exact (hstep j).symm
        rw [hwu, hp₂'end]
      rw [unbounded_iff_exists_self_covering]
      refine ⟨p₁, w :: p₂', List.cons_ne_nil _ _, hv12, ?_⟩
      rw [hp₁end, hend2]
      exact ⟨fun j => Int.ofNat_le.mpr (hle j), j_pos, Int.ofNat_lt.mpr hjlt⟩
    · intro hunb
      obtain ⟨p₁, p₂, hp₂_ne, hlen, _, hv₁₂, hlt⟩ :=
        (rack78_unbounded_short_witness hk1 Wlist.toFinset v₀).mp hunb
      have hL_eq : rackoffSelfCoverBound k (max 1 (maxStep Wlist.toFinset)) k =
          boundStepBound Wlist := by
        simp only [boundStepBound, listMaxStep_eq_maxStep]
      have hlen' : (p₁ ++ p₂).length ≤ boundStepBound Wlist := by
        rw [List.length_append]; exact hL_eq ▸ hlen
      have hB_eq : maxEntry v₀ + max 1 (maxStep Wlist.toFinset) * boundStepBound Wlist =
          boundCoordBound Wlist v₀ := by
        simp only [boundCoordBound, listMaxEntry_eq_maxEntry, listMaxStep_eq_maxStep]
      have hbd_all : ∀ r ≤ (p₁ ++ p₂).length, ∀ j : Fin k,
          execInt (toIntVec v₀) ((p₁ ++ p₂).take r) j ≤ (boundCoordBound Wlist v₀ : ℤ) := by
        rw [← hB_eq]
        exact validFrom_prefix_coord_le (le_max_right 1 _) hv₁₂ hlen'
      obtain ⟨v_mid, hp₁val, hvmid_eq, hp₂val⟩ := validFrom_append_iff.mp hv₁₂
      have hv₀_le : ∀ j, v₀ j ≤ boundCoordBound Wlist v₀ := fun j => by
        have h1 : v₀ j ≤ listMaxEntry v₀ := by rw [listMaxEntry_eq_maxEntry]; exact le_maxEntry v₀ j
        exact le_trans h1 (Nat.le_add_right _ _)
      have hbd₁ : ∀ r ≤ p₁.length, ∀ j : Fin k,
          execInt (toIntVec v₀) (p₁.take r) j ≤ (boundCoordBound Wlist v₀ : ℤ) := by
        intro r hr j
        have h1 := hbd_all r (by rw [List.length_append]; omega) j
        rwa [List.take_append_of_le_length hr] at h1
      obtain ⟨u, hu_eq, hwalk1⟩ := validFrom_to_boxWalk Wlist p₁ v₀ hv₀_le hp₁val hbd₁
      have hu_vmid : boxToNatVec u = v_mid := toIntVec_injective (hu_eq.trans hvmid_eq.symm)
      cases hp₂ : p₂ with
      | nil => exact absurd hp₂ hp₂_ne
      | cons w p₂' =>
          subst hp₂
          obtain ⟨hwW, v₁, hstep, hp₂'val⟩ := hp₂val
          have hv₁_eq : toIntVec v₁ = vecAdd (toIntVec v_mid) w := by
            funext j; exact hstep j
          have hbd₂_shift : ∀ r ≤ (w :: p₂').length, ∀ j : Fin k,
              execInt (toIntVec v_mid) ((w :: p₂').take r) j ≤ (boundCoordBound Wlist v₀ : ℤ) := by
            intro r hr j
            have h1 := hbd_all (p₁.length + r) (by rw [List.length_append]; omega) j
            have htk : (p₁ ++ w :: p₂').take (p₁.length + r) = p₁ ++ (w :: p₂').take r := by
              rw [List.take_append, List.take_of_length_le (Nat.le_add_right _ _)]
              simp
            rw [htk, execInt_append, ← hvmid_eq] at h1
            exact h1
          have hv₁_le : ∀ j, v₁ j ≤ boundCoordBound Wlist v₀ := fun j => by
            have h1 := hbd₂_shift 1 (Nat.succ_le_succ (Nat.zero_le _)) j
            simp only [List.take_succ_cons, List.take_zero, execInt_cons, execInt_nil] at h1
            exact Int.ofNat_le.mp (by rw [← toIntVec_apply, hv₁_eq]; exact h1)
          have hbd₂' : ∀ r ≤ p₂'.length, ∀ j : Fin k,
              execInt (toIntVec v₁) (p₂'.take r) j ≤ (boundCoordBound Wlist v₀ : ℤ) := by
            intro r hr j
            have h1 := hbd₂_shift (r + 1) (Nat.succ_le_succ hr) j
            simp only [List.take_succ_cons, execInt_cons] at h1
            rwa [hv₁_eq]
          obtain ⟨u', hu'_eq, hwalk2⟩ := validFrom_to_boxWalk Wlist p₂' v₁ hv₁_le hp₂'val hbd₂'
          have hedge : vasBoxEdge Wlist u (natVecToBox v₁ hv₁_le) = true := by
            rw [vasBoxEdge_iff]
            refine ⟨w, hwW, ?_⟩
            simpa [hu_vmid, boxToNatVec_natVecToBox] using hstep
          have hend_u' : execInt (toIntVec v₀) (p₁ ++ w :: p₂') = toIntVec (boxToNatVec u') := by
            rw [execInt_append, ← hvmid_eq, execInt_cons, ← hv₁_eq, hu'_eq]
          rw [← hu_eq, hend_u'] at hlt
          obtain ⟨hle_int, j_pos, hjlt_int⟩ := hlt
          refine ⟨u, mem_enumBoxConfigs u, ?_, natVecToBox v₁ hv₁_le, mem_enumBoxConfigs _, hedge,
            u', mem_enumBoxConfigs u', ⟨⟨fun j => Int.ofNat_le.mp (hle_int j),
              j_pos, trivial, Int.ofNat_lt.mp hjlt_int⟩, ?_⟩⟩
          · rw [savitchReach_iff (mem_enumBoxConfigs (k := k) (B := boundCoordBound Wlist v₀))]
            refine ⟨p₁.length, ?_, hwalk1⟩
            have hp₁_le : p₁.length ≤ boundStepBound Wlist := by
              rw [List.length_append] at hlen'; omega
            exact le_trans hp₁_le (le_of_lt (Nat.lt_size_self (boundStepBound Wlist)))
          · rw [savitchReach_iff (mem_enumBoxConfigs (k := k) (B := boundCoordBound Wlist v₀))]
            refine ⟨p₂'.length, ?_, hwalk2⟩
            have hp₂'_le : p₂'.length ≤ boundStepBound Wlist := by
              rw [List.length_append, List.length_cons] at hlen'; omega
            exact le_trans hp₂'_le (le_of_lt (Nat.lt_size_self (boundStepBound Wlist)))

/-- Exact correctness of `vasBoundedSavitch`: `vasBoundedSavitch Wlist v₀ = true` iff
`IsBounded Wlist.toFinset v₀`. -/
theorem vasBoundedSavitch_iff {k : ℕ} (Wlist : List (IntVec k)) (v₀ : NatVec k) :
    vasBoundedSavitch Wlist v₀ = true ↔ IsBounded Wlist.toFinset v₀ := by
  simp only [vasBoundedSavitch, Bool.not_eq_true', Bool.eq_false_iff,
    ne_eq, vasUnboundedSavitch_iff, not_not]

/-- **Flagship Theorem 2 (`rack78_boundedness_in_expspace`):**
For every `k`-dimensional VAS `(Wlist, v₀)` (`1 ≤ k`) with parameters
`R = max 1 (maxStep Wlist.toFinset)`, `V₀ = maxEntry v₀`:
1. The computable deterministic Savitch decider `vasBoundedSavitch Wlist v₀` decides
   `IsBounded Wlist.toFinset v₀` exactly;
2. The nondeterministic register space `nondetBoundSpaceBits` is bounded by
   `12 * (k + 1) * 2 ^ (8 * (k + 1) * log₂ (k + 2)) * (Nat.size (V₀ + R + k + 2) + 1)`;
3. The deterministic Savitch work-tape space `boundSpaceBits` is bounded by
   `96 * k * 2 ^ (16 * (k + 1) * log₂ (k + 2)) * (Nat.size (V₀ + R + k + 2) + 1) ^ 2` (`EXPSPACE`). -/
theorem rack78_boundedness_in_expspace {k : ℕ} (hk : 1 ≤ k) (Wlist : List (IntVec k))
    (v₀ : NatVec k) :
    let R := max 1 (maxStep Wlist.toFinset)
    let V₀ := maxEntry v₀
    let E := 2 ^ (8 * (k + 1) * Nat.log 2 (k + 2))
    let S := Nat.size (V₀ + R + k + 2) + 1
    (vasBoundedSavitch Wlist v₀ = true ↔ IsBounded Wlist.toFinset v₀) ∧
    nondetBoundSpaceBits Wlist v₀ ≤ 12 * (k + 1) * E * S ∧
    boundSpaceBits Wlist v₀ ≤ 96 * k * (E ^ 2) * (S ^ 2) := by
  intro R V₀ E S
  have hiff := vasBoundedSavitch_iff Wlist v₀
  have hE1 : 1 ≤ E := Nat.one_le_pow _ _ (by omega)
  have hS1 : 1 ≤ S := by omega
  have hA_le : R + k + 2 ≤ V₀ + R + k + 2 := by omega
  have hL_le : boundStepBound Wlist ≤ (V₀ + R + k + 2) ^ E := by
    have h1 : boundStepBound Wlist = rackoffSelfCoverBound k R k := by
      simp only [boundStepBound, R, listMaxStep_eq_maxStep]
    rw [h1]
    exact le_trans (rackoffSelfCoverBound_le_doubly_exp k R hk (le_max_left 1 _))
      (Nat.pow_le_pow_left hA_le E)
  have hB_le : boundCoordBound Wlist v₀ ≤ (V₀ + R + k + 2) ^ (E + 2) := by
    have h1 : boundCoordBound Wlist v₀ = V₀ + R * boundStepBound Wlist := by
      simp only [boundCoordBound, V₀, R, listMaxEntry_eq_maxEntry, listMaxStep_eq_maxStep]
    rw [h1]
    have hpow1 : 1 ≤ (V₀ + R + k + 2) ^ E := Nat.one_le_pow _ _ (by omega)
    calc V₀ + R * boundStepBound Wlist
        ≤ V₀ * (V₀ + R + k + 2) ^ E + R * (V₀ + R + k + 2) ^ E :=
          Nat.add_le_add (Nat.le_mul_of_pos_right V₀ hpow1) (Nat.mul_le_mul_left R hL_le)
      _ = (V₀ + R) * (V₀ + R + k + 2) ^ E := by ring
      _ ≤ (V₀ + R + k + 2) * (V₀ + R + k + 2) ^ E := Nat.mul_le_mul_right _ (by omega)
      _ = (V₀ + R + k + 2) ^ (E + 1) := by rw [Nat.pow_succ']
      _ ≤ (V₀ + R + k + 2) ^ (E + 2) := Nat.pow_le_pow_right (by omega) (by omega)
  have hszL : boundSavitchDepth Wlist ≤ E * S := by
    calc boundSavitchDepth Wlist
        = Nat.size (boundStepBound Wlist) := rfl
      _ ≤ Nat.size ((V₀ + R + k + 2) ^ E) := Nat.size_le_size hL_le
      _ ≤ E * Nat.size (V₀ + R + k + 2) + 1 := size_pow_le_aux _ _
      _ ≤ E * S := by
          have : E * S = E * Nat.size (V₀ + R + k + 2) + E := by dsimp only [S]; ring
          omega
  have hszB : Nat.size (boundCoordBound Wlist v₀) + 1 ≤ 4 * E * S := by
    have h1 : Nat.size (boundCoordBound Wlist v₀) ≤ (E + 2) * Nat.size (V₀ + R + k + 2) + 1 :=
      le_trans (Nat.size_le_size hB_le) (size_pow_le_aux _ _)
    have h2 : (E + 2) * Nat.size (V₀ + R + k + 2) + 2 ≤ (E + 2) * S := by
      have : (E + 2) * S = (E + 2) * Nat.size (V₀ + R + k + 2) + (E + 2) := by
        dsimp only [S]; ring
      omega
    have h3 : (E + 2) * S ≤ 4 * E * S := Nat.mul_le_mul_right S (by omega)
    omega
  have hnd : nondetBoundSpaceBits Wlist v₀ ≤ 12 * (k + 1) * E * S := by
    dsimp only [nondetBoundSpaceBits, boxConfigBits]
    have h1 : 2 * (k * (Nat.size (boundCoordBound Wlist v₀) + 1)) ≤ 8 * k * E * S := by
      calc 2 * (k * (Nat.size (boundCoordBound Wlist v₀) + 1))
          ≤ 2 * (k * (4 * E * S)) := Nat.mul_le_mul_left 2 (Nat.mul_le_mul_left k hszB)
        _ = 8 * k * E * S := by ring
    have h2 : boundSavitchDepth Wlist + 1 ≤ 2 * E * S := by
      have : 1 ≤ E * S := Nat.mul_pos hE1 hS1
      nlinarith
    nlinarith
  have hdet : boundSpaceBits Wlist v₀ ≤ 96 * k * (E ^ 2) * (S ^ 2) := by
    dsimp only [boundSpaceBits, savitchStackBits, boxConfigBits]
    have hES1 : 1 ≤ E * S := Nat.mul_pos hE1 hS1
    have h3cfg : 3 * (k * (Nat.size (boundCoordBound Wlist v₀) + 1)) ≤ 12 * k * E * S := by
      calc 3 * (k * (Nat.size (boundCoordBound Wlist v₀) + 1))
          ≤ 3 * (k * (4 * E * S)) := Nat.mul_le_mul_left 3 (Nat.mul_le_mul_left k hszB)
        _ = 12 * k * E * S := by ring
    have h3cfg_sq : 12 * k * E * S ≤ 12 * k * (E ^ 2) * (S ^ 2) := by
      calc 12 * k * E * S = (12 * k * E * S) * 1 := (Nat.mul_one _).symm
        _ ≤ (12 * k * E * S) * (E * S) := Nat.mul_le_mul_left _ hES1
        _ = 12 * k * (E ^ 2) * (S ^ 2) := by ring
    have hstk : (boundSavitchDepth Wlist + 1) * (3 * (k * (Nat.size (boundCoordBound Wlist v₀) + 1))) ≤
        24 * k * (E ^ 2) * (S ^ 2) := by
      have hd1 : boundSavitchDepth Wlist + 1 ≤ 2 * E * S := by nlinarith
      calc (boundSavitchDepth Wlist + 1) * (3 * (k * (Nat.size (boundCoordBound Wlist v₀) + 1)))
          ≤ (2 * E * S) * (12 * k * E * S) := Nat.mul_le_mul hd1 h3cfg
        _ = 24 * k * (E ^ 2) * (S ^ 2) := by ring
    have hsum := Nat.add_le_add (le_trans h3cfg h3cfg_sq) hstk
    nlinarith
  exact ⟨hiff, hnd, hdet⟩

/-! ## Section 4: Flagship Theorem 3 — Exponential Shortest-Path Separation & Concrete Witnesses -/

/-- Initial marking of the `2k`-dimensional `k`-bit Petri-net binary counter (all bits `0`:
`zero_i = 1`, `one_i = 0`). -/
def binaryCounterInit (k : ℕ) : NatVec (2 * k) :=
  fun j => if j.val % 2 = 0 then 1 else 0

/-- Target marking of the `k`-bit binary counter (all bits `1`: `zero_i = 0`, `one_i = 1`, value `2^k - 1`). -/
def binaryCounterTarget (k : ℕ) : NatVec (2 * k) :=
  fun j => if j.val % 2 = 0 then 0 else 1

/-- Transition `inc_r` of the `k`-bit binary counter: resets low bits `i < r` from `1` to `0` and
flips bit `r` from `0` to `1`. All entries lie in `{-1, 0, 1}`. -/
def binaryCounterStep (k : ℕ) (r : Fin k) : IntVec (2 * k) :=
  fun j =>
    if j.val / 2 < r.val then (if j.val % 2 = 0 then 1 else -1)
    else if j.val / 2 = r.val then (if j.val % 2 = 0 then -1 else 1)
    else 0

/-- Transition list of the `k`-bit binary counter VAS. -/
def binaryCounterWList (k : ℕ) : List (IntVec (2 * k)) :=
  (List.finRange k).map (binaryCounterStep k)

/-- Transition set of the `k`-bit binary counter VAS. -/
def binaryCounterW (k : ℕ) : Finset (IntVec (2 * k)) :=
  (binaryCounterWList k).toFinset

/-- Marking of the `k`-bit binary counter representing the integer `m`. -/
def binaryCounterState (k m : ℕ) : NatVec (2 * k) :=
  fun j =>
    if j.val % 2 = 0 then (if m.testBit (j.val / 2) then 0 else 1)
    else (if m.testBit (j.val / 2) then 1 else 0)

/-- Weighted integer counter value `∑_{i < k} 2^i · one_i` of a `2k`-dimensional vector. -/
def counterVal {k : ℕ} (v : IntVec (2 * k)) : ℤ :=
  ∑ i : Fin k, (2 ^ i.val : ℤ) * v ⟨2 * i.val + 1, by omega⟩

private theorem sum_two_pow_int (k : ℕ) :
    (∑ i : Fin k, (2 ^ i.val : ℤ)) = (2 ^ k : ℤ) - 1 := by
  induction k with
  | zero => simp
  | succ k ih =>
      rw [Fin.sum_univ_castSucc]
      simp only [Fin.val_castSucc, Fin.val_last, ih, pow_succ]
      ring

private theorem binaryCounterStep_delta_val (k : ℕ) (r : Fin k) :
    counterVal (binaryCounterStep k r) = 1 := by
  have haux : ∀ (n r' : ℕ), r' < n →
      (∑ i : Fin n, (2 ^ i.val : ℤ) *
        (if i.val < r' then (-1 : ℤ) else if i.val = r' then 1 else 0)) = 1 := by
    intro n
    induction n with
    | zero => intro r' hr'; omega
    | succ n ih =>
        intro r' hr'
        rw [Fin.sum_univ_castSucc]
        simp only [Fin.val_castSucc, Fin.val_last]
        by_cases hlt : r' < n
        · have hne1 : ¬ (n < r') := by omega
          have hne2 : n ≠ r' := by omega
          simp only [hne1, hne2, ↓reduceIte, mul_zero, add_zero]
          exact ih r' hlt
        · have heq : r' = n := by omega
          rcases heq with rfl
          have hlow : ∑ i : Fin r', (2 ^ i.val : ℤ) *
              (if i.val < r' then (-1 : ℤ) else if i.val = r' then 1 else 0) =
              -(∑ i : Fin r', (2 ^ i.val : ℤ)) := by
            rw [← Finset.sum_neg_distrib]
            refine Finset.sum_congr rfl fun i _ => ?_
            simp only [i.isLt, ↓reduceIte]; ring
          rw [hlow, sum_two_pow_int]
          simp only [lt_irrefl, ↓reduceIte, mul_one]
          ring
  have heq_fn : counterVal (binaryCounterStep k r) =
      ∑ i : Fin k, (2 ^ i.val : ℤ) *
        (if i.val < r.val then (-1 : ℤ) else if i.val = r.val then 1 else 0) := by
    dsimp only [counterVal, binaryCounterStep]
    refine Finset.sum_congr rfl fun i _ => ?_
    have hdiv : (2 * i.val + 1) / 2 = i.val := by omega
    have hmod : (2 * i.val + 1) % 2 ≠ 0 := by omega
    simp only [hdiv, hmod, ↓reduceIte]
  rw [heq_fn]
  exact haux k r.val r.isLt

private theorem counterVal_vecAdd {k : ℕ} (x y : IntVec (2 * k)) :
    counterVal (vecAdd x y) = counterVal x + counterVal y := by
  dsimp only [counterVal]
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [vecAdd_apply]; ring

private theorem binaryCounter_unit_step_bound (k : ℕ) :
    maxStep (binaryCounterW k) ≤ 1 := by
  rw [maxStep, Finset.sup_le_iff]
  intro w hw
  have hw' := List.mem_toFinset.mp hw
  rcases List.mem_map.mp hw' with ⟨r, _, rfl⟩
  rw [vecAbsMax, Finset.sup_le_iff]
  intro j _
  dsimp only [binaryCounterStep]
  split_ifs <;> decide

private theorem binaryCounter_val_eq_length {k : ℕ} (p : List (IntVec (2 * k)))
    (hp : ∀ w ∈ p, w ∈ binaryCounterW k) :
    counterVal (execInt (toIntVec (binaryCounterInit k)) p) = (p.length : ℤ) := by
  have hgen : ∀ (x : IntVec (2 * k)) (l : List (IntVec (2 * k))),
      (∀ w ∈ l, w ∈ binaryCounterW k) →
      counterVal (execInt x l) = counterVal x + (l.length : ℤ) := by
    intro x l
    induction l generalizing x with
    | nil => intro _; simp
    | cons w l ih =>
        intro hl
        have hw : w ∈ binaryCounterW k := hl w (List.mem_cons_self ..)
        rcases List.mem_map.mp (List.mem_toFinset.mp hw) with ⟨r, _, rfl⟩
        rw [execInt_cons, ih _ (fun u hu => hl u (List.mem_cons_of_mem _ hu)),
          counterVal_vecAdd, binaryCounterStep_delta_val]
        simp only [List.length_cons, Nat.cast_succ]
        ring
  rw [hgen _ p hp]
  have hinit : counterVal (toIntVec (binaryCounterInit k)) = 0 := by
    dsimp only [counterVal, toIntVec, binaryCounterInit]
    refine Finset.sum_eq_zero fun i _ => ?_
    simp
  rw [hinit, zero_add]

private theorem binaryCounter_pair_invariant {k : ℕ} (p : List (IntVec (2 * k)))
    (hp : ∀ w ∈ p, w ∈ binaryCounterW k) (i : Fin k) :
    execInt (toIntVec (binaryCounterInit k)) p ⟨2 * i.val, by omega⟩ +
      execInt (toIntVec (binaryCounterInit k)) p ⟨2 * i.val + 1, by omega⟩ = 1 := by
  have hgen : ∀ (x : IntVec (2 * k)) (l : List (IntVec (2 * k))),
      (∀ w ∈ l, w ∈ binaryCounterW k) →
      execInt x l ⟨2 * i.val, by omega⟩ + execInt x l ⟨2 * i.val + 1, by omega⟩ =
        x ⟨2 * i.val, by omega⟩ + x ⟨2 * i.val + 1, by omega⟩ := by
    intro x l
    induction l generalizing x with
    | nil => intro _; rfl
    | cons w l ih =>
        intro hl
        have hw : w ∈ binaryCounterW k := hl w (List.mem_cons_self ..)
        rcases List.mem_map.mp (List.mem_toFinset.mp hw) with ⟨r, _, rfl⟩
        rw [execInt_cons, ih _ (fun u hu => hl u (List.mem_cons_of_mem _ hu))]
        simp only [vecAdd_apply, binaryCounterStep]
        have hd0 : (2 * i.val) / 2 = i.val := by omega
        have hd1 : (2 * i.val + 1) / 2 = i.val := by omega
        have hm0 : (2 * i.val) % 2 = 0 := by omega
        have hm1 : (2 * i.val + 1) % 2 ≠ 0 := by omega
        simp only [hd0, hd1, hm0, hm1, ↓reduceIte]
        split_ifs <;> ring
  rw [hgen _ p hp]
  dsimp only [toIntVec, binaryCounterInit]
  have hm0 : (2 * i.val) % 2 = 0 := by omega
  simp [hm0]

private theorem testBit_pow_sub_one {k i : ℕ} (hi : i < k) :
    (2 ^ k - 1).testBit i = true := by
  have h1 : (2 ^ k - 1) / 2 ^ i = 2 ^ (k - i) - 1 := by
    have hpow : 2 ^ k = 2 ^ i * 2 ^ (k - i) := by rw [← Nat.pow_add, Nat.add_sub_cancel' (le_of_lt hi)]
    have h2i : 0 < 2 ^ i := Nat.pow_pos (by omega)
    have h2ki : 1 ≤ 2 ^ (k - i) := Nat.one_le_pow _ _ (by omega)
    have hdiv : 2 ^ k - 1 = 2 ^ i * (2 ^ (k - i) - 1) + (2 ^ i - 1) := by
      have : 2 ^ i * (2 ^ (k - i) - 1) + (2 ^ i - 1) = 2 ^ i * 2 ^ (k - i) - 1 := by
        rw [Nat.mul_sub_left_distrib, Nat.mul_one]
        have : 2 ^ i ≤ 2 ^ i * 2 ^ (k - i) := Nat.le_mul_of_pos_right _ h2ki
        omega
      rw [this, ← hpow]
    rw [hdiv, Nat.mul_add_div h2i, Nat.div_eq_of_lt (by omega), Nat.add_zero]
  rw [Nat.testBit_eq_decide_div_mod_eq, h1]
  have hge : 1 ≤ k - i := by omega
  have heven : 2 ∣ 2 ^ (k - i) := by
    have : 2 ^ (k - i) = 2 * 2 ^ (k - i - 1) := by
      rw [← Nat.pow_succ']; congr 1; omega
    exact ⟨2 ^ (k - i - 1), this⟩
  have hpos : 2 ≤ 2 ^ (k - i) := by
    calc 2 = 2 ^ 1 := (Nat.pow_one 2).symm
      _ ≤ 2 ^ (k - i) := Nat.pow_le_pow_right (by omega) hge
  have hmod : (2 ^ (k - i) - 1) % 2 = 1 := by
    rcases heven with ⟨q, hq⟩
    omega
  simp [hmod]

private theorem binaryCounter_succ_step {k m : ℕ} (hm : m + 1 < 2 ^ k) :
    ∃ r : Fin k, ∀ j : Fin (2 * k),
      (binaryCounterState k (m + 1) j : ℤ) =
        (binaryCounterState k m j : ℤ) + binaryCounterStep k r j := by
  classical
  have hex_zero : ∃ i : ℕ, i < k ∧ m.testBit i = false := by
    by_contra hall
    push Not at hall
    have hge : 2 ^ k - 1 ≤ m := by
      have haux : ∀ n, (∀ i < n, m.testBit i = true) → 2 ^ n - 1 ≤ m % 2 ^ n := by
        intro n
        induction n with
        | zero => intro _; simp
        | succ n ih =>
            intro hbits
            have hn : m.testBit n = true := hbits n (Nat.lt_succ_self n)
            have hlow := ih (fun i hi => hbits i (Nat.lt_succ_of_lt hi))
            have hmod_n : (m / 2 ^ n) % 2 = 1 := by
              rw [Nat.testBit_eq_decide_div_mod_eq, decide_eq_true_eq] at hn
              exact hn
            have hsplit : m % 2 ^ (n + 1) = (m / 2 ^ n) % 2 * 2 ^ n + m % 2 ^ n := by
              have h1 : m % (2 ^ n * 2) = 2 ^ n * ((m / 2 ^ n) % 2) + m % 2 ^ n := by
                have hdiv := Nat.div_add_mod m (2 ^ n)
                have hdiv2 := Nat.div_add_mod (m / 2 ^ n) 2
                have hrem : 2 ^ n * ((m / 2 ^ n) % 2) + m % 2 ^ n < 2 ^ n * 2 := by
                  have hlt1 : m % 2 ^ n < 2 ^ n := Nat.mod_lt m (Nat.pow_pos (by omega))
                  have hlt2 : (m / 2 ^ n) % 2 ≤ 1 := by omega
                  have : 2 ^ n * ((m / 2 ^ n) % 2) ≤ 2 ^ n * 1 := Nat.mul_le_mul_left _ hlt2
                  omega
                have heq : m = (2 ^ n * 2) * ((m / 2 ^ n) / 2) +
                    (2 ^ n * ((m / 2 ^ n) % 2) + m % 2 ^ n) := by
                  calc m = 2 ^ n * (m / 2 ^ n) + m % 2 ^ n := hdiv.symm
                    _ = 2 ^ n * (2 * ((m / 2 ^ n) / 2) + (m / 2 ^ n) % 2) + m % 2 ^ n := by
                        rw [hdiv2]
                    _ = (2 ^ n * 2) * ((m / 2 ^ n) / 2) +
                        (2 ^ n * ((m / 2 ^ n) % 2) + m % 2 ^ n) := by ring
                conv_lhs => rw [heq]
                rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hrem]
              rw [Nat.pow_succ, h1, Nat.mul_comm (2 ^ n)]
            rw [hsplit, hmod_n, Nat.one_mul, Nat.pow_succ]
            have h2n : 1 ≤ 2 ^ n := Nat.one_le_pow _ _ (by omega)
            omega
      exact le_trans (haux k (fun i hi => Bool.eq_true_of_not_eq_false (hall i hi)))
        (Nat.mod_le m (2 ^ k))
    omega
  let r0 := Nat.find hex_zero
  have hr0_spec := Nat.find_spec hex_zero
  have hr0_lt : r0 < k := hr0_spec.1
  have hr0_bit : m.testBit r0 = false := hr0_spec.2
  have hbelow : ∀ i < r0, m.testBit i = true := by
    intro i hi
    by_contra hne
    have hfalse : m.testBit i = false := Bool.eq_false_iff.mpr hne
    exact Nat.find_min hex_zero hi ⟨lt_trans hi hr0_lt, hfalse⟩
  have hmod_r0 : m % 2 ^ r0 = 2 ^ r0 - 1 := by
    have hlt_mod : m % 2 ^ r0 < 2 ^ r0 := Nat.mod_lt m (Nat.pow_pos (by omega))
    have hge_mod : 2 ^ r0 - 1 ≤ m % 2 ^ r0 := by
      have haux : ∀ n, (∀ i < n, m.testBit i = true) → 2 ^ n - 1 ≤ m % 2 ^ n := by
        intro n
        induction n with
        | zero => intro _; simp
        | succ n ih =>
            intro hbits
            have hn : m.testBit n = true := hbits n (Nat.lt_succ_self n)
            have hlow := ih (fun i hi => hbits i (Nat.lt_succ_of_lt hi))
            have hmod_n : (m / 2 ^ n) % 2 = 1 := by
              rw [Nat.testBit_eq_decide_div_mod_eq, decide_eq_true_eq] at hn
              exact hn
            have hsplit : m % 2 ^ (n + 1) = (m / 2 ^ n) % 2 * 2 ^ n + m % 2 ^ n := by
              have h1 : m % (2 ^ n * 2) = 2 ^ n * ((m / 2 ^ n) % 2) + m % 2 ^ n := by
                have hdiv := Nat.div_add_mod m (2 ^ n)
                have hdiv2 := Nat.div_add_mod (m / 2 ^ n) 2
                have hrem : 2 ^ n * ((m / 2 ^ n) % 2) + m % 2 ^ n < 2 ^ n * 2 := by
                  have hlt1 : m % 2 ^ n < 2 ^ n := Nat.mod_lt m (Nat.pow_pos (by omega))
                  have hlt2 : (m / 2 ^ n) % 2 ≤ 1 := by omega
                  have : 2 ^ n * ((m / 2 ^ n) % 2) ≤ 2 ^ n * 1 := Nat.mul_le_mul_left _ hlt2
                  omega
                have heq : m = (2 ^ n * 2) * ((m / 2 ^ n) / 2) +
                    (2 ^ n * ((m / 2 ^ n) % 2) + m % 2 ^ n) := by
                  calc m = 2 ^ n * (m / 2 ^ n) + m % 2 ^ n := hdiv.symm
                    _ = 2 ^ n * (2 * ((m / 2 ^ n) / 2) + (m / 2 ^ n) % 2) + m % 2 ^ n := by
                        rw [hdiv2]
                    _ = (2 ^ n * 2) * ((m / 2 ^ n) / 2) +
                        (2 ^ n * ((m / 2 ^ n) % 2) + m % 2 ^ n) := by ring
                conv_lhs => rw [heq]
                rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hrem]
              rw [Nat.pow_succ, h1, Nat.mul_comm (2 ^ n)]
            rw [hsplit, hmod_n, Nat.one_mul, Nat.pow_succ]
            have h2n : 1 ≤ 2 ^ n := Nat.one_le_pow _ _ (by omega)
            omega
      exact haux r0 hbelow
    omega
  have hdiv_r0_even : (m / 2 ^ r0) % 2 = 0 := by
    rw [Nat.testBit_eq_decide_div_mod_eq, decide_eq_false_iff_not] at hr0_bit
    omega
  let q := (m / 2 ^ r0) / 2
  have hm_form : m = q * 2 ^ (r0 + 1) + (2 ^ r0 - 1) := by
    have hdiv := Nat.div_add_mod m (2 ^ r0)
    have hdiv2 := Nat.div_add_mod (m / 2 ^ r0) 2
    rw [hdiv_r0_even, Nat.add_zero] at hdiv2
    calc m = 2 ^ r0 * (m / 2 ^ r0) + m % 2 ^ r0 := hdiv.symm
      _ = 2 ^ r0 * (2 * q) + (2 ^ r0 - 1) := by rw [← hdiv2, hmod_r0]
      _ = q * 2 ^ (r0 + 1) + (2 ^ r0 - 1) := by rw [Nat.pow_succ]; ring
  have hm1_form : m + 1 = q * 2 ^ (r0 + 1) + 2 ^ r0 := by
    have h2r0 : 1 ≤ 2 ^ r0 := Nat.one_le_pow _ _ (by omega)
    omega
  have hsucc_lt : ∀ i < r0, (m + 1).testBit i = false := by
    intro i hi
    rw [Nat.testBit_eq_decide_div_mod_eq, decide_eq_false_iff_not]
    have hdiv_eq : (m + 1) / 2 ^ i = 2 * (q * 2 ^ (r0 - i) + 2 ^ (r0 - i - 1)) := by
      have h2i : 0 < 2 ^ i := Nat.pow_pos (by omega)
      have h1 : 2 ^ (r0 + 1) = 2 ^ i * (2 * 2 ^ (r0 - i)) := by
        rw [← Nat.pow_succ', ← Nat.pow_add]; congr 1; omega
      have h2 : 2 ^ r0 = 2 ^ i * (2 * 2 ^ (r0 - i - 1)) := by
        rw [← Nat.pow_succ', ← Nat.pow_add]; congr 1; omega
      have hmul : m + 1 = 2 ^ i * (2 * (q * 2 ^ (r0 - i) + 2 ^ (r0 - i - 1))) := by
        rw [hm1_form, h1, h2]; ring
      rw [hmul, Nat.mul_div_right _ h2i]
    rw [hdiv_eq]; omega
  have hsucc_eq : (m + 1).testBit r0 = true := by
    rw [Nat.testBit_eq_decide_div_mod_eq, decide_eq_true_eq]
    have h2r0 : 0 < 2 ^ r0 := Nat.pow_pos (by omega)
    have hmul : m + 1 = 2 ^ r0 * (2 * q + 1) := by
      rw [hm1_form, Nat.pow_succ]; ring
    rw [hmul, Nat.mul_div_right _ h2r0]; omega
  have hsucc_gt : ∀ i, r0 < i → (m + 1).testBit i = m.testBit i := by
    intro i hi
    rw [Nat.testBit_eq_decide_div_mod_eq, Nat.testBit_eq_decide_div_mod_eq]
    have h2i : 0 < 2 ^ i := Nat.pow_pos (by omega)
    have hdiv_same : (m + 1) / 2 ^ i = m / 2 ^ i := by
      have hpow : 2 ^ (r0 + 1) ≤ 2 ^ i := Nat.pow_le_pow_right (by omega) (by omega)
      have hstep_div : 2 ^ i = 2 ^ (r0 + 1) * 2 ^ (i - (r0 + 1)) := by
        rw [← Nat.pow_add, Nat.add_sub_cancel' (by omega)]
      have hq_div := Nat.div_add_mod q (2 ^ (i - (r0 + 1)))
      have hrem1 : (q % 2 ^ (i - (r0 + 1))) * 2 ^ (r0 + 1) + (2 ^ r0 - 1) < 2 ^ i := by
        have hltq : q % 2 ^ (i - (r0 + 1)) + 1 ≤ 2 ^ (i - (r0 + 1)) :=
          Nat.mod_lt q (Nat.pow_pos (by omega))
        have hmul1 : (q % 2 ^ (i - (r0 + 1)) + 1) * 2 ^ (r0 + 1) ≤ 2 ^ i := by
          rw [hstep_div, Nat.mul_comm (2 ^ (r0 + 1))]
          exact Nat.mul_le_mul_right _ hltq
        have h2r0 : 1 ≤ 2 ^ r0 := Nat.one_le_pow _ _ (by omega)
        have h2r1 : 2 ^ r0 < 2 ^ (r0 + 1) := by rw [Nat.pow_succ]; omega
        rw [Nat.add_mul, Nat.one_mul] at hmul1
        omega
      have hrem2 : (q % 2 ^ (i - (r0 + 1))) * 2 ^ (r0 + 1) + 2 ^ r0 < 2 ^ i := by
        have hltq : q % 2 ^ (i - (r0 + 1)) + 1 ≤ 2 ^ (i - (r0 + 1)) :=
          Nat.mod_lt q (Nat.pow_pos (by omega))
        have hmul1 : (q % 2 ^ (i - (r0 + 1)) + 1) * 2 ^ (r0 + 1) ≤ 2 ^ i := by
          rw [hstep_div, Nat.mul_comm (2 ^ (r0 + 1))]
          exact Nat.mul_le_mul_right _ hltq
        have h2r0 : 1 ≤ 2 ^ r0 := Nat.one_le_pow _ _ (by omega)
        have h2r1 : 2 ^ r0 < 2 ^ (r0 + 1) := by rw [Nat.pow_succ]; omega
        rw [Nat.add_mul, Nat.one_mul] at hmul1
        omega
      have hm_eq : m = 2 ^ i * (q / 2 ^ (i - (r0 + 1))) +
          ((q % 2 ^ (i - (r0 + 1))) * 2 ^ (r0 + 1) + (2 ^ r0 - 1)) := by
        calc m = q * 2 ^ (r0 + 1) + (2 ^ r0 - 1) := hm_form
          _ = (2 ^ (i - (r0 + 1)) * (q / 2 ^ (i - (r0 + 1))) + q % 2 ^ (i - (r0 + 1))) *
                2 ^ (r0 + 1) + (2 ^ r0 - 1) := by rw [hq_div]
          _ = (2 ^ (r0 + 1) * 2 ^ (i - (r0 + 1))) * (q / 2 ^ (i - (r0 + 1))) +
                ((q % 2 ^ (i - (r0 + 1))) * 2 ^ (r0 + 1) + (2 ^ r0 - 1)) := by ring
          _ = 2 ^ i * (q / 2 ^ (i - (r0 + 1))) +
                ((q % 2 ^ (i - (r0 + 1))) * 2 ^ (r0 + 1) + (2 ^ r0 - 1)) := by rw [← hstep_div]
      have hm1_eq : m + 1 = 2 ^ i * (q / 2 ^ (i - (r0 + 1))) +
          ((q % 2 ^ (i - (r0 + 1))) * 2 ^ (r0 + 1) + 2 ^ r0) := by
        calc m + 1 = q * 2 ^ (r0 + 1) + 2 ^ r0 := hm1_form
          _ = (2 ^ (i - (r0 + 1)) * (q / 2 ^ (i - (r0 + 1))) + q % 2 ^ (i - (r0 + 1))) *
                2 ^ (r0 + 1) + 2 ^ r0 := by rw [hq_div]
          _ = (2 ^ (r0 + 1) * 2 ^ (i - (r0 + 1))) * (q / 2 ^ (i - (r0 + 1))) +
                ((q % 2 ^ (i - (r0 + 1))) * 2 ^ (r0 + 1) + 2 ^ r0) := by ring
          _ = 2 ^ i * (q / 2 ^ (i - (r0 + 1))) +
                ((q % 2 ^ (i - (r0 + 1))) * 2 ^ (r0 + 1) + 2 ^ r0) := by rw [← hstep_div]
      rw [hm1_eq, hm_eq, Nat.mul_add_div h2i, Nat.mul_add_div h2i,
        Nat.div_eq_of_lt hrem1, Nat.div_eq_of_lt hrem2]
    rw [hdiv_same]
  refine ⟨⟨r0, hr0_lt⟩, fun j => ?_⟩
  simp only [binaryCounterState, binaryCounterStep]
  by_cases hlt : j.val / 2 < r0
  · simp [hlt, hbelow (j.val / 2) hlt, hsucc_lt (j.val / 2) hlt]
    split_ifs <;> norm_num
  · by_cases heq : j.val / 2 = r0
    · simp [heq, hr0_bit, hsucc_eq]
      split_ifs <;> norm_num
    · have hgt : r0 < j.val / 2 := by omega
      simp [hlt, heq, hsucc_gt (j.val / 2) hgt]

private theorem int_finset_sum_le_sum {α : Type*} [DecidableEq α] {s : Finset α}
    {f g : α → ℤ} (h : ∀ x ∈ s, f x ≤ g x) : ∑ x ∈ s, f x ≤ ∑ x ∈ s, g x := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha]
      exact add_le_add (h a (Finset.mem_insert_self a s))
        (ih fun x hx => h x (Finset.mem_insert_of_mem hx))

/-- **Binary-Counter Exponential Shortest-Path Separation:**
For every `k : ℕ`, the `2k`-dimensional unit-step binary-counter VAS (`maxStep ≤ 1`,
`maxEntry v₀ ≤ 1`, `maxEntry t ≤ 1`) is bounded and covers `binaryCounterTarget k`, yet EVERY
valid covering path has length at least `2 ^ k - 1` (and one of exact length `2 ^ k - 1` exists). -/
theorem binaryCounter_exponential_cover_separation (k : ℕ) :
    maxStep (binaryCounterW k) ≤ 1 ∧
    IsBounded (binaryCounterW k) (binaryCounterInit k) ∧
    Covers (binaryCounterW k) (binaryCounterInit k) (binaryCounterTarget k) ∧
    (∃ p : List (IntVec (2 * k)), p.length = 2 ^ k - 1 ∧
      ValidFrom (binaryCounterW k) (binaryCounterInit k) p ∧
      execInt (toIntVec (binaryCounterInit k)) p = toIntVec (binaryCounterTarget k)) ∧
    (∀ p : List (IntVec (2 * k)), ValidFrom (binaryCounterW k) (binaryCounterInit k) p →
      CoversOn Finset.univ (toIntVec (binaryCounterTarget k))
        (execInt (toIntVec (binaryCounterInit k)) p) →
      2 ^ k - 1 ≤ p.length) := by
  have hstep1 := binaryCounter_unit_step_bound k
  have hreach_box : Reachable (binaryCounterW k) (binaryCounterInit k) ⊆
      { v : NatVec (2 * k) | ∀ j, v j ≤ 1 } := by
    rintro v ⟨p, hpval, hpend⟩ j
    have hpW : ∀ w ∈ p, w ∈ binaryCounterW k := fun w hw =>
      mem_W_of_validOn ((validOn_univ_iff_validFrom _ _).mpr hpval) hw
    have hinv := binaryCounter_pair_invariant p hpW ⟨j.val / 2, by omega⟩
    rw [← hpend] at hinv
    simp only [toIntVec_apply] at hinv
    have hjlt : j.val < 2 * k := j.isLt
    have hnat : v ⟨2 * (j.val / 2), by omega⟩ + v ⟨2 * (j.val / 2) + 1, by omega⟩ = 1 :=
      Int.ofNat.inj (by simpa [Nat.cast_add] using hinv)
    rcases Nat.mod_two_eq_zero_or_one j.val with hm0 | hm1
    · have hj : j = ⟨2 * (j.val / 2), by omega⟩ := Fin.ext (by dsimp only; omega)
      rw [hj]; omega
    · have hj : j = ⟨2 * (j.val / 2) + 1, by omega⟩ := Fin.ext (by dsimp only; omega)
      rw [hj]; omega
  have hbox_fin : ({ v : NatVec (2 * k) | ∀ j, v j ≤ 1 } : Set (NatVec (2 * k))).Finite := by
    have hrange : { v : NatVec (2 * k) | ∀ j, v j ≤ 1 } =
        Set.range (boxToNatVec (k := 2 * k) (B := 1)) := by
      ext v
      constructor
      · intro hv
        exact ⟨natVecToBox v hv, boxToNatVec_natVecToBox v hv⟩
      · rintro ⟨c, rfl⟩ j
        exact Nat.lt_succ_iff.mp (c j).isLt
    rw [hrange]
    exact Set.finite_range _
  have hbd : IsBounded (binaryCounterW k) (binaryCounterInit k) := hbox_fin.subset hreach_box
  have hex_path : ∀ m ≤ 2 ^ k - 1,
      ∃ p : List (IntVec (2 * k)), p.length = m ∧
        ValidFrom (binaryCounterW k) (binaryCounterInit k) p ∧
        execInt (toIntVec (binaryCounterInit k)) p = toIntVec (binaryCounterState k m) := by
    intro m
    induction m with
    | zero =>
        intro _
        refine ⟨[], rfl, trivial, ?_⟩
        funext j; simp [toIntVec, binaryCounterInit, binaryCounterState]
    | succ m ih =>
        intro hm
        obtain ⟨p, hplen, hpval, hpend⟩ := ih (by omega)
        have hlt : m + 1 < 2 ^ k := by
          have : 1 ≤ 2 ^ k := Nat.one_le_pow k 2 (by omega)
          omega
        obtain ⟨r, hstep⟩ := binaryCounter_succ_step hlt
        have hrW : binaryCounterStep k r ∈ binaryCounterW k :=
          List.mem_toFinset.mpr (List.mem_map.mpr ⟨r, List.mem_finRange r, rfl⟩)
        refine ⟨p ++ [binaryCounterStep k r], by simp [hplen], ?_, ?_⟩
        · exact validFrom_append_iff.mpr ⟨binaryCounterState k m, hpval, hpend.symm,
            ⟨hrW, binaryCounterState k (m + 1), hstep, trivial⟩⟩
        · rw [execInt_append, hpend, execInt_cons, execInt_nil]
          funext j; exact (hstep j).symm
  obtain ⟨p_cov, hpcov_len, hpcov_val, hpcov_end⟩ := hex_path (2 ^ k - 1) (le_refl _)
  have hstate_top : binaryCounterState k (2 ^ k - 1) = binaryCounterTarget k := by
    funext j
    simp only [binaryCounterState, binaryCounterTarget, testBit_pow_sub_one (by omega : j.val / 2 < k),
      ↓reduceIte]
  rw [hstate_top] at hpcov_end
  have hcov : Covers (binaryCounterW k) (binaryCounterInit k) (binaryCounterTarget k) :=
    ⟨binaryCounterTarget k, ⟨p_cov, hpcov_val, hpcov_end.symm⟩, fun _ => le_refl _⟩
  have hlb : ∀ p : List (IntVec (2 * k)), ValidFrom (binaryCounterW k) (binaryCounterInit k) p →
      CoversOn Finset.univ (toIntVec (binaryCounterTarget k))
        (execInt (toIntVec (binaryCounterInit k)) p) →
      2 ^ k - 1 ≤ p.length := by
    intro p hpval hpcov
    have hpW : ∀ w ∈ p, w ∈ binaryCounterW k := fun w hw =>
      mem_W_of_validOn ((validOn_univ_iff_validFrom _ _).mpr hpval) hw
    have hval_len := binaryCounter_val_eq_length p hpW
    have hge_target : (2 ^ k : ℤ) - 1 ≤ counterVal (execInt (toIntVec (binaryCounterInit k)) p) := by
      rw [← sum_two_pow_int k]
      dsimp only [counterVal]
      refine int_finset_sum_le_sum fun i _ => ?_
      have hc := hpcov ⟨2 * i.val + 1, by omega⟩ (Finset.mem_univ _)
      have hm1 : (2 * i.val + 1) % 2 ≠ 0 := by omega
      simp only [toIntVec_apply, binaryCounterTarget, hm1, ↓reduceIte, Nat.cast_one] at hc
      have hpos : (0 : ℤ) ≤ (2 ^ i.val : ℤ) := by positivity
      nlinarith
    rw [hval_len] at hge_target
    have h2k : 1 ≤ 2 ^ k := Nat.one_le_pow k 2 (by omega)
    have hcast : ((2 ^ k - 1 : ℕ) : ℤ) = (2 ^ k : ℤ) - 1 := by
      rw [Nat.cast_sub h2k]; simp
    exact Int.ofNat_le.mp (hcast ▸ hge_target)
  exact ⟨hstep1, hbd, hcov, ⟨p_cov, hpcov_len, hpcov_val, hpcov_end⟩, hlb⟩

/-- Concrete 2D self-covering pump VAS: transitions `(-1, 1)` and `(1, 1)` from `(1, 0)` produce a
2-step self-covering cycle `(1, 0) → (0, 1) → (1, 2) > (1, 0)`. -/
def pumpVAS2D : Finset (IntVec 2) :=
  {![(-1 : ℤ), 1], ![(1 : ℤ), 1]}

/-- Concrete 2D token-conserving Petri-net VAS: transitions `(-1, 1)` and `(1, -1)` from `(2, 0)`
conserve `v 0 + v 1 = 2`, hence are bounded, cover `(0, 2)`, and cannot cover `(1, 2)`. -/
def conservingVAS2D : Finset (IntVec 2) :=
  {![(-1 : ℤ), 1], ![(1 : ℤ), -1]}

/-- **Flagship Theorem 3 (`rack78_self_covering_pump_separation`):**
Unites three concrete non-vacuity and separation results:
1. For every `k : ℕ`, `binaryCounterW k` (`maxStep ≤ 1`) is bounded and covers its target while
   forcing shortest covering-path length `= 2 ^ k - 1` (exponential in dimension `2k`, separating
   VAS coverability witnesses from polynomial-length `NP` paths);
2. `pumpVAS2D` from `(1, 0)` is unbounded via an explicit 2-step self-covering cycle;
3. `conservingVAS2D` from `(2, 0)` is bounded, covers `(0, 2)`, and does not cover `(1, 2)`. -/
theorem rack78_self_covering_pump_separation :
    (∀ k : ℕ,
      maxStep (binaryCounterW k) ≤ 1 ∧
      IsBounded (binaryCounterW k) (binaryCounterInit k) ∧
      Covers (binaryCounterW k) (binaryCounterInit k) (binaryCounterTarget k) ∧
      (∀ p : List (IntVec (2 * k)), ValidFrom (binaryCounterW k) (binaryCounterInit k) p →
        CoversOn Finset.univ (toIntVec (binaryCounterTarget k))
          (execInt (toIntVec (binaryCounterInit k)) p) →
        2 ^ k - 1 ≤ p.length)) ∧
    ¬ IsBounded pumpVAS2D ![1, 0] ∧
    (IsBounded conservingVAS2D ![2, 0] ∧
      Covers conservingVAS2D ![2, 0] ![0, 2] ∧
      ¬ Covers conservingVAS2D ![2, 0] ![1, 2]) := by
  refine ⟨fun k => ?_, ?_, ?_, ?_, ?_⟩
  · obtain ⟨h1, h2, h3, _, h5⟩ := binaryCounter_exponential_cover_separation k
    exact ⟨h1, h2, h3, h5⟩
  · rw [unbounded_iff_exists_self_covering]
    refine ⟨[], [![(-1 : ℤ), 1], ![(1 : ℤ), 1]], List.cons_ne_nil _ _, ?_, ?_⟩
    · refine ⟨by simp [pumpVAS2D], ![0, 1], by decide,
        ⟨by simp [pumpVAS2D], ![1, 2], by decide, trivial⟩⟩
    · exact ⟨by unfold intVecLe; decide, ⟨1, by omega⟩, by decide⟩
  · have hsum_inv : ∀ (v : NatVec 2), v ∈ Reachable conservingVAS2D ![2, 0] → v 0 + v 1 = 2 := by
      rintro v ⟨p, hpval, hpend⟩
      have hpW : ∀ w ∈ p, w ∈ conservingVAS2D := fun w hw =>
        mem_W_of_validOn ((validOn_univ_iff_validFrom _ _).mpr hpval) hw
      have hgen : ∀ (x : IntVec 2) (l : List (IntVec 2)),
          (∀ w ∈ l, w ∈ conservingVAS2D) →
          execInt x l 0 + execInt x l 1 = x 0 + x 1 := by
        intro x l
        induction l generalizing x with
        | nil => intro _; rfl
        | cons w l ih =>
            intro hl
            have hw := hl w (List.mem_cons_self ..)
            rw [execInt_cons, ih _ (fun u hu => hl u (List.mem_cons_of_mem _ hu))]
            simp only [conservingVAS2D, Finset.mem_insert, Finset.mem_singleton] at hw
            rcases hw with rfl | rfl
            · simp only [vecAdd_apply, Matrix.cons_val_zero, Matrix.cons_val_one]; omega
            · simp only [vecAdd_apply, Matrix.cons_val_zero, Matrix.cons_val_one]; omega
      have h1 := hgen (toIntVec ![2, 0]) p hpW
      rw [← hpend] at h1
      simp only [toIntVec_apply, Matrix.cons_val_zero, Matrix.cons_val_one] at h1
      omega
    have hsub : Reachable conservingVAS2D ![2, 0] ⊆ Set.range (boxToNatVec (k := 2) (B := 2)) := by
      intro v hv
      have hs := hsum_inv v hv
      have hle : ∀ j : Fin 2, v j ≤ 2 := fun j => by
        rcases j with ⟨_ | _ | _, hj⟩
        · change v 0 ≤ 2; omega
        · change v 1 ≤ 2; omega
        · omega
      exact ⟨natVecToBox v hle, boxToNatVec_natVecToBox v hle⟩
    exact (Set.finite_range _).subset hsub
  · refine ⟨![0, 2], ⟨[![(-1 : ℤ), 1], ![(-1 : ℤ), 1]], ?_, ?_⟩, fun _ => le_refl _⟩
    · exact ⟨by simp [conservingVAS2D], ![1, 1], by decide,
        ⟨by simp [conservingVAS2D], ![0, 2], by decide, trivial⟩⟩
    · funext j
      revert j
      decide
  · rintro ⟨v, ⟨p, hpval, hpend⟩, hcov⟩
    have hpW : ∀ w ∈ p, w ∈ conservingVAS2D := fun w hw =>
      mem_W_of_validOn ((validOn_univ_iff_validFrom _ _).mpr hpval) hw
    have hgen : ∀ (x : IntVec 2) (l : List (IntVec 2)),
        (∀ w ∈ l, w ∈ conservingVAS2D) →
        execInt x l 0 + execInt x l 1 = x 0 + x 1 := by
      intro x l
      induction l generalizing x with
      | nil => intro _; rfl
      | cons w l ih =>
          intro hl
          have hw := hl w (List.mem_cons_self ..)
          rw [execInt_cons, ih _ (fun u hu => hl u (List.mem_cons_of_mem _ hu))]
          simp only [conservingVAS2D, Finset.mem_insert, Finset.mem_singleton] at hw
          rcases hw with rfl | rfl
          · simp only [vecAdd_apply, Matrix.cons_val_zero, Matrix.cons_val_one]; omega
          · simp only [vecAdd_apply, Matrix.cons_val_zero, Matrix.cons_val_one]; omega
    have h1 := hgen (toIntVec ![2, 0]) p hpW
    rw [← hpend] at h1
    simp only [toIntVec_apply, Matrix.cons_val_zero, Matrix.cons_val_one] at h1
    have h0 : (1 : ℕ) ≤ v 0 := hcov 0
    have h2 : (2 : ℕ) ≤ v 1 := hcov 1
    omega

end PNP.Rack78EXPSPACEComplexityTheorem
