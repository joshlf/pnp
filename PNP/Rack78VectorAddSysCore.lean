/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import Mathlib.Data.Fin.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.Data.Set.Finite.Basic
import Mathlib.Order.WellQuasiOrder
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Vector Addition Systems: Monotonicity, Self-Covering, and Partial-Coordinate Paths

This module establishes the foundational mathematical model of `k`-dimensional Vector Addition
Systems (`VAS`) used in Charles Rackoff, *The covering and boundedness problems for vector addition
systems*, Theoretical Computer Science 6(2):223–231 (1978), `doi:10.1016/0304-3975(78)90036-1`.

## Main Definitions and Results

1. **Configurations, Transitions, and Execution (`NatVec`, `IntVec`, `ValidFrom`, `VASPath`):**
   - `NatVec k := Fin k → ℕ` for non-negative VAS markings and `IntVec k := Fin k → ℤ` for
     arbitrary integer vectors (needed for Rackoff's partial-coordinate `i`-valid paths).
   - Transition magnitude bounds `vecAbsMax`, `maxStep`, and configuration entry bound `maxEntry`.
   - Reachability (`Reachable`), Coverability (`Covers`), and Boundedness (`IsBounded`).
2. **Upward Monotonicity (`vas_path_monotone`, `validOn_monotone`):**
   - Any valid firing sequence from `v₀` remains valid from every componentwise larger `v₀' ≥ v₀`
     and reaches a correspondingly larger configuration.
3. **Karp–Miller Self-Covering Characterization (`unbounded_iff_exists_self_covering`):**
   - Using Dickson's Lemma (`Mathlib.Order.WellQuasiOrder`) and König's Lemma on finite-branching
     prefix-closed path sets, proves unconditionally that `¬ IsBounded W v₀` holds if and only if
     there exists a valid path `v₀ →* u →+ u'` with `u ≤ u'` and `u ≠ u'` (strictly increasing in at
     least one coordinate).
4. **Partial-Coordinate & `i`-Valid Framework (`ValidOn`, `BoundedOn`, `IsIValid`, `IsIBounded`, `CoversI`):**
   - Formalizes both Rackoff's prefix-coordinate notions (`j < i`) and the permutation-free general
     subset versions (`S : Finset (Fin k)`) together with prefix/drop splitting, loop excision
     invariance, and exact equivalence at `i = k` (`coversI_k_iff_covers`).
-/

namespace PNP.Rack78VectorAddSysCore

/-! ## Section 1: Vector Operations, Transition Bounds, and Execution -/

/-- Non-negative `k`-dimensional VAS configuration vector in `ℕ^k`. -/
abbrev NatVec (k : ℕ) := Fin k → ℕ

/-- Integer `k`-dimensional vector in `ℤ^k` supporting partial-coordinate negative entries. -/
abbrev IntVec (k : ℕ) := Fin k → ℤ

/-- Embed a non-negative configuration `ℕ^k` into `ℤ^k`. -/
def toIntVec {k : ℕ} (v : NatVec k) : IntVec k := fun j => (v j : ℤ)

/-- Componentwise addition of integer vectors. -/
def vecAdd {k : ℕ} (x y : IntVec k) : IntVec k := fun j => x j + y j

/-- Componentwise subtraction of integer vectors. -/
def vecSub {k : ℕ} (x y : IntVec k) : IntVec k := fun j => x j - y j

/-- Componentwise `≤` on `ℕ^k`. -/
def vecLe {k : ℕ} (u v : NatVec k) : Prop := ∀ j, u j ≤ v j

/-- Componentwise strict vector domination `u ≤ v ∧ u ≠ v` on `ℕ^k`. -/
def vecLt {k : ℕ} (u v : NatVec k) : Prop := vecLe u v ∧ ∃ j, u j < v j

/-- Componentwise `≤` on `ℤ^k`. -/
def intVecLe {k : ℕ} (x y : IntVec k) : Prop := ∀ j, x j ≤ y j

/-- Componentwise strict vector domination `x ≤ y ∧ x ≠ y` on `ℤ^k`. -/
def intVecLt {k : ℕ} (x y : IntVec k) : Prop := intVecLe x y ∧ ∃ j, x j < y j

/-- Maximum entry of a non-negative vector `v : Fin k → ℕ` (0 when `k = 0`). -/
def maxEntry {k : ℕ} (v : NatVec k) : ℕ := Finset.univ.sup v

/-- Maximum coordinate absolute value of an integer transition vector `w : Fin k → ℤ`. -/
def vecAbsMax {k : ℕ} (w : IntVec k) : ℕ := Finset.univ.sup (fun j => (w j).natAbs)

/-- Maximum entry magnitude across all transition vectors in a finite set `W`. -/
def maxStep {k : ℕ} (W : Finset (IntVec k)) : ℕ := W.sup vecAbsMax

/-- Every coordinate of `v` is bounded above by `maxEntry v`. -/
theorem le_maxEntry {k : ℕ} (v : NatVec k) (j : Fin k) : v j ≤ maxEntry v :=
  Finset.le_sup (Finset.mem_univ j)

/-- Every coordinate of `w` has `natAbs ≤ vecAbsMax w`. -/
theorem natAbs_le_vecAbsMax {k : ℕ} (w : IntVec k) (j : Fin k) :
    (w j).natAbs ≤ vecAbsMax w :=
  Finset.le_sup (f := fun i => (w i).natAbs) (Finset.mem_univ j)

/-- Every transition `w ∈ W` has coordinate magnitude `≤ maxStep W`. -/
theorem natAbs_le_maxStep {k : ℕ} {W : Finset (IntVec k)} {w : IntVec k}
    (hw : w ∈ W) (j : Fin k) : (w j).natAbs ≤ maxStep W :=
  le_trans (natAbs_le_vecAbsMax w j) (Finset.le_sup hw)

/-- Signed coordinate bounds `-(R : ℤ) ≤ w j` and `w j ≤ R` whenever `w ∈ W` and `maxStep W ≤ R`. -/
theorem step_entry_bounds {k : ℕ} {W : Finset (IntVec k)} {R : ℕ}
    (hR : maxStep W ≤ R) {w : IntVec k} (hw : w ∈ W) (j : Fin k) :
    -(R : ℤ) ≤ w j ∧ w j ≤ (R : ℤ) := by
  have hle : (w j).natAbs ≤ R := le_trans (natAbs_le_maxStep hw j) hR
  have habs : |w j| ≤ (R : ℤ) := by
    rw [← Int.natCast_natAbs (w j)]
    exact Int.ofNat_le.mpr hle
  exact abs_le.mp habs

/-- Componentwise projection of `toIntVec`. -/
@[simp] theorem toIntVec_apply {k : ℕ} (v : NatVec k) (j : Fin k) :
    toIntVec v j = (v j : ℤ) := rfl

/-- Componentwise projection of `vecAdd`. -/
@[simp] theorem vecAdd_apply {k : ℕ} (x y : IntVec k) (j : Fin k) :
    vecAdd x y j = x j + y j := rfl

/-- Componentwise projection of `vecSub`. -/
@[simp] theorem vecSub_apply {k : ℕ} (x y : IntVec k) (j : Fin k) :
    vecSub x y j = x j - y j := rfl

/-- Injective conversion `toIntVec`. -/
theorem toIntVec_injective {k : ℕ} : Function.Injective (toIntVec (k := k)) := by
  intro u v huv
  funext j
  have h := congrFun huv j
  exact Int.ofNat.inj h

/-- Componentwise order equivalence `vecLe u v ↔ u ≤ v`. -/
theorem vecLe_iff_le {k : ℕ} (u v : NatVec k) : vecLe u v ↔ u ≤ v :=
  Iff.rfl

/-- Equivalence between `vecLt` and strict inequality in `ℤ^k` via `toIntVec`. -/
theorem vecLt_iff_intVecLt {k : ℕ} (u v : NatVec k) :
    vecLt u v ↔ intVecLt (toIntVec u) (toIntVec v) := by
  constructor
  · rintro ⟨hle, j, hlt⟩
    exact ⟨fun i => Int.ofNat_le.mpr (hle i), j, Int.ofNat_lt.mpr hlt⟩
  · rintro ⟨hle, j, hlt⟩
    exact ⟨fun i => Int.ofNat_le.mp (hle i), j, Int.ofNat_lt.mp hlt⟩

/-- Execute a sequence of integer transition vectors starting from `x : IntVec k`. -/
def execInt {k : ℕ} (x : IntVec k) (p : List (IntVec k)) : IntVec k :=
  p.foldl vecAdd x

/-- Net integer displacement vector of a transition sequence `p`. -/
def pathDelta {k : ℕ} (p : List (IntVec k)) : IntVec k :=
  execInt (fun _ => 0) p

/-- Empty transition sequences preserve the configuration. -/
@[simp] theorem execInt_nil {k : ℕ} (x : IntVec k) : execInt x [] = x := rfl

/-- Cons transition execution advances by `vecAdd x w`. -/
@[simp] theorem execInt_cons {k : ℕ} (x w : IntVec k) (p : List (IntVec k)) :
    execInt x (w :: p) = execInt (vecAdd x w) p := rfl

/-- Concatenation splits execution sequentially. -/
@[simp] theorem execInt_append {k : ℕ} (x : IntVec k) (p q : List (IntVec k)) :
    execInt x (p ++ q) = execInt (execInt x p) q := by
  simp [execInt, List.foldl_append]

/-- Translation equivariance: `execInt (vecAdd x y) p = vecAdd x (execInt y p)`. -/
theorem execInt_vecAdd_left {k : ℕ} (x y : IntVec k) (p : List (IntVec k)) :
    execInt (vecAdd x y) p = vecAdd x (execInt y p) := by
  induction p generalizing x y with
  | nil => rfl
  | cons w p ih =>
      simp only [execInt_cons]
      have hassoc : vecAdd (vecAdd x y) w = vecAdd x (vecAdd y w) := by
        funext j; simp only [vecAdd_apply]; omega
      rw [hassoc, ih]

/-- Execution splits into initial state plus `pathDelta`. -/
theorem execInt_eq_add_delta {k : ℕ} (x : IntVec k) (p : List (IntVec k)) :
    execInt x p = vecAdd x (pathDelta p) := by
  have h := execInt_vecAdd_left x (fun _ => 0) p
  have hz : vecAdd x (fun _ => 0) = x := by
    funext j; simp
  rwa [hz] at h

/-- `pathDelta` is additive under list append. -/
theorem pathDelta_append {k : ℕ} (p q : List (IntVec k)) :
    pathDelta (p ++ q) = vecAdd (pathDelta p) (pathDelta q) := by
  simp only [pathDelta, execInt_append]
  exact execInt_eq_add_delta (execInt (fun _ => 0) p) q

/-- Cyclic rotation preserves net displacement. -/
theorem pathDelta_append_comm {k : ℕ} (p q : List (IntVec k)) :
    pathDelta (p ++ q) = pathDelta (q ++ p) := by
  rw [pathDelta_append, pathDelta_append]
  funext j
  simp only [vecAdd_apply]
  omega

/-- Magnitude bound on `pathDelta p` from per-step transition bound `R`. -/
theorem abs_pathDelta_le {k : ℕ} {W : Finset (IntVec k)} {R : ℕ}
    (hR : maxStep W ≤ R) {p : List (IntVec k)} (hp : ∀ w ∈ p, w ∈ W) (j : Fin k) :
    |pathDelta p j| ≤ (R : ℤ) * (p.length : ℤ) := by
  induction p with
  | nil => simp [pathDelta]
  | cons w p ih =>
      have hw : w ∈ W := hp w (List.mem_cons_self ..)
      have hp' : ∀ u ∈ p, u ∈ W := fun u hu => hp u (List.mem_cons_of_mem _ hu)
      have hwb := step_entry_bounds hR hw j
      have hwabs : |w j| ≤ (R : ℤ) := abs_le.mpr hwb
      have ih' := ih hp'
      have hcons : pathDelta (w :: p) = vecAdd w (pathDelta p) := by
        have h0 : vecAdd (fun _ => 0) w = w := by funext i; simp
        change execInt (vecAdd (fun _ => 0) w) p = vecAdd w (pathDelta p)
        rw [h0, execInt_eq_add_delta]
      rw [hcons, vecAdd_apply, List.length_cons, Nat.cast_succ]
      have htri : |w j + pathDelta p j| ≤ |w j| + |pathDelta p j| := abs_add_le _ _
      linarith

/-- Lower and upper displacement bounds along any prefix of a valid transition sequence. -/
theorem execInt_step_bounds {k : ℕ} {W : Finset (IntVec k)} {R : ℕ}
    (hR : maxStep W ≤ R) (x : IntVec k) {p : List (IntVec k)} (hp : ∀ w ∈ p, w ∈ W)
    (j : Fin k) :
    x j - (R : ℤ) * (p.length : ℤ) ≤ execInt x p j ∧
      execInt x p j ≤ x j + (R : ℤ) * (p.length : ℤ) := by
  rw [execInt_eq_add_delta, vecAdd_apply]
  have habs := abs_le.mp (abs_pathDelta_le hR hp j)
  constructor <;> linarith

/-! ## Section 2: Concrete VAS Semantics, Paths, Coverability, and Boundedness -/

/-- A single valid firing step in `ℕ^k` using transition `w ∈ W`. -/
def ValidStep {k : ℕ} (W : Finset (IntVec k)) (v : NatVec k) (w : IntVec k)
    (v' : NatVec k) : Prop :=
  w ∈ W ∧ ∀ j, (v' j : ℤ) = (v j : ℤ) + w j

/-- Inductive predicate asserting that transition list `p` stays in `ℕ^k` from `v₀`. -/
def ValidFrom {k : ℕ} (W : Finset (IntVec k)) : NatVec k → List (IntVec k) → Prop
  | _, [] => True
  | v, w :: ws =>
      w ∈ W ∧ ∃ v' : NatVec k, (∀ j, (v' j : ℤ) = (v j : ℤ) + w j) ∧ ValidFrom W v' ws

/-- A bundled valid VAS firing path witnessing `v₀ →* v` under transition set `W`. -/
structure VASPath {k : ℕ} (W : Finset (IntVec k)) (v₀ v : NatVec k) where
  -- Sequence of transition vectors fired along the path.
  seq : List (IntVec k)
  -- Every intermediate configuration remains non-negative and transitions belong to `W`.
  valid : ValidFrom W v₀ seq
  -- Final configuration reached by executing `seq` from `v₀`.
  end_eq : toIntVec v = execInt (toIntVec v₀) seq

/-- The set of configurations reachable from `v₀` in `W`. -/
def Reachable {k : ℕ} (W : Finset (IntVec k)) (v₀ : NatVec k) : Set (NatVec k) :=
  { v | ∃ p : List (IntVec k), ValidFrom W v₀ p ∧ toIntVec v = execInt (toIntVec v₀) p }

/-- Coverability predicate: `t` is componentwise covered by some reachable marking from `v₀`. -/
def Covers {k : ℕ} (W : Finset (IntVec k)) (v₀ t : NatVec k) : Prop :=
  ∃ v ∈ Reachable W v₀, ∀ j, t j ≤ v j

/-- Boundedness predicate: the reachable set from `v₀` in `W` is finite. -/
def IsBounded {k : ℕ} (W : Finset (IntVec k)) (v₀ : NatVec k) : Prop :=
  (Reachable W v₀).Finite

/-- Membership in `Reachable` is equivalent to nonemptiness of `VASPath`. -/
theorem reachable_iff_nonempty_path {k : ℕ} {W : Finset (IntVec k)} {v₀ v : NatVec k} :
    v ∈ Reachable W v₀ ↔ Nonempty (VASPath W v₀ v) := by
  constructor
  · rintro ⟨p, hv, he⟩
    exact ⟨⟨p, hv, he⟩⟩
  · rintro ⟨⟨p, hv, he⟩⟩
    exact ⟨p, hv, he⟩

/-- The initial configuration is reachable via the empty path. -/
theorem self_mem_reachable {k : ℕ} (W : Finset (IntVec k)) (v₀ : NatVec k) :
    v₀ ∈ Reachable W v₀ :=
  ⟨[], trivial, rfl⟩

/-- Every transition appearing in a `ValidFrom` path belongs to `W`. -/
theorem mem_W_of_validFrom {k : ℕ} {W : Finset (IntVec k)} {v₀ : NatVec k}
    {p : List (IntVec k)} (hp : ValidFrom W v₀ p) {w : IntVec k} (hw : w ∈ p) : w ∈ W := by
  induction p generalizing v₀ with
  | nil => cases hw
  | cons u p ih =>
      rcases hp with ⟨hu, v', _, hv'⟩
      rcases List.mem_cons.mp hw with rfl | hw'
      · exact hu
      · exact ih hv' hw'

/-- If `ValidFrom W v₀ p`, the integer endpoint `execInt (toIntVec v₀) p` is non-negative. -/
theorem nonneg_of_validFrom {k : ℕ} {W : Finset (IntVec k)} {v₀ : NatVec k}
    {p : List (IntVec k)} (hp : ValidFrom W v₀ p) :
    ∀ j, 0 ≤ execInt (toIntVec v₀) p j := by
  induction p generalizing v₀ with
  | nil => intro j; exact Int.natCast_nonneg _
  | cons w p ih =>
      rcases hp with ⟨_, v', hv', hrest⟩
      have hvec : vecAdd (toIntVec v₀) w = toIntVec v' := by
        funext j; exact (hv' j).symm
      simpa [execInt_cons, hvec] using ih hrest

/-- Every `ValidFrom W v₀ p` yields a unique `NatVec k` endpoint matching `execInt`. -/
theorem exists_natVec_of_validFrom {k : ℕ} {W : Finset (IntVec k)} {v₀ : NatVec k}
    {p : List (IntVec k)} (hp : ValidFrom W v₀ p) :
    ∃ v : NatVec k, toIntVec v = execInt (toIntVec v₀) p := by
  refine ⟨fun j => Int.toNat (execInt (toIntVec v₀) p j), ?_⟩
  funext j
  exact Int.toNat_of_nonneg (nonneg_of_validFrom hp j)

/-- Concatenation law for `ValidFrom`. -/
theorem validFrom_append_iff {k : ℕ} {W : Finset (IntVec k)} {v₀ : NatVec k}
    {p q : List (IntVec k)} :
    ValidFrom W v₀ (p ++ q) ↔
      ∃ v : NatVec k, ValidFrom W v₀ p ∧ toIntVec v = execInt (toIntVec v₀) p ∧
        ValidFrom W v q := by
  induction p generalizing v₀ with
  | nil =>
      simp only [List.nil_append, ValidFrom, execInt_nil, true_and]
      constructor
      · intro hq; exact ⟨v₀, rfl, hq⟩
      · rintro ⟨v, hv, hq⟩
        have hvv₀ : v = v₀ := toIntVec_injective hv
        rwa [← hvv₀]
  | cons w p ih =>
      simp only [List.cons_append, ValidFrom, execInt_cons]
      constructor
      · rintro ⟨hw, v', hv', hrest⟩
        have hvec : vecAdd (toIntVec v₀) w = toIntVec v' := by
          funext j; exact (hv' j).symm
        rw [hvec]
        obtain ⟨v, hp', hend, hq⟩ := (ih (v₀ := v')).mp hrest
        exact ⟨v, ⟨hw, v', hv', hp'⟩, hend, hq⟩
      · rintro ⟨v, ⟨hw, v', hv', hp'⟩, hend, hq⟩
        have hvec : vecAdd (toIntVec v₀) w = toIntVec v' := by
          funext j; exact (hv' j).symm
        rw [hvec] at hend
        exact ⟨hw, v', hv', (ih (v₀ := v')).mpr ⟨v, hp', hend, hq⟩⟩

/-- Every prefix of a `ValidFrom` path is also `ValidFrom`. -/
theorem validFrom_prefix {k : ℕ} {W : Finset (IntVec k)} {v₀ : NatVec k}
    {p q : List (IntVec k)} (hpq : ValidFrom W v₀ (p ++ q)) : ValidFrom W v₀ p := by
  obtain ⟨_, hp, _⟩ := validFrom_append_iff.mp hpq
  exact hp

/-- Taking `r` steps preserves `ValidFrom`. -/
theorem validFrom_take {k : ℕ} {W : Finset (IntVec k)} {v₀ : NatVec k}
    {p : List (IntVec k)} (hp : ValidFrom W v₀ p) (r : ℕ) :
    ValidFrom W v₀ (p.take r) := by
  have hsplit : p.take r ++ p.drop r = p := List.take_append_drop r p
  exact validFrom_prefix (hsplit ▸ hp)

/-! ## Section 3: Partial-Coordinate Framework (`ValidOn`, `IsIValid`, `IsIBounded`) -/

/-- Transition sequence `p` starting at `x : IntVec k` keeps all coordinates in `S` non-negative
at every step and uses only transitions from `W`. -/
def ValidOn {k : ℕ} (S : Finset (Fin k)) (W : Finset (IntVec k)) :
    IntVec k → List (IntVec k) → Prop
  | x, [] => ∀ j ∈ S, 0 ≤ x j
  | x, w :: ws => (∀ j ∈ S, 0 ≤ x j) ∧ w ∈ W ∧ ValidOn S W (vecAdd x w) ws

/-- Transition sequence `p` starting at `x : IntVec k` keeps all coordinates in `S` within
`[0, B)` at every intermediate and final configuration. -/
def BoundedOn {k : ℕ} (S : Finset (Fin k)) (B : ℤ) (W : Finset (IntVec k)) :
    IntVec k → List (IntVec k) → Prop
  | x, [] => ∀ j ∈ S, 0 ≤ x j ∧ x j < B
  | x, w :: ws => (∀ j ∈ S, 0 ≤ x j ∧ x j < B) ∧ w ∈ W ∧ BoundedOn S B W (vecAdd x w) ws

/-- Partial-coordinate covering predicate on subset `S`. -/
def CoversOn {k : ℕ} (S : Finset (Fin k)) (t x : IntVec k) : Prop :=
  ∀ j ∈ S, t j ≤ x j

/-- The canonical prefix coordinate set `{j : Fin k | j.val < i}`. -/
def prefixCoords {k : ℕ} (i : ℕ) : Finset (Fin k) :=
  Finset.univ.filter (fun j : Fin k => j.val < i)

/-- Rackoff's `i`-valid path predicate: non-negative on all coordinates `j < i`. -/
def IsIValid {k : ℕ} (i : ℕ) (W : Finset (IntVec k)) (x : IntVec k)
    (p : List (IntVec k)) : Prop :=
  ValidOn (prefixCoords i) W x p

/-- Rackoff's `(i, B)`-bounded path predicate: values in `[0, B)` on all coordinates `j < i`. -/
def IsIBounded {k : ℕ} (i : ℕ) (B : ℤ) (W : Finset (IntVec k)) (x : IntVec k)
    (p : List (IntVec k)) : Prop :=
  BoundedOn (prefixCoords i) B W x p

/-- Rackoff's `i`-coverability predicate: covers `t` on coordinates `j < i` via an `i`-valid path. -/
def CoversI {k : ℕ} (i : ℕ) (W : Finset (IntVec k)) (v₀ t : NatVec k) : Prop :=
  ∃ p : List (IntVec k), IsIValid i W (toIntVec v₀) p ∧
    CoversOn (prefixCoords i) (toIntVec t) (execInt (toIntVec v₀) p)

/-- When `k ≤ i`, `prefixCoords i` covers all `k` coordinates. -/
theorem prefixCoords_ge {k i : ℕ} (hi : k ≤ i) :
    prefixCoords (k := k) i = Finset.univ := by
  ext j
  simp [prefixCoords, Nat.lt_of_lt_of_le j.isLt hi]

/-- Cardinality of `prefixCoords i` for `i ≤ k`. -/
theorem prefixCoords_card {k i : ℕ} (hi : i ≤ k) :
    (prefixCoords (k := k) i).card = i := by
  have hbij : Finset.image (fun m : Fin i => (⟨m.val, lt_of_lt_of_le m.isLt hi⟩ : Fin k))
      Finset.univ = prefixCoords (k := k) i := by
    ext j
    simp only [Finset.mem_image, Finset.mem_univ, true_and, prefixCoords, Finset.mem_filter]
    constructor
    · rintro ⟨m, rfl⟩; exact m.isLt
    · intro hj; exact ⟨⟨j.val, hj⟩, Fin.ext rfl⟩
  rw [← hbij, Finset.card_image_of_injective]
  · simp
  · intro a b hab
    exact Fin.ext (by simpa using congrArg Fin.val hab)

/-- Monotonicity in the coordinate subset for `ValidOn`. -/
theorem validOn_subset {k : ℕ} {S' S : Finset (Fin k)} (hsub : S' ⊆ S)
    {W : Finset (IntVec k)} {x : IntVec k} {p : List (IntVec k)}
    (hp : ValidOn S W x p) : ValidOn S' W x p := by
  induction p generalizing x with
  | nil => exact fun j hj => hp j (hsub hj)
  | cons w p ih =>
      rcases hp with ⟨hx, hw, hrest⟩
      exact ⟨fun j hj => hx j (hsub hj), hw, ih hrest⟩

/-- Monotonicity in the coordinate subset for `CoversOn`. -/
theorem coversOn_subset {k : ℕ} {S' S : Finset (Fin k)} (hsub : S' ⊆ S)
    {t x : IntVec k} (h : CoversOn S t x) : CoversOn S' t x :=
  fun j hj => h j (hsub hj)

/-- Every `BoundedOn` path is `ValidOn`. -/
theorem validOn_of_boundedOn {k : ℕ} {S : Finset (Fin k)} {B : ℤ} {W : Finset (IntVec k)}
    {x : IntVec k} {p : List (IntVec k)} (hp : BoundedOn S B W x p) : ValidOn S W x p := by
  induction p generalizing x with
  | nil => exact fun j hj => (hp j hj).1
  | cons w p ih =>
      rcases hp with ⟨hx, hw, hrest⟩
      exact ⟨fun j hj => (hx j hj).1, hw, ih hrest⟩

/-- Every `(i, B)`-bounded path is `i`-valid. -/
theorem isIValid_of_isIBounded {k i : ℕ} {B : ℤ} {W : Finset (IntVec k)}
    {x : IntVec k} {p : List (IntVec k)} (hp : IsIBounded i B W x p) :
    IsIValid i W x p :=
  validOn_of_boundedOn hp

/-- Transitions of a `ValidOn` path belong to `W`. -/
theorem mem_W_of_validOn {k : ℕ} {S : Finset (Fin k)} {W : Finset (IntVec k)}
    {x : IntVec k} {p : List (IntVec k)} (hp : ValidOn S W x p)
    {w : IntVec k} (hw : w ∈ p) : w ∈ W := by
  induction p generalizing x with
  | nil => cases hw
  | cons u p ih =>
      rcases hp with ⟨_, hu, hrest⟩
      rcases List.mem_cons.mp hw with rfl | hw'
      · exact hu
      · exact ih hrest hw'

/-- Equivalence between `ValidOn` and prefix non-negativity at every step `r ≤ p.length`. -/
theorem validOn_iff_forall_prefix {k : ℕ} (S : Finset (Fin k)) (W : Finset (IntVec k))
    (x : IntVec k) (p : List (IntVec k)) :
    ValidOn S W x p ↔
      (∀ w ∈ p, w ∈ W) ∧ ∀ r ≤ p.length, ∀ j ∈ S, 0 ≤ execInt x (p.take r) j := by
  induction p generalizing x with
  | nil =>
      simp only [ValidOn, List.not_mem_nil, IsEmpty.forall_iff, implies_true,
        List.length_nil, Nat.le_zero, List.take_nil, execInt_nil, true_and]
      constructor
      · intro hx r hr; subst hr; exact hx
      · intro h; exact h 0 rfl
  | cons w p ih =>
      simp only [ValidOn, ih]
      constructor
      · rintro ⟨hx, hw, hmem, hpref⟩
        refine ⟨fun u hu => ?_, fun r hr j hj => ?_⟩
        · rcases List.mem_cons.mp hu with rfl | hu'
          · exact hw
          · exact hmem u hu'
        · cases r with
          | zero => exact hx j hj
          | succ r' =>
              have hr' : r' ≤ p.length := Nat.le_of_succ_le_succ hr
              simpa [List.take_succ_cons, execInt_cons] using hpref r' hr' j hj
      · rintro ⟨hmem, hpref⟩
        refine ⟨fun j hj => hpref 0 (Nat.zero_le _) j hj, hmem w (List.mem_cons_self ..),
          fun u hu => hmem u (List.mem_cons_of_mem _ hu), fun r hr j hj => ?_⟩
        simpa [List.take_succ_cons, execInt_cons] using hpref (r + 1) (Nat.succ_le_succ hr) j hj

/-- Equivalence between `BoundedOn` and prefix `< B` bounds at every step `r ≤ p.length`. -/
theorem boundedOn_iff_forall_prefix {k : ℕ} (S : Finset (Fin k)) (B : ℤ)
    (W : Finset (IntVec k)) (x : IntVec k) (p : List (IntVec k)) :
    BoundedOn S B W x p ↔
      (∀ w ∈ p, w ∈ W) ∧
        ∀ r ≤ p.length, ∀ j ∈ S, 0 ≤ execInt x (p.take r) j ∧ execInt x (p.take r) j < B := by
  induction p generalizing x with
  | nil =>
      simp only [BoundedOn, List.not_mem_nil, IsEmpty.forall_iff, implies_true,
        List.length_nil, Nat.le_zero, List.take_nil, execInt_nil, true_and]
      constructor
      · intro hx r hr; subst hr; exact hx
      · intro h; exact h 0 rfl
  | cons w p ih =>
      simp only [BoundedOn, ih]
      constructor
      · rintro ⟨hx, hw, hmem, hpref⟩
        refine ⟨fun u hu => ?_, fun r hr j hj => ?_⟩
        · rcases List.mem_cons.mp hu with rfl | hu'
          · exact hw
          · exact hmem u hu'
        · cases r with
          | zero => exact hx j hj
          | succ r' =>
              have hr' : r' ≤ p.length := Nat.le_of_succ_le_succ hr
              simpa [List.take_succ_cons, execInt_cons] using hpref r' hr' j hj
      · rintro ⟨hmem, hpref⟩
        refine ⟨fun j hj => hpref 0 (Nat.zero_le _) j hj, hmem w (List.mem_cons_self ..),
          fun u hu => hmem u (List.mem_cons_of_mem _ hu), fun r hr j hj => ?_⟩
        simpa [List.take_succ_cons, execInt_cons] using hpref (r + 1) (Nat.succ_le_succ hr) j hj

/-- `ValidOn S W x p` depends only on coordinates of `x` in `S`. -/
theorem validOn_congr_on {k : ℕ} {S : Finset (Fin k)} {W : Finset (IntVec k)}
    {x y : IntVec k} (hxy : ∀ j ∈ S, x j = y j) {p : List (IntVec k)} :
    ValidOn S W x p ↔ ValidOn S W y p := by
  induction p generalizing x y with
  | nil =>
      simp only [ValidOn]
      constructor <;> intro h j hj <;> [rw [← hxy j hj]; rw [hxy j hj]] <;> exact h j hj
  | cons w p ih =>
      simp only [ValidOn]
      have hxy' : ∀ j ∈ S, vecAdd x w j = vecAdd y w j := fun j hj => by
        simp [vecAdd_apply, hxy j hj]
      constructor
      · rintro ⟨hx, hw, hp⟩
        exact ⟨fun j hj => hxy j hj ▸ hx j hj, hw, (ih hxy').mp hp⟩
      · rintro ⟨hy, hw, hp⟩
        exact ⟨fun j hj => (hxy j hj).symm ▸ hy j hj, hw, (ih hxy').mpr hp⟩

/-- `execInt` on coordinate `j` depends only on `x j` and `p`. -/
theorem execInt_coord_eq_of_eq {k : ℕ} {x y : IntVec k} {j : Fin k}
    (hxy : x j = y j) (p : List (IntVec k)) :
    execInt x p j = execInt y p j := by
  rw [execInt_eq_add_delta, execInt_eq_add_delta, vecAdd_apply, vecAdd_apply, hxy]

/-- Concatenation law for `ValidOn`. -/
theorem validOn_append_iff {k : ℕ} {S : Finset (Fin k)} {W : Finset (IntVec k)}
    {x : IntVec k} {p q : List (IntVec k)} :
    ValidOn S W x (p ++ q) ↔ ValidOn S W x p ∧ ValidOn S W (execInt x p) q := by
  induction p generalizing x with
  | nil =>
      simp only [List.nil_append, ValidOn, execInt_nil]
      constructor
      · intro hq
        refine ⟨fun j hj => ?_, hq⟩
        cases q with
        | nil => exact hq j hj
        | cons w q' => exact hq.1 j hj
      · rintro ⟨_, hq⟩; exact hq
  | cons w p ih =>
      simp only [List.cons_append, ValidOn, execInt_cons, ih]
      tauto

/-- Concatenation law for `BoundedOn`. -/
theorem boundedOn_append_iff {k : ℕ} {S : Finset (Fin k)} {B : ℤ} {W : Finset (IntVec k)}
    {x : IntVec k} {p q : List (IntVec k)} :
    BoundedOn S B W x (p ++ q) ↔ BoundedOn S B W x p ∧ BoundedOn S B W (execInt x p) q := by
  induction p generalizing x with
  | nil =>
      simp only [List.nil_append, BoundedOn, execInt_nil]
      constructor
      · intro hq
        refine ⟨fun j hj => ?_, hq⟩
        cases q with
        | nil => exact hq j hj
        | cons w q' => exact hq.1 j hj
      · rintro ⟨_, hq⟩; exact hq
  | cons w p ih =>
      simp only [List.cons_append, BoundedOn, execInt_cons, ih]
      tauto

/-- `ValidOn Finset.univ` on an embedded `NatVec` agrees with `ValidFrom`. -/
theorem validOn_univ_iff_validFrom {k : ℕ} {W : Finset (IntVec k)}
    (v₀ : NatVec k) (p : List (IntVec k)) :
    ValidOn Finset.univ W (toIntVec v₀) p ↔ ValidFrom W v₀ p := by
  induction p generalizing v₀ with
  | nil =>
      simp only [ValidOn, ValidFrom, Finset.mem_univ, toIntVec_apply, true_imp_iff, iff_true]
      intro j; exact Int.natCast_nonneg _
  | cons w p ih =>
      simp only [ValidOn, ValidFrom, Finset.mem_univ, toIntVec_apply, true_imp_iff]
      constructor
      · rintro ⟨_, hw, hp⟩
        refine ⟨hw, fun j => Int.toNat (vecAdd (toIntVec v₀) w j), fun j => ?_, ?_⟩
        · have h0 : 0 ≤ vecAdd (toIntVec v₀) w j := by
            cases p with
            | nil => exact hp j (Finset.mem_univ j)
            | cons u p' => exact hp.1 j (Finset.mem_univ j)
          exact Int.toNat_of_nonneg h0
        · have hvec : toIntVec (fun j => Int.toNat (vecAdd (toIntVec v₀) w j)) =
              vecAdd (toIntVec v₀) w := by
            funext j
            have h0 : 0 ≤ vecAdd (toIntVec v₀) w j := by
              cases p with
              | nil => exact hp j (Finset.mem_univ j)
              | cons u p' => exact hp.1 j (Finset.mem_univ j)
            exact Int.toNat_of_nonneg h0
          exact (ih _).mp (hvec ▸ hp)
      · rintro ⟨hw, v', hv', hrest⟩
        refine ⟨fun j => Int.natCast_nonneg _, hw, ?_⟩
        have hvec : vecAdd (toIntVec v₀) w = toIntVec v' := by
          funext j; exact (hv' j).symm
        rw [hvec]
        exact (ih v').mpr hrest

/-- At `i = k`, `IsIValid k` matches `ValidFrom`. -/
theorem isIValid_k_iff_validFrom {k : ℕ} {W : Finset (IntVec k)}
    (v₀ : NatVec k) (p : List (IntVec k)) :
    IsIValid k W (toIntVec v₀) p ↔ ValidFrom W v₀ p := by
  simp only [IsIValid, prefixCoords_ge (le_refl k)]
  exact validOn_univ_iff_validFrom v₀ p

/-- At `i = k`, `CoversI k` is equivalent to `Covers`. -/
theorem coversI_k_iff_covers {k : ℕ} {W : Finset (IntVec k)} {v₀ t : NatVec k} :
    CoversI k W v₀ t ↔ Covers W v₀ t := by
  constructor
  · rintro ⟨p, hp, hcov⟩
    have hvp : ValidFrom W v₀ p := (isIValid_k_iff_validFrom v₀ p).mp hp
    obtain ⟨v, hv⟩ := exists_natVec_of_validFrom hvp
    refine ⟨v, ⟨p, hvp, hv⟩, fun j => ?_⟩
    have hj : j ∈ prefixCoords (k := k) k := by
      rw [prefixCoords_ge (le_refl k)]; exact Finset.mem_univ j
    have hcovj := hcov j hj
    rw [← hv] at hcovj
    exact Int.ofNat_le.mp hcovj
  · rintro ⟨v, ⟨p, hp, hv⟩, hcov⟩
    refine ⟨p, (isIValid_k_iff_validFrom v₀ p).mpr hp, fun j _ => ?_⟩
    rw [← hv]
    exact Int.ofNat_le.mpr (hcov j)

/-- Upward monotonicity on `S`: increasing initial coordinates in `S` preserves `ValidOn S`. -/
theorem validOn_monotone {k : ℕ} {S : Finset (Fin k)} {W : Finset (IntVec k)}
    {x y : IntVec k} (hxy : ∀ j ∈ S, x j ≤ y j) {p : List (IntVec k)}
    (hp : ValidOn S W x p) :
    ValidOn S W y p ∧ ∀ j ∈ S, execInt x p j ≤ execInt y p j := by
  induction p generalizing x y with
  | nil =>
      refine ⟨fun j hj => le_trans (hp j hj) (hxy j hj), hxy⟩
  | cons w p ih =>
      rcases hp with ⟨hx, hw, hrest⟩
      have hxy' : ∀ j ∈ S, vecAdd x w j ≤ vecAdd y w j := fun j hj => by
        simp only [vecAdd_apply]; linarith [hxy j hj]
      obtain ⟨ih₁, ih₂⟩ := ih hxy' hrest
      exact ⟨⟨fun j hj => le_trans (hx j hj) (hxy j hj), hw, ih₁⟩, ih₂⟩

/-- **Upward Monotonicity (`vas_path_monotone`):** if `v₀ ≤ v₀'` componentwise, any valid firing
sequence from `v₀` is valid from `v₀'` and lands at a configuration `v' ≥ v`. -/
theorem vas_path_monotone {k : ℕ} {W : Finset (IntVec k)} {v₀ v₀' v : NatVec k}
    (hle : vecLe v₀ v₀') {p : List (IntVec k)}
    (hp : ValidFrom W v₀ p) (hv : toIntVec v = execInt (toIntVec v₀) p) :
    ∃ v' : NatVec k, ValidFrom W v₀' p ∧ toIntVec v' = execInt (toIntVec v₀') p ∧ vecLe v v' := by
  have hS : ValidOn Finset.univ W (toIntVec v₀) p :=
    (validOn_univ_iff_validFrom v₀ p).mpr hp
  have hxy : ∀ j ∈ (Finset.univ : Finset (Fin k)), toIntVec v₀ j ≤ toIntVec v₀' j :=
    fun j _ => Int.ofNat_le.mpr (hle j)
  obtain ⟨hS', hle_end⟩ := validOn_monotone hxy hS
  have hp' : ValidFrom W v₀' p := (validOn_univ_iff_validFrom v₀' p).mp hS'
  obtain ⟨v', hv'⟩ := exists_natVec_of_validFrom hp'
  refine ⟨v', hp', hv', fun j => ?_⟩
  have h1 := hle_end j (Finset.mem_univ j)
  rw [← hv, ← hv'] at h1
  exact Int.ofNat_le.mp h1

/-- Pigeonhole loop excision lemma for `ValidOn S`: if `p` stays strictly below `B` on `S` and
`p.length ≥ B ^ S.card`, or if two step configurations agree on `S`, excising `[a, b)` preserves
`ValidOn S`, exact endpoint values on `S`, and `CoversOn S`. -/
theorem validOn_excise_loop {k : ℕ} {S : Finset (Fin k)} {W : Finset (IntVec k)}
    {x : IntVec k} {p : List (IntVec k)} (hp : ValidOn S W x p)
    {a b : ℕ} (hab : a ≤ b) (hb : b ≤ p.length)
    (heq : ∀ j ∈ S, execInt x (p.take a) j = execInt x (p.take b) j) :
    let p' := p.take a ++ p.drop b
    ValidOn S W x p' ∧ p'.length = p.length - (b - a) ∧
      (∀ j ∈ S, execInt x p' j = execInt x p j) := by
  have hsplit_b : p = p.take b ++ p.drop b := (List.take_append_drop b p).symm
  have hp_split : ValidOn S W x (p.take b ++ p.drop b) := hsplit_b ▸ hp
  obtain ⟨hpb, hdrop⟩ := validOn_append_iff.mp hp_split
  have htake_ab : (p.take b).take a = p.take a := by
    rw [List.take_take, min_eq_left hab]
  have hsplit_a : p.take b = p.take a ++ (p.take b).drop a := by
    simpa [htake_ab] using (List.take_append_drop a (p.take b)).symm
  have hpa : ValidOn S W x (p.take a) := by
    rw [hsplit_a] at hpb
    exact (validOn_append_iff.mp hpb).1
  have hdrop' : ValidOn S W (execInt x (p.take a)) (p.drop b) :=
    (validOn_congr_on heq).mpr hdrop
  have hp' : ValidOn S W x (p.take a ++ p.drop b) :=
    validOn_append_iff.mpr ⟨hpa, hdrop'⟩
  have hlen : (p.take a ++ p.drop b).length = p.length - (b - a) := by
    rw [List.length_append, List.length_take, List.length_drop, min_eq_left (le_trans hab hb)]
    omega
  have hend : ∀ j ∈ S, execInt x (p.take a ++ p.drop b) j = execInt x p j := by
    intro j hj
    rw [execInt_append, execInt_coord_eq_of_eq (heq j hj)]
    conv_rhs => rw [hsplit_b, execInt_append]
  exact ⟨hp', hlen, hend⟩

/-- Prefix-boundedness transfers when excising a loop inside `[0, b)` before reaching `b`. -/
theorem boundedOn_excise_loop {k : ℕ} {S : Finset (Fin k)} {B : ℤ} {W : Finset (IntVec k)}
    {x : IntVec k} {p : List (IntVec k)} (hp : BoundedOn S B W x p)
    {a b : ℕ} (hab : a ≤ b) (_hb : b ≤ p.length)
    (heq : ∀ j ∈ S, execInt x (p.take a) j = execInt x (p.take b) j) :
    BoundedOn S B W x (p.take a ++ p.drop b) := by
  have hsplit_b : p = p.take b ++ p.drop b := (List.take_append_drop b p).symm
  have hp_split : BoundedOn S B W x (p.take b ++ p.drop b) := hsplit_b ▸ hp
  obtain ⟨hpb, hdrop⟩ := boundedOn_append_iff.mp hp_split
  have htake_ab : (p.take b).take a = p.take a := by
    rw [List.take_take, min_eq_left hab]
  have hsplit_a : p.take b = p.take a ++ (p.take b).drop a := by
    simpa [htake_ab] using (List.take_append_drop a (p.take b)).symm
  have hpa : BoundedOn S B W x (p.take a) := by
    rw [hsplit_a] at hpb
    exact (boundedOn_append_iff.mp hpb).1
  have hdrop_iff := (boundedOn_iff_forall_prefix S B W (execInt x (p.take b)) (p.drop b)).mp hdrop
  have hdrop' : BoundedOn S B W (execInt x (p.take a)) (p.drop b) := by
    rw [boundedOn_iff_forall_prefix]
    refine ⟨hdrop_iff.1, fun r hr j hj => ?_⟩
    rw [execInt_coord_eq_of_eq (heq j hj)]
    exact hdrop_iff.2 r hr j hj
  exact boundedOn_append_iff.mpr ⟨hpa, hdrop'⟩

/-- Bounded-length paths that stay below `B` on `S` can be shortened to length `< B ^ S.card`. -/
theorem shorten_boundedOn {k : ℕ} {S : Finset (Fin k)} {B : ℕ} (_hB : 1 ≤ B)
    {W : Finset (IntVec k)} {x : IntVec k} {p : List (IntVec k)}
    (hp : BoundedOn S (B : ℤ) W x p) :
    ∃ p' : List (IntVec k), p'.length < B ^ S.card ∧
      BoundedOn S (B : ℤ) W x p' ∧ (∀ j ∈ S, execInt x p' j = execInt x p j) := by
  induction hlen : p.length using Nat.strong_induction_on generalizing p with
  | h m ih =>
      by_cases hlt : p.length < B ^ S.card
      · exact ⟨p, hlt, hp, fun _ _ => rfl⟩
      · have hge : B ^ S.card ≤ p.length := Nat.le_of_not_lt hlt
        have hp_pref := (boundedOn_iff_forall_prefix S (B : ℤ) W x p).mp hp
        let state : Fin (p.length + 1) → ({ j : Fin k // j ∈ S } → Fin B) :=
          fun r j => ⟨Int.toNat (execInt x (p.take r.val) j.1), by
            have hr := hp_pref.2 r.val (Nat.le_of_lt_succ r.isLt) j.1 j.2
            exact Int.ofNat_lt.mp (by rw [Int.toNat_of_nonneg hr.1]; exact hr.2)⟩
        have hcard : Fintype.card ({ j : Fin k // j ∈ S } → Fin B) <
            Fintype.card (Fin (p.length + 1)) := by
          simp only [Fintype.card_fun, Fintype.card_coe, Fintype.card_fin]
          exact Nat.lt_succ_of_le hge
        obtain ⟨r₁, r₂, hne, hstate⟩ := Fintype.exists_ne_map_eq_of_card_lt state hcard
        have hord : r₁.val < r₂.val ∨ r₂.val < r₁.val := Nat.lt_or_gt.mp (Fin.val_ne_of_ne hne)
        have hpair : ∃ a b : ℕ, a < b ∧ b ≤ p.length ∧
            ∀ j ∈ S, execInt x (p.take a) j = execInt x (p.take b) j := by
          rcases hord with h12 | h21
          · refine ⟨r₁.val, r₂.val, h12, Nat.le_of_lt_succ r₂.isLt, fun j hj => ?_⟩
            have h0₁ := (hp_pref.2 r₁.val (Nat.le_of_lt_succ r₁.isLt) j hj).1
            have h0₂ := (hp_pref.2 r₂.val (Nat.le_of_lt_succ r₂.isLt) j hj).1
            have hfeq := congrArg Fin.val (congrFun hstate ⟨j, hj⟩)
            dsimp only [state] at hfeq
            have hcast := congrArg (fun n : ℕ => (n : ℤ)) hfeq
            simpa [Int.toNat_of_nonneg h0₁, Int.toNat_of_nonneg h0₂] using hcast
          · refine ⟨r₂.val, r₁.val, h21, Nat.le_of_lt_succ r₁.isLt, fun j hj => ?_⟩
            have h0₁ := (hp_pref.2 r₁.val (Nat.le_of_lt_succ r₁.isLt) j hj).1
            have h0₂ := (hp_pref.2 r₂.val (Nat.le_of_lt_succ r₂.isLt) j hj).1
            have hfeq := congrArg Fin.val (congrFun hstate ⟨j, hj⟩)
            dsimp only [state] at hfeq
            have hcast := congrArg (fun n : ℕ => (n : ℤ)) hfeq.symm
            simpa [Int.toNat_of_nonneg h0₂, Int.toNat_of_nonneg h0₁] using hcast
        rcases hpair with ⟨a, b, hab, hb, heq⟩
        have hloop := validOn_excise_loop (validOn_of_boundedOn hp) (le_of_lt hab) hb heq
        have hbd' := boundedOn_excise_loop hp (le_of_lt hab) hb heq
        have hlt_len : (p.take a ++ p.drop b).length < m := by
          rw [hloop.2.1, hlen]
          omega
        obtain ⟨p', hp'len, hp'bd, hp'end⟩ := ih _ hlt_len hbd' rfl
        exact ⟨p', hp'len, hp'bd, fun j hj => (hp'end j hj).trans (hloop.2.2 j hj)⟩

/-- Any `ValidOn S` path that reaches `< B` strictly before its final state can be shortened so its
length is `≤ B ^ S.card` while preserving the final configuration on `S`. -/
theorem shorten_prefix_until_threshold {k : ℕ} {S : Finset (Fin k)} {B : ℕ} (hB : 1 ≤ B)
    {W : Finset (IntVec k)} {x : IntVec k} {p : List (IntVec k)}
    (hp : ValidOn S W x p)
    (hstrict : ∀ r < p.length, ∀ j ∈ S, execInt x (p.take r) j < (B : ℤ)) :
    ∃ p' : List (IntVec k), p'.length ≤ B ^ S.card ∧
      ValidOn S W x p' ∧ (∀ j ∈ S, execInt x p' j = execInt x p j) := by
  cases p using List.reverseRecOn with
  | nil =>
      refine ⟨[], Nat.zero_le _, hp, fun _ _ => rfl⟩
  | append_singleton q w =>
      have hsplit := validOn_append_iff.mp hp
      have hq_val : ValidOn S W x q := hsplit.1
      have hq_pref := (validOn_iff_forall_prefix S W x q).mp hq_val
      have hq_bd : BoundedOn S (B : ℤ) W x q := by
        rw [boundedOn_iff_forall_prefix]
        refine ⟨hq_pref.1, fun r hr j hj => ⟨hq_pref.2 r hr j hj, ?_⟩⟩
        have hlt_len : r < (q ++ [w]).length := by
          rw [List.length_append, List.length_singleton]; omega
        have htake : (q ++ [w]).take r = q.take r := List.take_append_of_le_length hr
        simpa [htake] using hstrict r hlt_len j hj
      obtain ⟨q', hq'len, hq'bd, hq'end⟩ := shorten_boundedOn hB hq_bd
      have hw_val : ValidOn S W (execInt x q') [w] :=
        (validOn_congr_on hq'end).mpr hsplit.2
      refine ⟨q' ++ [w], ?_, validOn_append_iff.mpr ⟨validOn_of_boundedOn hq'bd, hw_val⟩,
        fun j hj => ?_⟩
      · rw [List.length_append, List.length_singleton]; omega
      · rw [execInt_append, execInt_append, execInt_coord_eq_of_eq (hq'end j hj)]

/-! ## Section 4: Karp–Miller Self-Covering Characterization of Unboundedness -/

private theorem konig_list_lemma {α : Type*} [Finite α] (P : List α → Prop)
    (hpref : ∀ l a, P (l ++ [a]) → P l) (hinf : Set.Infinite { l : List α | P l }) :
    ∃ f : ℕ → List α, (∀ n, P (f n)) ∧ (∀ n, (f n).length = n) ∧
      (∀ n, ∃ a : α, f (n + 1) = f n ++ [a]) := by
  classical
  let HasInfExt : List α → Prop := fun l => Set.Infinite { m : List α | P (l ++ m) }
  have h0 : HasInfExt [] := by simpa [HasInfExt] using hinf
  have hext : ∀ l, HasInfExt l → ∃ a : α, HasInfExt (l ++ [a]) := by
    intro l hl
    have hl_ne : Set.Infinite { m : List α | P (l ++ m) ∧ m ≠ [] } := by
      have hdiff : ({ m : List α | P (l ++ m) } \ {[]}) ⊆ { m : List α | P (l ++ m) ∧ m ≠ [] } := by
        intro m hm
        exact ⟨hm.1, fun h => hm.2 (Set.mem_singleton_iff.mpr h)⟩
      exact (hl.sdiff (Set.finite_singleton [])).mono hdiff
    by_contra hnone
    push Not at hnone
    have hfin_union : Set.Finite (⋃ a : α, (fun m' : List α => a :: m') ''
        { m' : List α | P ((l ++ [a]) ++ m') }) := by
      refine Set.finite_iUnion fun a => ?_
      exact (Set.not_infinite.mp (hnone a)).image _
    have hsub : { m : List α | P (l ++ m) ∧ m ≠ [] } ⊆
        ⋃ a : α, (fun m' : List α => a :: m') '' { m' : List α | P ((l ++ [a]) ++ m') } := by
      rintro m ⟨hmP, hmne⟩
      cases m with
      | nil => exact absurd rfl hmne
      | cons a m' =>
          refine Set.mem_iUnion.mpr ⟨a, m', ?_, rfl⟩
          simpa [List.append_assoc] using hmP
    exact hl_ne (Set.Finite.subset hfin_union hsub)
  let next : { l : List α // HasInfExt l } → { l : List α // HasInfExt l } :=
    fun s => ⟨s.1 ++ [Classical.choose (hext s.1 s.2)],
      Classical.choose_spec (hext s.1 s.2)⟩
  let seq : ℕ → { l : List α // HasInfExt l } := Nat.rec ⟨[], h0⟩ (fun _ s => next s)
  have hP_of_ext : ∀ l, HasInfExt l → P l := by
    intro l hl
    obtain ⟨m, hm⟩ := hl.nonempty
    clear hl
    induction m using List.reverseRecOn generalizing l with
    | nil => simpa using hm
    | append_singleton m a ih =>
        have hstep : P ((l ++ m) ++ [a]) := by simpa [List.append_assoc] using hm
        exact ih l (hpref (l ++ m) a hstep)
  refine ⟨fun n => (seq n).1, fun n => hP_of_ext _ (seq n).2, fun n => ?_, fun n => ?_⟩
  · induction n with
    | zero => rfl
    | succ n ih =>
        change ((seq n).1 ++ [Classical.choose (hext (seq n).1 (seq n).2)]).length = n + 1
        simp [ih]
  · exact ⟨Classical.choose (hext (seq n).1 (seq n).2), rfl⟩

private theorem stepChain_take_eq {α : Type*} (f : ℕ → List α)
    (hlen : ∀ n, (f n).length = n) (hstep : ∀ n, ∃ a, f (n + 1) = f n ++ [a]) :
    ∀ m n, m ≤ n → (f n).take m = f m := by
  intro m n hmn
  induction n generalizing m with
  | zero =>
      have hm : m = 0 := Nat.le_zero.mp hmn
      subst hm
      rw [List.length_eq_zero_iff.mp (hlen 0), List.take_nil]
  | succ n ih =>
      rcases Nat.eq_or_lt_of_le hmn with rfl | hlt
      · exact List.take_of_length_le (le_of_eq (hlen (n + 1)))
      · obtain ⟨a, ha⟩ := hstep n
        have hle : m ≤ n := Nat.lt_succ_iff.mp hlt
        rw [ha, List.take_append_of_le_length (by rw [hlen n]; exact hle)]
        exact ih m hle

/-- **Karp–Miller Self-Covering Characterization (`unbounded_iff_exists_self_covering`):**
a VAS `(W, v₀)` has infinitely many reachable configurations if and only if there exists a valid
path `v₀ →* u →+ u'` where `u ≤ u'` componentwise and `u ≠ u'` (at least one coordinate increases
strictly). -/
theorem unbounded_iff_exists_self_covering {k : ℕ} (W : Finset (IntVec k)) (v₀ : NatVec k) :
    ¬ IsBounded W v₀ ↔
      ∃ p₁ p₂ : List (IntVec k), p₂ ≠ [] ∧ ValidFrom W v₀ (p₁ ++ p₂) ∧
        intVecLt (execInt (toIntVec v₀) p₁) (execInt (toIntVec v₀) (p₁ ++ p₂)) := by
  constructor
  · intro hunb
    classical
    by_contra hno
    let Good : List { w : IntVec k // w ∈ W } → Prop := fun ls =>
      let p := ls.map Subtype.val
      ValidFrom W v₀ p ∧ ∀ a b : ℕ, a < b → b ≤ p.length →
        ¬ intVecLe (execInt (toIntVec v₀) (p.take a)) (execInt (toIntVec v₀) (p.take b))
    have hpref : ∀ ls a, Good (ls ++ [a]) → Good ls := by
      intro ls a ⟨hv, hno_le⟩
      have hp_eq : (ls ++ [a]).map Subtype.val = ls.map Subtype.val ++ [a.1] := by simp
      have hv' : ValidFrom W v₀ (ls.map Subtype.val) :=
        validFrom_prefix (hp_eq ▸ hv)
      refine ⟨hv', fun i j hij hjle hle => ?_⟩
      have hi_le : i ≤ (ls.map Subtype.val).length := le_trans (le_of_lt hij) hjle
      have hj_le' : j ≤ ((ls ++ [a]).map Subtype.val).length := by
        rw [hp_eq, List.length_append, List.length_singleton]; omega
      have hti : ((ls ++ [a]).map Subtype.val).take i = (ls.map Subtype.val).take i := by
        rw [hp_eq, List.take_append_of_le_length hi_le]
      have htj : ((ls ++ [a]).map Subtype.val).take j = (ls.map Subtype.val).take j := by
        rw [hp_eq, List.take_append_of_le_length hjle]
      exact hno_le i j hij hj_le' (by rw [hti, htj]; exact hle)
    have hgood_inf : Set.Infinite { ls : List { w : IntVec k // w ∈ W } | Good ls } := by
      have hreach_inf : Set.Infinite (Reachable W v₀) := hunb
      let hex (v : Reachable W v₀) : ∃ n : ℕ, ∃ p : List (IntVec k),
          p.length = n ∧ ValidFrom W v₀ p ∧ toIntVec v.1 = execInt (toIntVec v₀) p := by
        obtain ⟨p, hp, hv⟩ := v.2
        exact ⟨p.length, p, rfl, hp, hv⟩
      let pmin (v : Reachable W v₀) : List (IntVec k) :=
        Classical.choose (Nat.find_spec (hex v))
      have hpmin (v : Reachable W v₀) :
          (pmin v).length = Nat.find (hex v) ∧ ValidFrom W v₀ (pmin v) ∧
            toIntVec v.1 = execInt (toIntVec v₀) (pmin v) :=
        Classical.choose_spec (Nat.find_spec (hex v))
      let embedPath : Reachable W v₀ → List { w : IntVec k // w ∈ W } := fun v =>
        (pmin v).pmap (fun w hw => ⟨w, hw⟩)
          (fun w hw => mem_W_of_validFrom (hpmin v).2.1 hw)
      have hmap_val : ∀ v : Reachable W v₀, (embedPath v).map Subtype.val = pmin v := by
        intro v
        simp [embedPath, List.map_pmap]
      have hembed_good : ∀ v : Reachable W v₀, Good (embedPath v) := by
        intro v
        rw [show Good (embedPath v) ↔ ValidFrom W v₀ (pmin v) ∧
            ∀ a b : ℕ, a < b → b ≤ (pmin v).length →
              ¬ intVecLe (execInt (toIntVec v₀) ((pmin v).take a))
                  (execInt (toIntVec v₀) ((pmin v).take b)) by simp only [Good, hmap_val v]]
        refine ⟨(hpmin v).2.1, fun a b hab hb hle => ?_⟩
        by_cases heq : execInt (toIntVec v₀) ((pmin v).take a) =
            execInt (toIntVec v₀) ((pmin v).take b)
        · have hloop := validOn_excise_loop
            ((validOn_univ_iff_validFrom v₀ (pmin v)).mpr (hpmin v).2.1) (le_of_lt hab) hb
            (fun j _ => congrFun heq j)
          have hp'_val : ValidFrom W v₀ ((pmin v).take a ++ (pmin v).drop b) :=
            (validOn_univ_iff_validFrom v₀ _).mp hloop.1
          have hp'_end : toIntVec v.1 =
              execInt (toIntVec v₀) ((pmin v).take a ++ (pmin v).drop b) := by
            rw [(hpmin v).2.2]
            funext j
            exact (hloop.2.2 j (Finset.mem_univ j)).symm
          have hlt_len : ((pmin v).take a ++ (pmin v).drop b).length < Nat.find (hex v) := by
            rw [hloop.2.1, ← (hpmin v).1]; omega
          exact Nat.find_min (hex v) hlt_len ⟨_, rfl, hp'_val, hp'_end⟩
        · have hne_coord : ∃ j,
              execInt (toIntVec v₀) ((pmin v).take a) j <
                execInt (toIntVec v₀) ((pmin v).take b) j := by
            by_contra hno_lt
            push Not at hno_lt
            apply heq
            funext j
            exact le_antisymm (hle j) (hno_lt j)
          have hpb : ValidFrom W v₀ ((pmin v).take b) := validFrom_take (hpmin v).2.1 b
          have htake_ab : ((pmin v).take b).take a = (pmin v).take a := by
            rw [List.take_take, min_eq_left (le_of_lt hab)]
          have hsplit_a : (pmin v).take b = (pmin v).take a ++ ((pmin v).take b).drop a := by
            simpa [htake_ab] using (List.take_append_drop a ((pmin v).take b)).symm
          have hdrop_ne : ((pmin v).take b).drop a ≠ [] := by
            intro hnil
            have hgt : 0 < (((pmin v).take b).drop a).length := by
              rw [List.length_drop, List.length_take_of_le hb]
              omega
            rw [hnil, List.length_nil] at hgt
            exact Nat.lt_irrefl 0 hgt
          apply hno
          refine ⟨(pmin v).take a, ((pmin v).take b).drop a, hdrop_ne, ?_, ?_⟩
          · rwa [← hsplit_a]
          · rw [← hsplit_a]
            exact ⟨hle, hne_coord⟩
      have heval_inv : ∀ v : Reachable W v₀,
          execInt (toIntVec v₀) ((embedPath v).map Subtype.val) = toIntVec v.1 := by
        intro v
        rw [hmap_val v, (hpmin v).2.2]
      have hinj : Function.Injective embedPath := by
        intro v₁ v₂ h12
        have h12' := congrArg (fun ls => execInt (toIntVec v₀) (ls.map Subtype.val)) h12
        rw [heval_inv v₁, heval_inv v₂] at h12'
        exact Subtype.ext (toIntVec_injective h12')
      have hsub : Set.range embedPath ⊆ { ls | Good ls } := by
        rintro _ ⟨v, rfl⟩
        exact hembed_good v
      have hdom : Set.Infinite (Set.range embedPath) := by
        have : Infinite (Reachable W v₀) := Set.infinite_coe_iff.mpr hreach_inf
        exact Set.infinite_range_of_injective hinj
      exact hdom.mono hsub
    obtain ⟨f, hfGood, hflen, hfstep⟩ := konig_list_lemma Good hpref hgood_inf
    let seq : ℕ → NatVec k := fun n =>
      fun j => Int.toNat (execInt (toIntVec v₀) ((f n).map Subtype.val) j)
    have hseq_eq : ∀ n, toIntVec (seq n) = execInt (toIntVec v₀) ((f n).map Subtype.val) := by
      intro n
      funext j
      exact Int.toNat_of_nonneg (nonneg_of_validFrom (hfGood n).1 j)
    obtain ⟨a, b, hab, hle⟩ := wellQuasiOrdered_le seq
    have htake_a : ((f b).map Subtype.val).take a = (f a).map Subtype.val := by
      rw [← List.map_take, stepChain_take_eq f hflen hfstep a b (le_of_lt hab)]
    have htake_b : ((f b).map Subtype.val).take b = (f b).map Subtype.val := by
      exact List.take_of_length_le (by simp [hflen])
    have hb_len : b ≤ ((f b).map Subtype.val).length := by simp [hflen]
    refine (hfGood b).2 a b hab hb_len ?_
    rw [htake_a, htake_b, ← hseq_eq a, ← hseq_eq b]
    intro j
    exact Int.ofNat_le.mpr (hle j)
  · rintro ⟨p₁, p₂, hp₂_ne, hv₁₂, hlt⟩
    obtain ⟨u, hp₁, hu, hp₂⟩ := validFrom_append_iff.mp hv₁₂
    obtain ⟨u', hu'⟩ := exists_natVec_of_validFrom hp₂
    have hlt_nat : vecLt u u' := by
      rw [vecLt_iff_intVecLt, hu, hu']
      simpa [execInt_append, ← hu] using hlt
    have hpow : ∀ m : ℕ, ∃ v : NatVec k, v ∈ Reachable W v₀ ∧
        toIntVec v = vecAdd (toIntVec u) (fun j => (m : ℤ) * pathDelta p₂ j) := by
      intro m
      induction m with
      | zero =>
          refine ⟨u, ⟨p₁, hp₁, hu⟩, ?_⟩
          funext j; simp
      | succ m ih =>
          rcases ih with ⟨vm, ⟨pm, hpm, hvm⟩, hdelta⟩
          have hle_u : vecLe u vm := by
            intro j
            have hdj : 0 ≤ pathDelta p₂ j := by
              have hu_le := hlt_nat.1 j
              have hdj' : (u j : ℤ) + pathDelta p₂ j = (u' j : ℤ) := by
                have := congrFun hu' j
                rw [execInt_eq_add_delta, vecAdd_apply] at this
                exact this.symm
              linarith [Int.ofNat_le.mpr hu_le]
            have hm0 : (0 : ℤ) ≤ (m : ℤ) * pathDelta p₂ j := mul_nonneg (Int.natCast_nonneg m) hdj
            have hvmj : (vm j : ℤ) = (u j : ℤ) + (m : ℤ) * pathDelta p₂ j := by
              simpa [vecAdd_apply] using congrFun hdelta j
            exact Int.ofNat_le.mp (by linarith)
          obtain ⟨vm', hpm', hvm', _⟩ := vas_path_monotone hle_u hp₂ hu'
          have hpm_all : ValidFrom W v₀ (pm ++ p₂) :=
            validFrom_append_iff.mpr ⟨vm, hpm, hvm, hpm'⟩
          refine ⟨vm', ⟨pm ++ p₂, hpm_all, ?_⟩, ?_⟩
          · rw [execInt_append, ← hvm, hvm']
          · funext j
            have h1 := congrFun hvm' j
            have h2 := congrFun hdelta j
            rw [execInt_eq_add_delta, vecAdd_apply] at h1
            rw [vecAdd_apply] at h2 ⊢
            rw [h1, h2]
            push_cast
            ring
    obtain ⟨j₀, hj₀⟩ := hlt_nat.2
    have hΔpos : 0 < pathDelta p₂ j₀ := by
      have h1 := congrFun hu' j₀
      rw [execInt_eq_add_delta, vecAdd_apply] at h1
      simp only [toIntVec_apply] at h1
      have hlt0 : (u j₀ : ℤ) < (u' j₀ : ℤ) := Int.ofNat_lt.mpr hj₀
      omega
    let f : ℕ → NatVec k := fun m => Classical.choose (hpow m)
    have hf_mem : ∀ m, f m ∈ Reachable W v₀ := fun m => (Classical.choose_spec (hpow m)).1
    have hf_inj : Function.Injective f := by
      intro m n hmn
      have hm := congrFun (Classical.choose_spec (hpow m)).2 j₀
      have hn := congrFun (Classical.choose_spec (hpow n)).2 j₀
      have heq : toIntVec (f m) j₀ = toIntVec (f n) j₀ := by rw [hmn]
      rw [hm, hn, vecAdd_apply, vecAdd_apply] at heq
      have hmul : (m : ℤ) * pathDelta p₂ j₀ = (n : ℤ) * pathDelta p₂ j₀ := by omega
      have hmnZ : (m : ℤ) = (n : ℤ) := mul_right_cancel₀ (ne_of_gt hΔpos) hmul
      exact Int.ofNat.inj hmnZ
    have hinf_range : Set.Infinite (Set.range f) := Set.infinite_range_of_injective hf_inj
    exact fun hfin => hinf_range (hfin.subset (by rintro _ ⟨m, rfl⟩; exact hf_mem m))

end PNP.Rack78VectorAddSysCore
