/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.DegreeKThresholdAndCCProofCore
import PNP.LovaszSchrijverPSDCore
import PNP.LSAndLSPlusDAGProofCore
import PNP.ProofHardnessAmplificationAtlas

/-!
# Multiparty Number-on-the-Forehead Protocols, Cylinder Intersections, and Tree-Like `LS`/`LS₊`

This module develops the structural foundations for the Beame–Pitassi–Segerlind (2007)
connection between tree-like Lovász–Schrijver / degree-`d` polynomial threshold proof systems
and multiparty number-on-the-forehead (NOF) communication complexity:

1. **Cylinder Sets, Cylinder Intersections, and Exact Protocol Leaf Partitions (`Section 1`):**
   - Defines propositional `j`-cylinders (`IsCylinder`) and `k`-party cylinder intersections
     (`IsCylinderIntersection`) alongside Boolean cylinder intersection descriptors (`CylPred`,
     `cylInterEval`) over `NOFProtocol k X α` from `PNP.DegreeKThresholdAndCCProofCore`.
   - Decomposes every `NOFProtocol k X α` into its list of leaf cylinder intersections
     `nofLeaves π` with `(nofLeaves π).length ≤ 2 ^ π.cost`, proving that every input `x`
     belongs to a unique leaf carrying output `π.eval x` (`nofProtocol_leaves_partition`) and
     that any finite sum over the domain splits cleanly across the leaf partition
     (`nofProtocol_partition_sum`).

2. **Tree-Like Lovász–Schrijver (`TreeLS`, `TreeLSPlus`) and Degree-`d` Systems (`Section 2`):**
   - Formalizes syntactic tree-like Lovász–Schrijver (`TreeLSDeriv false`, `TreeLSProof`) and
     semidefinite tree-like Lovász–Schrijver (`TreeLSDeriv true`, `TreeLSPlusProof`)
     derivations over multilinear integer polynomials `Poly V`, supporting axiom introductions,
     `{0, 1}` box constraints, non-negative linear combinations, literal lifts `x_v · p` and
     `(1 - x_v) · p` modulo `x_v^2 = x_v`, exact semidefinite square cuts `(a_0 + ∑ c_i x_i)^2`
     modulo `x_i^2 = x_i` (bridged to `PNP.LovaszSchrijverPSDCore.AffineForm`), and projection.
   - Proves soundness (`treeLSPlus_sound`, `treeLSPlusCNF_sound`),
     `TreeLS ⊆ TreeLSPlus ⊆ TreeTh(2)` (`treeLS_embeds_in_treeLSPlus`,
     `treeLSPlus_embeds_in_treeTh2`), and CNF clause threshold encoding (`cnfClause_isThLine`).

3. **Beame–Pitassi–Segerlind Core Simulation Theorems (`Section 3`):**
   - Establishes the explicit logarithmic-cost centroid balancing lemma
     (`two_pow_double_clog_mul_le_three_pow`: `2 ^ (2 * Nat.clog 2 L) * L ≤ 3 ^ (2 * Nat.clog 2 L)`).
   - Proves `treeThD_to_nof_protocol` (general `(d + 1)`-party NOF simulation of tree-like
     `Th(d)` refutations with cost `≤ (d + 1) * b * (2 * Nat.clog 2 T.axLeaves + 3)`),
     `treeLS_to_nof_protocol` and `treeLSPlus_to_nof_protocol` (3-party NOF simulation of
     `TreeLS` and `TreeLSPlus` refutations with cost `≤ 3 * b * (2 * Nat.clog 2 π.axLeaves + 3)`),
     and the contrapositive tree-size and rank lower-bound bridges
     (`treeLSPlus_bounds_of_nof_search_lb`, `treeThD_bounds_of_nof_search_lb`).

## References

- Paul Beame, Toniann Pitassi, and Nathan Segerlind, *Lower bounds for Lovász–Schrijver
  systems and beyond follow from multiparty communication complexity*, SIAM J. Comput.
  37(3):845–869, 2007, `doi:10.1137/060654645` (preliminary version in ICALP 2005).
- László Lovász and Alexander Schrijver, *Cones of matrices and set-functions and 0–1
  optimization*, SIAM J. Optim. 1(2):166–190, 1991.
- Paul Beame, Trinh Huynh, and Toniann Pitassi, *Hardness amplification in proof complexity*,
  STOC 2010, pp. 87–96, `doi:10.1145/1806689.1806703`.
-/

set_option maxHeartbeats 1600000
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

namespace PNP.MultipartyNOFAndLSProtocolCore

open scoped BigOperators
open PNP.FiniteSearch (Assignment)
open PNP.PigeonholeTreeResolution (CNF Clause Lit)
open PNP.ThresholdAndNaturalProofsFrontier (intSum intSum_nil intSum_cons intSum_append
  intSum_map intSum_congr)
open PNP.DegreeKThresholdAndCCProofCore
open PNP.LovaszSchrijverPSDCore (AffineForm)

/-! ## Section 1: Cylinder Sets, Cylinder Intersections, and NOF Leaf Partitions -/

/-- The input domain of a `k`-party NOF protocol with coordinate spaces `X : Fin k → Type`. -/
abbrev NOFDomain (k : Nat) (X : Fin k → Type) := (i : Fin k) → X i

/-- The view available to party `j`: every input coordinate except `j`. -/
abbrev NOFView (k : Nat) (X : Fin k → Type) (j : Fin k) := (i : Fin k) → i ≠ j → X i

/-- Restrict a full `k`-party tuple `x` to the forehead view of party `j`. -/
def nofViewOf {k : Nat} {X : Fin k → Type} (j : Fin k) (x : NOFDomain k X) : NOFView k X j :=
  fun i _ => x i

/-- A subset `S` of `NOFDomain k X` is a `j`-cylinder if membership depends only on coordinates
other than `j`. -/
def IsCylinder (k : Nat) (X : Fin k → Type) (j : Fin k) (S : NOFDomain k X → Prop) : Prop :=
  ∃ P : NOFView k X j → Prop, ∀ x, S x ↔ P (nofViewOf j x)

/-- A subset `R` of `NOFDomain k X` is a `k`-party cylinder intersection if it is the
intersection of `k` cylinders, one per party `j : Fin k`. -/
def IsCylinderIntersection (k : Nat) (X : Fin k → Type) (R : NOFDomain k X → Prop) : Prop :=
  ∃ C : (j : Fin k) → (NOFDomain k X → Prop),
    (∀ j, IsCylinder k X j (C j)) ∧ ∀ x, R x ↔ ∀ j, C j x

/-- Explicit Boolean representation of a `k`-party cylinder intersection: for each party `j`, a
Boolean predicate on party `j`'s forehead view. -/
abbrev CylPred (k : Nat) (X : Fin k → Type) := (j : Fin k) → (NOFView k X j → Bool)

/-- Evaluate a `k`-party cylinder intersection predicate `C` at input `x`. -/
def cylInterEval {k : Nat} {X : Fin k → Type} (C : CylPred k X) (x : NOFDomain k X) : Bool :=
  (List.finRange k).all (fun j => C j (nofViewOf j x))

/-- The universal cylinder intersection containing every point in `NOFDomain k X`. -/
def CylPred.univ (k : Nat) (X : Fin k → Type) : CylPred k X :=
  fun _ _ => true

/-- Evaluating the universal cylinder intersection always returns `true`. -/
@[simp] theorem cylInterEval_univ {k : Nat} {X : Fin k → Type} (x : NOFDomain k X) :
    cylInterEval (CylPred.univ k X) x = true := by
  simp [cylInterEval, CylPred.univ]

/-- Characterization of `cylInterEval C x = true` as universal quantification over all parties. -/
theorem cylInterEval_eq_true_iff {k : Nat} {X : Fin k → Type}
    (C : CylPred k X) (x : NOFDomain k X) :
    cylInterEval C x = true ↔ ∀ j : Fin k, C j (nofViewOf j x) = true := by
  simp [cylInterEval, List.all_eq_true]

/-- Every Boolean `CylPred k X` defines a genuine propositional `IsCylinderIntersection k X`. -/
theorem cylInterEval_isCylinderIntersection {k : Nat} {X : Fin k → Type} (C : CylPred k X) :
    IsCylinderIntersection k X (fun x => cylInterEval C x = true) := by
  refine ⟨fun j x => C j (nofViewOf j x) = true,
    fun j => ⟨fun w => C j w = true, fun _ => Iff.rfl⟩,
    fun x => cylInterEval_eq_true_iff C x⟩

/-- Intersect the `j`-th cylinder of `C` with a new view predicate `g` for party `j`. -/
def CylPred.refine {k : Nat} {X : Fin k → Type} (C : CylPred k X) (j : Fin k)
    (g : NOFView k X j → Bool) : CylPred k X :=
  fun j' w => if h : j' = j then C j' w && g (h ▸ w) else C j' w

/-- Evaluating `C.refine j g` at `x` equals `cylInterEval C x && g (nofViewOf j x)`. -/
theorem cylInterEval_refine {k : Nat} {X : Fin k → Type} (C : CylPred k X) (j : Fin k)
    (g : NOFView k X j → Bool) (x : NOFDomain k X) :
    cylInterEval (C.refine j g) x = (cylInterEval C x && g (nofViewOf j x)) := by
  apply Bool.eq_iff_iff.mpr
  simp only [Bool.and_eq_true, cylInterEval_eq_true_iff, CylPred.refine]
  constructor
  · intro h
    refine ⟨fun j' => ?_, ?_⟩
    · have hj' := h j'
      by_cases heq : j' = j
      · simp only [heq, ↓reduceDIte, Bool.and_eq_true] at hj'
        exact hj'.1
      · simp only [heq, ↓reduceDIte] at hj'
        exact hj'
    · have hj := h j
      simp only [↓reduceDIte, Bool.and_eq_true] at hj
      exact hj.2
  · rintro ⟨hC, hg⟩ j'
    by_cases heq : j' = j
    · subst heq
      simp only [↓reduceDIte, Bool.and_eq_true]
      exact ⟨hC j', hg⟩
    · simp only [heq, ↓reduceDIte]
      exact hC j'

/-- Extract the list of `(cylinderIntersection, output)` leaves of a `k`-party NOF protocol. -/
def nofLeaves {k : Nat} {X : Fin k → Type} {α : Type} :
    NOFProtocol k X α → List (CylPred k X × α)
  | .leaf a => [(CylPred.univ k X, a)]
  | .speak j f l r =>
      (nofLeaves l).map (fun p => (p.1.refine j (fun w => !f w), p.2)) ++
      (nofLeaves r).map (fun p => (p.1.refine j f, p.2))

/-- A `c`-bit `k`-party NOF protocol has at most `2 ^ c` cylinder-intersection leaves. -/
theorem nofLeaves_length_le_two_pow_cost {k : Nat} {X : Fin k → Type} {α : Type}
    (π : NOFProtocol k X α) : (nofLeaves π).length ≤ 2 ^ π.cost := by
  induction π with
  | leaf a => simp [nofLeaves, NOFProtocol.cost]
  | speak j f l r ihl ihr =>
      simp only [nofLeaves, NOFProtocol.cost, List.length_append, List.length_map]
      have hl : (nofLeaves l).length ≤ 2 ^ max l.cost r.cost :=
        Nat.le_trans ihl (Nat.pow_le_pow_right (by decide) (Nat.le_max_left _ _))
      have hr : (nofLeaves r).length ≤ 2 ^ max l.cost r.cost :=
        Nat.le_trans ihr (Nat.pow_le_pow_right (by decide) (Nat.le_max_right _ _))
      rw [Nat.pow_succ]
      omega

/-- Every leaf cylinder in `nofLeaves π` is a `k`-party cylinder intersection. -/
theorem nofLeaves_are_cylinderIntersections {k : Nat} {X : Fin k → Type} {α : Type}
    (π : NOFProtocol k X α) :
    ∀ p ∈ nofLeaves π, IsCylinderIntersection k X (fun x => cylInterEval p.1 x = true) :=
  fun p _ => cylInterEval_isCylinderIntersection p.1

/-- Count how many leaves of `L` contain `x`, as a helper for exact partitioning. -/
def leafHitCount {k : Nat} {X : Fin k → Type} {α : Type}
    (L : List (CylPred k X × α)) (x : NOFDomain k X) : Nat :=
  (L.filter (fun p => cylInterEval p.1 x)).length

/-- Exact leaf-hit invariance: every input `x` hits exactly one leaf of `nofLeaves π`, and every
leaf hit by `x` carries the protocol's output `π.eval x`. -/
theorem nofLeaves_exact_hit {k : Nat} {X : Fin k → Type} {α : Type}
    (π : NOFProtocol k X α) (x : NOFDomain k X) :
    leafHitCount (nofLeaves π) x = 1 ∧
      ∀ p ∈ nofLeaves π, cylInterEval p.1 x = true → p.2 = π.eval x := by
  induction π with
  | leaf a =>
      refine ⟨by simp [leafHitCount, nofLeaves], fun p hp _ => ?_⟩
      simp only [nofLeaves, List.mem_singleton] at hp
      subst hp; rfl
  | speak j f l r ihl ihr =>
      obtain ⟨hlcnt, hlout⟩ := ihl
      obtain ⟨hrcnt, hrout⟩ := ihr
      have hmap_false : ∀ (L : List (CylPred k X × α)) (g : NOFView k X j → Bool),
          g (nofViewOf j x) = false →
          leafHitCount (L.map (fun p => (p.1.refine j g, p.2))) x = 0 := by
        intro L g hg
        induction L with
        | nil => rfl
        | cons hd tl ihL =>
            simp only [leafHitCount, List.map_cons, List.filter_cons, cylInterEval_refine, hg,
              Bool.and_false] at ihL ⊢
            exact ihL
      have hmap_true : ∀ (L : List (CylPred k X × α)) (g : NOFView k X j → Bool),
          g (nofViewOf j x) = true →
          leafHitCount (L.map (fun p => (p.1.refine j g, p.2))) x = leafHitCount L x := by
        intro L g hg
        induction L with
        | nil => rfl
        | cons hd tl ihL =>
            simp only [leafHitCount, List.map_cons, List.filter_cons, cylInterEval_refine, hg,
              Bool.and_true] at ihL ⊢
            cases cylInterEval hd.1 x <;> simp [ihL]
      have happ : ∀ L₁ L₂ : List (CylPred k X × α),
          leafHitCount (L₁ ++ L₂) x = leafHitCount L₁ x + leafHitCount L₂ x := by
        intro L₁ L₂
        simp [leafHitCount, List.filter_append]
      simp only [nofLeaves, NOFProtocol.eval, happ]
      cases hfx : f (nofViewOf j x) with
      | false =>
          have hnf : (!f (nofViewOf j x)) = true := by simp [hfx]
          have hfx' : f (fun i _ => x i) = false := hfx
          simp only [hfx', Bool.false_eq_true, ↓reduceIte]
          rw [hmap_true (nofLeaves l) (fun w => !f w) hnf, hmap_false (nofLeaves r) f hfx, hlcnt,
            Nat.add_zero]
          refine ⟨rfl, fun p hp hmem => ?_⟩
          rcases List.mem_append.mp hp with hpL | hpR
          · obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hpL
            rw [cylInterEval_refine, hnf, Bool.and_true] at hmem
            exact hlout q hq hmem
          · obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hpR
            rw [cylInterEval_refine, hfx, Bool.and_false] at hmem
            cases hmem
      | true =>
          have hnf : (!f (nofViewOf j x)) = false := by simp [hfx]
          have hfx' : f (fun i _ => x i) = true := hfx
          simp only [hfx', ↓reduceIte]
          rw [hmap_false (nofLeaves l) (fun w => !f w) hnf, hmap_true (nofLeaves r) f hfx, hrcnt,
            Nat.zero_add]
          refine ⟨rfl, fun p hp hmem => ?_⟩
          rcases List.mem_append.mp hp with hpL | hpR
          · obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hpL
            rw [cylInterEval_refine, hnf, Bool.and_false] at hmem
            cases hmem
          · obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hpR
            rw [cylInterEval_refine, hfx, Bool.and_true] at hmem
            exact hrout q hq hmem

/-- **NOF Protocol Leaf Partition Theorem (`nofProtocol_leaves_partition`):**
For every `π : NOFProtocol k X α`:
1. `(nofLeaves π).length ≤ 2 ^ π.cost`;
2. every leaf is a `k`-party cylinder intersection;
3. every input `x : NOFDomain k X` lies in a unique leaf `idx < (nofLeaves π).length`, and that
   leaf's label equals `π.eval x`. -/
theorem nofProtocol_leaves_partition {k : Nat} {X : Fin k → Type} {α : Type}
    (π : NOFProtocol k X α) :
    (nofLeaves π).length ≤ 2 ^ π.cost ∧
    (∀ p ∈ nofLeaves π, IsCylinderIntersection k X (fun x => cylInterEval p.1 x = true)) ∧
    (∀ x : NOFDomain k X,
      ∃! idx : Fin (nofLeaves π).length,
        cylInterEval ((nofLeaves π).get idx).1 x = true) ∧
    (∀ x : NOFDomain k X, ∀ idx : Fin (nofLeaves π).length,
      cylInterEval ((nofLeaves π).get idx).1 x = true →
      ((nofLeaves π).get idx).2 = π.eval x) := by
  refine ⟨nofLeaves_length_le_two_pow_cost π,
    nofLeaves_are_cylinderIntersections π, fun x => ?_, fun x idx hmem => ?_⟩
  · have hcnt := (nofLeaves_exact_hit π x).1
    have hfin : (Finset.univ.filter (fun idx : Fin (nofLeaves π).length =>
        cylInterEval ((nofLeaves π).get idx).1 x = true)).card = 1 := by
      have hlen : ∀ (L : List (CylPred k X × α)),
          (Finset.univ.filter (fun idx : Fin L.length =>
            cylInterEval (L.get idx).1 x = true)).card = leafHitCount L x := by
        intro L
        induction L with
        | nil => simp [leafHitCount]
        | cons hd tl ih =>
            simp only [leafHitCount, List.filter_cons] at ih ⊢
            dsimp only [List.length_cons]
            rw [Fin.card_filter_univ_succ]
            simp only [List.get_eq_getElem, Fin.val_zero, Fin.val_succ,
              List.getElem_cons_zero, List.getElem_cons_succ] at ih ⊢
            rw [ih]
            cases hhd : cylInterEval hd.1 x <;> simp [Nat.add_comm]
      rw [hlen, hcnt]
    obtain ⟨idx, hidx⟩ := Finset.card_eq_one.mp hfin
    refine ⟨idx, ?_, fun j hj => ?_⟩
    · have : idx ∈ Finset.univ.filter (fun i : Fin (nofLeaves π).length =>
          cylInterEval ((nofLeaves π).get i).1 x = true) := by rw [hidx]; simp
      exact (Finset.mem_filter.mp this).2
    · have : j ∈ Finset.univ.filter (fun i : Fin (nofLeaves π).length =>
          cylInterEval ((nofLeaves π).get i).1 x = true) :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj⟩
      rw [hidx, Finset.mem_singleton] at this
      exact this
  · exact (nofLeaves_exact_hit π x).2 _ (List.get_mem _ idx) hmem

/-- **Leaf-Partition Sum Identity (`nofProtocol_partition_sum`):**
Over any finite `k`-party domain and any additive commutative monoid `M` (e.g. `Int`, `ℚ`, `Nat`),
summing `g x (π.eval x)` over all `x` equals summing over all leaves `idx` of `nofLeaves π` the
sum of `g x leaf.2` restricted to `x` inside `leaf.1`. -/
theorem nofProtocol_partition_sum {k : Nat} {X : Fin k → Type} {α M : Type}
    [∀ j, Fintype (X j)] [AddCommMonoid M]
    (π : NOFProtocol k X α) (g : NOFDomain k X → α → M) :
    (∑ x : NOFDomain k X, g x (π.eval x)) =
      ∑ idx : Fin (nofLeaves π).length,
        ∑ x : NOFDomain k X,
          if cylInterEval ((nofLeaves π).get idx).1 x = true
          then g x ((nofLeaves π).get idx).2 else 0 := by
  have hpart := nofProtocol_leaves_partition π
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun x _ => ?_
  obtain ⟨idx₀, hmem₀, huniq⟩ := hpart.2.2.1 x
  have hval := hpart.2.2.2 x idx₀ hmem₀
  rw [Finset.sum_eq_single idx₀]
  · split_ifs
    exact congrArg (g x) hval.symm
  · intro idx _ hne
    have hfalse : cylInterEval ((nofLeaves π).get idx).1 x ≠ true :=
      fun ht => hne (huniq idx ht)
    split_ifs with h
    · exact absurd h hfalse
    · rfl
  · intro hnot; exact absurd (Finset.mem_univ idx₀) hnot

/-- Map the output type of an `NOFProtocol` with zero extra communication cost. -/
def nofMap {k : Nat} {X : Fin k → Type} {α β : Type} (f : α → β) :
    NOFProtocol k X α → NOFProtocol k X β
  | .leaf a => .leaf (f a)
  | .speak j g l r => .speak j g (nofMap f l) (nofMap f r)

/-- Evaluation of `nofMap`. -/
@[simp] theorem nofMap_eval {k : Nat} {X : Fin k → Type} {α β : Type} (f : α → β)
    (π : NOFProtocol k X α) (x : NOFDomain k X) :
    (nofMap f π).eval x = f (π.eval x) := by
  induction π with
  | leaf a => rfl
  | speak j g l r ihl ihr =>
      simp only [nofMap, NOFProtocol.eval]
      cases g (fun i _ => x i) <;> simp [ihl, ihr]

/-- Cost of `nofMap` equals the original protocol cost. -/
@[simp] theorem nofMap_cost {k : Nat} {X : Fin k → Type} {α β : Type} (f : α → β)
    (π : NOFProtocol k X α) :
    (nofMap f π).cost = π.cost := by
  induction π with
  | leaf a => rfl
  | speak j g l r ihl ihr => simp [nofMap, NOFProtocol.cost, ihl, ihr]

/-- Pull back a `k`-party NOF protocol along coordinate-wise input maps `e : ∀ j, Y j → X j`
without increasing communication cost. -/
def nofPull {k : Nat} {X Y : Fin k → Type} {α : Type}
    (e : ∀ j : Fin k, Y j → X j) : NOFProtocol k X α → NOFProtocol k Y α
  | .leaf a => .leaf a
  | .speak j g l r =>
      .speak j (fun w => g (fun i hi => e i (w i hi))) (nofPull e l) (nofPull e r)

/-- Evaluation of `nofPull`. -/
@[simp] theorem nofPull_eval {k : Nat} {X Y : Fin k → Type} {α : Type}
    (e : ∀ j : Fin k, Y j → X j) (π : NOFProtocol k X α) (y : NOFDomain k Y) :
    (nofPull e π).eval y = π.eval (fun i => e i (y i)) := by
  induction π with
  | leaf a => rfl
  | speak j g l r ihl ihr =>
      simp only [nofPull, NOFProtocol.eval]
      cases g (fun i _ => e i (y i)) <;> simp [ihl, ihr]

/-- Pulling back preserves communication cost. -/
@[simp] theorem nofPull_cost {k : Nat} {X Y : Fin k → Type} {α : Type}
    (e : ∀ j : Fin k, Y j → X j) (π : NOFProtocol k X α) :
    (nofPull e π).cost = π.cost := by
  induction π with
  | leaf a => rfl
  | speak j g l r ihl ihr => simp [nofPull, NOFProtocol.cost, ihl, ihr]

/-! ## Section 2: Tree-Like Lovász–Schrijver (`TreeLS`, `TreeLSPlus`) and Degree-`d` Systems -/

section MultilinearLS

variable {V : Type} [DecidableEq V]

/-- Multiply a monomial by a variable `v`, reducing modulo `v^2 = v` (idempotence on `{0, 1}`). -/
def mulVarMono (v : V) (mo : Monomial V) : Monomial V :=
  if v ∈ mo then mo else v :: mo

/-- Evaluation of `mulVarMono v mo` equals `(if σ v then 1 else 0) * monoEval mo σ`. -/
theorem monoEval_mulVarMono (v : V) (mo : Monomial V) (σ : V → Bool) :
    monoEval (mulVarMono v mo) σ = (if σ v then 1 else 0) * monoEval mo σ := by
  unfold mulVarMono monoEval
  by_cases hmem : v ∈ mo
  · simp only [hmem, ↓reduceIte]
    cases hσv : σ v
    · have hall : mo.all σ = false := by
        cases h : mo.all σ
        · rfl
        · have := List.all_eq_true.mp h v hmem
          rw [hσv] at this; cases this
      simp [hall]
    · simp
  · simp only [hmem, ↓reduceIte, List.all_cons]
    cases σ v <;> cases mo.all σ <;> rfl

/-- Length of `mulVarMono v mo` grows by at most `1`. -/
theorem mulVarMono_length_le (v : V) (mo : Monomial V) :
    (mulVarMono v mo).length ≤ mo.length + 1 := by
  unfold mulVarMono
  split <;> simp

/-- Multiply a multilinear polynomial `p` by `x_v` modulo `x_v^2 = x_v`. -/
def mulVarMod01 (v : V) (p : Poly V) : Poly V :=
  p.map (fun t => (t.1, mulVarMono v t.2))

/-- Evaluation of `mulVarMod01 v p` equals `(if σ v then 1 else 0) * polyEval p σ`. -/
theorem polyEval_mulVarMod01 (v : V) (p : Poly V) (σ : V → Bool) :
    polyEval (mulVarMod01 v p) σ = (if σ v then 1 else 0) * polyEval p σ := by
  induction p with
  | nil => simp [mulVarMod01, polyEval]
  | cons t rest ih =>
      simp only [mulVarMod01, List.map_cons, polyEval, intSum_cons] at ih ⊢
      rw [ih, monoEval_mulVarMono]
      cases σ v <;> ring

/-- Lifting a degree-`≤ d` polynomial by `x_v` produces a polynomial of degree `≤ d + 1`. -/
theorem degLe_mulVarMod01 {d : Nat} (v : V) {p : Poly V} (hp : DegLe d p) :
    DegLe (d + 1) (mulVarMod01 v p) := by
  intro t ht
  obtain ⟨s, hs, rfl⟩ := List.mem_map.mp ht
  exact Nat.le_trans (mulVarMono_length_le v s.2) (Nat.add_le_add_right (hp s hs) 1)

/-- Multiply a multilinear polynomial `p` by `1 - x_v` modulo `x_v^2 = x_v`. -/
def mulOneSubVarMod01 (v : V) (p : Poly V) : Poly V :=
  p ++ p.map (fun t => (-t.1, mulVarMono v t.2))

/-- Evaluation of `mulOneSubVarMod01 v p` equals `(if σ v then 0 else 1) * polyEval p σ`. -/
theorem polyEval_mulOneSubVarMod01 (v : V) (p : Poly V) (σ : V → Bool) :
    polyEval (mulOneSubVarMod01 v p) σ = (if σ v then 0 else 1) * polyEval p σ := by
  have hneg : polyEval (p.map (fun t => (-t.1, mulVarMono v t.2))) σ =
      -(if σ v then 1 else 0) * polyEval p σ := by
    induction p with
    | nil => simp [polyEval]
    | cons t rest ih =>
        simp only [List.map_cons, polyEval, intSum_cons] at ih ⊢
        rw [ih, monoEval_mulVarMono]
        cases σ v <;> ring
  have happ : polyEval (mulOneSubVarMod01 v p) σ =
      polyEval p σ + polyEval (p.map (fun t => (-t.1, mulVarMono v t.2))) σ := by
    simp [mulOneSubVarMod01, polyEval, intSum_append]
  rw [happ, hneg]
  cases σ v <;> simp

/-- Lifting a degree-`≤ d` polynomial by `1 - x_v` produces a polynomial of degree `≤ d + 1`. -/
theorem degLe_mulOneSubVarMod01 {d : Nat} (v : V) {p : Poly V} (hp : DegLe d p) :
    DegLe (d + 1) (mulOneSubVarMod01 v p) := by
  intro t ht
  rcases List.mem_append.mp ht with h1 | h2
  · exact Nat.le_trans (hp t h1) (Nat.le_succ d)
  · obtain ⟨s, hs, rfl⟩ := List.mem_map.mp h2
    exact Nat.le_trans (mulVarMono_length_le v s.2) (Nat.add_le_add_right (hp s hs) 1)

/-- Scale a multilinear polynomial `p` by a non-negative integer `c`. -/
def scalePoly (c : Nat) (p : Poly V) : Poly V :=
  p.map (fun t => ((c : Int) * t.1, t.2))

/-- Evaluation of `scalePoly c p`. -/
theorem polyEval_scalePoly (c : Nat) (p : Poly V) (σ : V → Bool) :
    polyEval (scalePoly c p) σ = (c : Int) * polyEval p σ := by
  induction p with
  | nil => simp [scalePoly, polyEval]
  | cons t rest ih =>
      simp only [scalePoly, List.map_cons, polyEval, intSum_cons] at ih ⊢
      rw [ih]; ring

/-- Scaling preserves degree bounds. -/
theorem degLe_scalePoly {d : Nat} (c : Nat) {p : Poly V} (hp : DegLe d p) :
    DegLe d (scalePoly c p) := by
  intro t ht
  obtain ⟨s, hs, rfl⟩ := List.mem_map.mp ht
  exact hp s hs

/-- Evaluation of polynomial concatenation `p ++ q`. -/
theorem polyEval_append (p q : Poly V) (σ : V → Bool) :
    polyEval (p ++ q) σ = polyEval p σ + polyEval q σ := by
  simp [polyEval, intSum_append]

/-- Degree bound of polynomial concatenation `p ++ q`. -/
theorem degLe_append {d : Nat} {p q : Poly V} (hp : DegLe d p) (hq : DegLe d q) :
    DegLe d (p ++ q) := by
  intro t ht
  rcases List.mem_append.mp ht with h | h
  · exact hp t h
  · exact hq t h

/-- Evaluate an integer affine linear form `a0 + ∑ c_i x_{v_i}` at `σ : V → Bool`. -/
def intAffineEval (a0 : Int) (terms : List (Int × V)) (σ : V → Bool) : Int :=
  a0 + intSum terms (fun t => t.1 * monoEval [t.2] σ)

/-- Exact multilinear expansion of `(a0 + ∑ c_i x_{v_i})^2` modulo `x_v^2 = x_v` (the integer
counterpart of `LovaszSchrijverPSDCore.sqCutMod01`). -/
def intSqCutMod01 (a0 : Int) (terms : List (Int × V)) : Poly V :=
  (a0 * a0, []) ::
    (terms.map (fun t => (2 * a0 * t.1, [t.2])) ++
      terms.flatMap (fun s => terms.map (fun t => (s.1 * t.1, mulVarMono s.2 [t.2]))))

/-- Helper: evaluating one row of the bilinear cross-term product. -/
private theorem polyEval_map_cross_row (s : Int × V) (ys : List (Int × V)) (σ : V → Bool) :
    polyEval (ys.map (fun t => (s.1 * t.1, mulVarMono s.2 [t.2]))) σ =
      (s.1 * monoEval [s.2] σ) * intSum ys (fun t => t.1 * monoEval [t.2] σ) := by
  induction ys with
  | nil => simp [polyEval]
  | cons t ys' ih =>
      simp only [List.map_cons, polyEval, intSum_cons] at ih ⊢
      rw [ih, monoEval_mulVarMono]
      have hm : monoEval [s.2] σ = if σ s.2 then 1 else 0 := by
        cases hσ : σ s.2 <;> simp [monoEval, hσ]
      rw [hm]; ring

/-- Helper: evaluating the bilinear cross-term `flatMap` over two linear lists. -/
private theorem polyEval_flatMap_cross (xs ys : List (Int × V)) (σ : V → Bool) :
    polyEval (xs.flatMap (fun s => ys.map (fun t => (s.1 * t.1, mulVarMono s.2 [t.2])))) σ =
      intSum xs (fun s => s.1 * monoEval [s.2] σ) *
      intSum ys (fun t => t.1 * monoEval [t.2] σ) := by
  induction xs with
  | nil => simp [polyEval]
  | cons s rest ih =>
      simp only [List.flatMap_cons, polyEval_append, ih, intSum_cons, polyEval_map_cross_row]
      ring

/-- `intSqCutMod01 a0 terms` evaluates to the exact square `(intAffineEval a0 terms σ)^2 ≥ 0`. -/
theorem polyEval_intSqCutMod01 (a0 : Int) (terms : List (Int × V)) (σ : V → Bool) :
    polyEval (intSqCutMod01 a0 terms) σ = (intAffineEval a0 terms σ) ^ 2 := by
  have hlin : polyEval (terms.map (fun t => (2 * a0 * t.1, [t.2]))) σ =
      2 * a0 * intSum terms (fun t => t.1 * monoEval [t.2] σ) := by
    induction terms with
    | nil => simp [polyEval]
    | cons t rest ih =>
        simp only [List.map_cons, polyEval, intSum_cons] at ih ⊢
        rw [ih]; ring
  simp only [intSqCutMod01, polyEval, intSum_cons, intSum_append]
  change a0 * a0 * monoEval [] σ +
    (polyEval (terms.map (fun t => (2 * a0 * t.1, [t.2]))) σ +
      polyEval (terms.flatMap (fun s => terms.map (fun t => (s.1 * t.1, mulVarMono s.2 [t.2]))))
        σ) = _
  rw [hlin, polyEval_flatMap_cross]
  simp only [monoEval, List.all_nil, ↓reduceIte, intAffineEval]
  ring

/-- Every `intSqCutMod01` cut is non-negative on all Boolean points. -/
theorem polyLine_intSqCutMod01_true (a0 : Int) (terms : List (Int × V)) (σ : V → Bool) :
    polyLine (intSqCutMod01 a0 terms) σ = true := by
  simp only [polyLine, polyEval_intSqCutMod01, decide_eq_true_eq]
  exact sq_nonneg _

/-- Every `intSqCutMod01` cut has multilinear degree at most `2`. -/
theorem degLe_intSqCutMod01 (a0 : Int) (terms : List (Int × V)) :
    DegLe 2 (intSqCutMod01 a0 terms) := by
  intro t ht
  simp only [intSqCutMod01, List.mem_cons, List.mem_append, List.mem_map, List.mem_flatMap] at ht
  rcases ht with rfl | ⟨s, _, rfl⟩ | ⟨s, _, u, _, rfl⟩
  · simp
  · simp
  · exact Nat.le_trans (mulVarMono_length_le s.2 [u.2]) (by simp)

/-- Exact bridge to `LovaszSchrijverPSDCore.AffineForm`: on `Fin n`, an integer affine form
casts directly to a rational `AffineForm n` whose `evalQ` agrees with `intAffineEval`. -/
def intAffineToQAffine {n : Nat} (a0 : Int) (coeffs : Fin n → Int) : AffineForm n where
  const := (a0 : ℚ)
  coeff i := (coeffs i : ℚ)

/-- On every Boolean assignment `σ : Assignment n`, the cast of `intSqCutMod01` matches the
squared value of `LovaszSchrijverPSDCore.AffineForm.evalQ`. -/
theorem intSqCutMod01_matches_lovaszSchrijverPSD {n : Nat} (a0 : Int) (coeffs : Fin n → Int)
    (σ : Assignment n) :
    (polyEval (intSqCutMod01 a0 ((List.finRange n).map (fun i => (coeffs i, i)))) σ : ℚ) =
      ((intAffineToQAffine a0 coeffs).evalQ σ) ^ 2 := by
  rw [polyEval_intSqCutMod01]
  have hsum : (intSum ((List.finRange n).map (fun i => (coeffs i, i)))
      (fun t => t.1 * monoEval [t.2] σ) : ℚ) =
      PNP.SheraliAdamsCore.ratSum (List.finRange n)
        (fun i => if σ i then (coeffs i : ℚ) else 0) := by
    have hgen : ∀ (xs : List (Fin n)),
        (intSum (xs.map (fun i => (coeffs i, i))) (fun t => t.1 * monoEval [t.2] σ) : ℚ) =
        PNP.SheraliAdamsCore.ratSum xs (fun i => if σ i then (coeffs i : ℚ) else 0) := by
      intro xs
      induction xs with
      | nil => simp [PNP.SheraliAdamsCore.ratSum]
      | cons i rest ih =>
          simp only [List.map_cons, intSum_cons, PNP.SheraliAdamsCore.ratSum_cons, Int.cast_add,
            ih]
          congr 1
          cases hσ : σ i <;> simp [monoEval, hσ]
    exact hgen (List.finRange n)
  simp only [intAffineEval, AffineForm.evalQ, intAffineToQAffine, Int.cast_pow, Int.cast_add, hsum]

/-- Multilinear polynomial encoding of a CNF clause `c : Clause n`:
`∑_{sign = true} x_v + ∑_{sign = false} (1 - x_v) - 1 ≥ 0`. -/
def clausePolyZ {n : Nat} (c : Clause n) : Poly (Fin n) :=
  (-1, []) :: c.flatMap (fun lt => if lt.sign then [(1, [lt.var])] else [(1, []), (-1, [lt.var])])

/-- `clausePolyZ c` has degree at most `1`. -/
theorem clausePolyZ_degLe {n : Nat} (c : Clause n) : DegLe 1 (clausePolyZ c) := by
  intro t ht
  simp only [clausePolyZ, List.mem_cons, List.mem_flatMap] at ht
  rcases ht with rfl | ⟨lt, _, hlt⟩
  · simp
  · cases h : lt.sign
    · simp only [h, Bool.false_eq_true, ↓reduceIte, List.mem_cons, List.not_mem_nil, or_false]
        at hlt
      rcases hlt with rfl | rfl <;> simp
    · simp only [h, ↓reduceIte, List.mem_singleton] at hlt
      subst hlt; simp

/-- Total coefficient weight of `clausePolyZ c` is at most `2 * c.length + 1`. -/
theorem clausePolyZ_weight_le {n : Nat} (c : Clause n) :
    polyWeight (clausePolyZ c) ≤ 2 * c.length + 1 := by
  have haux : ∀ (l : Clause n),
      polyWeight (l.flatMap (fun lt =>
        if lt.sign then [((1 : Int), [lt.var])] else [(1, []), (-1, [lt.var])])) ≤
        2 * l.length := by
    intro l
    induction l with
    | nil => simp [polyWeight]
    | cons lt rest ih =>
        simp only [List.flatMap_cons, List.length_cons]
        cases lt.sign
        · simp only [Bool.false_eq_true, ↓reduceIte, List.cons_append, List.nil_append, polyWeight]
          omega
        · simp only [↓reduceIte, List.cons_append, List.nil_append, polyWeight]
          omega
  simp only [clausePolyZ, polyWeight]
  have := haux c
  omega

/-- `polyLine (clausePolyZ c) a` agrees identically with `c.eval a`. -/
theorem clausePolyZ_line {n : Nat} (c : Clause n) (a : Assignment n) :
    polyLine (clausePolyZ c) a = c.eval a := by
  have hsum : ∀ (l : Clause n),
      polyEval (l.flatMap (fun lt =>
        if lt.sign then [((1 : Int), [lt.var])] else [(1, []), (-1, [lt.var])])) a =
      intSum l (fun lt => if lt.eval a then 1 else 0) := by
    intro l
    induction l with
    | nil => simp [polyEval]
    | cons lt rest ih =>
        simp only [List.flatMap_cons, polyEval_append, ih, intSum_cons]
        congr 1
        cases hs : lt.sign <;> cases hv : a lt.var <;>
          simp [polyEval, monoEval, Lit.eval, hs, hv]
  have hnn : ∀ (l : Clause n), 0 ≤ intSum l (fun lt => if lt.eval a then 1 else 0) := by
    intro l
    induction l with
    | nil => simp
    | cons lt rest ih => simp only [intSum_cons]; split <;> omega
  have hpos : ∀ (l : Clause n),
      1 ≤ intSum l (fun lt => if lt.eval a then 1 else 0) ↔ l.eval a = true := by
    intro l
    induction l with
    | nil => simp [Clause.eval]
    | cons lt rest ih =>
        have h0 := hnn rest
        simp only [intSum_cons, Clause.eval, List.any_cons, Bool.or_eq_true] at ih ⊢
        cases hlt : lt.eval a
        · simp only [Bool.false_eq_true, ↓reduceIte, Int.zero_add, false_or, ih]
        · simp only [↓reduceIte, true_or, iff_true]; omega
  have hpe : polyEval (clausePolyZ c) a = -1 + intSum c (fun lt => if lt.eval a then 1 else 0) := by
    simp only [clausePolyZ, polyEval, intSum_cons]
    change (-1 : Int) * monoEval [] a +
      polyEval (c.flatMap (fun lt =>
        if lt.sign then [(1, [lt.var])] else [(1, []), (-1, [lt.var])])) a = _
    rw [hsum c]; simp [monoEval]
  simp only [polyLine, hpe]
  apply Bool.eq_iff_iff.mpr
  simp only [decide_eq_true_eq]
  rw [← hpos c]
  omega

/-- Every CNF clause `c : Clause n` is a degree-`1` polynomial threshold line of weight at most
`2 * c.length + 1`. -/
theorem cnfClause_isThLine {n : Nat} (c : Clause n) :
    IsThLine 1 (2 * c.length + 1) (fun a => c.eval a) :=
  ⟨clausePolyZ c, clausePolyZ_degLe c, clausePolyZ_weight_le c, fun a => (clausePolyZ_line c a).symm⟩

/-- Syntactic tree-like Lovász–Schrijver (`allowPSD = false`) and semidefinite Lovász–Schrijver
(`allowPSD = true`, `Tree-LS₊`) derivations of multilinear integer inequalities `p(x) ≥ 0` from
an axiom list `Φ`. -/
inductive TreeLSDeriv (allowPSD : Bool) (Φ : List ((V → Bool) → Bool)) : Poly V → Type where
  -- Introduce a degree-`≤ 2` consequence `p` of axiom `i < Φ.length`.
  | ax (i : Nat) (hi : i < Φ.length) (p : Poly V) (hp : DegLe 2 p)
      (hsem : ∀ σ, axLine Φ i σ = true → polyLine p σ = true) :
      TreeLSDeriv allowPSD Φ p
  -- Hypercube lower-bound axiom `x_v ≥ 0`.
  | boxNonneg (v : V) : TreeLSDeriv allowPSD Φ [(1, [v])]
  -- Hypercube upper-bound axiom `1 - x_v ≥ 0`.
  | boxUpper (v : V) : TreeLSDeriv allowPSD Φ [(1, []), (-1, [v])]
  -- Constant positivity axiom `1 ≥ 0`.
  | constOne : TreeLSDeriv allowPSD Φ [(1, [])]
  -- Non-negative addition of two derived inequalities.
  | add {p q : Poly V} (t₁ : TreeLSDeriv allowPSD Φ p) (t₂ : TreeLSDeriv allowPSD Φ q) :
      TreeLSDeriv allowPSD Φ (p ++ q)
  -- Non-negative integer scaling `c · p ≥ 0`.
  | scale (c : Nat) {p : Poly V} (t : TreeLSDeriv allowPSD Φ p) :
      TreeLSDeriv allowPSD Φ (scalePoly c p)
  -- Lovász–Schrijver positive lift `x_v · p ≥ 0` (mod `x_v^2 = x_v`) of a linear line `p`.
  | liftPos (v : V) {p : Poly V} (hlin : DegLe 1 p) (t : TreeLSDeriv allowPSD Φ p) :
      TreeLSDeriv allowPSD Φ (mulVarMod01 v p)
  -- Lovász–Schrijver negative lift `(1 - x_v) · p ≥ 0` (mod `x_v^2 = x_v`) of a linear line `p`.
  | liftNeg (v : V) {p : Poly V} (hlin : DegLe 1 p) (t : TreeLSDeriv allowPSD Φ p) :
      TreeLSDeriv allowPSD Φ (mulOneSubVarMod01 v p)
  -- Semidefinite `LS₊` square cut `(a0 + ∑ c_i x_i)^2 ≥ 0` (mod `x_i^2 = x_i`).
  | psdSquare (hpsd : allowPSD = true) (a0 : Int) (terms : List (Int × V)) :
      TreeLSDeriv allowPSD Φ (intSqCutMod01 a0 terms)
  -- Projection / cancellation / weakening to a degree-`≤ 2` polynomial `q`.
  | project {p : Poly V} (q : Poly V) (hq : DegLe 2 q)
      (himp : ∀ σ, polyLine p σ = true → polyLine q σ = true) (t : TreeLSDeriv allowPSD Φ p) :
      TreeLSDeriv allowPSD Φ q

/-- Number of nodes in a `TreeLSDeriv` tree. -/
def TreeLSDeriv.size {allowPSD : Bool} {Φ : List ((V → Bool) → Bool)} :
    {p : Poly V} → TreeLSDeriv allowPSD Φ p → Nat
  | _, .ax _ _ _ _ _ => 1
  | _, .boxNonneg _ => 1
  | _, .boxUpper _ => 1
  | _, .constOne => 1
  | _, .add t₁ t₂ => t₁.size + t₂.size + 1
  | _, .scale _ t => t.size + 1
  | _, .liftPos _ _ t => t.size + 1
  | _, .liftNeg _ _ t => t.size + 1
  | _, .psdSquare _ _ _ => 1
  | _, .project _ _ _ t => t.size + 1

/-- Number of axiom leaves in a `TreeLSDeriv` tree. -/
def TreeLSDeriv.axLeaves {allowPSD : Bool} {Φ : List ((V → Bool) → Bool)} :
    {p : Poly V} → TreeLSDeriv allowPSD Φ p → Nat
  | _, .ax _ _ _ _ _ => 1
  | _, .boxNonneg _ => 0
  | _, .boxUpper _ => 0
  | _, .constOne => 0
  | _, .add t₁ t₂ => t₁.axLeaves + t₂.axLeaves
  | _, .scale _ t => t.axLeaves
  | _, .liftPos _ _ t => t.axLeaves
  | _, .liftNeg _ _ t => t.axLeaves
  | _, .psdSquare _ _ _ => 0
  | _, .project _ _ _ t => t.axLeaves

/-- Depth (rank) of a `TreeLSDeriv` tree. -/
def TreeLSDeriv.depth {allowPSD : Bool} {Φ : List ((V → Bool) → Bool)} :
    {p : Poly V} → TreeLSDeriv allowPSD Φ p → Nat
  | _, .ax _ _ _ _ _ => 1
  | _, .boxNonneg _ => 0
  | _, .boxUpper _ => 0
  | _, .constOne => 0
  | _, .add t₁ t₂ => max t₁.depth t₂.depth + 1
  | _, .scale _ t => t.depth + 1
  | _, .liftPos _ _ t => t.depth + 1
  | _, .liftNeg _ _ t => t.depth + 1
  | _, .psdSquare _ _ _ => 0
  | _, .project _ _ _ t => t.depth + 1

/-- Maximum coefficient weight of any polynomial line occurring in a `TreeLSDeriv` tree. -/
def TreeLSDeriv.maxWeight {allowPSD : Bool} {Φ : List ((V → Bool) → Bool)} :
    {p : Poly V} → TreeLSDeriv allowPSD Φ p → Nat
  | _, .ax _ _ p _ _ => polyWeight p
  | _, .boxNonneg v => polyWeight ([(1, [v])] : Poly V)
  | _, .boxUpper v => polyWeight ([(1, []), (-1, [v])] : Poly V)
  | _, .constOne => polyWeight ([(1, [])] : Poly V)
  | _, @TreeLSDeriv.add _ _ _ _ p q t₁ t₂ =>
      max (polyWeight (p ++ q)) (max t₁.maxWeight t₂.maxWeight)
  | _, @TreeLSDeriv.scale _ _ _ _ c p t => max (polyWeight (scalePoly c p)) t.maxWeight
  | _, @TreeLSDeriv.liftPos _ _ _ _ v p _ t => max (polyWeight (mulVarMod01 v p)) t.maxWeight
  | _, @TreeLSDeriv.liftNeg _ _ _ _ v p _ t => max (polyWeight (mulOneSubVarMod01 v p)) t.maxWeight
  | _, .psdSquare _ a0 terms => polyWeight (intSqCutMod01 a0 terms)
  | _, .project q _ _ t => max (polyWeight q) t.maxWeight

/-- Every derived polynomial in `TreeLSDeriv` has multilinear degree at most `2`. -/
theorem TreeLSDeriv.degLe_two {allowPSD : Bool} {Φ : List ((V → Bool) → Bool)} :
    {p : Poly V} → TreeLSDeriv allowPSD Φ p → DegLe 2 p
  | _, .ax _ _ _ hp _ => hp
  | _, .boxNonneg _ => fun t ht => by simp at ht; subst ht; simp
  | _, .boxUpper _ => fun t ht => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
      rcases ht with rfl | rfl <;> simp
  | _, .constOne => fun t ht => by simp at ht; subst ht; simp
  | _, .add t₁ t₂ => degLe_append t₁.degLe_two t₂.degLe_two
  | _, .scale c t => degLe_scalePoly c t.degLe_two
  | _, .liftPos v hlin _ => degLe_mulVarMod01 v hlin
  | _, .liftNeg v hlin _ => degLe_mulOneSubVarMod01 v hlin
  | _, .psdSquare _ a0 terms => degLe_intSqCutMod01 a0 terms
  | _, .project _ hq _ _ => hq

/-- Axiom leaves are always at most tree size. -/
theorem TreeLSDeriv.axLeaves_le_size {allowPSD : Bool} {Φ : List ((V → Bool) → Bool)} :
    {p : Poly V} → (t : TreeLSDeriv allowPSD Φ p) → t.axLeaves ≤ t.size
  | _, .ax _ _ _ _ _ => Nat.le_refl 1
  | _, .boxNonneg _ => Nat.zero_le 1
  | _, .boxUpper _ => Nat.zero_le 1
  | _, .constOne => Nat.zero_le 1
  | _, .add t₁ t₂ => by
      have h1 := t₁.axLeaves_le_size; have h2 := t₂.axLeaves_le_size
      simp only [axLeaves, size]; omega
  | _, .scale _ t => by have := t.axLeaves_le_size; simp only [axLeaves, size]; omega
  | _, .liftPos _ _ t => by have := t.axLeaves_le_size; simp only [axLeaves, size]; omega
  | _, .liftNeg _ _ t => by have := t.axLeaves_le_size; simp only [axLeaves, size]; omega
  | _, .psdSquare _ _ _ => Nat.zero_le 1
  | _, .project _ _ _ t => by have := t.axLeaves_le_size; simp only [axLeaves, size]; omega

/-- A tree-like `LS` or `LS₊` refutation of `Φ` with line weights bounded by `W`. -/
structure TreeLSRefutation (allowPSD : Bool) (W : Nat) (Φ : List ((V → Bool) → Bool)) where
  -- Final derived contradictory polynomial.
  contraPoly : Poly V
  -- Syntactic derivation tree of `contraPoly`.
  deriv : TreeLSDeriv allowPSD Φ contraPoly
  -- Every derived polynomial line has total weight at most `W`.
  weightBound : deriv.maxWeight ≤ W
  -- The root polynomial is strictly negative on every Boolean assignment.
  isContra : ∀ σ, polyLine contraPoly σ = false

/-- Tree-like linear Lovász–Schrijver (`Tree-LS`) refutation of weight `≤ W`. -/
abbrev TreeLSProof (W : Nat) (Φ : List ((V → Bool) → Bool)) := TreeLSRefutation false W Φ

/-- Tree-like semidefinite Lovász–Schrijver (`Tree-LS₊`) refutation of weight `≤ W`. -/
abbrev TreeLSPlusProof (W : Nat) (Φ : List ((V → Bool) → Bool)) := TreeLSRefutation true W Φ

/-- Tree-like `LS` refutation of a CNF formula `cnf : CNF n`. -/
abbrev TreeLSCNFProof {n : Nat} (W : Nat) (cnf : CNF n) := TreeLSProof W (cnfLines cnf)

/-- Tree-like `LS₊` refutation of a CNF formula `cnf : CNF n`. -/
abbrev TreeLSPlusCNFProof {n : Nat} (W : Nat) (cnf : CNF n) := TreeLSPlusProof W (cnfLines cnf)

/-- Lift a `TreeLSDeriv false` derivation into `TreeLSDeriv true`, preserving size, leaves, depth,
and weight. -/
def TreeLSDeriv.toPSD {Φ : List ((V → Bool) → Bool)} :
    {p : Poly V} → TreeLSDeriv false Φ p → TreeLSDeriv true Φ p
  | _, .ax i hi p hp hsem => .ax i hi p hp hsem
  | _, .boxNonneg v => .boxNonneg v
  | _, .boxUpper v => .boxUpper v
  | _, .constOne => .constOne
  | _, .add t₁ t₂ => .add t₁.toPSD t₂.toPSD
  | _, .scale c t => .scale c t.toPSD
  | _, .liftPos v hlin t => .liftPos v hlin t.toPSD
  | _, .liftNeg v hlin t => .liftNeg v hlin t.toPSD
  | _, .psdSquare h _ _ => by cases h
  | _, .project q hq himp t => .project q hq himp t.toPSD

/-- `TreeLSDeriv.toPSD` preserves size, axiom leaves, depth, and max weight. -/
theorem TreeLSDeriv.toPSD_metrics {Φ : List ((V → Bool) → Bool)} :
    {p : Poly V} → (t : TreeLSDeriv false Φ p) →
      t.toPSD.size = t.size ∧ t.toPSD.axLeaves = t.axLeaves ∧
      t.toPSD.depth = t.depth ∧ t.toPSD.maxWeight = t.maxWeight
  | _, .ax _ _ _ _ _ => ⟨rfl, rfl, rfl, rfl⟩
  | _, .boxNonneg _ => ⟨rfl, rfl, rfl, rfl⟩
  | _, .boxUpper _ => ⟨rfl, rfl, rfl, rfl⟩
  | _, .constOne => ⟨rfl, rfl, rfl, rfl⟩
  | _, .add t₁ t₂ => by
      obtain ⟨s1, a1, d1, w1⟩ := t₁.toPSD_metrics
      obtain ⟨s2, a2, d2, w2⟩ := t₂.toPSD_metrics
      simp [toPSD, size, axLeaves, depth, maxWeight, s1, s2, a1, a2, d1, d2, w1, w2]
  | _, .scale _ t => by
      obtain ⟨s, a, d, w⟩ := t.toPSD_metrics
      simp [toPSD, size, axLeaves, depth, maxWeight, s, a, d, w]
  | _, .liftPos _ _ t => by
      obtain ⟨s, a, d, w⟩ := t.toPSD_metrics
      simp [toPSD, size, axLeaves, depth, maxWeight, s, a, d, w]
  | _, .liftNeg _ _ t => by
      obtain ⟨s, a, d, w⟩ := t.toPSD_metrics
      simp [toPSD, size, axLeaves, depth, maxWeight, s, a, d, w]
  | _, .psdSquare h _ _ => by cases h
  | _, .project _ _ _ t => by
      obtain ⟨s, a, d, w⟩ := t.toPSD_metrics
      simp [toPSD, size, axLeaves, depth, maxWeight, s, a, d, w]

/-- **Embedding `Tree-LS ⊆ Tree-LS₊` (`treeLS_embeds_in_treeLSPlus`):** every `TreeLSProof` embeds
into `TreeLSPlusProof` with identical size, axiom leaves, depth, and weight bound. -/
def treeLS_embeds_in_treeLSPlus {W : Nat} {Φ : List ((V → Bool) → Bool)}
    (π : TreeLSProof W Φ) : TreeLSPlusProof W Φ where
  contraPoly := π.contraPoly
  deriv := π.deriv.toPSD
  weightBound := by rw [(π.deriv.toPSD_metrics).2.2.2]; exact π.weightBound
  isContra := π.isContra

/-- Compile a `TreeLSDeriv allowPSD Φ p` into a semantic proof tree `SemTree (V → Bool)`. -/
def TreeLSDeriv.toSemTree {allowPSD : Bool} {Φ : List ((V → Bool) → Bool)} :
    {p : Poly V} → TreeLSDeriv allowPSD Φ p → SemTree (V → Bool)
  | _, .ax i _ p _ _ => .node1 (polyLine p) (.leaf (some i) (axLine Φ i))
  | _, .boxNonneg v => .leaf none (polyLine [(1, [v])])
  | _, .boxUpper v => .leaf none (polyLine [(1, []), (-1, [v])])
  | _, .constOne => .leaf none (polyLine [(1, [])])
  | _, @TreeLSDeriv.add _ _ _ _ p q t₁ t₂ => .node2 (polyLine (p ++ q)) t₁.toSemTree t₂.toSemTree
  | _, @TreeLSDeriv.scale _ _ _ _ c p t => .node1 (polyLine (scalePoly c p)) t.toSemTree
  | _, @TreeLSDeriv.liftPos _ _ _ _ v p _ t => .node1 (polyLine (mulVarMod01 v p)) t.toSemTree
  | _, @TreeLSDeriv.liftNeg _ _ _ _ v p _ t =>
      .node1 (polyLine (mulOneSubVarMod01 v p)) t.toSemTree
  | _, .psdSquare _ a0 terms => .leaf none (polyLine (intSqCutMod01 a0 terms))
  | _, .project q _ _ t => .node1 (polyLine q) t.toSemTree

/-- The root line of `t.toSemTree` is `polyLine p`. -/
theorem TreeLSDeriv.toSemTree_line {allowPSD : Bool} {Φ : List ((V → Bool) → Bool)} :
    {p : Poly V} → (t : TreeLSDeriv allowPSD Φ p) → t.toSemTree.line = polyLine p
  | _, .ax _ _ _ _ _ => rfl
  | _, .boxNonneg _ => rfl
  | _, .boxUpper _ => rfl
  | _, .constOne => rfl
  | _, .add _ _ => rfl
  | _, .scale _ _ => rfl
  | _, .liftPos _ _ _ => rfl
  | _, .liftNeg _ _ _ => rfl
  | _, .psdSquare _ _ _ => rfl
  | _, .project _ _ _ _ => rfl

/-- Specification of `TreeLSDeriv.toSemTree`: validity, tautological hypotheses, degree-`≤ 2`
weight-`≤ t.maxWeight` lines, and exact leaf/depth/size preservation. -/
theorem TreeLSDeriv.toSemTree_spec {allowPSD : Bool} {Φ : List ((V → Bool) → Bool)} :
    {p : Poly V} → (t : TreeLSDeriv allowPSD Φ p) →
      t.toSemTree.Valid Φ ∧ (∀ σ, t.toSemTree.HypsTrue σ) ∧
      t.toSemTree.NonAxLines (IsThLine 2 t.maxWeight) ∧
      t.toSemTree.axLeaves = t.axLeaves ∧
      t.toSemTree.depth = t.depth ∧
      t.toSemTree.size ≤ 2 * t.size
  | _, .ax i hi p hp hsem => by
      refine ⟨⟨⟨hi, fun _ => rfl⟩, fun σ h => hsem σ h⟩, fun _ => trivial,
        ⟨⟨p, hp, Nat.le_refl _, fun _ => rfl⟩, trivial⟩, rfl, rfl, by simp [toSemTree, SemTree.size,
          size]⟩
  | _, .boxNonneg v => by
      refine ⟨trivial, fun σ => ?_, ⟨[(1, [v])], ?_, Nat.le_refl _, fun _ => rfl⟩,
        rfl, rfl, by simp [toSemTree, SemTree.size, size]⟩
      · simp only [toSemTree, SemTree.HypsTrue, polyLine, polyEval, intSum_cons, intSum_nil,
          decide_eq_true_eq]
        cases hσ : σ v <;> simp [monoEval, hσ]
      · exact (TreeLSDeriv.boxNonneg (allowPSD := allowPSD) (Φ := Φ) v).degLe_two
  | _, .boxUpper v => by
      refine ⟨trivial, fun σ => ?_, ⟨[(1, []), (-1, [v])], ?_, Nat.le_refl _, fun _ => rfl⟩,
        rfl, rfl, by simp [toSemTree, SemTree.size, size]⟩
      · simp only [toSemTree, SemTree.HypsTrue, polyLine, polyEval, intSum_cons, intSum_nil,
          decide_eq_true_eq]
        cases hσ : σ v <;> simp [monoEval, hσ]
      · exact (TreeLSDeriv.boxUpper (allowPSD := allowPSD) (Φ := Φ) v).degLe_two
  | _, .constOne => by
      refine ⟨trivial, fun σ => ?_, ⟨[(1, [])], ?_, Nat.le_refl _, fun _ => rfl⟩,
        rfl, rfl, by simp [toSemTree, SemTree.size, size]⟩
      · simp [toSemTree, SemTree.HypsTrue, polyLine, polyEval, monoEval]
      · exact (TreeLSDeriv.constOne (allowPSD := allowPSD) (Φ := Φ)).degLe_two
  | _, .add t₁ t₂ => by
      obtain ⟨v₁, h₁, l₁, a₁, d₁, s₁⟩ := t₁.toSemTree_spec
      obtain ⟨v₂, h₂, l₂, a₂, d₂, s₂⟩ := t₂.toSemTree_spec
      refine ⟨⟨v₁, v₂, fun σ ha hb => ?_⟩, fun σ => ⟨h₁ σ, h₂ σ⟩,
        ⟨⟨_, degLe_append t₁.degLe_two t₂.degLe_two, Nat.le_max_left _ _, fun _ => rfl⟩,
          SemTree.NonAxLines.mono (fun _ hℓ => isThLine_mono (Nat.le_refl 2)
            (Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_right _ _)) hℓ) l₁,
          SemTree.NonAxLines.mono (fun _ hℓ => isThLine_mono (Nat.le_refl 2)
            (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _)) hℓ) l₂⟩,
        by simp [toSemTree, SemTree.axLeaves, axLeaves, a₁, a₂],
        by simp [toSemTree, SemTree.depth, depth, d₁, d₂],
        by simp only [toSemTree, SemTree.size, size]; omega⟩
      rw [toSemTree_line] at ha hb
      simp only [polyLine, decide_eq_true_eq] at ha hb ⊢
      rw [polyEval_append]; omega
  | _, .scale c t => by
      obtain ⟨v, h, l, a, d, s⟩ := t.toSemTree_spec
      refine ⟨⟨v, fun σ ha => ?_⟩, h,
        ⟨⟨_, degLe_scalePoly c t.degLe_two, Nat.le_max_left _ _, fun _ => rfl⟩,
          SemTree.NonAxLines.mono (fun _ hℓ => isThLine_mono (Nat.le_refl 2)
            (Nat.le_max_right _ _) hℓ) l⟩,
        a, by simp [toSemTree, SemTree.depth, depth, d],
        by simp only [toSemTree, SemTree.size, size]; omega⟩
      rw [toSemTree_line] at ha
      simp only [polyLine, decide_eq_true_eq] at ha ⊢
      rw [polyEval_scalePoly]
      exact Int.mul_nonneg (Int.natCast_nonneg c) ha
  | _, .liftPos v hlin t => by
      obtain ⟨vh, h, l, a, d, s⟩ := t.toSemTree_spec
      refine ⟨⟨vh, fun σ ha => ?_⟩, h,
        ⟨⟨_, degLe_mulVarMod01 v hlin, Nat.le_max_left _ _, fun _ => rfl⟩,
          SemTree.NonAxLines.mono (fun _ hℓ => isThLine_mono (Nat.le_refl 2)
            (Nat.le_max_right _ _) hℓ) l⟩,
        a, by simp [toSemTree, SemTree.depth, depth, d],
        by simp only [toSemTree, SemTree.size, size]; omega⟩
      rw [toSemTree_line] at ha
      simp only [polyLine, decide_eq_true_eq] at ha ⊢
      rw [polyEval_mulVarMod01]
      cases σ v <;> simp [ha]
  | _, .liftNeg v hlin t => by
      obtain ⟨vh, h, l, a, d, s⟩ := t.toSemTree_spec
      refine ⟨⟨vh, fun σ ha => ?_⟩, h,
        ⟨⟨_, degLe_mulOneSubVarMod01 v hlin, Nat.le_max_left _ _, fun _ => rfl⟩,
          SemTree.NonAxLines.mono (fun _ hℓ => isThLine_mono (Nat.le_refl 2)
            (Nat.le_max_right _ _) hℓ) l⟩,
        a, by simp [toSemTree, SemTree.depth, depth, d],
        by simp only [toSemTree, SemTree.size, size]; omega⟩
      rw [toSemTree_line] at ha
      simp only [polyLine, decide_eq_true_eq] at ha ⊢
      rw [polyEval_mulOneSubVarMod01]
      cases σ v <;> simp [ha]
  | _, .psdSquare _ a0 terms => by
      refine ⟨trivial, fun σ => polyLine_intSqCutMod01_true a0 terms σ,
        ⟨intSqCutMod01 a0 terms, degLe_intSqCutMod01 a0 terms, Nat.le_refl _, fun _ => rfl⟩,
        rfl, rfl, by simp [toSemTree, SemTree.size, size]⟩
  | _, .project q hq himp t => by
      obtain ⟨vh, h, l, a, d, s⟩ := t.toSemTree_spec
      refine ⟨⟨vh, fun σ ha => himp σ (by rwa [toSemTree_line] at ha)⟩, h,
        ⟨⟨q, hq, Nat.le_max_left _ _, fun _ => rfl⟩,
          SemTree.NonAxLines.mono (fun _ hℓ => isThLine_mono (Nat.le_refl 2)
            (Nat.le_max_right _ _) hℓ) l⟩,
        a, by simp [toSemTree, SemTree.depth, depth, d],
        by simp only [toSemTree, SemTree.size, size]; omega⟩

/-- **Embedding `Tree-LS₊ ⊆ Tree-Th(2)` (`treeLSPlus_embeds_in_treeTh2`):** every tree-like
`LS` or `LS₊` refutation of weight `≤ W` compiles into a `ThKRefutation 2 W` semantic proof tree
preserving exact axiom-leaf count and depth, with at most twice the node size. -/
theorem treeLSPlus_embeds_in_treeTh2 {allowPSD : Bool} {W : Nat} {Φ : List ((V → Bool) → Bool)}
    (π : TreeLSRefutation allowPSD W Φ) :
    ThKRefutation 2 W Φ π.deriv.toSemTree ∧
    π.deriv.toSemTree.axLeaves = π.deriv.axLeaves ∧
    π.deriv.toSemTree.depth = π.deriv.depth ∧
    π.deriv.toSemTree.size ≤ 2 * π.deriv.size := by
  obtain ⟨hv, hh, hl, ha, hd, hs⟩ := π.deriv.toSemTree_spec
  refine ⟨⟨⟨hv, hh, fun σ => by rw [TreeLSDeriv.toSemTree_line]; exact π.isContra σ⟩,
    SemTree.NonAxLines.mono (fun _ hℓ => isThLine_mono (Nat.le_refl 2) π.weightBound hℓ) hl⟩,
    ha, hd, hs⟩

/-- **Soundness of `Tree-LS` and `Tree-LS₊` (`treeLSPlus_sound`):** if `Φ` has a `Tree-LS` or
`Tree-LS₊` refutation, then no assignment satisfies every axiom of `Φ`. -/
theorem treeLSPlus_sound {allowPSD : Bool} {W : Nat} {Φ : List ((V → Bool) → Bool)}
    (π : TreeLSRefutation allowPSD W Φ) (σ : V → Bool) :
    ∃ i, AxFalse Φ σ i :=
  thK_sound (treeLSPlus_embeds_in_treeTh2 π).1 σ

/-- **CNF soundness of `Tree-LS` and `Tree-LS₊` (`treeLSPlusCNF_sound`):** any CNF admitting a
`TreeLS` or `TreeLSPlus` refutation is unsatisfiable. -/
theorem treeLSPlusCNF_sound {n W : Nat} {allowPSD : Bool} {cnf : CNF n}
    (π : TreeLSRefutation allowPSD W (cnfLines cnf)) : cnf.Unsatisfiable := by
  intro a
  cases hsat : cnf.eval a with
  | false => rfl
  | true =>
      obtain ⟨i, hlt, hfalse⟩ := treeLSPlus_sound π a
      have hlt' : i < cnf.length := by simpa [cnfLines] using hlt
      have hmem : cnf[i]'hlt' ∈ cnf := List.getElem_mem hlt'
      have htrue : (cnf[i]'hlt').eval a = true := List.all_eq_true.mp hsat _ hmem
      simp only [axLine, cnfLines, List.getElem?_map, List.getElem?_eq_getElem hlt',
        Option.map_some, Option.getD_some] at hfalse
      rw [htrue] at hfalse; cases hfalse

end MultilinearLS

/-! ## Section 3: Beame–Pitassi–Segerlind Core Simulation Theorems -/

/-- Explicit balanced-tree potential bound: for every `L : Nat`,
`2 ^ (2 * Nat.clog 2 L) * L ≤ 3 ^ (2 * Nat.clog 2 L)`. -/
theorem two_pow_double_clog_mul_le_three_pow (L : Nat) :
    2 ^ (2 * Nat.clog 2 L) * L ≤ 3 ^ (2 * Nat.clog 2 L) := by
  set m := Nat.clog 2 L
  have hL : L ≤ 2 ^ m := Nat.le_pow_clog (by decide : 1 < 2) L
  have h2m : 2 ^ (2 * m) = 4 ^ m := by rw [Nat.pow_mul]
  have h3m : 3 ^ (2 * m) = 9 ^ m := by rw [Nat.pow_mul]
  calc
    2 ^ (2 * m) * L ≤ 2 ^ (2 * m) * 2 ^ m := Nat.mul_le_mul_left _ hL
    _ = 4 ^ m * 2 ^ m := by rw [h2m]
    _ = (4 * 2) ^ m := (Nat.mul_pow 4 2 m).symm
    _ = 8 ^ m := rfl
    _ ≤ 9 ^ m := Nat.pow_le_pow_left (by decide) m
    _ = 3 ^ (2 * m) := h3m.symm

/-- **BPS General Degree-`d` Simulation Theorem (`treeThD_to_nof_protocol`):**
Every tree-like `Th(d)` refutation of `Φ` over a `(d + 1)`-party variable partition with weights
`2 * W < 2 ^ b` (and axioms other than at most one index `e` also degree-`≤ d`, weight-`≤ W`)
compiles into a `(d + 1)`-party deterministic NOF protocol solving the falsified-axiom search
problem with cost at most `(d + 1) * b * (2 * Nat.clog 2 T.axLeaves + 3)` (and at most
`(d + 1) * b * (t + 3)` for every `t` with `2 ^ t * T.axLeaves ≤ 3 ^ t`). -/
theorem treeThD_to_nof_protocol {d : Nat} {B : Fin (d + 1) → Type} {W b e : Nat}
    {Φ : List ((NOFVar B → Bool) → Bool)} {T : SemTree (NOFVar B → Bool)}
    (h : ThKRefutation d W Φ T) (hb : 2 * W < 2 ^ b)
    (hax : ∀ i, i ≠ e → i < Φ.length → IsThLine d W (axLine Φ i)) :
    (∀ t, 2 ^ t * T.axLeaves ≤ 3 ^ t →
      ∃ π : NOFProtocol (d + 1) (fun j => B j → Bool) Nat,
        π.cost ≤ (d + 1) * b * (t + 3) ∧
        SolvesSearch (nofModel (d + 1) (fun j => B j → Bool))
          (Φ.map (fun ℓ x => ℓ (nofEnc x))) π) ∧
    (∃ π : NOFProtocol (d + 1) (fun j => B j → Bool) Nat,
      π.cost ≤ (d + 1) * b * (2 * Nat.clog 2 T.axLeaves + 3) ∧
      SolvesSearch (nofModel (d + 1) (fun j => B j → Bool))
        (Φ.map (fun ℓ x => ℓ (nofEnc x))) π) := by
  have hk : 0 < d + 1 := Nat.succ_pos d
  obtain ⟨htcc, _, _, hleaves⟩ := thK_embeds_into_tcc (k := d + 1) hk h hb hax
  have hgen : ∀ t, 2 ^ t * T.axLeaves ≤ 3 ^ t →
      ∃ π : NOFProtocol (d + 1) (fun j => B j → Bool) Nat,
        π.cost ≤ (d + 1) * b * (t + 3) ∧
        SolvesSearch (nofModel (d + 1) (fun j => B j → Bool))
          (Φ.map (fun ℓ x => ℓ (nofEnc x))) π := by
    intro t ht
    rw [← hleaves] at ht
    exact tcc_size_protocol htcc t ht
  exact ⟨hgen, hgen (2 * Nat.clog 2 T.axLeaves) (two_pow_double_clog_mul_le_three_pow T.axLeaves)⟩

/-- **BPS Core Simulation Theorem for Tree-Like `LS` and `LS₊` (`treeLS_to_nof_protocol`):**
Every tree-like `LS` (`allowPSD = false`) or semidefinite `LS₊` (`allowPSD = true`) refutation
over a 3-party variable partition with line weights `2 * W < 2 ^ b` (and axioms other than at
most one index `e` degree-`≤ 2`, weight-`≤ W`) compiles into a **3-party NOF deterministic
communication protocol** solving the falsified-axiom search problem with communication cost at
most `3 * b * (2 * Nat.clog 2 π_ls.deriv.axLeaves + 3)`. -/
theorem treeLS_to_nof_protocol {allowPSD : Bool} {B : Fin 3 → Type} [DecidableEq (NOFVar B)]
    {W b e : Nat} {Φ : List ((NOFVar B → Bool) → Bool)}
    (π_ls : TreeLSRefutation allowPSD W Φ) (hb : 2 * W < 2 ^ b)
    (hax : ∀ i, i ≠ e → i < Φ.length → IsThLine 2 W (axLine Φ i)) :
    (∀ t, 2 ^ t * π_ls.deriv.axLeaves ≤ 3 ^ t →
      ∃ π : NOFProtocol 3 (fun j => B j → Bool) Nat,
        π.cost ≤ 3 * b * (t + 3) ∧
        SolvesSearch (nofModel 3 (fun j => B j → Bool))
          (Φ.map (fun ℓ x => ℓ (nofEnc x))) π) ∧
    (∃ π : NOFProtocol 3 (fun j => B j → Bool) Nat,
      π.cost ≤ 3 * b * (2 * Nat.clog 2 π_ls.deriv.axLeaves + 3) ∧
      SolvesSearch (nofModel 3 (fun j => B j → Bool))
        (Φ.map (fun ℓ x => ℓ (nofEnc x))) π) := by
  obtain ⟨hth, hleaves, _, _⟩ := treeLSPlus_embeds_in_treeTh2 π_ls
  have hsim := treeThD_to_nof_protocol (d := 2) (e := e) hth hb hax
  simpa [hleaves] using hsim

/-- Specialization of `treeLS_to_nof_protocol` to semidefinite `Tree-LS₊` refutations. -/
theorem treeLSPlus_to_nof_protocol {B : Fin 3 → Type} [DecidableEq (NOFVar B)]
    {W b e : Nat} {Φ : List ((NOFVar B → Bool) → Bool)}
    (π_ls : TreeLSPlusProof W Φ) (hb : 2 * W < 2 ^ b)
    (hax : ∀ i, i ≠ e → i < Φ.length → IsThLine 2 W (axLine Φ i)) :
    ∃ π : NOFProtocol 3 (fun j => B j → Bool) Nat,
      π.cost ≤ 3 * b * (2 * Nat.clog 2 π_ls.deriv.axLeaves + 3) ∧
      SolvesSearch (nofModel 3 (fun j => B j → Bool))
        (Φ.map (fun ℓ x => ℓ (nofEnc x))) π :=
  (treeLS_to_nof_protocol π_ls hb hax).2

/-- **Contrapositive Size and Rank Bound for `Tree-LS` and `Tree-LS₊`
(`treeLSPlus_bounds_of_nof_search_lb`):**
If every 3-party NOF protocol solving the falsified-axiom search problem of `Φ` costs at least
`L`, then every `TreeLS` or `TreeLSPlus` refutation of `Φ` with weights `2 * W < 2 ^ b` has:
1. rank (depth) `L ≤ 3 * b * π_ls.deriv.depth`;
2. exponential tree size `3 ^ t < 2 ^ t * π_ls.deriv.axLeaves` (and hence
   `3 ^ t < 2 ^ t * π_ls.deriv.size`) whenever `3 * b * (t + 3) < L`;
3. explicit logarithmic bound `L ≤ 3 * b * (2 * Nat.clog 2 π_ls.deriv.axLeaves + 3)`. -/
theorem treeLSPlus_bounds_of_nof_search_lb {allowPSD : Bool} {B : Fin 3 → Type}
    [DecidableEq (NOFVar B)] {W b e L : Nat} {Φ : List ((NOFVar B → Bool) → Bool)}
    (hlb : ∀ π : NOFProtocol 3 (fun j => B j → Bool) Nat,
      SolvesSearch (nofModel 3 (fun j => B j → Bool))
        (Φ.map (fun ℓ x => ℓ (nofEnc x))) π → L ≤ π.cost)
    (hb : 2 * W < 2 ^ b)
    (hax : ∀ i, i ≠ e → i < Φ.length → IsThLine 2 W (axLine Φ i))
    (π_ls : TreeLSRefutation allowPSD W Φ) :
    L ≤ 3 * b * π_ls.deriv.depth ∧
    (∀ t, 3 * b * (t + 3) < L →
      3 ^ t < 2 ^ t * π_ls.deriv.axLeaves ∧ 3 ^ t < 2 ^ t * π_ls.deriv.size) ∧
    L ≤ 3 * b * (2 * Nat.clog 2 π_ls.deriv.axLeaves + 3) := by
  obtain ⟨hth, hleaves, hdepth, _⟩ := treeLSPlus_embeds_in_treeTh2 π_ls
  have hbhp := PNP.BHPLiftingTreeResToThKRank.bhp_nof_thK_bounds_of_search_lb
    (k := 3) (by decide) hlb hb (e := e) hax hth
  obtain ⟨π, hcost, hsol⟩ := (treeLS_to_nof_protocol π_ls hb hax).2
  have hlog : L ≤ 3 * b * (2 * Nat.clog 2 π_ls.deriv.axLeaves + 3) :=
    Nat.le_trans (hlb π hsol) hcost
  have hdep_lb : L ≤ 3 * b * π_ls.deriv.depth := by
    have h1 := hbhp.1
    rw [hdepth] at h1
    exact h1
  refine ⟨hdep_lb, fun t ht => ?_, hlog⟩
  have hax_lt : 3 ^ t < 2 ^ t * π_ls.deriv.axLeaves := by
    have := hbhp.2 t ht
    rwa [hleaves] at this
  have hsz_le := π_ls.deriv.axLeaves_le_size
  exact ⟨hax_lt, lt_of_lt_of_le hax_lt (Nat.mul_le_mul_left _ hsz_le)⟩

/-- **Contrapositive Size and Rank Bound for General `Tree-Th(d)`
(`treeThD_bounds_of_nof_search_lb`):**
Under any `(d + 1)`-party NOF search lower bound `L`, every `ThKRefutation d W Φ T` with
`2 * W < 2 ^ b` satisfies `L ≤ (d + 1) * b * T.depth`, `3 ^ t < 2 ^ t * T.axLeaves` whenever
`(d + 1) * b * (t + 3) < L`, and `L ≤ (d + 1) * b * (2 * Nat.clog 2 T.axLeaves + 3)`. -/
theorem treeThD_bounds_of_nof_search_lb {d : Nat} {B : Fin (d + 1) → Type}
    {W b e L : Nat} {Φ : List ((NOFVar B → Bool) → Bool)} {T : SemTree (NOFVar B → Bool)}
    (hlb : ∀ π : NOFProtocol (d + 1) (fun j => B j → Bool) Nat,
      SolvesSearch (nofModel (d + 1) (fun j => B j → Bool))
        (Φ.map (fun ℓ x => ℓ (nofEnc x))) π → L ≤ π.cost)
    (hb : 2 * W < 2 ^ b)
    (hax : ∀ i, i ≠ e → i < Φ.length → IsThLine d W (axLine Φ i))
    (h : ThKRefutation d W Φ T) :
    L ≤ (d + 1) * b * T.depth ∧
    (∀ t, (d + 1) * b * (t + 3) < L → 3 ^ t < 2 ^ t * T.axLeaves) ∧
    L ≤ (d + 1) * b * (2 * Nat.clog 2 T.axLeaves + 3) := by
  have hbhp := PNP.BHPLiftingTreeResToThKRank.bhp_nof_thK_bounds_of_search_lb
    (k := d + 1) (Nat.succ_pos d) hlb hb (e := e) hax h
  obtain ⟨π, hcost, hsol⟩ := (treeThD_to_nof_protocol (e := e) h hb hax).2
  exact ⟨hbhp.1, hbhp.2, Nat.le_trans (hlb π hsol) hcost⟩

end PNP.MultipartyNOFAndLSProtocolCore
