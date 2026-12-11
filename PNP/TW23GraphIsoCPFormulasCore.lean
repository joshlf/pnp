/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.CuttingPlanesFixedDivisorCore
import PNP.SheraliAdamsCountingLogicAtlas
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Data.Rat.Floor
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-!
# Cutting Planes Width, Graph Isomorphism Formulas (`Iso` & `MIso`), & Polytope Protection

This module lays the proof-complexity and polyhedral foundation for Jacobo Torán and Florian Wörz,
*"Cutting Planes Width and the Complexity of Graph Isomorphism Refutations"* (*SAT 2023*, LIPIcs
Vol. 271, pp. 26:1–26:19, `https://doi.org/10.4230/LIPIcs.SAT.2023.26`; journal version *ACM
Trans. Comput. Logic*, 2024, `https://doi.org/10.1145/3677121`), bridging directly to the
repository's `CPLineq` / `CPProof` infrastructure (`PNP.CuttingPlanesFixedDivisorCore`) and
`graphIsoCNF` / `SimpleGraphSpec` infrastructure (`PNP.SheraliAdamsCountingLogicAtlas`):

1. **General Gomory–Chvátal Cutting Planes with Simultaneous Rank & Cutwidth (`Section 1`):**
   - Defines `GeneralCPStep`, `GeneralCPDeriv`, and `GeneralCPProof` over arbitrary integer
     inequality axiom systems `Axiom : CPLineq m → Prop`, separating pure non-negative integer
     linear combinations (`.linComb`, rank increment `0`, cutwidth `0`) from Gomory–Chvátal
     rounding cuts (`.gcCut`, rank increment `1`, cutwidth equal to the number of nonzero
     coefficients remaining in the rounded inequality).
   - Proves Boolean soundness (`GeneralCPProof.sound`), proof composition under axiom substitution
     (`GeneralCPProof.compose`), bridges to `CPProof` and `CPLEPlusProof`, and the master
     rational-polytope preservation theorem (`generalCP_preserves_self_protected`).

2. **`MIso(G, H)` and `Iso(G, H)` Affine Systems & `graphIsoCNF` Bridge (`Section 2`):**
   - Formalizes `IsMIsoAxiom G H` (doubly-stochastic Type 1, matrix-commutation `AX = XB` Type 2,
     and `0 ≤ x ≤ 1` Type 3 inequalities) and `IsIsoAxiom G H` (local non-isomorphism
     `x_{v, w} + x_{v', w'} ≤ 1` Type 2 inequalities).
   - Proves exact `0-1` faithfulness (`isoAxioms_sat_iff_iso`, `mIsoAxioms_sat_iff_iso`), links
     every clause of `graphIsoCNF G H` directly into `IsIsoAxiom G H` (`graphIsoCNF_subset_iso`),
     and characterizes fractional isomorphisms `IsFractionalIso G H X` as rational solutions of
     `IsMIsoAxiom G H` (`isFractionalIso_iff_satRat_mIso`).

3. **Bidirectional Simulations: `Lemma 9` & Repaired Connectedness-Free `Lemma 10` (`Section 3`):**
   - Proves `Lemma 9` (`tw23_lemma9_iso_from_mIso`): every inequality in `Iso(G, H)` is derived
     from `MIso(G, H)` at rank `0` and cutwidth `0` (zero GC cuts), transferring every `Iso` or
     `graphIsoCNF` refutation to `MIso` with unchanged rank and cutwidth.
   - Proves repaired connectedness-free `Lemma 10` (`tw23_lemma10_mIso_from_iso`): handles
     `|N_H(j)| = 0` directly at rank `0`, width `0` (repairing division-by-zero on isolated
     vertices such as `K_1`) and uses `i ∈ \overline{N_G(i)}` (`|\overline{N_G(i)}| ≥ 1` for every
     simple graph, connected or disconnected) to derive every `MIso(G, H)` inequality from
     `Iso(G, H)` with rank `≤ 2` and cutwidth `≤ 2 * d`, together with an explicit `K_1` witness.

4. **Chvátal Width Protection for the Graph Isomorphism Polytope (`Lemma 28`, `Section 4`):**
   - Defines row-projection `matrixRowsProj X I`, Frobenius inner product `frobInner`, and the
     width-`w` Chvátal closure `IsInChvatalWidthClosure G H w X`.
   - Proves `Lemma 28` (`tw23_lemma28_protection_lemma`) and its iterative self-protected family
     corollaries blocking all width-`≤ w` Cutting Planes refutations of `MIso(G, H)`, `Iso(G, H)`,
     and `graphIsoCNF G H`.
-/

set_option autoImplicit false

namespace PNP.TW23GraphIsoCPFormulasCore

open PNP.FiniteSearch
open PNP.PigeonholeTreeResolution hiding Word
open PNP.ThresholdAndNaturalProofsFrontier (intSum intSum_nil intSum_cons intSum_add intSum_congr
  intSum_comm intSum_const)
open PNP.BoundedDepthFregeAndInterpolation hiding Word
open PNP.CuttingPlanesFixedDivisorCore
open PNP.GraphOrderingPrincipleCore
open PNP.BijectivePebbleGameAndCountingLogicCore
open PNP.AtseriasManevaSAToCountingLogicSandwich
open PNP.SheraliAdamsCountingLogicAtlas

/-! ## Section 1: General Gomory–Chvátal Cutting Planes (Rank, Cutwidth, & Soundness) -/

/-- Support of a `CPLineq m`: the finset of variables carrying a nonzero integer coefficient. -/
def lineqSupport {m : Nat} (l : CPLineq m) : Finset (Fin m) :=
  Finset.univ.filter fun v : Fin m => l.coeffs v ≠ 0

/-- Number of nonzero variables occurring in `l : CPLineq m`. -/
def lineqWidth {m : Nat} (l : CPLineq m) : Nat :=
  (lineqSupport l).card

/-- Pointwise evaluation of `CPLineq m` on a rational vector `x : Fin m → ℚ`. -/
def evalRat {m : Nat} (l : CPLineq m) (x : Fin m → ℚ) : ℚ :=
  ∑ v : Fin m, (l.coeffs v : ℚ) * x v

/-- Rational satisfaction of `l : CPLineq m` at `x : Fin m → ℚ`: `l.rhs ≤ ∑_v c_v x_v`. -/
def SatRat {m : Nat} (l : CPLineq m) (x : Fin m → ℚ) : Prop :=
  (l.rhs : ℚ) ≤ evalRat l x

/-- Embed a Boolean assignment `a : Assignment m` as a `{0, 1}`-valued rational vector. -/
def assignToRat {m : Nat} (a : Assignment m) : Fin m → ℚ :=
  fun v => if a v then 1 else 0

/-- Helper: `intSum` over a duplicate-free list equals the `Finset.sum` over its `toFinset`. -/
private theorem intSum_eq_finset_sum_of_nodup {α : Type} [DecidableEq α]
    (l : List α) (hnd : l.Nodup) (f : α → Int) :
    intSum l f = ∑ x ∈ l.toFinset, f x := by
  induction l with
  | nil => simp [intSum_nil]
  | cons x xs ih =>
      obtain ⟨hx, hnd'⟩ := List.nodup_cons.mp hnd
      rw [intSum_cons, ih hnd', List.toFinset_cons,
        Finset.sum_insert (by simpa [List.mem_toFinset] using hx)]

/-- Bridge between integer `intSum` over `List.finRange m` and `Finset.sum` over `Fin m`. -/
theorem intSum_finRange_eq_sum {m : Nat} (f : Fin m → Int) :
    intSum (List.finRange m) f = ∑ v : Fin m, f v := by
  rw [intSum_eq_finset_sum_of_nodup (List.finRange m) (List.nodup_finRange m) f]
  have huniv : (List.finRange m).toFinset = Finset.univ := by
    ext v; simp
  rw [huniv]

/-- `evalRat` on `assignToRat a` matches the integer `CPLineq.lhs a` cast to `ℚ`. -/
theorem evalRat_assignToRat {m : Nat} (l : CPLineq m) (a : Assignment m) :
    evalRat l (assignToRat a) = (l.lhs a : ℚ) := by
  dsimp only [evalRat, assignToRat, CPLineq.lhs]
  rw [intSum_finRange_eq_sum, Int.cast_sum]
  refine Finset.sum_congr rfl fun v _ => ?_
  cases a v <;> simp

/-- `SatRat l (assignToRat a)` is equivalent to Boolean `l.eval a = true`. -/
theorem satRat_assignToRat_iff {m : Nat} (l : CPLineq m) (a : Assignment m) :
    SatRat l (assignToRat a) ↔ l.eval a = true := by
  rw [SatRat, evalRat_assignToRat, CPLineq.eval_eq_true_iff]
  exact_mod_cast Iff.rfl

/-- `evalRat` of `CPLineq.zero m` is `0`. -/
@[simp] theorem evalRat_zero {m : Nat} (x : Fin m → ℚ) : evalRat (.zero m) x = 0 := by
  simp [evalRat, CPLineq.zero]

/-- `evalRat` is additive under `CPLineq.add`. -/
theorem evalRat_add {m : Nat} (l₁ l₂ : CPLineq m) (x : Fin m → ℚ) :
    evalRat (l₁.add l₂) x = evalRat l₁ x + evalRat l₂ x := by
  dsimp only [evalRat, CPLineq.add]
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun v _ => ?_
  push_cast; ring

/-- `evalRat` scales linearly under `CPLineq.scale k`. -/
theorem evalRat_scale {m : Nat} (k : Nat) (l : CPLineq m) (x : Fin m → ℚ) :
    evalRat (l.scale k) x = (k : ℚ) * evalRat l x := by
  dsimp only [evalRat, CPLineq.scale]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun v _ => ?_
  push_cast; ring

/-- Rational soundness of `CPLineq.zero`. -/
theorem satRat_zero {m : Nat} (x : Fin m → ℚ) : SatRat (.zero m) x := by
  dsimp only [SatRat]; rw [evalRat_zero]; exact le_refl 0

/-- Rational soundness of `CPLineq.add`. -/
theorem SatRat.add {m : Nat} {l₁ l₂ : CPLineq m} {x : Fin m → ℚ}
    (h₁ : SatRat l₁ x) (h₂ : SatRat l₂ x) : SatRat (l₁.add l₂) x := by
  dsimp only [SatRat] at h₁ h₂ ⊢
  rw [evalRat_add]; dsimp only [CPLineq.add]; push_cast; linarith

/-- Rational soundness of non-negative scaling `CPLineq.scale k`. -/
theorem SatRat.scale {m : Nat} (k : Nat) {l : CPLineq m} {x : Fin m → ℚ}
    (h : SatRat l x) : SatRat (l.scale k) x := by
  dsimp only [SatRat] at h ⊢
  rw [evalRat_scale]; dsimp only [CPLineq.scale]; push_cast
  exact mul_le_mul_of_nonneg_left h (Nat.cast_nonneg k)

/-- Exact link between `ceilDiv b d` and `Int.ceil ((b : ℚ) / (d : ℚ))` for `d > 0`. -/
theorem ceilDiv_eq_int_ceil {b : Int} {d : Nat} (hd : 0 < d) :
    ceilDiv b d = Int.ceil ((b : ℚ) / (d : ℚ)) := by
  have hd_q : (0 : ℚ) < (d : ℚ) := Nat.cast_pos.mpr hd
  apply le_antisymm
  · rw [ceilDiv_le_iff hd]
    have h1 : (b : ℚ) / (d : ℚ) ≤ (Int.ceil ((b : ℚ) / (d : ℚ)) : ℚ) := Int.le_ceil _
    have h2 : (b : ℚ) ≤ (Int.ceil ((b : ℚ) / (d : ℚ)) : ℚ) * (d : ℚ) :=
      (div_le_iff₀ hd_q).mp h1
    have h3 : (b : ℚ) ≤ (((d : Int) * Int.ceil ((b : ℚ) / (d : ℚ)) : Int) : ℚ) := by
      push_cast; linarith
    exact_mod_cast h3
  · rw [Int.ceil_le, div_le_iff₀ hd_q]
    have h1 : b ≤ (d : Int) * ceilDiv b d := (ceilDiv_le_iff hd).mp (le_refl _)
    have h2 : (b : ℚ) ≤ (((d : Int) * ceilDiv b d : Int) : ℚ) := by exact_mod_cast h1
    push_cast at h2; linarith

/-- Exact division identity for `evalRat` when `d > 0` divides every coefficient of `l`. -/
theorem evalRat_div_of_dvd {m : Nat} {l : CPLineq m} {d : Nat} (hd : 0 < d)
    (hdvd : ∀ v : Fin m, (d : Int) ∣ l.coeffs v) (x : Fin m → ℚ) :
    (d : ℚ) * evalRat (l.div d) x = evalRat l x := by
  dsimp only [evalRat, CPLineq.div]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun v _ => ?_
  have hd_ne : (d : Int) ≠ 0 := Int.natCast_ne_zero.mpr (Nat.ne_of_gt hd)
  obtain ⟨q, hq⟩ := hdvd v
  have hdiv : l.coeffs v / (d : Int) = q := by rw [hq, Int.mul_ediv_cancel_left q hd_ne]
  rw [hdiv, hq]; push_cast; ring

/-- Extensionality for `CPLineq m`. -/
theorem CPLineq.ext {m : Nat} {l₁ l₂ : CPLineq m}
    (hc : ∀ v : Fin m, l₁.coeffs v = l₂.coeffs v) (hr : l₁.rhs = l₂.rhs) : l₁ = l₂ := by
  cases l₁; cases l₂; exact congrArg₂ CPLineq.mk (funext hc) hr

/-- Non-negative integer linear combination of a list of `(weight, inequality)` pairs. -/
def linCombList {m : Nat} : List (Nat × CPLineq m) → CPLineq m
  | [] => .zero m
  | (k, l) :: rest => (l.scale k).add (linCombList rest)

/-- Coefficient formula for `linCombList`. -/
theorem linCombList_coeffs {m : Nat} (xs : List (Nat × CPLineq m)) (v : Fin m) :
    (linCombList xs).coeffs v = (xs.map fun t => (t.1 : Int) * t.2.coeffs v).sum := by
  induction xs with
  | nil => rfl
  | cons p rest ih =>
      rcases p with ⟨k, l⟩
      simp only [linCombList, CPLineq.add, CPLineq.scale, List.map_cons, List.sum_cons, ih]

/-- Right-hand side formula for `linCombList`. -/
theorem linCombList_rhs {m : Nat} (xs : List (Nat × CPLineq m)) :
    (linCombList xs).rhs = (xs.map fun t => (t.1 : Int) * t.2.rhs).sum := by
  induction xs with
  | nil => rfl
  | cons p rest ih =>
      rcases p with ⟨k, l⟩
      simp only [linCombList, CPLineq.add, CPLineq.scale, List.map_cons, List.sum_cons, ih]

/-- Rational soundness of `linCombList`. -/
theorem satRat_linCombList {m : Nat} {xs : List (Nat × CPLineq m)} {x : Fin m → ℚ}
    (h : ∀ t ∈ xs, SatRat t.2 x) : SatRat (linCombList xs) x := by
  induction xs with
  | nil => exact satRat_zero x
  | cons p rest ih =>
      rcases p with ⟨k, l⟩
      exact (h (k, l) List.mem_cons_self).scale k |>.add
        (ih fun t ht => h t (List.mem_cons_of_mem _ ht))

/-- Evaluate a list of `(weight, lineIndex)` references against previously derived lines `prev`. -/
def linCombTerms {m : Nat} (prev : List (CPLineq m)) (terms : List (Nat × Nat)) : CPLineq m :=
  linCombList (terms.map fun t => (t.1, prev.getD t.2 (.zero m)))

/-- Singleton `linCombTerms` simplifies to `CPLineq.scale`. -/
theorem linCombTerms_singleton {m : Nat} (prev : List (CPLineq m)) (k i : Nat) :
    linCombTerms prev [(k, i)] = (prev.getD i (.zero m)).scale k :=
  CPLineq.ext
    (fun v => by simp [linCombTerms, linCombList, CPLineq.add, CPLineq.zero])
    (by simp [linCombTerms, linCombList, CPLineq.add, CPLineq.zero])

/-- Unit scaling `l.scale 1 = l`. -/
theorem CPLineq.scale_one {m : Nat} (l : CPLineq m) : l.scale 1 = l :=
  CPLineq.ext (fun v => by simp [CPLineq.scale]) (by simp [CPLineq.scale])

/-- Pair `linCombTerms` with unit weights simplifies to `CPLineq.add`. -/
theorem linCombTerms_pair_one {m : Nat} (prev : List (CPLineq m)) (i j : Nat) :
    linCombTerms prev [(1, i), (1, j)] =
      (prev.getD i (.zero m)).add (prev.getD j (.zero m)) :=
  CPLineq.ext
    (fun v => by simp [linCombTerms, linCombList, CPLineq.add, CPLineq.scale, CPLineq.zero])
    (by simp [linCombTerms, linCombList, CPLineq.add, CPLineq.scale, CPLineq.zero])

/-- Maximum element of a list of natural numbers (returning `0` on `[]`). -/
def listMax : List Nat → Nat
  | [] => 0
  | x :: xs => max x (listMax xs)

/-- Every element of `xs` is at most `listMax xs`. -/
theorem le_listMax_of_mem {xs : List Nat} {x : Nat} (hx : x ∈ xs) : x ≤ listMax xs := by
  induction xs with
  | nil => cases hx
  | cons y ys ih =>
      rcases List.mem_cons.mp hx with rfl | hmem
      · exact Nat.le_max_left _ _
      · exact Nat.le_trans (ih hmem) (Nat.le_max_right _ _)

/-- `listMax xs ≤ b` iff every element of `xs` is at most `b`. -/
theorem listMax_le_iff {xs : List Nat} {b : Nat} :
    listMax xs ≤ b ↔ ∀ x ∈ xs, x ≤ b := by
  induction xs with
  | nil => simp [listMax]
  | cons y ys ih =>
      simp only [listMax, Nat.max_le, ih, List.mem_cons]
      exact ⟨fun ⟨hy, hys⟩ x hx => hx.elim (fun h => h ▸ hy) (hys x),
             fun h => ⟨h y (Or.inl rfl), fun x hx => h x (Or.inr hx)⟩⟩

/-- `listMax` distributes over list append via `max`. -/
theorem listMax_append (xs ys : List Nat) :
    listMax (xs ++ ys) = max (listMax xs) (listMax ys) := by
  induction xs with
  | nil => simp [listMax]
  | cons x xs ih => simp [listMax, ih, Nat.max_assoc]

/-- General Gomory–Chvátal Cutting Planes inference step (TW '23 Definitions 2, 4, 5):
- `.ax l`: axiom inequality `l` from the input system (rank `0`, cutwidth `0`);
- `.linComb terms`: non-negative integer linear combination without rounding (rank = max of
  premise ranks, cutwidth `0`);
- `.gcCut terms d`: Gomory–Chvátal cut dividing a non-negative integer linear combination by
  `d > 0` and rounding the RHS up to `⌈rhs / d⌉` (rank = `1 +` max of premise ranks, cutwidth =
  number of nonzero variables in the resulting inequality). -/
inductive GeneralCPStep (m : Nat) where
  | ax (l : CPLineq m)
  | linComb (terms : List (Nat × Nat))
  | gcCut (terms : List (Nat × Nat)) (d : Nat)

/-- The `CPLineq m` produced by a single `GeneralCPStep`. -/
def GeneralCPStep.ineq {m : Nat} (prev : List (CPLineq m)) : GeneralCPStep m → CPLineq m
  | .ax l => l
  | .linComb terms => linCombTerms prev terms
  | .gcCut terms d => (linCombTerms prev terms).div d

/-- Validity predicate for a single `GeneralCPStep` against axiom predicate `Axiom`. -/
def GeneralCPStep.Valid {m : Nat} (Axiom : CPLineq m → Prop) (prev : List (CPLineq m)) :
    GeneralCPStep m → Prop
  | .ax l => Axiom l
  | .linComb terms => ∀ t ∈ terms, t.2 < prev.length
  | .gcCut terms d =>
      (∀ t ∈ terms, t.2 < prev.length) ∧
      0 < d ∧
      ∀ v : Fin m, (d : Int) ∣ (linCombTerms prev terms).coeffs v

/-- Rank assigned to a single `GeneralCPStep` given the rank list `ranks` of prior lines. -/
def GeneralCPStep.stepRank {m : Nat} (ranks : List Nat) : GeneralCPStep m → Nat
  | .ax _ => 0
  | .linComb terms => listMax (terms.map fun t => ranks.getD t.2 0)
  | .gcCut terms _ => 1 + listMax (terms.map fun t => ranks.getD t.2 0)

/-- Cutwidth contribution of a single `GeneralCPStep` (`0` unless `.gcCut`). -/
def GeneralCPStep.stepWidth {m : Nat} (prev : List (CPLineq m)) : GeneralCPStep m → Nat
  | .ax _ => 0
  | .linComb _ => 0
  | .gcCut terms d => lineqWidth ((linCombTerms prev terms).div d)

/-- Execute a sequence of `GeneralCPStep`s, accumulating all derived inequalities. -/
def gcRun {m : Nat} (prev : List (CPLineq m)) : List (GeneralCPStep m) → List (CPLineq m)
  | [] => prev
  | s :: ss => gcRun (prev ++ [s.ineq prev]) ss

/-- Execute a sequence of `GeneralCPStep`s, accumulating the Chvátal rank of every derived line. -/
def gcRanks {m : Nat} (ranks : List Nat) : List (GeneralCPStep m) → List Nat
  | [] => ranks
  | s :: ss => gcRanks (ranks ++ [s.stepRank ranks]) ss

/-- Execute a sequence of `GeneralCPStep`s, accumulating the cutwidth of every derived line. -/
def gcWidths {m : Nat} (prev : List (CPLineq m)) (ws : List Nat) :
    List (GeneralCPStep m) → List Nat
  | [] => ws
  | s :: ss => gcWidths (prev ++ [s.ineq prev]) (ws ++ [s.stepWidth prev]) ss

/-- Sequential validity of a list of `GeneralCPStep`s against `Axiom` and prior lines `prev`. -/
def gcStepsValid {m : Nat} (Axiom : CPLineq m → Prop) (prev : List (CPLineq m)) :
    List (GeneralCPStep m) → Prop
  | [] => True
  | s :: ss => s.Valid Axiom prev ∧ gcStepsValid Axiom (prev ++ [s.ineq prev]) ss

/-- Length of `gcRun prev ss`. -/
theorem gcRun_length {m : Nat} (prev : List (CPLineq m)) (ss : List (GeneralCPStep m)) :
    (gcRun prev ss).length = prev.length + ss.length := by
  induction ss generalizing prev with
  | nil => simp [gcRun]
  | cons s ss ih =>
      simp only [gcRun, ih, List.length_append, List.length_cons, List.length_nil]
      omega

/-- Length of `gcRanks ranks ss`. -/
theorem gcRanks_length {m : Nat} (ranks : List Nat) (ss : List (GeneralCPStep m)) :
    (gcRanks ranks ss).length = ranks.length + ss.length := by
  induction ss generalizing ranks with
  | nil => simp [gcRanks]
  | cons s ss ih =>
      simp only [gcRanks, ih, List.length_append, List.length_cons, List.length_nil]
      omega

/-- Length of `gcWidths prev ws ss`. -/
theorem gcWidths_length {m : Nat} (prev : List (CPLineq m)) (ws : List Nat)
    (ss : List (GeneralCPStep m)) :
    (gcWidths prev ws ss).length = ws.length + ss.length := by
  induction ss generalizing prev ws with
  | nil => simp [gcWidths]
  | cons s ss ih =>
      simp only [gcWidths, ih, List.length_append, List.length_cons, List.length_nil]
      omega

/-- Prepending `ws₁` to the width accumulator of `gcWidths` prepends `ws₁` to the output. -/
theorem gcWidths_append_prefix {m : Nat} (prev : List (CPLineq m)) (ws₁ ws₂ : List Nat)
    (ss : List (GeneralCPStep m)) :
    gcWidths prev (ws₁ ++ ws₂) ss = ws₁ ++ gcWidths prev ws₂ ss := by
  induction ss generalizing prev ws₂ with
  | nil => rfl
  | cons s ss ih => simp only [gcWidths, List.append_assoc, ih]

/-- `gcRun` distributes over list append. -/
theorem gcRun_append {m : Nat} (prev : List (CPLineq m)) (s₁ s₂ : List (GeneralCPStep m)) :
    gcRun prev (s₁ ++ s₂) = gcRun (gcRun prev s₁) s₂ := by
  induction s₁ generalizing prev with
  | nil => rfl
  | cons s ss ih => simp only [List.cons_append, gcRun, ih]

/-- `gcRanks` distributes over list append. -/
theorem gcRanks_append {m : Nat} (ranks : List Nat) (s₁ s₂ : List (GeneralCPStep m)) :
    gcRanks ranks (s₁ ++ s₂) = gcRanks (gcRanks ranks s₁) s₂ := by
  induction s₁ generalizing ranks with
  | nil => rfl
  | cons s ss ih => simp only [List.cons_append, gcRanks, ih]

/-- `gcWidths` distributes over list append. -/
theorem gcWidths_append {m : Nat} (prev : List (CPLineq m)) (ws : List Nat)
    (s₁ s₂ : List (GeneralCPStep m)) :
    gcWidths prev ws (s₁ ++ s₂) = gcWidths (gcRun prev s₁) (gcWidths prev ws s₁) s₂ := by
  induction s₁ generalizing prev ws with
  | nil => rfl
  | cons s ss ih => simp only [List.cons_append, gcWidths, gcRun, ih]

/-- `gcStepsValid` splits across list append. -/
theorem gcStepsValid_append {m : Nat} (Axiom : CPLineq m → Prop) (prev : List (CPLineq m))
    (s₁ s₂ : List (GeneralCPStep m)) :
    gcStepsValid Axiom prev (s₁ ++ s₂) ↔
      gcStepsValid Axiom prev s₁ ∧ gcStepsValid Axiom (gcRun prev s₁) s₂ := by
  induction s₁ generalizing prev with
  | nil => simp [gcStepsValid, gcRun]
  | cons s ss ih => simp only [List.cons_append, gcStepsValid, gcRun, ih, and_assoc]

/-- Earlier lines in `prev` are preserved unchanged by `gcRun prev ss`. -/
theorem gcRun_prefix_getD {m : Nat} (prev : List (CPLineq m)) (ss : List (GeneralCPStep m))
    {i : Nat} (hi : i < prev.length) :
    (gcRun prev ss).getD i (.zero m) = prev.getD i (.zero m) := by
  induction ss generalizing prev with
  | nil => rfl
  | cons s ss ih =>
      have hi' : i < (prev ++ [s.ineq prev]).length := by simp; omega
      simp only [gcRun, ih _ hi', List.getD_eq_getElem?_getD, List.getElem?_append_left hi]

/-- Earlier ranks in `ranks` are preserved unchanged by `gcRanks ranks ss`. -/
theorem gcRanks_prefix_getD {m : Nat} (ranks : List Nat) (ss : List (GeneralCPStep m))
    {i : Nat} (hi : i < ranks.length) :
    (gcRanks ranks ss).getD i 0 = ranks.getD i 0 := by
  induction ss generalizing ranks with
  | nil => rfl
  | cons s ss ih =>
      have hi' : i < (ranks ++ [s.stepRank ranks]).length := by simp; omega
      simp only [gcRanks, ih _ hi', List.getD_eq_getElem?_getD, List.getElem?_append_left hi]

/-- Every element in `ranks` is at most `listMax (gcRanks ranks ss)`. -/
theorem listMax_le_gcRanks {m : Nat} (ranks : List Nat) (ss : List (GeneralCPStep m)) :
    listMax ranks ≤ listMax (gcRanks ranks ss) := by
  induction ss generalizing ranks with
  | nil => exact Nat.le_refl _
  | cons s ss ih =>
      refine Nat.le_trans ?_ (ih (ranks ++ [s.stepRank ranks]))
      rw [listMax_append]; exact Nat.le_max_left _ _

/-- A valid General Gomory–Chvátal Cutting Planes derivation of `target` from `Axiom`. -/
structure GeneralCPDeriv {m : Nat} (Axiom : CPLineq m → Prop) (target : CPLineq m) where
  steps : List (GeneralCPStep m)
  valid : gcStepsValid Axiom [] steps
  nonempty : steps ≠ []
  last_eq : (gcRun [] steps).getD (steps.length - 1) (.zero m) = target

/-- Proof size (number of lines) of a `GeneralCPDeriv`. -/
def GeneralCPDeriv.size {m : Nat} {Axiom : CPLineq m → Prop} {target : CPLineq m}
    (d : GeneralCPDeriv Axiom target) : Nat := d.steps.length

/-- Chvátal rank (maximum GC-cut depth across all lines) of a `GeneralCPDeriv`. -/
def GeneralCPDeriv.rank {m : Nat} {Axiom : CPLineq m → Prop} {target : CPLineq m}
    (d : GeneralCPDeriv Axiom target) : Nat := listMax (gcRanks [] d.steps)

/-- Cutwidth (maximum nonzero variable count across GC cuts) of a `GeneralCPDeriv`. -/
def GeneralCPDeriv.cutwidth {m : Nat} {Axiom : CPLineq m → Prop} {target : CPLineq m}
    (d : GeneralCPDeriv Axiom target) : Nat := listMax (gcWidths [] [] d.steps)

/-- Rewrite the target inequality of a `GeneralCPDeriv` along an equality `h : l₁ = l₂`,
preserving `steps`, `rank`, `cutwidth`, and `size` definitionally. -/
def GeneralCPDeriv.cast {m : Nat} {Axiom : CPLineq m → Prop} {l₁ l₂ : CPLineq m}
    (h : l₁ = l₂) (d : GeneralCPDeriv Axiom l₁) : GeneralCPDeriv Axiom l₂ where
  steps := d.steps
  valid := d.valid
  nonempty := d.nonempty
  last_eq := h ▸ d.last_eq

/-- `GeneralCPDeriv.cast` preserves `rank` definitionally. -/
@[simp] theorem GeneralCPDeriv.cast_rank {m : Nat} {Axiom : CPLineq m → Prop}
    {l₁ l₂ : CPLineq m} (h : l₁ = l₂) (d : GeneralCPDeriv Axiom l₁) :
    (d.cast h).rank = d.rank := rfl

/-- `GeneralCPDeriv.cast` preserves `cutwidth` definitionally. -/
@[simp] theorem GeneralCPDeriv.cast_cutwidth {m : Nat} {Axiom : CPLineq m → Prop}
    {l₁ l₂ : CPLineq m} (h : l₁ = l₂) (d : GeneralCPDeriv Axiom l₁) :
    (d.cast h).cutwidth = d.cutwidth := rfl

/-- `GeneralCPDeriv.cast` preserves `size` definitionally. -/
@[simp] theorem GeneralCPDeriv.cast_size {m : Nat} {Axiom : CPLineq m → Prop}
    {l₁ l₂ : CPLineq m} (h : l₁ = l₂) (d : GeneralCPDeriv Axiom l₁) :
    (d.cast h).size = d.size := rfl

/-- A valid General Gomory–Chvátal Cutting Planes refutation of `Axiom`, ending in a syntactic
contradiction `0 ≥ rhs` (`1 ≤ rhs`). -/
structure GeneralCPProof {m : Nat} (Axiom : CPLineq m → Prop) where
  steps : List (GeneralCPStep m)
  valid : gcStepsValid Axiom [] steps
  nonempty : steps ≠ []
  last_contra : ((gcRun [] steps).getD (steps.length - 1) (.zero m)).isContradiction = true

/-- Proof size (number of lines) of a `GeneralCPProof`. -/
def GeneralCPProof.size {m : Nat} {Axiom : CPLineq m → Prop} (π : GeneralCPProof Axiom) : Nat :=
  π.steps.length

/-- Chvátal rank of a `GeneralCPProof`. -/
def GeneralCPProof.rank {m : Nat} {Axiom : CPLineq m → Prop} (π : GeneralCPProof Axiom) : Nat :=
  listMax (gcRanks [] π.steps)

/-- Cutwidth of a `GeneralCPProof`. -/
def GeneralCPProof.cutwidth {m : Nat} {Axiom : CPLineq m → Prop} (π : GeneralCPProof Axiom) : Nat :=
  listMax (gcWidths [] [] π.steps)

/-- Construct a 1-step derivation of an axiom `l` (`rank = 0`, `cutwidth = 0`, `size = 1`). -/
def GeneralCPDeriv.ofAxiom {m : Nat} {Axiom : CPLineq m → Prop} {l : CPLineq m}
    (hl : Axiom l) : GeneralCPDeriv Axiom l where
  steps := [.ax l]
  valid := ⟨hl, trivial⟩
  nonempty := List.cons_ne_nil _ _
  last_eq := rfl

/-- `GeneralCPDeriv.ofAxiom` has rank `0`, cutwidth `0`, and size `1`. -/
theorem GeneralCPDeriv.ofAxiom_metrics {m : Nat} {Axiom : CPLineq m → Prop} {l : CPLineq m}
    (hl : Axiom l) :
    (GeneralCPDeriv.ofAxiom hl).rank = 0 ∧
    (GeneralCPDeriv.ofAxiom hl).cutwidth = 0 ∧
    (GeneralCPDeriv.ofAxiom hl).size = 1 := ⟨rfl, rfl, rfl⟩

/-- Helper: properties of emitting a list of axiom steps `.ax t.2`. -/
private theorem axSteps_props {m : Nat} {Axiom : CPLineq m → Prop}
    (ys : List (Nat × CPLineq m)) (hax : ∀ t ∈ ys, Axiom t.2) :
    (∀ prev, gcStepsValid Axiom prev (ys.map fun t => .ax t.2) ∧
      gcRun prev (ys.map fun t => .ax t.2) = prev ++ ys.map Prod.snd) ∧
    (∀ r, (∀ x ∈ r, x = 0) → ∀ x ∈ gcRanks r (ys.map fun t => .ax t.2), x = 0) ∧
    (∀ prev ws, (∀ x ∈ ws, x = 0) →
      ∀ x ∈ gcWidths prev ws (ys.map fun t => .ax t.2), x = 0) := by
  induction ys with
  | nil => exact ⟨fun prev => ⟨trivial, by simp [gcRun]⟩, fun _ hr => hr, fun _ _ hw => hw⟩
  | cons p rest ih =>
      obtain ⟨hrun, hrk, hwd⟩ := ih fun t ht => hax t (List.mem_cons_of_mem _ ht)
      refine ⟨fun prev => ?_, fun r hr => ?_, fun prev ws hw => ?_⟩
      · obtain ⟨hv, hr⟩ := hrun (prev ++ [p.2])
        exact ⟨⟨hax p List.mem_cons_self, hv⟩, by
          simp only [List.map_cons, gcRun, GeneralCPStep.ineq, hr, List.append_assoc,
            List.singleton_append]⟩
      · simp only [List.map_cons, gcRanks, GeneralCPStep.stepRank]
        exact hrk (r ++ [0]) fun x hx =>
          (List.mem_append.mp hx).elim (hr x) (fun h => List.mem_singleton.mp h)
      · simp only [List.map_cons, gcWidths, GeneralCPStep.stepWidth]
        exact hwd _ (ws ++ [0]) fun x hx =>
          (List.mem_append.mp hx).elim (hw x) (fun h => List.mem_singleton.mp h)

/-- Helper: `linCombTerms` over the emitted axiom lines reproduces `linCombList xs`. -/
private theorem linCombTerms_axSteps {m : Nat} {Axiom : CPLineq m → Prop}
    (xs : List (Nat × CPLineq m)) (hax : ∀ t ∈ xs, Axiom t.2) :
    linCombTerms (gcRun [] (xs.map fun t => .ax t.2))
      ((List.finRange xs.length).map fun i : Fin xs.length => (xs[i.val].1, i.val)) =
      linCombList xs := by
  rw [((axSteps_props xs hax).1 []).2, List.nil_append]
  dsimp only [linCombTerms]
  congr 1; rw [List.map_map]
  refine List.ext_getElem (by simp) fun i _ h₂ => ?_
  simp only [List.getElem_map, Function.comp, List.getElem_finRange, Fin.val_cast]
  rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem h₂]; rfl

/-- Construct a rank-`0`, cutwidth-`0` derivation from a single non-negative integer linear
combination of axioms. -/
def GeneralCPDeriv.ofAxiomLinComb {m : Nat} {Axiom : CPLineq m → Prop}
    (xs : List (Nat × CPLineq m)) (hax : ∀ t ∈ xs, Axiom t.2) :
    GeneralCPDeriv Axiom (linCombList xs) where
  steps := xs.map (fun t => .ax t.2) ++
    [.linComb ((List.finRange xs.length).map fun i : Fin xs.length => (xs[i.val].1, i.val))]
  valid := by
    rw [gcStepsValid_append]
    obtain ⟨hv1, hr1⟩ := (axSteps_props xs hax).1 []
    refine ⟨hv1, fun t ht => ?_, trivial⟩
    obtain ⟨i, _, rfl⟩ := List.mem_map.mp ht
    rw [hr1, List.nil_append, List.length_map]; exact i.isLt
  nonempty := by simp
  last_eq := by
    rw [gcRun_append]
    have hlen : (xs.map (fun t : Nat × CPLineq m => GeneralCPStep.ax t.2) ++
        [GeneralCPStep.linComb ((List.finRange xs.length).map
          fun i : Fin xs.length => (xs[i.val].1, i.val))]).length - 1 =
        (gcRun [] (xs.map fun t : Nat × CPLineq m => GeneralCPStep.ax t.2)).length := by
      rw [List.length_append, List.length_cons, List.length_nil, gcRun_length]; simp
    rw [hlen]
    simp only [gcRun, List.getD_eq_getElem?_getD, List.getElem?_append_right (Nat.le_refl _),
      Nat.sub_self, List.getElem?_cons_zero, Option.getD_some, GeneralCPStep.ineq,
      linCombTerms_axSteps xs hax]

/-- `GeneralCPDeriv.ofAxiomLinComb` has rank `0`, cutwidth `0`, and size `xs.length + 1`. -/
theorem GeneralCPDeriv.ofAxiomLinComb_metrics {m : Nat} {Axiom : CPLineq m → Prop}
    (xs : List (Nat × CPLineq m)) (hax : ∀ t ∈ xs, Axiom t.2) :
    (GeneralCPDeriv.ofAxiomLinComb xs hax).rank = 0 ∧
    (GeneralCPDeriv.ofAxiomLinComb xs hax).cutwidth = 0 ∧
    (GeneralCPDeriv.ofAxiomLinComb xs hax).size = xs.length + 1 := by
  have h0r := (axSteps_props xs hax).2.1 [] (fun _ h => by cases h)
  have h0w := (axSteps_props xs hax).2.2 [] [] (fun _ h => by cases h)
  let rk := gcRanks [] (xs.map fun t : Nat × CPLineq m => GeneralCPStep.ax t.2)
  refine ⟨?_, ?_, by simp [GeneralCPDeriv.size, GeneralCPDeriv.ofAxiomLinComb]⟩
  · apply Nat.eq_zero_of_le_zero
    rw [GeneralCPDeriv.rank, GeneralCPDeriv.ofAxiomLinComb, gcRanks_append, listMax_le_iff]
    dsimp only [gcRanks, GeneralCPStep.stepRank]
    intro x hx
    rcases List.mem_append.mp hx with h1 | h2
    · rw [h0r x h1]
    · rw [List.mem_singleton.mp h2, listMax_le_iff]
      intro y hy
      obtain ⟨t, _, rfl⟩ := List.mem_map.mp hy
      change rk.getD t.2 0 ≤ 0
      rw [List.getD_eq_getElem?_getD]
      cases hget : rk[t.2]? with
      | none => exact Nat.le_refl 0
      | some v => rw [Option.getD_some, h0r v (List.mem_of_getElem? hget)]
  · apply Nat.eq_zero_of_le_zero
    rw [GeneralCPDeriv.cutwidth, GeneralCPDeriv.ofAxiomLinComb, gcWidths_append, listMax_le_iff]
    dsimp only [gcWidths, GeneralCPStep.stepWidth]
    intro x hx
    rcases List.mem_append.mp hx with h1 | h2
    · rw [h0w x h1]
    · rw [List.mem_singleton.mp h2]

/-- Construct a rank-`1` derivation applying a single Gomory–Chvátal cut dividing a non-negative
integer linear combination of axioms by `d > 0`. -/
def GeneralCPDeriv.ofAxiomCut {m : Nat} {Axiom : CPLineq m → Prop}
    (xs : List (Nat × CPLineq m)) (hax : ∀ t ∈ xs, Axiom t.2)
    (d : Nat) (hd : 0 < d) (hdvd : ∀ v : Fin m, (d : Int) ∣ (linCombList xs).coeffs v) :
    GeneralCPDeriv Axiom ((linCombList xs).div d) where
  steps := xs.map (fun t => .ax t.2) ++
    [.gcCut ((List.finRange xs.length).map fun i : Fin xs.length => (xs[i.val].1, i.val)) d]
  valid := by
    rw [gcStepsValid_append]
    obtain ⟨hv1, hr1⟩ := (axSteps_props xs hax).1 []
    refine ⟨hv1, ⟨fun t ht => ?_, hd, fun v => ?_⟩, trivial⟩
    · obtain ⟨i, _, rfl⟩ := List.mem_map.mp ht
      rw [hr1, List.nil_append, List.length_map]; exact i.isLt
    · rw [linCombTerms_axSteps xs hax]; exact hdvd v
  nonempty := by simp
  last_eq := by
    rw [gcRun_append]
    have hlen : (xs.map (fun t : Nat × CPLineq m => GeneralCPStep.ax t.2) ++
        [GeneralCPStep.gcCut ((List.finRange xs.length).map
          fun i : Fin xs.length => (xs[i.val].1, i.val)) d]).length - 1 =
        (gcRun [] (xs.map fun t : Nat × CPLineq m => GeneralCPStep.ax t.2)).length := by
      rw [List.length_append, List.length_cons, List.length_nil, gcRun_length]; simp
    rw [hlen]
    simp only [gcRun, List.getD_eq_getElem?_getD, List.getElem?_append_right (Nat.le_refl _),
      Nat.sub_self, List.getElem?_cons_zero, Option.getD_some, GeneralCPStep.ineq,
      linCombTerms_axSteps xs hax]

/-- `GeneralCPDeriv.ofAxiomCut` has `rank ≤ 1` and `cutwidth = lineqWidth ((linCombList xs).div d)`. -/
theorem GeneralCPDeriv.ofAxiomCut_metrics {m : Nat} {Axiom : CPLineq m → Prop}
    (xs : List (Nat × CPLineq m)) (hax : ∀ t ∈ xs, Axiom t.2)
    (d : Nat) (hd : 0 < d) (hdvd : ∀ v : Fin m, (d : Int) ∣ (linCombList xs).coeffs v) :
    (GeneralCPDeriv.ofAxiomCut xs hax d hd hdvd).rank ≤ 1 ∧
    (GeneralCPDeriv.ofAxiomCut xs hax d hd hdvd).cutwidth =
      lineqWidth ((linCombList xs).div d) := by
  have h0r := (axSteps_props xs hax).2.1 [] (fun _ h => by cases h)
  have h0w := (axSteps_props xs hax).2.2 [] [] (fun _ h => by cases h)
  let rk := gcRanks [] (xs.map fun t : Nat × CPLineq m => GeneralCPStep.ax t.2)
  constructor
  · rw [GeneralCPDeriv.rank, GeneralCPDeriv.ofAxiomCut, gcRanks_append]
    dsimp only [gcRanks, GeneralCPStep.stepRank]
    rw [listMax_append]
    have h1 : listMax rk = 0 :=
      Nat.eq_zero_of_le_zero (listMax_le_iff.mpr fun x hx => by rw [h0r x hx])
    have h2 : listMax (((List.finRange xs.length).map fun i => (xs[i.val].1, i.val)).map
        fun t => rk.getD t.2 0) = 0 := by
      apply Nat.eq_zero_of_le_zero; rw [listMax_le_iff]
      intro y hy; obtain ⟨t, _, rfl⟩ := List.mem_map.mp hy
      rw [List.getD_eq_getElem?_getD]
      cases hg : rk[t.2]? with
      | none => exact Nat.le_refl 0
      | some v => rw [Option.getD_some, h0r v (List.mem_of_getElem? hg)]
    change max (listMax rk) (listMax [1 + listMax _]) ≤ 1
    rw [h1, h2]; simp [listMax]
  · rw [GeneralCPDeriv.cutwidth, GeneralCPDeriv.ofAxiomCut, gcWidths_append]
    dsimp only [gcWidths, GeneralCPStep.stepWidth]
    rw [linCombTerms_axSteps xs hax, listMax_append]
    have h1 : listMax (gcWidths [] [] (xs.map fun t => GeneralCPStep.ax t.2)) = 0 :=
      Nat.eq_zero_of_le_zero (listMax_le_iff.mpr fun x hx => by rw [h0w x hx])
    rw [h1]; simp [listMax]

/-- Shift all line references inside a `GeneralCPStep` by an additive offset `off`. -/
def GeneralCPStep.shift {m : Nat} (off : Nat) : GeneralCPStep m → GeneralCPStep m
  | .ax l => .ax l
  | .linComb terms => .linComb (terms.map fun t => (t.1, t.2 + off))
  | .gcCut terms d => .gcCut (terms.map fun t => (t.1, t.2 + off)) d

/-- Shifted `linCombTerms` reads identically from `pref ++ prev`. -/
theorem linCombTerms_shift {m : Nat} (pref prev : List (CPLineq m)) (terms : List (Nat × Nat))
    (hvalid : ∀ t ∈ terms, t.2 < prev.length) :
    linCombTerms (pref ++ prev) (terms.map fun t => (t.1, t.2 + pref.length)) =
      linCombTerms prev terms := by
  dsimp only [linCombTerms]; congr 1; rw [List.map_map]
  refine List.map_congr_left fun t ht => ?_
  dsimp only [Function.comp]
  have _ := hvalid t ht
  simp only [List.getD_eq_getElem?_getD, Nat.add_comm t.2 pref.length]
  rw [List.getElem?_append_right (Nat.le_add_right _ _)]; simp

/-- Executing shifted steps after `pref` appends the same inequalities as running from `prev`. -/
theorem gcRun_shift_append {m : Nat} (Axiom : CPLineq m → Prop) (pref prev : List (CPLineq m))
    (ss : List (GeneralCPStep m)) (hv : gcStepsValid Axiom prev ss) :
    gcRun (pref ++ prev) (ss.map (GeneralCPStep.shift pref.length)) = pref ++ gcRun prev ss ∧
    gcStepsValid Axiom (pref ++ prev) (ss.map (GeneralCPStep.shift pref.length)) := by
  induction ss generalizing prev with
  | nil => exact ⟨rfl, trivial⟩
  | cons s ss ih =>
      obtain ⟨hs, hss⟩ := hv
      have hineq : (s.shift pref.length).ineq (pref ++ prev) = s.ineq prev := by
        cases s with
        | ax l => rfl
        | linComb terms => exact linCombTerms_shift pref prev terms hs
        | gcCut terms d =>
            dsimp only [GeneralCPStep.shift, GeneralCPStep.ineq]
            rw [linCombTerms_shift pref prev terms hs.1]
      have hvalid' : (s.shift pref.length).Valid Axiom (pref ++ prev) := by
        cases s with
        | ax l => exact hs
        | linComb terms =>
            intro t ht; obtain ⟨t₀, ht₀, rfl⟩ := List.mem_map.mp ht
            have hlt := hs t₀ ht₀; rw [List.length_append]; omega
        | gcCut terms d =>
            refine ⟨fun t ht => ?_, hs.2.1, ?_⟩
            · obtain ⟨t₀, ht₀, rfl⟩ := List.mem_map.mp ht
              have hlt := hs.1 t₀ ht₀; rw [List.length_append]; omega
            · rw [linCombTerms_shift pref prev terms hs.1]; exact hs.2.2
      have hrec := ih (prev ++ [s.ineq prev]) hss
      simp only [List.map_cons, gcRun, gcStepsValid, hineq, List.append_assoc] at hrec ⊢
      exact ⟨hrec.1, hvalid', hrec.2⟩

/-- Rank tracking under shifting after a prefix of ranks `prefR`. -/
theorem gcRanks_shift_append {m : Nat} (Axiom : CPLineq m → Prop) (prefR ranks : List Nat)
    (prev : List (CPLineq m)) (hpl : prev.length = ranks.length)
    (ss : List (GeneralCPStep m)) (hv : gcStepsValid Axiom prev ss) :
    gcRanks (prefR ++ ranks) (ss.map (GeneralCPStep.shift prefR.length)) =
      prefR ++ gcRanks ranks ss := by
  induction ss generalizing prev ranks with
  | nil => rfl
  | cons s ss ih =>
      obtain ⟨hs, hss⟩ := hv
      have hmap : ∀ terms : List (Nat × Nat),
          ((terms.map fun t => (t.1, t.2 + prefR.length)).map
            fun t => (prefR ++ ranks).getD t.2 0) = terms.map fun t => ranks.getD t.2 0 := by
        intro terms; rw [List.map_map]
        refine List.map_congr_left fun t _ => ?_
        dsimp only [Function.comp]
        simp only [List.getD_eq_getElem?_getD, Nat.add_comm t.2 prefR.length]
        rw [List.getElem?_append_right (Nat.le_add_right _ _)]; simp
      have hstepR : (s.shift prefR.length).stepRank (prefR ++ ranks) = s.stepRank ranks := by
        cases s with
        | ax _ => rfl
        | linComb terms => dsimp only [GeneralCPStep.shift, GeneralCPStep.stepRank]; rw [hmap]
        | gcCut terms _ => dsimp only [GeneralCPStep.shift, GeneralCPStep.stepRank]; rw [hmap]
      have hrec := ih (ranks ++ [s.stepRank ranks]) (prev ++ [s.ineq prev]) (by simp [hpl]) hss
      simp only [List.map_cons, gcRanks, hstepR, List.append_assoc] at hrec ⊢
      exact hrec

/-- Width tracking under shifting after a prefix `pref`. -/
theorem gcWidths_shift_append {m : Nat} (Axiom : CPLineq m → Prop) (pref prev : List (CPLineq m))
    (prefW ws : List Nat) (ss : List (GeneralCPStep m)) (hv : gcStepsValid Axiom prev ss) :
    gcWidths (pref ++ prev) (prefW ++ ws) (ss.map (GeneralCPStep.shift pref.length)) =
      prefW ++ gcWidths prev ws ss := by
  induction ss generalizing prev ws with
  | nil => rfl
  | cons s ss ih =>
      obtain ⟨hs, hss⟩ := hv
      have hineq : (s.shift pref.length).ineq (pref ++ prev) = s.ineq prev := by
        cases s with
        | ax l => rfl
        | linComb terms => exact linCombTerms_shift pref prev terms hs
        | gcCut terms d =>
            dsimp only [GeneralCPStep.shift, GeneralCPStep.ineq]
            rw [linCombTerms_shift pref prev terms hs.1]
      have hw : (s.shift pref.length).stepWidth (pref ++ prev) = s.stepWidth prev := by
        cases s with
        | ax _ => rfl
        | linComb _ => rfl
        | gcCut terms d =>
            dsimp only [GeneralCPStep.shift, GeneralCPStep.stepWidth]
            rw [linCombTerms_shift pref prev terms hs.1]
      have hrec := ih (prev ++ [s.ineq prev]) (ws ++ [s.stepWidth prev]) hss
      simp only [List.map_cons, gcWidths, hineq, hw, List.append_assoc] at hrec ⊢
      exact hrec

/-- Remapped `linCombTerms` evaluates identically whenever `idxMap` maps every prior line index
`i < prev.length` to an index `< out.length` holding the same inequality. -/
theorem linCombTerms_remap {m : Nat} (prev out : List (CPLineq m)) (idxMap : List Nat)
    (hmatch : ∀ i, i < prev.length →
      idxMap.getD i 0 < out.length ∧ out.getD (idxMap.getD i 0) (.zero m) = prev.getD i (.zero m))
    (terms : List (Nat × Nat)) (hv : ∀ t ∈ terms, t.2 < prev.length) :
    linCombTerms out (terms.map fun t => (t.1, idxMap.getD t.2 0)) = linCombTerms prev terms := by
  dsimp only [linCombTerms]; congr 1; rw [List.map_map]
  refine List.map_congr_left fun t ht => ?_
  dsimp only [Function.comp]; rw [(hmatch t.2 (hv t ht)).2]

/-- Compile a sequence of `GeneralCPStep`s over `Axiom₁` into steps over `Axiom₂`, replacing every
`.ax l` step by an explicit `GeneralCPDeriv Axiom₂ l` of rank `≤ r₀` and cutwidth `≤ w₀`. -/
theorem gcSteps_compose {m : Nat} {Axiom₁ Axiom₂ : CPLineq m → Prop} {r₀ w₀ : Nat}
    (hsub : ∀ l, Axiom₁ l → ∃ d : GeneralCPDeriv Axiom₂ l, d.rank ≤ r₀ ∧ d.cutwidth ≤ w₀) :
    ∀ (prev : List (CPLineq m)) (ranks : List Nat) (ss : List (GeneralCPStep m)),
      prev.length = ranks.length →
      gcStepsValid Axiom₁ prev ss →
      ∀ (out : List (CPLineq m)) (outR outW : List Nat) (idxMap : List Nat),
        out.length = outR.length →
        (∀ i, i < prev.length →
          idxMap.getD i 0 < out.length ∧
          out.getD (idxMap.getD i 0) (.zero m) = prev.getD i (.zero m) ∧
          outR.getD (idxMap.getD i 0) 0 ≤ ranks.getD i 0 + r₀) →
        ∃ (extra : List (GeneralCPStep m)) (idxMap' : List Nat),
          gcStepsValid Axiom₂ out extra ∧
          let out' := gcRun out extra
          let outR' := gcRanks outR extra
          let outW' := gcWidths out outW extra
          (∀ i, i < (gcRun prev ss).length →
            idxMap'.getD i 0 < out'.length ∧
            out'.getD (idxMap'.getD i 0) (.zero m) = (gcRun prev ss).getD i (.zero m) ∧
            outR'.getD (idxMap'.getD i 0) 0 ≤ (gcRanks ranks ss).getD i 0 + r₀) ∧
          listMax outW' ≤ max (listMax outW) (max (listMax (gcWidths prev [] ss)) w₀) ∧
          listMax outR' ≤ max (listMax outR) (listMax (gcRanks ranks ss) + r₀) := by
  intro prev ranks ss hpl hv
  induction ss generalizing prev ranks with
  | nil =>
      intro out outR outW idxMap _ hmatch
      exact ⟨[], idxMap, trivial, hmatch, by simp [gcWidths], by simp [gcRanks]⟩
  | cons s ss ih =>
      intro out outR outW idxMap hol hmatch
      obtain ⟨hs, hss⟩ := hv
      have h_ext : ∀ (newIdx : Nat) (l : CPLineq m) (rNew : Nat) (e1 : List (GeneralCPStep m)),
          newIdx < (gcRun out e1).length →
          (gcRun out e1).getD newIdx (.zero m) = l →
          (gcRanks outR e1).getD newIdx 0 ≤ rNew + r₀ →
          let im1 := (List.finRange prev.length).map (fun j => idxMap.getD j.val 0) ++ [newIdx]
          ∀ i, i < (prev ++ [l]).length →
            im1.getD i 0 < (gcRun out e1).length ∧
            (gcRun out e1).getD (im1.getD i 0) (.zero m) = (prev ++ [l]).getD i (.zero m) ∧
            (gcRanks outR e1).getD (im1.getD i 0) 0 ≤ (ranks ++ [rNew]).getD i 0 + r₀ := by
        intro newIdx l rNew e1 hlt_n heq_n hrk_n im1 i hi
        simp only [List.length_append, List.length_cons, List.length_nil] at hi
        by_cases hlt : i < prev.length
        · have him : im1.getD i 0 = idxMap.getD i 0 := by
            dsimp only [im1]
            rw [List.getD_eq_getElem?_getD, List.getElem?_append_left (by simp [hlt])]; simp [hlt]
          rw [him]
          obtain ⟨h1, h2, h3⟩ := hmatch i hlt
          have hp_eq : (prev ++ [l]).getD i (.zero m) = prev.getD i (.zero m) := by
            simp only [List.getD_eq_getElem?_getD, List.getElem?_append_left hlt]
          have hr_eq : (ranks ++ [rNew]).getD i 0 = ranks.getD i 0 := by
            simp only [List.getD_eq_getElem?_getD,
              List.getElem?_append_left (by omega : i < ranks.length)]
          rw [gcRun_prefix_getD out e1 h1, gcRanks_prefix_getD outR e1 (by omega), hp_eq, hr_eq]
          exact ⟨by rw [gcRun_length]; omega, h2, h3⟩
        · have hi_eq : i = prev.length := by omega
          subst hi_eq
          have him : im1.getD prev.length 0 = newIdx := by
            dsimp only [im1]
            rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (by simp)]; simp
          rw [him]
          have hp_eq : (prev ++ [l]).getD prev.length (.zero m) = l := by
            simp [List.getD_eq_getElem?_getD]
          have hr_eq : (ranks ++ [rNew]).getD prev.length 0 = rNew := by
            rw [hpl]; simp [List.getD_eq_getElem?_getD]
          rw [hp_eq, hr_eq]; exact ⟨hlt_n, heq_n, hrk_n⟩
      cases s with
      | ax l =>
          obtain ⟨d, hdr, hdw⟩ := hsub l hs
          let sh := d.steps.map (GeneralCPStep.shift out.length)
          have hrun := gcRun_shift_append Axiom₂ out [] d.steps d.valid
          simp only [List.append_nil] at hrun
          have hrk := gcRanks_shift_append Axiom₂ outR [] [] rfl d.steps d.valid
          simp only [List.append_nil, ← hol] at hrk
          have hwd := gcWidths_shift_append Axiom₂ out [] outW [] d.steps d.valid
          simp only [List.append_nil] at hwd
          have hpos : 0 < d.steps.length := List.length_pos_of_ne_nil d.nonempty
          have hlast_lt : out.length + (d.steps.length - 1) < (gcRun out sh).length := by
            rw [hrun.1, List.length_append, gcRun_length]; omega
          have hlast_eq : (gcRun out sh).getD (out.length + (d.steps.length - 1)) (.zero m) = l := by
            rw [hrun.1, List.getD_eq_getElem?_getD, List.getElem?_append_right (Nat.le_add_right _ _)]
            simpa only [Nat.add_sub_cancel_left, ← List.getD_eq_getElem?_getD] using d.last_eq
          have hlast_rk : (gcRanks outR sh).getD (out.length + (d.steps.length - 1)) 0 ≤ 0 + r₀ := by
            rw [hrk, hol, List.getD_eq_getElem?_getD, List.getElem?_append_right (Nat.le_add_right _ _)]
            simp only [Nat.add_sub_cancel_left, Nat.zero_add]
            have hlt_rk : d.steps.length - 1 < (gcRanks [] d.steps).length := by
              rw [gcRanks_length]; omega
            rw [List.getElem?_eq_getElem hlt_rk, Option.getD_some]
            exact Nat.le_trans (le_listMax_of_mem (List.getElem_mem hlt_rk)) hdr
          let im1 := (List.finRange prev.length).map (fun j => idxMap.getD j.val 0) ++
            [out.length + (d.steps.length - 1)]
          obtain ⟨extra2, idxMap', hv2, hm2, hw2, hr2⟩ :=
            ih (prev ++ [l]) (ranks ++ [0]) (by simp [hpl]) hss
              (gcRun out sh) (gcRanks outR sh) (gcWidths out outW sh) im1
              (by rw [gcRun_length, gcRanks_length, hol])
              (h_ext _ l 0 sh hlast_lt hlast_eq hlast_rk)
          refine ⟨sh ++ extra2, idxMap', (gcStepsValid_append Axiom₂ out sh extra2).mpr ⟨hrun.2, hv2⟩,
            ?_, ?_, ?_⟩
          · simpa only [gcRun_append, gcRanks_append, gcRun, gcRanks, GeneralCPStep.ineq,
              GeneralCPStep.stepRank] using hm2
          · simp only [gcWidths_append, gcWidths, GeneralCPStep.ineq, GeneralCPStep.stepWidth] at hw2 ⊢
            have hw1 : listMax (gcWidths out outW sh) ≤ max (listMax outW) w₀ := by
              rw [hwd, listMax_append]
              exact Nat.max_le.mpr ⟨Nat.le_max_left _ _, Nat.le_trans hdw (Nat.le_max_right _ _)⟩
            have hws_eq : listMax (gcWidths (prev ++ [l]) ([] ++ [0]) ss) =
                listMax (gcWidths (prev ++ [l]) [] ss) := by
              rw [List.nil_append, ← List.append_nil [0], gcWidths_append_prefix, listMax_append]
              simp [listMax]
            rw [hws_eq]; omega
          · simp only [gcRanks_append, gcRanks, GeneralCPStep.stepRank] at hr2 ⊢
            have hr1 : listMax (gcRanks outR sh) ≤ max (listMax outR) r₀ := by
              rw [hrk, listMax_append]
              exact Nat.max_le.mpr ⟨Nat.le_max_left _ _, Nat.le_trans hdr (Nat.le_max_right _ _)⟩
            omega
      | linComb terms =>
          let s' : GeneralCPStep m := .linComb (terms.map fun t => (t.1, idxMap.getD t.2 0))
          have hineq : s'.ineq out = linCombTerms prev terms :=
            linCombTerms_remap prev out idxMap (fun i hi => ⟨(hmatch i hi).1, (hmatch i hi).2.1⟩)
              terms hs
          have hvs' : s'.Valid Axiom₂ out := fun t ht => by
            obtain ⟨t₀, ht₀, rfl⟩ := List.mem_map.mp ht; exact (hmatch t₀.2 (hs t₀ ht₀)).1
          have hrk_le : s'.stepRank outR ≤ (@GeneralCPStep.linComb m terms).stepRank ranks + r₀ := by
            dsimp only [s', GeneralCPStep.stepRank]; rw [List.map_map, listMax_le_iff]
            intro x hx; obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hx
            dsimp only [Function.comp_apply]
            have h1 := (hmatch t.2 (hs t ht)).2.2
            have h2 : ranks.getD t.2 0 ≤ listMax (terms.map fun u => ranks.getD u.2 0) :=
              le_listMax_of_mem (List.mem_map.mpr ⟨t, ht, rfl⟩)
            omega
          let im1 := (List.finRange prev.length).map (fun j => idxMap.getD j.val 0) ++ [out.length]
          obtain ⟨extra2, idxMap', hv2, hm2, hw2, hr2⟩ :=
            ih (prev ++ [linCombTerms prev terms])
              (ranks ++ [(@GeneralCPStep.linComb m terms).stepRank ranks]) (by simp [hpl]) hss
              (gcRun out [s']) (gcRanks outR [s']) (gcWidths out outW [s']) im1
              (by simp [gcRun, gcRanks, hol])
              (h_ext out.length _ _ [s'] (by simp [gcRun])
                (by simp [gcRun, List.getD_eq_getElem?_getD, hineq])
                (by simp only [gcRanks, hol, List.getD_eq_getElem?_getD,
                      List.getElem?_append_right (Nat.le_refl _), Nat.sub_self,
                      List.getElem?_cons_zero, Option.getD_some]; exact hrk_le))
          refine ⟨s' :: extra2, idxMap', ⟨hvs', hv2⟩, ?_, ?_, ?_⟩
          · simpa only [gcRun, gcRanks, GeneralCPStep.ineq, GeneralCPStep.stepRank] using hm2
          · simp only [gcWidths, GeneralCPStep.ineq, GeneralCPStep.stepWidth, s'] at hw2 ⊢
            have hw1 : listMax (outW ++ [0]) = listMax outW := by rw [listMax_append]; simp [listMax]
            have hws_eq : listMax (gcWidths (prev ++ [linCombTerms prev terms]) ([] ++ [0]) ss) =
                listMax (gcWidths (prev ++ [linCombTerms prev terms]) [] ss) := by
              rw [List.nil_append, ← List.append_nil [0], gcWidths_append_prefix, listMax_append]
              simp [listMax]
            rw [hw1] at hw2; rw [hws_eq]; exact hw2
          · simp only [gcRanks] at hr2 ⊢
            have hr1 : listMax (outR ++ [s'.stepRank outR]) = max (listMax outR) (s'.stepRank outR) := by
              rw [listMax_append]; simp [listMax]
            have hr_ge : (@GeneralCPStep.linComb m terms).stepRank ranks ≤
                listMax (gcRanks (ranks ++ [(@GeneralCPStep.linComb m terms).stepRank ranks]) ss) := by
              refine Nat.le_trans ?_ (listMax_le_gcRanks _ ss)
              rw [listMax_append]
              exact Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_right _ _)
            rw [hr1] at hr2; omega
      | gcCut terms d =>
          let s' : GeneralCPStep m := .gcCut (terms.map fun t => (t.1, idxMap.getD t.2 0)) d
          have hlin : linCombTerms out (terms.map fun t => (t.1, idxMap.getD t.2 0)) =
              linCombTerms prev terms :=
            linCombTerms_remap prev out idxMap (fun i hi => ⟨(hmatch i hi).1, (hmatch i hi).2.1⟩)
              terms hs.1
          have hineq : s'.ineq out = (linCombTerms prev terms).div d := by
            dsimp only [s', GeneralCPStep.ineq]; rw [hlin]
          have hvs' : s'.Valid Axiom₂ out := by
            refine ⟨fun t ht => ?_, hs.2.1, ?_⟩
            · obtain ⟨t₀, ht₀, rfl⟩ := List.mem_map.mp ht; exact (hmatch t₀.2 (hs.1 t₀ ht₀)).1
            · rw [hlin]; exact hs.2.2
          have hrk_le : s'.stepRank outR ≤ (@GeneralCPStep.gcCut m terms d).stepRank ranks + r₀ := by
            dsimp only [s', GeneralCPStep.stepRank]
            have hmax : listMax ((terms.map fun t => (t.1, idxMap.getD t.2 0)).map
                fun t => outR.getD t.2 0) ≤
                listMax (terms.map fun u => ranks.getD u.2 0) + r₀ := by
              rw [List.map_map, listMax_le_iff]
              intro x hx; obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hx
              dsimp only [Function.comp_apply]
              have h1 := (hmatch t.2 (hs.1 t ht)).2.2
              have h2 : ranks.getD t.2 0 ≤ listMax (terms.map fun u => ranks.getD u.2 0) :=
                le_listMax_of_mem (List.mem_map.mpr ⟨t, ht, rfl⟩)
              omega
            omega
          let im1 := (List.finRange prev.length).map (fun j => idxMap.getD j.val 0) ++ [out.length]
          obtain ⟨extra2, idxMap', hv2, hm2, hw2, hr2⟩ :=
            ih (prev ++ [(linCombTerms prev terms).div d])
              (ranks ++ [(@GeneralCPStep.gcCut m terms d).stepRank ranks]) (by simp [hpl]) hss
              (gcRun out [s']) (gcRanks outR [s']) (gcWidths out outW [s']) im1
              (by simp [gcRun, gcRanks, hol])
              (h_ext out.length _ _ [s'] (by simp [gcRun])
                (by simp [gcRun, List.getD_eq_getElem?_getD, hineq])
                (by simp only [gcRanks, hol, List.getD_eq_getElem?_getD,
                      List.getElem?_append_right (Nat.le_refl _), Nat.sub_self,
                      List.getElem?_cons_zero, Option.getD_some]; exact hrk_le))
          refine ⟨s' :: extra2, idxMap', ⟨hvs', hv2⟩, ?_, ?_, ?_⟩
          · simpa only [gcRun, gcRanks, GeneralCPStep.ineq, GeneralCPStep.stepRank] using hm2
          · simp only [gcRun, gcWidths, GeneralCPStep.ineq, GeneralCPStep.stepWidth, s', hlin] at hw2 ⊢
            have hw1 : listMax (outW ++ [lineqWidth ((linCombTerms prev terms).div d)]) =
                max (listMax outW) (lineqWidth ((linCombTerms prev terms).div d)) := by
              rw [listMax_append]; simp [listMax]
            have hws_eq : listMax (gcWidths (prev ++ [(linCombTerms prev terms).div d])
                ([] ++ [lineqWidth ((linCombTerms prev terms).div d)]) ss) =
                max (lineqWidth ((linCombTerms prev terms).div d))
                  (listMax (gcWidths (prev ++ [(linCombTerms prev terms).div d]) [] ss)) := by
              rw [List.nil_append, ← List.append_nil [lineqWidth _], gcWidths_append_prefix,
                listMax_append]
              simp [listMax]
            rw [hw1] at hw2; rw [hws_eq]; omega
          · simp only [gcRanks] at hr2 ⊢
            have hr1 : listMax (outR ++ [s'.stepRank outR]) = max (listMax outR) (s'.stepRank outR) := by
              rw [listMax_append]; simp [listMax]
            have hr_ge : (@GeneralCPStep.gcCut m terms d).stepRank ranks ≤
                listMax (gcRanks (ranks ++ [(@GeneralCPStep.gcCut m terms d).stepRank ranks]) ss) := by
              refine Nat.le_trans ?_ (listMax_le_gcRanks _ ss)
              rw [listMax_append]
              exact Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_right _ _)
            rw [hr1] at hr2; omega

/-- Axiom-substitution composition theorem for `GeneralCPProof`. -/
theorem GeneralCPProof.compose {m : Nat} {Axiom₁ Axiom₂ : CPLineq m → Prop} {r₀ w₀ : Nat}
    (hsub : ∀ l, Axiom₁ l → ∃ d : GeneralCPDeriv Axiom₂ l, d.rank ≤ r₀ ∧ d.cutwidth ≤ w₀)
    (π : GeneralCPProof Axiom₁) :
    ∃ π' : GeneralCPProof Axiom₂, π'.rank ≤ π.rank + r₀ ∧ π'.cutwidth ≤ max π.cutwidth w₀ := by
  obtain ⟨extra, idxMap, hv, hmatch, hw, hr⟩ :=
    gcSteps_compose hsub [] [] π.steps rfl π.valid [] [] [] [] rfl (fun _ hi => by cases hi)
  have hpos : 0 < π.steps.length := List.length_pos_of_ne_nil π.nonempty
  have hlt_last : π.steps.length - 1 < (gcRun [] π.steps).length := by rw [gcRun_length]; omega
  obtain ⟨hlt_idx, heq_last, _⟩ := hmatch (π.steps.length - 1) hlt_last
  let finStep : GeneralCPStep m := .linComb [(1, idxMap.getD (π.steps.length - 1) 0)]
  have hfin_ineq : finStep.ineq (gcRun [] extra) =
      (gcRun [] π.steps).getD (π.steps.length - 1) (.zero m) := by
    dsimp only [finStep, GeneralCPStep.ineq]
    rw [linCombTerms_singleton, CPLineq.scale_one, heq_last]
  have hlast_c : ((gcRun [] (extra ++ [finStep])).getD ((extra ++ [finStep]).length - 1)
      (.zero m)).isContradiction = true := by
    rw [gcRun_append]
    have hlen : (extra ++ [finStep]).length - 1 = (gcRun [] extra).length := by
      rw [List.length_append, List.length_cons, List.length_nil, gcRun_length]; simp
    rw [hlen]
    simp only [gcRun, List.getD_eq_getElem?_getD, List.getElem?_append_right (Nat.le_refl _),
      Nat.sub_self, List.getElem?_cons_zero, Option.getD_some, hfin_ineq]
    exact π.last_contra
  refine ⟨⟨extra ++ [finStep], (gcStepsValid_append Axiom₂ [] extra [finStep]).mpr
      ⟨hv, fun t ht => by rw [List.mem_singleton.mp ht]; exact hlt_idx, trivial⟩,
      by simp, hlast_c⟩, ?_, ?_⟩
  · dsimp only [GeneralCPProof.rank]
    rw [gcRanks_append]; dsimp only [gcRanks, GeneralCPStep.stepRank, finStep]
    rw [listMax_append]
    have h1 : listMax (gcRanks [] extra) ≤ π.rank + r₀ := by
      simp only [listMax, Nat.zero_max] at hr; exact hr
    have h2 : (gcRanks [] extra).getD (idxMap.getD (π.steps.length - 1) 0) 0 ≤
        listMax (gcRanks [] extra) := by
      have hlen_rk : idxMap.getD (π.steps.length - 1) 0 < (gcRanks [] extra).length := by
        rw [gcRanks_length]; rw [gcRun_length] at hlt_idx; exact hlt_idx
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlen_rk, Option.getD_some]
      exact le_listMax_of_mem (List.getElem_mem hlen_rk)
    simp only [List.map_cons, List.map_nil, listMax, Nat.max_zero]
    exact Nat.max_le.mpr ⟨h1, Nat.le_trans h2 h1⟩
  · dsimp only [GeneralCPProof.cutwidth]
    rw [gcWidths_append]; dsimp only [gcWidths, GeneralCPStep.stepWidth, finStep]
    rw [listMax_append]
    simp only [listMax, Nat.max_zero, Nat.zero_max] at hw ⊢; exact hw

/-- Master Polytope-Preservation Theorem (`generalCP_preserves_self_protected`): if a family
`ℱ : (Fin m → ℚ) → Prop` satisfies every axiom in `Axiom` and is width-`w` Chvátal self-protected,
then every line derived by any valid sequence of `GeneralCPStep`s of cutwidth `≤ w` is satisfied
by every point in `ℱ`. -/
theorem generalCP_preserves_self_protected {m w : Nat} {Axiom : CPLineq m → Prop}
    (ℱ : (Fin m → ℚ) → Prop)
    (hax : ∀ x, ℱ x → ∀ l, Axiom l → SatRat l x)
    (hprot : ∀ x, ℱ x → ∀ l : CPLineq m, lineqWidth l ≤ w → ∀ b : ℚ,
      (∀ y, ℱ y → b ≤ evalRat l y) → (Int.ceil b : ℚ) ≤ evalRat l x) :
    ∀ (prev : List (CPLineq m)) (ws : List Nat) (ss : List (GeneralCPStep m)),
      gcStepsValid Axiom prev ss →
      listMax (gcWidths prev ws ss) ≤ w →
      (∀ i, i < prev.length → ∀ x, ℱ x → SatRat (prev.getD i (.zero m)) x) →
      ∀ i, i < (gcRun prev ss).length → ∀ x, ℱ x →
        SatRat ((gcRun prev ss).getD i (.zero m)) x := by
  intro prev ws ss hv hw hprev
  induction ss generalizing prev ws with
  | nil => exact hprev
  | cons s ss ih =>
      obtain ⟨hs, hss⟩ := hv
      have hnew : ∀ x, ℱ x → SatRat (s.ineq prev) x := by
        cases s with
        | ax l => intro x hx; exact hax x hx l hs
        | linComb terms =>
            intro x hx
            refine satRat_linCombList fun t ht => ?_
            obtain ⟨t₀, ht₀, rfl⟩ := List.mem_map.mp ht
            exact hprev t₀.2 (hs t₀ ht₀) x hx
        | gcCut terms d =>
            intro x hx
            obtain ⟨ht_lt, hd_pos, hdvd⟩ := hs
            have hlin_sat : ∀ y, ℱ y → SatRat (linCombTerms prev terms) y := fun y hy =>
              satRat_linCombList fun t ht => by
                obtain ⟨t₀, ht₀, rfl⟩ := List.mem_map.mp ht
                exact hprev t₀.2 (ht_lt t₀ ht₀) y hy
            have hdiv_w : lineqWidth ((linCombTerms prev terms).div d) ≤ w := by
              have hmem : lineqWidth ((linCombTerms prev terms).div d) ∈
                  gcWidths (prev ++ [(linCombTerms prev terms).div d])
                    (ws ++ [lineqWidth ((linCombTerms prev terms).div d)]) ss := by
                rw [← List.append_nil (ws ++ [lineqWidth _]), gcWidths_append_prefix]
                exact List.mem_append_left _ (List.mem_append_right _ (List.mem_singleton_self _))
              exact Nat.le_trans (le_listMax_of_mem hmem) hw
            have hb_all : ∀ y, ℱ y →
                ((linCombTerms prev terms).rhs : ℚ) / (d : ℚ) ≤
                  evalRat ((linCombTerms prev terms).div d) y := fun y hy => by
              have hd_q : (0 : ℚ) < (d : ℚ) := Nat.cast_pos.mpr hd_pos
              rw [div_le_iff₀ hd_q, mul_comm, evalRat_div_of_dvd hd_pos hdvd y]
              exact hlin_sat y hy
            have hceil := hprot x hx ((linCombTerms prev terms).div d) hdiv_w
              (((linCombTerms prev terms).rhs : ℚ) / (d : ℚ)) hb_all
            dsimp only [GeneralCPStep.ineq, SatRat]
            have hrhs : (((linCombTerms prev terms).div d).rhs : ℚ) =
                (Int.ceil (((linCombTerms prev terms).rhs : ℚ) / (d : ℚ)) : ℚ) := by
              dsimp only [CPLineq.div]; rw [ceilDiv_eq_int_ceil hd_pos]
            rw [hrhs]; exact hceil
      refine ih (prev ++ [s.ineq prev]) (ws ++ [s.stepWidth prev]) hss hw fun i hi x hx => ?_
      simp only [List.length_append, List.length_cons, List.length_nil] at hi
      by_cases hlt : i < prev.length
      · simp only [List.getD_eq_getElem?_getD, List.getElem?_append_left hlt]
        exact hprev i hlt x hx
      · have hi_eq : i = prev.length := by omega
        subst hi_eq
        simp only [List.getD_eq_getElem?_getD, List.getElem?_append_right (Nat.le_refl _),
          Nat.sub_self, List.getElem?_cons_zero, Option.getD_some]
        exact hnew x hx

/-- Any nonempty width-`w` Chvátal self-protected family `ℱ` blocks every `GeneralCPProof Axiom`
of cutwidth `≤ w` (`w < π.cutwidth`). -/
theorem GeneralCPProof.cutwidth_gt_of_self_protected {m w : Nat} {Axiom : CPLineq m → Prop}
    (ℱ : (Fin m → ℚ) → Prop) (hne : ∃ x, ℱ x)
    (hax : ∀ x, ℱ x → ∀ l, Axiom l → SatRat l x)
    (hprot : ∀ x, ℱ x → ∀ l : CPLineq m, lineqWidth l ≤ w → ∀ b : ℚ,
      (∀ y, ℱ y → b ≤ evalRat l y) → (Int.ceil b : ℚ) ≤ evalRat l x)
    (π : GeneralCPProof Axiom) : w < π.cutwidth := by
  by_contra hle
  have hcw : π.cutwidth ≤ w := Nat.le_of_not_lt hle
  obtain ⟨x, hx⟩ := hne
  have hpos : 0 < π.steps.length := List.length_pos_of_ne_nil π.nonempty
  have hlt : π.steps.length - 1 < (gcRun [] π.steps).length := by rw [gcRun_length]; omega
  have hsat := generalCP_preserves_self_protected ℱ hax hprot [] [] π.steps π.valid hcw
    (fun _ hi => by cases hi) (π.steps.length - 1) hlt x hx
  have hc := π.last_contra
  dsimp only [CPLineq.isContradiction] at hc
  simp only [Bool.and_eq_true, List.all_eq_true, beq_iff_eq, decide_eq_true_eq] at hc
  have hev0 : evalRat ((gcRun [] π.steps).getD (π.steps.length - 1) (.zero m)) x = 0 := by
    dsimp only [evalRat]
    refine Finset.sum_eq_zero fun v _ => ?_
    rw [hc.1 v (List.mem_finRange v)]; simp
  dsimp only [SatRat] at hsat; rw [hev0] at hsat
  have h1 : (1 : ℚ) ≤ (((gcRun [] π.steps).getD (π.steps.length - 1) (.zero m)).rhs : ℚ) := by
    exact_mod_cast hc.2
  linarith

/-- Boolean soundness of `GeneralCPProof`: no Boolean assignment satisfies all axioms of a
refutable system. -/
theorem GeneralCPProof.sound {m : Nat} {Axiom : CPLineq m → Prop}
    (π : GeneralCPProof Axiom) (a : Assignment m)
    (hsat : ∀ l, Axiom l → l.eval a = true) : False := by
  let ℱ : (Fin m → ℚ) → Prop := fun x => x = assignToRat a
  have hlt := GeneralCPProof.cutwidth_gt_of_self_protected (w := π.cutwidth) ℱ ⟨assignToRat a, rfl⟩
    (fun x hx l hl => by rw [hx, satRat_assignToRat_iff]; exact hsat l hl)
    (fun x hx l _ b hb => by
      rw [hx, evalRat_assignToRat]
      have h1 : b ≤ (l.lhs a : ℚ) := by
        have := hb (assignToRat a) rfl; rwa [evalRat_assignToRat] at this
      exact_mod_cast Int.ceil_le.mpr h1) π
  exact Nat.lt_irrefl _ hlt

/-! ### Bridge to `CPProof` (`PNP.BoundedDepthFregeAndInterpolation` / `CuttingPlanesFixedDivisorCore`) -/

/-- Box lower-bound inequality `x_v ≥ 0` in `CPLineq m`. -/
def boxNonneg (m : Nat) (v : Fin m) : CPLineq m :=
  ⟨fun w => if w == v then 1 else 0, 0⟩

/-- Box upper-bound inequality `-x_v ≥ -1` (i.e. `x_v ≤ 1`) in `CPLineq m`. -/
def boxUpper (m : Nat) (v : Fin m) : CPLineq m :=
  ⟨fun w => if w == v then -1 else 0, -1⟩

/-- Axiom predicate corresponding to a propositional CNF `cnf : CNF m` plus Boolean box axioms. -/
def IsCNFAxiom {m : Nat} (cnf : CNF m) (l : CPLineq m) : Prop :=
  (∃ v : Fin m, l = boxNonneg m v) ∨
  (∃ v : Fin m, l = boxUpper m v) ∨
  (∃ c ∈ cnf, l = clauseToCPLineq c)

/-- Translate a `CPStep m` from `PNP.BoundedDepthFregeAndInterpolation` into a `GeneralCPStep m`. -/
def cpStepToGeneral {m : Nat} : CPStep m → GeneralCPStep m
  | .axiomNonneg v => .ax (boxNonneg m v)
  | .axiomUpper v => .ax (boxUpper m v)
  | .axiomClause c => .ax (clauseToCPLineq c)
  | .add i j => .linComb [(1, i), (1, j)]
  | .scale k i => .linComb [(k, i)]
  | .div d i => .gcCut [(1, i)] d

/-- `cpStepToGeneral` preserves `cpRun` line-for-line and converts `cpStepsValid` into
`gcStepsValid (IsCNFAxiom cnf)`. -/
theorem cpSteps_to_general {m : Nat} (cnf : CNF m) (prev : List (CPLineq m))
    (ss : List (CPStep m)) (hv : cpStepsValid cnf prev ss = true) :
    gcRun prev (ss.map cpStepToGeneral) = cpRun prev ss ∧
    gcStepsValid (IsCNFAxiom cnf) prev (ss.map cpStepToGeneral) := by
  induction ss generalizing prev with
  | nil => exact ⟨rfl, trivial⟩
  | cons s ss ih =>
      simp only [cpStepsValid, Bool.and_eq_true] at hv
      have hstep : (cpStepToGeneral s).ineq prev = s.ineq prev ∧
          (cpStepToGeneral s).Valid (IsCNFAxiom cnf) prev := by
        cases s with
        | axiomNonneg v => exact ⟨rfl, Or.inl ⟨v, rfl⟩⟩
        | axiomUpper v => exact ⟨rfl, Or.inr (Or.inl ⟨v, rfl⟩)⟩
        | axiomClause c =>
            dsimp only [CPStep.isValid] at hv
            exact ⟨rfl, Or.inr (Or.inr ⟨c, of_decide_eq_true hv.1, rfl⟩)⟩
        | add i j =>
            dsimp only [CPStep.isValid] at hv
            simp only [Bool.and_eq_true, decide_eq_true_eq] at hv
            refine ⟨by dsimp only [cpStepToGeneral, GeneralCPStep.ineq, CPStep.ineq]
                       exact linCombTerms_pair_one prev i j, fun t ht => ?_⟩
            rcases List.mem_cons.mp ht with rfl | ht2
            · exact hv.1.1
            · rw [List.mem_singleton.mp ht2]; exact hv.1.2
        | scale k i =>
            dsimp only [CPStep.isValid] at hv
            simp only [decide_eq_true_eq] at hv
            refine ⟨by dsimp only [cpStepToGeneral, GeneralCPStep.ineq, CPStep.ineq]
                       exact linCombTerms_singleton prev k i,
              fun t ht => by rw [List.mem_singleton.mp ht]; exact hv.1⟩
        | div d i =>
            dsimp only [CPStep.isValid] at hv
            simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, beq_iff_eq] at hv
            have hlin : linCombTerms prev [(1, i)] = prev.getD i (.zero m) := by
              rw [linCombTerms_singleton, CPLineq.scale_one]
            refine ⟨by dsimp only [cpStepToGeneral, GeneralCPStep.ineq, CPStep.ineq]; rw [hlin],
              fun t ht => by rw [List.mem_singleton.mp ht]; exact hv.1.1.1, hv.1.1.2, fun v => ?_⟩
            rw [hlin]
            exact Int.dvd_of_emod_eq_zero (hv.1.2 v (List.mem_finRange v))
      have hrec := ih (prev ++ [s.ineq prev]) hv.2
      simp only [List.map_cons, gcRun, cpRun, gcStepsValid, hstep.1] at hrec ⊢
      exact ⟨hrec.1, hstep.2, hrec.2⟩

/-- Embed any `CPProof cnf` into `GeneralCPProof (IsCNFAxiom cnf)`. -/
def cpProofToGeneral {m : Nat} {cnf : CNF m} (π : CPProof cnf) :
    GeneralCPProof (IsCNFAxiom cnf) where
  steps := π.steps.map cpStepToGeneral
  valid := (cpSteps_to_general cnf [] π.steps π.valid).2
  nonempty := by simp [π.nonempty]
  last_contra := by
    rw [(cpSteps_to_general cnf [] π.steps π.valid).1, List.length_map]; exact π.last_contra

/-- Cutwidth of a `CPProof cnf` (maximum nonzero variable count across its `.div` cuts). -/
def cpProofCutwidth {m : Nat} {cnf : CNF m} (π : CPProof cnf) : Nat :=
  (cpProofToGeneral π).cutwidth

/-- Every `CPProof cnf` simulates directly into `CPLEPlusProof cnf` (connecting to
`CuttingPlanesFixedDivisorCore.cplePlus_p_simulates_cp`). -/
theorem cpProof_simulates_into_cplePlus {m : Nat} {cnf : CNF m} (π : CPProof cnf) :
    ∃ π' : CPLEPlusProof cnf, π'.size ≤ π.size := by
  have haux : ∀ (prev : List (CPLineq (m + 0))) (ss : List (CPStep m)),
      cpStepsValid cnf prev ss = true →
      cplePlusStepsValid cnf [] prev (ss.map cpStepToCPLEPlus) = true ∧
      cplePlusRun prev (ss.map cpStepToCPLEPlus) = cpRun prev ss := by
    intro prev ss hv
    induction ss generalizing prev with
    | nil => exact ⟨rfl, rfl⟩
    | cons s ss ih =>
        simp only [cpStepsValid, Bool.and_eq_true] at hv
        have h1 : (cpStepToCPLEPlus s).isValid cnf [] prev = true ∧
            (cpStepToCPLEPlus s).ineq prev = s.ineq prev := by cases s <;> exact ⟨hv.1, rfl⟩
        have hrec := ih (prev ++ [s.ineq prev]) hv.2
        simp only [List.map_cons, cplePlusStepsValid, cplePlusRun, cpRun, h1.1, h1.2,
          Bool.true_and] at hrec ⊢
        exact hrec
  refine ⟨{
    numExt := 0
    telescope := .nil
    steps := π.steps.map cpStepToCPLEPlus
    valid := (haux [] π.steps π.valid).1
    nonempty := by simp [π.nonempty]
    last_contra := by rw [(haux [] π.steps π.valid).2, List.length_map]; exact π.last_contra
  }, by simp [CPLEPlusProof.size, CPProof.size]⟩

/-! ## Section 2: `MIso(G, H)` & `Iso(G, H)` Affine Systems and `graphIsoCNF` Bridge -/

/-- Type 1 row lower-bound inequality `∑_{w : Fin n} x_{u, w} ≥ 1`. -/
def rowSumGe (n : Nat) (u : Fin n) : CPLineq (n * n) where
  coeffs := fun x => if h : 0 < n then if isoBlock n h x = u then 1 else 0 else 0
  rhs := 1

/-- Type 1 row upper-bound inequality `-∑_{w : Fin n} x_{u, w} ≥ -1`. -/
def rowSumLe (n : Nat) (u : Fin n) : CPLineq (n * n) where
  coeffs := fun x => if h : 0 < n then if isoBlock n h x = u then -1 else 0 else 0
  rhs := -1

/-- Type 1 column lower-bound inequality `∑_{u : Fin n} x_{u, v} ≥ 1`. -/
def colSumGe (n : Nat) (v : Fin n) : CPLineq (n * n) where
  coeffs := fun x => if h : 0 < n then if isoCol n h x = v then 1 else 0 else 0
  rhs := 1

/-- Type 1 column upper-bound inequality `-∑_{u : Fin n} x_{u, v} ≥ -1`. -/
def colSumLe (n : Nat) (v : Fin n) : CPLineq (n * n) where
  coeffs := fun x => if h : 0 < n then if isoCol n h x = v then -1 else 0 else 0
  rhs := -1

/-- Type 2 `MIso` matrix-commutation inequality `(AX)_{i, j} ≥ (XB)_{i, j}`, i.e.
`∑_{a ∈ N_G(i)} x_{a, j} - ∑_{b ∈ N_H(j)} x_{i, b} ≥ 0`. -/
def mIsoCommGe {n : Nat} (G H : SimpleGraphSpec n) (i j : Fin n) : CPLineq (n * n) where
  coeffs := fun x =>
    if h : 0 < n then
      (if isoCol n h x = j ∧ G.adj i (isoBlock n h x) = true then (1 : Int) else 0) -
      (if isoBlock n h x = i ∧ H.adj j (isoCol n h x) = true then (1 : Int) else 0)
    else 0
  rhs := 0

/-- Type 2 `MIso` reverse matrix-commutation inequality `(XB)_{i, j} ≥ (AX)_{i, j}`, i.e.
`∑_{b ∈ N_H(j)} x_{i, b} - ∑_{a ∈ N_G(i)} x_{a, j} ≥ 0`. -/
def mIsoCommLe {n : Nat} (G H : SimpleGraphSpec n) (i j : Fin n) : CPLineq (n * n) where
  coeffs := fun x =>
    if h : 0 < n then
      (if isoBlock n h x = i ∧ H.adj j (isoCol n h x) = true then (1 : Int) else 0) -
      (if isoCol n h x = j ∧ G.adj i (isoBlock n h x) = true then (1 : Int) else 0)
    else 0
  rhs := 0

/-- Local non-isomorphism test on two pairs `(u₁, v₁), (u₂, v₂)`. -/
def IsBadIsoPair {n : Nat} (G H : SimpleGraphSpec n) (u₁ v₁ u₂ v₂ : Fin n) : Prop :=
  ¬ ((u₁ = u₂ ↔ v₁ = v₂) ∧ G.adj u₁ u₂ = H.adj v₁ v₂)

/-- Every bad pair `(u₁, v₁), (u₂, v₂)` has distinct variables `isoVar n u₁ v₁ ≠ isoVar n u₂ v₂`. -/
theorem IsBadIsoPair.var_ne {n : Nat} {G H : SimpleGraphSpec n} {u₁ v₁ u₂ v₂ : Fin n}
    (hbad : IsBadIsoPair G H u₁ v₁ u₂ v₂) : isoVar n u₁ v₁ ≠ isoVar n u₂ v₂ := by
  intro heq
  have hn : 0 < n := Nat.lt_of_le_of_lt (Nat.zero_le _) u₁.isLt
  have hu : u₁ = u₂ := by simpa using congrArg (isoBlock n hn) heq
  have hv : v₁ = v₂ := by simpa using congrArg (isoCol n hn) heq
  subst hu; subst hv; exact hbad ⟨⟨fun _ => rfl, fun _ => rfl⟩, by rw [G.irrefl, H.irrefl]⟩

/-- Type 2 `Iso` inequality `-x_{u₁, v₁} - x_{u₂, v₂} ≥ -1` (i.e. `x_{u₁, v₁} + x_{u₂, v₂} ≤ 1`). -/
def isoForbidPair (n : Nat) (u₁ v₁ u₂ v₂ : Fin n) : CPLineq (n * n) where
  coeffs := fun x =>
    (if x = isoVar n u₁ v₁ then (-1 : Int) else 0) +
    (if x = isoVar n u₂ v₂ then (-1 : Int) else 0)
  rhs := -1

/-- Axiom predicate for the Matrix Graph Isomorphism system `MIso(G, H)` (TW '23 Definition 6). -/
def IsMIsoAxiom {n : Nat} (G H : SimpleGraphSpec n) (l : CPLineq (n * n)) : Prop :=
  (∃ u : Fin n, l = rowSumGe n u ∨ l = rowSumLe n u) ∨
  (∃ v : Fin n, l = colSumGe n v ∨ l = colSumLe n v) ∨
  (∃ i j : Fin n, l = mIsoCommGe G H i j ∨ l = mIsoCommLe G H i j) ∨
  (∃ x : Fin (n * n), l = boxNonneg (n * n) x ∨ l = boxUpper (n * n) x)

/-- Axiom predicate for the Pairwise Graph Isomorphism system `Iso(G, H)` (TW '23 Definition 7). -/
def IsIsoAxiom {n : Nat} (G H : SimpleGraphSpec n) (l : CPLineq (n * n)) : Prop :=
  (∃ u : Fin n, l = rowSumGe n u ∨ l = rowSumLe n u) ∨
  (∃ v : Fin n, l = colSumGe n v ∨ l = colSumLe n v) ∨
  (∃ u₁ v₁ u₂ v₂ : Fin n, IsBadIsoPair G H u₁ v₁ u₂ v₂ ∧ l = isoForbidPair n u₁ v₁ u₂ v₂) ∨
  (∃ x : Fin (n * n), l = boxNonneg (n * n) x ∨ l = boxUpper (n * n) x)

/-- Explicit finite list enumerating all axioms of `Iso(G, H)`. -/
def isoAxiomList {n : Nat} (G H : SimpleGraphSpec n) : List (CPLineq (n * n)) :=
  (List.finRange n).map (rowSumGe n) ++
  (List.finRange n).map (rowSumLe n) ++
  (List.finRange n).map (colSumGe n) ++
  (List.finRange n).map (colSumLe n) ++
  ((List.finRange n).flatMap fun u₁ =>
    (List.finRange n).flatMap fun v₁ =>
      (List.finRange n).flatMap fun u₂ =>
        ((List.finRange n).filter fun v₂ =>
          !((decide (u₁ = u₂) == decide (v₁ = v₂)) && (G.adj u₁ u₂ == H.adj v₁ v₂))).map
          fun v₂ => isoForbidPair n u₁ v₁ u₂ v₂) ++
  (List.finRange (n * n)).map (boxNonneg (n * n)) ++
  (List.finRange (n * n)).map (boxUpper (n * n))

/-- Exact membership equivalence between `isoAxiomList G H` and `IsIsoAxiom G H`. -/
theorem mem_isoAxiomList_iff {n : Nat} (G H : SimpleGraphSpec n) (l : CPLineq (n * n)) :
    l ∈ isoAxiomList G H ↔ IsIsoAxiom G H l := by
  dsimp only [isoAxiomList, IsIsoAxiom]
  simp only [List.mem_append, List.mem_map, List.mem_flatMap, List.mem_filter, List.mem_finRange,
    true_and, Bool.not_eq_true', Bool.and_eq_false_iff, beq_eq_false_iff_ne]
  constructor
  · intro h
    rcases h with (((((⟨u, rfl⟩ | ⟨u, rfl⟩) | ⟨v, rfl⟩) | ⟨v, rfl⟩) |
        ⟨u₁, v₁, u₂, v₂, hbad, rfl⟩) | ⟨x, rfl⟩) | ⟨x, rfl⟩
    · exact Or.inl ⟨u, Or.inl rfl⟩
    · exact Or.inl ⟨u, Or.inr rfl⟩
    · exact Or.inr (Or.inl ⟨v, Or.inl rfl⟩)
    · exact Or.inr (Or.inl ⟨v, Or.inr rfl⟩)
    · refine Or.inr (Or.inr (Or.inl ⟨u₁, v₁, u₂, v₂, fun ⟨heq, hadj⟩ => ?_, rfl⟩))
      exact hbad.elim (fun h1 => h1 (by simp [heq])) (fun h2 => h2 hadj)
    · exact Or.inr (Or.inr (Or.inr ⟨x, Or.inl rfl⟩))
    · exact Or.inr (Or.inr (Or.inr ⟨x, Or.inr rfl⟩))
  · rintro (⟨u, rfl | rfl⟩ | ⟨v, rfl | rfl⟩ | ⟨u₁, v₁, u₂, v₂, hbad, rfl⟩ | ⟨x, rfl | rfl⟩)
    · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl ⟨u, rfl⟩)))))
    · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr ⟨u, rfl⟩)))))
    · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr ⟨v, rfl⟩))))
    · exact Or.inl (Or.inl (Or.inl (Or.inr ⟨v, rfl⟩)))
    · refine Or.inl (Or.inl (Or.inr ⟨u₁, v₁, u₂, v₂, ?_, rfl⟩))
      by_cases heq : u₁ = u₂ ↔ v₁ = v₂
      · exact Or.inr fun hadj => hbad ⟨heq, hadj⟩
      · exact Or.inl fun h => heq (by simpa using h)
    · exact Or.inl (Or.inr ⟨x, rfl⟩)
    · exact Or.inr ⟨x, rfl⟩

/-- Polynomial upper bound on the number of axioms in `isoAxiomList G H`. -/
theorem isoAxiomList_length_le {n : Nat} (G H : SimpleGraphSpec n) :
    (isoAxiomList G H).length ≤ 4 * n + 2 * (n * n) + n ^ 4 := by
  have hflat : ∀ {α β : Type} (xs : List α) (f : α → List β) (B : Nat),
      (∀ x ∈ xs, (f x).length ≤ B) → (xs.flatMap f).length ≤ xs.length * B := by
    intro α β xs f B hB
    induction xs with
    | nil => simp
    | cons x xs ih =>
        simp only [List.flatMap_cons, List.length_append, List.length_cons, Nat.add_mul, Nat.one_mul]
        have h1 := hB x List.mem_cons_self
        have h2 := ih fun y hy => hB y (List.mem_cons_of_mem _ hy)
        omega
  dsimp only [isoAxiomList]
  simp only [List.length_append, List.length_map, List.length_finRange]
  have h4 : ((List.finRange n).flatMap fun u₁ =>
      (List.finRange n).flatMap fun v₁ =>
        (List.finRange n).flatMap fun u₂ =>
          ((List.finRange n).filter fun v₂ =>
            !((decide (u₁ = u₂) == decide (v₁ = v₂)) && (G.adj u₁ u₂ == H.adj v₁ v₂))).map
            fun v₂ => isoForbidPair n u₁ v₁ u₂ v₂).length ≤ n ^ 4 := by
    have b1 : ∀ u₁ ∈ List.finRange n,
        ((List.finRange n).flatMap fun v₁ =>
          (List.finRange n).flatMap fun u₂ =>
            ((List.finRange n).filter fun v₂ =>
              !((decide (u₁ = u₂) == decide (v₁ = v₂)) && (G.adj u₁ u₂ == H.adj v₁ v₂))).map
              fun v₂ => isoForbidPair n u₁ v₁ u₂ v₂).length ≤ n * (n * n) := fun u₁ _ => by
      have b2 := hflat (List.finRange n) (fun v₁ =>
        (List.finRange n).flatMap fun u₂ =>
          ((List.finRange n).filter fun v₂ =>
            !((decide (u₁ = u₂) == decide (v₁ = v₂)) && (G.adj u₁ u₂ == H.adj v₁ v₂))).map
            fun v₂ => isoForbidPair n u₁ v₁ u₂ v₂) (n * n) fun v₁ _ => by
        have b3 := hflat (List.finRange n) (fun u₂ =>
          ((List.finRange n).filter fun v₂ =>
            !((decide (u₁ = u₂) == decide (v₁ = v₂)) && (G.adj u₁ u₂ == H.adj v₁ v₂))).map
            fun v₂ => isoForbidPair n u₁ v₁ u₂ v₂) n fun u₂ _ => by
          rw [List.length_map]
          exact Nat.le_trans (List.length_filter_le _ _) (by simp)
        simpa [List.length_finRange] using b3
      simpa [List.length_finRange] using b2
    have h0 := hflat (List.finRange n) _ (n * (n * n)) b1
    rw [List.length_finRange] at h0
    have hp : n * (n * (n * n)) = n ^ 4 := by ring
    omega
  omega

/-- Convert an `n × n` rational matrix `X` to a vector in `Fin (n * n) → ℚ`. -/
def matToVec {n : Nat} (X : Fin n → Fin n → ℚ) : Fin (n * n) → ℚ :=
  fun x => if h : 0 < n then X (isoBlock n h x) (isoCol n h x) else 0

/-- Convert a vector `x : Fin (n * n) → ℚ` to an `n × n` rational matrix. -/
def vecToMat {n : Nat} (x : Fin (n * n) → ℚ) : Fin n → Fin n → ℚ :=
  fun u v => x (isoVar n u v)

/-- Round-trip identity `vecToMat (matToVec X) = X`. -/
@[simp] theorem vecToMat_matToVec {n : Nat} (X : Fin n → Fin n → ℚ) :
    vecToMat (matToVec X) = X := by
  funext u v
  have hn : 0 < n := Nat.lt_of_le_of_lt (Nat.zero_le _) u.isLt
  simp [vecToMat, matToVec, hn]

/-- Round-trip identity `matToVec (vecToMat x) = x`. -/
@[simp] theorem matToVec_vecToMat {n : Nat} (x : Fin (n * n) → ℚ) :
    matToVec (vecToMat x) = x := by
  funext z
  have hn : 0 < n := Nat.pos_of_ne_zero fun hz => by subst hz; exact Fin.elim0 z
  simp [matToVec, vecToMat, hn]

/-- Summation splitting over `Fin (n * n)` via `(u, v) ↦ isoVar n u v`. -/
theorem sum_fin_mul_eq_double_sum {n : Nat} {α : Type*} [AddCommMonoid α]
    (f : Fin (n * n) → α) :
    (∑ x : Fin (n * n), f x) = ∑ u : Fin n, ∑ v : Fin n, f (isoVar n u v) := by
  by_cases hn : 0 < n
  · rw [← Finset.sum_product']
    refine Finset.sum_bij (fun x _ => (isoBlock n hn x, isoCol n hn x))
      (fun _ _ => Finset.mem_univ _)
      (fun x₁ _ x₂ _ h => by
        have h1 : isoBlock n hn x₁ = isoBlock n hn x₂ := congrArg Prod.fst h
        have h2 : isoCol n hn x₁ = isoCol n hn x₂ := congrArg Prod.snd h
        rw [← isoVar_block_col hn x₁, ← isoVar_block_col hn x₂, h1, h2])
      (fun p _ => ⟨isoVar n p.1 p.2, Finset.mem_univ _, by simp⟩)
      (fun x _ => by simp)
  · have hz : n = 0 := by omega
    subst hz; simp

/-- `IsFractionalIso G H X`: doubly stochastic matrix `X : Fin n → Fin n → ℚ` commuting with the
adjacency matrices (`AX = XB`) — TW '23 Definition 8. -/
def IsFractionalIso {n : Nat} (G H : SimpleGraphSpec n) (X : Fin n → Fin n → ℚ) : Prop :=
  (∀ u v : Fin n, 0 ≤ X u v) ∧
  (∀ u : Fin n, (∑ v : Fin n, X u v) = 1) ∧
  (∀ v : Fin n, (∑ u : Fin n, X u v) = 1) ∧
  (∀ i j : Fin n,
    (∑ a : Fin n, if G.adj i a = true then X a j else 0) =
    (∑ b : Fin n, if H.adj j b = true then X i b else 0))

/-- Every entry of a fractional isomorphism lies in `[0, 1]`. -/
theorem IsFractionalIso.le_one {n : Nat} {G H : SimpleGraphSpec n} {X : Fin n → Fin n → ℚ}
    (hX : IsFractionalIso G H X) (u v : Fin n) : X u v ≤ 1 := by
  rw [← hX.2.1 u]; exact Finset.single_le_sum (fun w _ => hX.1 u w) (Finset.mem_univ v)

/-- Evaluate `rowSumGe` on `matToVec X`. -/
theorem evalRat_rowSumGe {n : Nat} (X : Fin n → Fin n → ℚ) (u : Fin n) :
    evalRat (rowSumGe n u) (matToVec X) = ∑ v : Fin n, X u v := by
  have hn : 0 < n := Nat.lt_of_le_of_lt (Nat.zero_le _) u.isLt
  dsimp only [evalRat]; rw [sum_fin_mul_eq_double_sum, Finset.sum_eq_single u]
  · refine Finset.sum_congr rfl fun v _ => by simp [rowSumGe, matToVec, hn]
  · intro u' _ hne; exact Finset.sum_eq_zero fun v _ => by simp [rowSumGe, hn, hne]
  · intro h; exact False.elim (h (Finset.mem_univ u))

/-- Evaluate `rowSumLe` on `matToVec X`. -/
theorem evalRat_rowSumLe {n : Nat} (X : Fin n → Fin n → ℚ) (u : Fin n) :
    evalRat (rowSumLe n u) (matToVec X) = -(∑ v : Fin n, X u v) := by
  have hn : 0 < n := Nat.lt_of_le_of_lt (Nat.zero_le _) u.isLt
  dsimp only [evalRat]; rw [sum_fin_mul_eq_double_sum, Finset.sum_eq_single u]
  · rw [← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun v _ => by simp [rowSumLe, matToVec, hn]
  · intro u' _ hne; exact Finset.sum_eq_zero fun v _ => by simp [rowSumLe, hn, hne]
  · intro h; exact False.elim (h (Finset.mem_univ u))

/-- Evaluate `colSumGe` on `matToVec X`. -/
theorem evalRat_colSumGe {n : Nat} (X : Fin n → Fin n → ℚ) (v : Fin n) :
    evalRat (colSumGe n v) (matToVec X) = ∑ u : Fin n, X u v := by
  have hn : 0 < n := Nat.lt_of_le_of_lt (Nat.zero_le _) v.isLt
  dsimp only [evalRat]; rw [sum_fin_mul_eq_double_sum]
  refine Finset.sum_congr rfl fun u _ => ?_
  rw [Finset.sum_eq_single v]
  · simp [colSumGe, matToVec, hn]
  · intro v' _ hne; simp [colSumGe, hn, hne]
  · intro h; exact False.elim (h (Finset.mem_univ v))

/-- Evaluate `colSumLe` on `matToVec X`. -/
theorem evalRat_colSumLe {n : Nat} (X : Fin n → Fin n → ℚ) (v : Fin n) :
    evalRat (colSumLe n v) (matToVec X) = -(∑ u : Fin n, X u v) := by
  have hn : 0 < n := Nat.lt_of_le_of_lt (Nat.zero_le _) v.isLt
  dsimp only [evalRat]; rw [sum_fin_mul_eq_double_sum, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun u _ => ?_
  rw [Finset.sum_eq_single v]
  · simp [colSumLe, matToVec, hn]
  · intro v' _ hne; simp [colSumLe, hn, hne]
  · intro h; exact False.elim (h (Finset.mem_univ v))

/-- Evaluate `mIsoCommGe` on `matToVec X`. -/
theorem evalRat_mIsoCommGe {n : Nat} (G H : SimpleGraphSpec n) (X : Fin n → Fin n → ℚ)
    (i j : Fin n) :
    evalRat (mIsoCommGe G H i j) (matToVec X) =
      (∑ a : Fin n, if G.adj i a = true then X a j else 0) -
      (∑ b : Fin n, if H.adj j b = true then X i b else 0) := by
  have hn : 0 < n := Nat.lt_of_le_of_lt (Nat.zero_le _) i.isLt
  dsimp only [evalRat]; rw [sum_fin_mul_eq_double_sum]
  have hsplit : ∀ a b : Fin n,
      ((mIsoCommGe G H i j).coeffs (isoVar n a b) : ℚ) * matToVec X (isoVar n a b) =
      (if b = j ∧ G.adj i a = true then X a b else 0) -
      (if a = i ∧ H.adj j b = true then X a b else 0) := fun a b => by
    simp only [mIsoCommGe, matToVec, hn, ↓reduceDIte, isoBlock_isoVar, isoCol_isoVar]
    push_cast; split_ifs <;> ring
  simp_rw [hsplit, Finset.sum_sub_distrib]
  congr 1
  · refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.sum_eq_single j]
    · simp
    · intro b _ hne; simp [hne]
    · intro h; exact False.elim (h (Finset.mem_univ j))
  · rw [Finset.sum_eq_single i]
    · exact Finset.sum_congr rfl fun b _ => by simp
    · intro a _ hne; exact Finset.sum_eq_zero fun b _ => by simp [hne]
    · intro h; exact False.elim (h (Finset.mem_univ i))

/-- Evaluate `mIsoCommLe` on `matToVec X`. -/
theorem evalRat_mIsoCommLe {n : Nat} (G H : SimpleGraphSpec n) (X : Fin n → Fin n → ℚ)
    (i j : Fin n) :
    evalRat (mIsoCommLe G H i j) (matToVec X) =
      (∑ b : Fin n, if H.adj j b = true then X i b else 0) -
      (∑ a : Fin n, if G.adj i a = true then X a j else 0) := by
  have hneg : evalRat (mIsoCommLe G H i j) (matToVec X) =
      -evalRat (mIsoCommGe G H i j) (matToVec X) := by
    dsimp only [evalRat]; rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun x _ => ?_
    dsimp only [mIsoCommLe, mIsoCommGe]; split_ifs <;> push_cast <;> ring
  rw [hneg, evalRat_mIsoCommGe]; ring

/-- Evaluate `boxNonneg` on `x`. -/
theorem evalRat_boxNonneg {m : Nat} (v : Fin m) (x : Fin m → ℚ) :
    evalRat (boxNonneg m v) x = x v := by
  dsimp only [evalRat, boxNonneg]
  rw [Finset.sum_eq_single v]
  · simp
  · intro w _ hne; simp [hne]
  · intro h; exact False.elim (h (Finset.mem_univ v))

/-- Evaluate `boxUpper` on `x`. -/
theorem evalRat_boxUpper {m : Nat} (v : Fin m) (x : Fin m → ℚ) :
    evalRat (boxUpper m v) x = -(x v) := by
  dsimp only [evalRat, boxUpper]
  rw [Finset.sum_eq_single v]
  · simp
  · intro w _ hne; simp [hne]
  · intro h; exact False.elim (h (Finset.mem_univ v))

/-- Exact characterization of the `MIso(G, H)` polytope `P_{G, H}`: `IsFractionalIso G H X` holds
iff `matToVec X` satisfies every axiom in `IsMIsoAxiom G H`. -/
theorem isFractionalIso_iff_satRat_mIso {n : Nat} (G H : SimpleGraphSpec n)
    (X : Fin n → Fin n → ℚ) :
    IsFractionalIso G H X ↔ ∀ l, IsMIsoAxiom G H l → SatRat l (matToVec X) := by
  constructor
  · intro hX l hl
    rcases hl with ⟨u, rfl | rfl⟩ | ⟨v, rfl | rfl⟩ | ⟨i, j, rfl | rfl⟩ | ⟨x, rfl | rfl⟩
    · dsimp only [SatRat]; rw [evalRat_rowSumGe, hX.2.1 u]; dsimp only [rowSumGe]; norm_num
    · dsimp only [SatRat]; rw [evalRat_rowSumLe, hX.2.1 u]; dsimp only [rowSumLe]; norm_num
    · dsimp only [SatRat]; rw [evalRat_colSumGe, hX.2.2.1 v]; dsimp only [colSumGe]; norm_num
    · dsimp only [SatRat]; rw [evalRat_colSumLe, hX.2.2.1 v]; dsimp only [colSumLe]; norm_num
    · dsimp only [SatRat]; rw [evalRat_mIsoCommGe, hX.2.2.2 i j]; dsimp only [mIsoCommGe]; norm_num
    · dsimp only [SatRat]; rw [evalRat_mIsoCommLe, hX.2.2.2 i j]; dsimp only [mIsoCommLe]; norm_num
    · dsimp only [SatRat]; rw [evalRat_boxNonneg]; dsimp only [boxNonneg, matToVec]
      split_ifs with hn; exact hX.1 _ _; exact le_refl 0
    · dsimp only [SatRat]; rw [evalRat_boxUpper]; dsimp only [boxUpper, matToVec]
      split_ifs with hn
      · have hle := hX.le_one (isoBlock n hn x) (isoCol n hn x); push_cast; linarith
      · norm_num
  · intro hsat
    refine ⟨fun u v => ?_, fun u => ?_, fun v => ?_, fun i j => ?_⟩
    · have h1 := hsat (boxNonneg (n * n) (isoVar n u v))
        (Or.inr (Or.inr (Or.inr ⟨isoVar n u v, Or.inl rfl⟩)))
      dsimp only [SatRat] at h1; rw [evalRat_boxNonneg] at h1
      have hn : 0 < n := Nat.lt_of_le_of_lt (Nat.zero_le _) u.isLt
      simpa [boxNonneg, matToVec, hn] using h1
    · have hge := hsat (rowSumGe n u) (Or.inl ⟨u, Or.inl rfl⟩)
      have hle := hsat (rowSumLe n u) (Or.inl ⟨u, Or.inr rfl⟩)
      dsimp only [SatRat] at hge hle
      rw [evalRat_rowSumGe] at hge; rw [evalRat_rowSumLe] at hle
      dsimp only [rowSumGe, rowSumLe] at hge hle; push_cast at hge hle; linarith
    · have hge := hsat (colSumGe n v) (Or.inr (Or.inl ⟨v, Or.inl rfl⟩))
      have hle := hsat (colSumLe n v) (Or.inr (Or.inl ⟨v, Or.inr rfl⟩))
      dsimp only [SatRat] at hge hle
      rw [evalRat_colSumGe] at hge; rw [evalRat_colSumLe] at hle
      dsimp only [colSumGe, colSumLe] at hge hle; push_cast at hge hle; linarith
    · have hge := hsat (mIsoCommGe G H i j) (Or.inr (Or.inr (Or.inl ⟨i, j, Or.inl rfl⟩)))
      have hle := hsat (mIsoCommLe G H i j) (Or.inr (Or.inr (Or.inl ⟨i, j, Or.inr rfl⟩)))
      dsimp only [SatRat] at hge hle
      rw [evalRat_mIsoCommGe] at hge; rw [evalRat_mIsoCommLe] at hle
      dsimp only [mIsoCommGe, mIsoCommLe] at hge hle; push_cast at hge hle; linarith

/-- Every clause of `graphIsoCNF G H` translates via `clauseToCPLineq` into an axiom of
`Iso(G, H)` (`IsIsoAxiom G H`). -/
theorem graphIsoCNF_subset_iso {n : Nat} (G H : SimpleGraphSpec n) :
    ∀ l, IsCNFAxiom (graphIsoCNF G H) l → IsIsoAxiom G H l := by
  rintro l (⟨x, rfl⟩ | ⟨x, rfl⟩ | ⟨c, hc, rfl⟩)
  · exact Or.inr (Or.inr (Or.inr ⟨x, Or.inl rfl⟩))
  · exact Or.inr (Or.inr (Or.inr ⟨x, Or.inr rfl⟩))
  · dsimp only [graphIsoCNF] at hc
    have hpair : ∀ u₁ v₁ u₂ v₂ : Fin n,
        clauseToCPLineq [⟨isoVar n u₁ v₁, false⟩, ⟨isoVar n u₂ v₂, false⟩] =
          isoForbidPair n u₁ v₁ u₂ v₂ := fun u₁ v₁ u₂ v₂ =>
      CPLineq.ext (fun x => by
        dsimp only [clauseToCPLineq, isoForbidPair]
        simp only [intSum_cons, intSum_nil, beq_iff_eq]
        by_cases h1 : isoVar n u₁ v₁ = x <;> by_cases h2 : isoVar n u₂ v₂ = x
        · subst h1; simp [h2]
        · subst h1; simp [h2, Ne.symm h2]
        · subst h2; simp [h1, Ne.symm h1]
        · simp [h1, h2, Ne.symm h1, Ne.symm h2])
        (by dsimp only [clauseToCPLineq, isoForbidPair]; simp [intSum_cons, intSum_nil])
    rcases List.mem_append.mp hc with h123 | h4
    · rcases List.mem_append.mp h123 with h12 | h3
      · rcases List.mem_append.mp h12 with h1 | h2
        · obtain ⟨u, _, rfl⟩ := List.mem_map.mp h1
          refine Or.inl ⟨u, Or.inl ?_⟩
          have hn : 0 < n := Nat.lt_of_le_of_lt (Nat.zero_le _) u.isLt
          refine CPLineq.ext (fun x => ?_) ?_
          · dsimp only [clauseToCPLineq, rowSumGe]; simp only [hn, ↓reduceDIte]
            have hmap : ∀ xs : List (Fin n),
                intSum (xs.map fun v => (⟨isoVar n u v, true⟩ : Lit (n * n)))
                  (fun l => if l.var == x then (if l.sign then (1 : Int) else -1) else 0) =
                intSum xs (fun v => if isoVar n u v == x then (1 : Int) else 0) := fun xs => by
              induction xs with
              | nil => simp [intSum_nil]
              | cons v vs ih => simp only [List.map_cons, intSum_cons, ih, ↓reduceIte]
            rw [hmap, intSum_finRange_eq_sum]
            by_cases hb : isoBlock n hn x = u
            · rw [Finset.sum_eq_single (isoCol n hn x)]
              · have heq : isoVar n u (isoCol n hn x) = x := by rw [← hb, isoVar_block_col]
                simp [hb, heq]
              · intro v _ hne
                have hne' : isoVar n u v ≠ x := fun h => hne (by simpa using congrArg (isoCol n hn) h)
                simp [hne']
              · intro h; exact False.elim (h (Finset.mem_univ _))
            · simp only [hb, ↓reduceIte]
              refine Finset.sum_eq_zero fun v _ => ?_
              have hne' : isoVar n u v ≠ x := fun h => hb (by simpa using (congrArg (isoBlock n hn) h).symm)
              simp [hne']
          · dsimp only [clauseToCPLineq, rowSumGe]
            have h0 : intSum ((List.finRange n).map fun v => (⟨isoVar n u v, true⟩ : Lit (n * n)))
                (fun l => if l.sign then (0 : Int) else 1) = 0 := by
              rw [intSum_congr (g := fun _ => (0 : Int)) (fun l hl => by
                obtain ⟨v, _, rfl⟩ := List.mem_map.mp hl; rfl), intSum_const]; omega
            rw [h0]; omega
        · obtain ⟨u, _, hm1⟩ := List.mem_flatMap.mp h2
          obtain ⟨v₁, _, hm2⟩ := List.mem_flatMap.mp hm1
          obtain ⟨v₂, hv₂, rfl⟩ := List.mem_map.mp hm2
          have hne : v₁ ≠ v₂ := of_decide_eq_true (List.mem_filter.mp hv₂).2
          rw [hpair]; exact Or.inr (Or.inr (Or.inl ⟨u, v₁, u, v₂, fun h => hne (h.1.mp rfl), rfl⟩))
      · obtain ⟨u₁, _, hm1⟩ := List.mem_flatMap.mp h3
        obtain ⟨u₂, hu₂, hm2⟩ := List.mem_flatMap.mp hm1
        obtain ⟨v, _, rfl⟩ := List.mem_map.mp hm2
        have hne : u₁ ≠ u₂ := of_decide_eq_true (List.mem_filter.mp hu₂).2
        rw [hpair]; exact Or.inr (Or.inr (Or.inl ⟨u₁, v, u₂, v, fun h => hne (h.1.mpr rfl), rfl⟩))
    · obtain ⟨u₁, _, hm1⟩ := List.mem_flatMap.mp h4
      obtain ⟨u₂, _, hm2⟩ := List.mem_flatMap.mp hm1
      obtain ⟨v₁, _, hm3⟩ := List.mem_flatMap.mp hm2
      obtain ⟨v₂, hv₂, rfl⟩ := List.mem_map.mp hm3
      have hne : G.adj u₁ u₂ ≠ H.adj v₁ v₂ := of_decide_eq_true (List.mem_filter.mp hv₂).2
      rw [hpair]; exact Or.inr (Or.inr (Or.inl ⟨u₁, v₁, u₂, v₂, fun h => hne h.2, rfl⟩))

/-- `0-1` faithfulness of `Iso(G, H)`: a Boolean assignment satisfies all axioms of `Iso(G, H)` iff
`G` and `H` are isomorphic. -/
theorem isoAxioms_sat_iff_iso {n : Nat} (G H : SimpleGraphSpec n) :
    (∃ a : Assignment (n * n), ∀ l, IsIsoAxiom G H l → l.eval a = true) ↔
      Nonempty (GraphIso G H) := by
  constructor
  · rintro ⟨a, ha⟩
    refine (graphIsoCNF_sat_iff_iso G H).mp ⟨a, List.all_eq_true.mpr fun c hc => ?_⟩
    have hsat := ha (clauseToCPLineq c) (graphIsoCNF_subset_iso G H _ (Or.inr (Or.inr ⟨c, hc, rfl⟩)))
    by_cases hev : c.eval a = true
    · exact hev
    · exfalso
      have hfalse : ∀ l ∈ c, l.eval a = false := fun l hl => by
        cases h : l.eval a with
        | false => rfl
        | true => exact False.elim (hev (List.any_eq_true.mpr ⟨l, hl, h⟩))
      rw [CPLineq.eval_eq_true_iff] at hsat
      have hlhs : (clauseToCPLineq c).lhs a + intSum c (fun l => if l.sign then 0 else 1) = 0 := by
        have heq : (clauseToCPLineq c).lhs a =
            intSum c (fun l => if a l.var then (if l.sign then 1 else -1) else 0) := by
          dsimp only [CPLineq.lhs, clauseToCPLineq]
          have hsplit : intSum (List.finRange (n * n))
              (fun i => if a i then intSum c (fun l => if l.var == i then (if l.sign then 1 else -1) else 0) else 0) =
              intSum (List.finRange (n * n)) (fun i =>
                intSum c (fun l => if a i then (if l.var == i then (if l.sign then 1 else -1) else 0) else 0)) :=
            intSum_congr fun i _ => by
              cases a i
              · simp only [Bool.false_eq_true, ↓reduceIte, intSum_const]; omega
              · rfl
          rw [hsplit, intSum_comm]
          refine intSum_congr fun l _ => ?_
          rw [intSum_finRange_eq_sum, Finset.sum_eq_single l.var]
          · simp
          · intro w _ hne
            have hbf : (l.var == w) = false := decide_eq_false (fun h => hne h.symm)
            cases a w <;> simp [hbf]
          · intro h; exact False.elim (h (Finset.mem_univ _))
        rw [heq, ← intSum_add]
        rw [intSum_congr (g := fun _ => (0 : Int)) (fun l hl => by
          have hlf := hfalse l hl
          rcases hv : a l.var with _ | _ <;> rcases hs : l.sign with _ | _ <;>
            simp [Lit.eval, hv, hs] at hlf ⊢), intSum_const]; omega
      have hrhs : (clauseToCPLineq c).rhs = 1 - intSum c (fun l => if l.sign then 0 else 1) := rfl
      omega
  · rintro ⟨e⟩
    let X : Fin n → Fin n → ℚ := fun u v => if e.bij.toFun u = v then 1 else 0
    let a : Assignment (n * n) := fun x =>
      if h : 0 < n then decide (e.bij.toFun (isoBlock n h x) = isoCol n h x) else false
    have hrat : assignToRat a = matToVec X := by
      funext x; dsimp only [assignToRat, matToVec, a, X]; split_ifs <;> simp_all
    refine ⟨a, fun l hl => ?_⟩
    rw [← satRat_assignToRat_iff, hrat]
    have hrow : ∀ u : Fin n, (∑ v : Fin n, X u v) = 1 := fun u => by
      dsimp only [X]; rw [Finset.sum_eq_single (e.bij.toFun u)]
      · simp
      · intro v _ hne; simp [Ne.symm hne]
      · intro h; exact False.elim (h (Finset.mem_univ _))
    have hcol : ∀ v : Fin n, (∑ u : Fin n, X u v) = 1 := fun v => by
      dsimp only [X]; rw [Finset.sum_eq_single (e.bij.invFun v)]
      · simp [e.bij.right_inv]
      · intro u _ hne; simp [show e.bij.toFun u ≠ v from fun h => hne (by rw [← h, e.bij.left_inv])]
      · intro h; exact False.elim (h (Finset.mem_univ _))
    rcases hl with ⟨u, rfl | rfl⟩ | ⟨v, rfl | rfl⟩ | ⟨u₁, v₁, u₂, v₂, hbad, rfl⟩ | ⟨x, rfl | rfl⟩
    · dsimp only [SatRat]; rw [evalRat_rowSumGe, hrow u]; dsimp only [rowSumGe]; norm_num
    · dsimp only [SatRat]; rw [evalRat_rowSumLe, hrow u]; dsimp only [rowSumLe]; norm_num
    · dsimp only [SatRat]; rw [evalRat_colSumGe, hcol v]; dsimp only [colSumGe]; norm_num
    · dsimp only [SatRat]; rw [evalRat_colSumLe, hcol v]; dsimp only [colSumLe]; norm_num
    · dsimp only [SatRat, evalRat, isoForbidPair]
      have hn : 0 < n := Nat.lt_of_le_of_lt (Nat.zero_le _) u₁.isLt
      have h1 : ∀ x : Fin (n * n),
          ((((if x = isoVar n u₁ v₁ then (-1 : Int) else 0) +
             (if x = isoVar n u₂ v₂ then (-1 : Int) else 0)) : Int) : ℚ) * matToVec X x =
          (if x = isoVar n u₁ v₁ then -matToVec X x else 0) +
          (if x = isoVar n u₂ v₂ then -matToVec X x else 0) := fun x => by
        split_ifs <;> push_cast <;> ring
      simp_rw [h1, Finset.sum_add_distrib, Finset.sum_ite_eq']
      simp only [Finset.mem_univ, ↓reduceIte, matToVec, hn, ↓reduceDIte, isoBlock_isoVar,
        isoCol_isoVar]
      dsimp only [X]
      by_cases h1' : e.bij.toFun u₁ = v₁ <;> by_cases h2' : e.bij.toFun u₂ = v₂
      · exfalso; subst h1'; subst h2'
        exact hbad ⟨⟨fun h => congrArg _ h, fun h => e.bij.injective h⟩, e.map_adj u₁ u₂⟩
      · simp [h1', h2']
      · simp [h1', h2']
      · simp [h1', h2']
    · dsimp only [SatRat]; rw [evalRat_boxNonneg]
      dsimp only [boxNonneg, matToVec, X]; split_ifs <;> norm_num
    · dsimp only [SatRat]; rw [evalRat_boxUpper]
      dsimp only [boxUpper, matToVec, X]; split_ifs <;> norm_num

/-- `0-1` faithfulness of `MIso(G, H)`: a Boolean assignment satisfies all axioms of `MIso(G, H)`
iff `G` and `H` are isomorphic. -/
theorem mIsoAxioms_sat_iff_iso {n : Nat} (G H : SimpleGraphSpec n) :
    (∃ a : Assignment (n * n), ∀ l, IsMIsoAxiom G H l → l.eval a = true) ↔
      Nonempty (GraphIso G H) := by
  constructor
  · rintro ⟨a, ha⟩
    have hX : IsFractionalIso G H (vecToMat (assignToRat a)) := by
      rw [isFractionalIso_iff_satRat_mIso, matToVec_vecToMat]
      exact fun l hl => (satRat_assignToRat_iff l a).mpr (ha l hl)
    have hrow_ex : ∀ u : Fin n, ∃ v : Fin n, a (isoVar n u v) = true := fun u => by
      by_contra hnone; push Not at hnone
      have h0 : (∑ v : Fin n, vecToMat (assignToRat a) u v) = 0 :=
        Finset.sum_eq_zero fun v _ => by
          have hf : a (isoVar n u v) = false := by
            cases h : a (isoVar n u v) with | false => rfl | true => exact False.elim (hnone v h)
          simp [vecToMat, assignToRat, hf]
      linarith [hX.2.1 u]
    let f : Fin n → Fin n := fun u => Classical.choose (hrow_ex u)
    have hf : ∀ u : Fin n, a (isoVar n u (f u)) = true := fun u => Classical.choose_spec (hrow_ex u)
    have hf_uniq : ∀ u v : Fin n, a (isoVar n u v) = true ↔ v = f u := fun u v =>
      ⟨fun hv => by
        by_contra hne
        have h1 := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ ({v, f u} : Finset (Fin n)))
          (fun w _ _ => hX.1 u w)
        rw [Finset.sum_pair hne] at h1
        have hv1 : vecToMat (assignToRat a) u v = 1 := by simp [vecToMat, assignToRat, hv]
        have hf1 : vecToMat (assignToRat a) u (f u) = 1 := by simp [vecToMat, assignToRat, hf u]
        linarith [hX.2.1 u],
       fun h => h ▸ hf u⟩
    have hf_inj : Function.Injective f := fun u₁ u₂ heq => by
      by_contra hne
      have h1 := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ ({u₁, u₂} : Finset (Fin n)))
        (fun u _ _ => hX.1 u (f u₁))
      rw [Finset.sum_pair hne] at h1
      have h1' : vecToMat (assignToRat a) u₁ (f u₁) = 1 := by simp [vecToMat, assignToRat, hf u₁]
      have h2' : vecToMat (assignToRat a) u₂ (f u₁) = 1 := by rw [heq]; simp [vecToMat, assignToRat, hf u₂]
      linarith [hX.2.2.1 (f u₁)]
    refine ⟨⟨finBijOfInjective f hf_inj, fun u₁ u₂ => ?_⟩⟩
    have hcomm := hX.2.2.2 u₁ (f u₂)
    have hlhs : (∑ x : Fin n, if G.adj u₁ x = true then vecToMat (assignToRat a) x (f u₂) else 0) =
        if G.adj u₁ u₂ = true then 1 else 0 := by
      rw [Finset.sum_eq_single u₂]
      · simp [vecToMat, assignToRat, hf u₂]
      · intro x _ hne; split_ifs with hadj
        · have hx : a (isoVar n x (f u₂)) = false := by
            cases h : a (isoVar n x (f u₂)) with
            | false => rfl
            | true => exact False.elim (hne (hf_inj ((hf_uniq x (f u₂)).mp h).symm))
          simp [vecToMat, assignToRat, hx]
        · rfl
      · intro h; exact False.elim (h (Finset.mem_univ u₂))
    have hrhs : (∑ y : Fin n, if H.adj (f u₂) y = true then vecToMat (assignToRat a) u₁ y else 0) =
        if H.adj (f u₂) (f u₁) = true then 1 else 0 := by
      rw [Finset.sum_eq_single (f u₁)]
      · simp [vecToMat, assignToRat, hf u₁]
      · intro y _ hne; split_ifs with hadj
        · have hy : a (isoVar n u₁ y) = false := by
            cases h : a (isoVar n u₁ y) with
            | false => rfl
            | true => exact False.elim (hne ((hf_uniq u₁ y).mp h))
          simp [vecToMat, assignToRat, hy]
        · rfl
      · intro h; exact False.elim (h (Finset.mem_univ _))
    rw [hlhs, hrhs, H.symm] at hcomm
    change G.adj u₁ u₂ = H.adj (f u₁) (f u₂)
    cases hg : G.adj u₁ u₂ <;> cases hh : H.adj (f u₁) (f u₂) <;> simp [hg, hh] at hcomm ⊢
  · rintro ⟨e⟩
    let X : Fin n → Fin n → ℚ := fun u v => if e.bij.toFun u = v then 1 else 0
    let a : Assignment (n * n) := fun x =>
      if h : 0 < n then decide (e.bij.toFun (isoBlock n h x) = isoCol n h x) else false
    have hrat : assignToRat a = matToVec X := by
      funext x; dsimp only [assignToRat, matToVec, a, X]; split_ifs <;> simp_all
    have hX : IsFractionalIso G H X :=
      ⟨fun u v => by dsimp only [X]; split_ifs <;> norm_num,
       fun u => by
         dsimp only [X]; rw [Finset.sum_eq_single (e.bij.toFun u)]
         · simp
         · intro v _ hne; simp [Ne.symm hne]
         · intro h; exact False.elim (h (Finset.mem_univ _)),
       fun v => by
         dsimp only [X]; rw [Finset.sum_eq_single (e.bij.invFun v)]
         · simp [e.bij.right_inv]
         · intro u _ hne; simp [show e.bij.toFun u ≠ v from fun h => hne (by rw [← h, e.bij.left_inv])]
         · intro h; exact False.elim (h (Finset.mem_univ _)),
       fun i j => by
         dsimp only [X]
         rw [Finset.sum_eq_single (e.bij.invFun j), Finset.sum_eq_single (e.bij.toFun i)]
         · simp only [e.bij.right_inv, ↓reduceIte]
           have hadj := e.map_adj i (e.bij.invFun j)
           rw [e.bij.right_inv, H.symm] at hadj; rw [hadj]
         · intro b _ hne; simp [hne.symm]
         · intro h; exact False.elim (h (Finset.mem_univ _))
         · intro u _ hne; simp [show e.bij.toFun u ≠ j from fun h => hne (by rw [← h, e.bij.left_inv])]
         · intro h; exact False.elim (h (Finset.mem_univ _))⟩
    refine ⟨a, fun l hl => ?_⟩
    rw [← satRat_assignToRat_iff, hrat]
    exact (isFractionalIso_iff_satRat_mIso G H X).mp hX l hl

/-! ## Section 3: Bidirectional Simulations (`Lemma 9` & Repaired Connectedness-Free `Lemma 10`) -/

/-- Sorted list of non-neighbors of vertex `u` in `G` (always contains `u` itself). -/
def nonNbrs {n : Nat} (G : SimpleGraphSpec n) (u : Fin n) : List (Fin n) :=
  (List.finRange n).filter fun v => !G.adj u v

/-- Membership characterization for `nonNbrs G u`. -/
@[simp] theorem mem_nonNbrs_iff {n : Nat} (G : SimpleGraphSpec n) (u v : Fin n) :
    v ∈ nonNbrs G u ↔ G.adj u v = false := by
  dsimp only [nonNbrs]; rw [List.mem_filter]; simp [List.mem_finRange]

/-- `nonNbrs G u` has no duplicates. -/
theorem nodup_nonNbrs {n : Nat} (G : SimpleGraphSpec n) (u : Fin n) : (nonNbrs G u).Nodup :=
  (List.nodup_finRange n).filter _

/-- Every vertex `u` belongs to its own non-neighbor list `nonNbrs G u`. -/
theorem self_mem_nonNbrs {n : Nat} (G : SimpleGraphSpec n) (u : Fin n) : u ∈ nonNbrs G u :=
  (mem_nonNbrs_iff G u u).mpr (G.irrefl u)

/-- `0 < (nonNbrs G u).length` unconditionally for every simple graph (connected or not). -/
theorem nonNbrs_length_pos {n : Nat} (G : SimpleGraphSpec n) (u : Fin n) :
    0 < (nonNbrs G u).length :=
  List.length_pos_of_mem (self_mem_nonNbrs G u)

/-- Helper: sum of a `0/1` indicator over a nodup list `xs`. -/
private theorem list_sum_ite_eq {α : Type*} [DecidableEq α] (xs : List α) (hnd : xs.Nodup)
    (a : α) (c : Int) :
    (xs.map fun y => if a = y then c else 0).sum = if a ∈ xs then c else 0 := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
      obtain ⟨hx, hnd'⟩ := List.nodup_cons.mp hnd
      rw [List.map_cons, List.sum_cons, ih hnd']
      by_cases hax : a = x
      · subst hax; simp [hx]
      · simp [hax]

/-- Helper: coefficient sum of scaled row box axioms `k * (x_{u, w} ≥ 0)` over nodup `ws`. -/
private theorem sum_boxRow_coeffs {n : Nat} (hn : 0 < n) (ws : List (Fin n)) (hnd : ws.Nodup)
    (u : Fin n) (k : Nat) (x : Fin (n * n)) :
    (ws.map ((fun t : Nat × CPLineq (n * n) => (t.1 : Int) * t.2.coeffs x) ∘
        fun w => (k, boxNonneg (n * n) (isoVar n u w)))).sum =
      if isoBlock n hn x = u ∧ isoCol n hn x ∈ ws then (k : Int) else 0 := by
  have h1 : (ws.map ((fun t : Nat × CPLineq (n * n) => (t.1 : Int) * t.2.coeffs x) ∘
      fun w => (k, boxNonneg (n * n) (isoVar n u w)))) =
      ws.map fun w => if x = isoVar n u w then (k : Int) else 0 :=
    List.map_congr_left fun w _ => by dsimp only [Function.comp, boxNonneg]; simp [beq_iff_eq]
  rw [h1]
  by_cases hb : isoBlock n hn x = u
  · have h2 : (ws.map fun w => if x = isoVar n u w then (k : Int) else 0) =
        ws.map fun w => if isoCol n hn x = w then (k : Int) else 0 :=
      List.map_congr_left fun w _ => by
        have : x = isoVar n u w ↔ isoCol n hn x = w :=
          ⟨fun hx => by rw [hx, isoCol_isoVar], fun hc => by rw [← hb, ← hc, isoVar_block_col]⟩
        simp [this]
    rw [h2, list_sum_ite_eq ws hnd (isoCol n hn x) (k : Int)]; simp [hb]
  · simp only [hb, false_and, ↓reduceIte]
    have h0 : ∀ w ∈ ws, (if x = isoVar n u w then (k : Int) else 0) = 0 := fun w _ =>
      by simp [show x ≠ isoVar n u w from fun hx => hb (by rw [hx, isoBlock_isoVar])]
    rw [List.map_congr_left h0]
    induction ws with | nil => rfl | cons _ _ _ => simp

/-- Helper: coefficient sum of scaled column box axioms `k * (x_{a, v} ≥ 0)` over nodup `as`. -/
private theorem sum_boxCol_coeffs {n : Nat} (hn : 0 < n) (as : List (Fin n)) (hnd : as.Nodup)
    (v : Fin n) (k : Nat) (x : Fin (n * n)) :
    (as.map ((fun t : Nat × CPLineq (n * n) => (t.1 : Int) * t.2.coeffs x) ∘
        fun a => (k, boxNonneg (n * n) (isoVar n a v)))).sum =
      if isoCol n hn x = v ∧ isoBlock n hn x ∈ as then (k : Int) else 0 := by
  have h1 : (as.map ((fun t : Nat × CPLineq (n * n) => (t.1 : Int) * t.2.coeffs x) ∘
      fun a => (k, boxNonneg (n * n) (isoVar n a v)))) =
      as.map fun a => if x = isoVar n a v then (k : Int) else 0 :=
    List.map_congr_left fun a _ => by dsimp only [Function.comp, boxNonneg]; simp [beq_iff_eq]
  rw [h1]
  by_cases hc : isoCol n hn x = v
  · have h2 : (as.map fun a => if x = isoVar n a v then (k : Int) else 0) =
        as.map fun a => if isoBlock n hn x = a then (k : Int) else 0 :=
      List.map_congr_left fun a _ => by
        have : x = isoVar n a v ↔ isoBlock n hn x = a :=
          ⟨fun hx => by rw [hx, isoBlock_isoVar], fun hb => by rw [← hb, ← hc, isoVar_block_col]⟩
        simp [this]
    rw [h2, list_sum_ite_eq as hnd (isoBlock n hn x) (k : Int)]; simp [hc]
  · simp only [hc, false_and, ↓reduceIte]
    have h0 : ∀ a ∈ as, (if x = isoVar n a v then (k : Int) else 0) = 0 := fun a _ =>
      by simp [show x ≠ isoVar n a v from fun hx => hc (by rw [hx, isoCol_isoVar])]
    rw [List.map_congr_left h0]
    induction as with | nil => rfl | cons _ _ _ => simp

/-- Helper: RHS sum of any scaled list of `boxNonneg` axioms is `0`. -/
private theorem sum_boxNonneg_rhs {m : Nat} {α : Type*} (xs : List α) (k : Nat) (f : α → Fin m) :
    (xs.map ((fun t : Nat × CPLineq m => (t.1 : Int) * t.2.rhs) ∘
        fun a => (k, boxNonneg m (f a)))).sum = 0 := by
  induction xs with
  | nil => rfl
  | cons _ _ ih => rw [List.map_cons, List.sum_cons, ih]; simp [Function.comp, boxNonneg]

/-- **TW '23 `Lemma 9` (`tw23_lemma9_iso_from_mIso`):** Every inequality `l ∈ Iso(G, H)` has a
polynomial-size Cutting Planes derivation from `MIso(G, H)` of **rank `0`** and **cutwidth `0`**
(using zero Gomory–Chvátal rounding cuts, `size ≤ 2 * n + 3`). -/
theorem tw23_lemma9_iso_from_mIso {n : Nat} (G H : SimpleGraphSpec n) (l : CPLineq (n * n))
    (hl : IsIsoAxiom G H l) :
    ∃ d : GeneralCPDeriv (IsMIsoAxiom G H) l, d.rank = 0 ∧ d.cutwidth = 0 ∧ d.size ≤ 2 * n + 3 := by
  rcases hl with ⟨u, rfl | rfl⟩ | ⟨v, rfl | rfl⟩ | ⟨u₁, v₁, u₂, v₂, hbad, rfl⟩ | ⟨x, rfl | rfl⟩
  · exact ⟨.ofAxiom (Or.inl ⟨u, Or.inl rfl⟩), rfl, rfl,
      by dsimp [GeneralCPDeriv.size, GeneralCPDeriv.ofAxiom]; omega⟩
  · exact ⟨.ofAxiom (Or.inl ⟨u, Or.inr rfl⟩), rfl, rfl,
      by dsimp [GeneralCPDeriv.size, GeneralCPDeriv.ofAxiom]; omega⟩
  · exact ⟨.ofAxiom (Or.inr (Or.inl ⟨v, Or.inl rfl⟩)), rfl, rfl,
      by dsimp [GeneralCPDeriv.size, GeneralCPDeriv.ofAxiom]; omega⟩
  · exact ⟨.ofAxiom (Or.inr (Or.inl ⟨v, Or.inr rfl⟩)), rfl, rfl,
      by dsimp [GeneralCPDeriv.size, GeneralCPDeriv.ofAxiom]; omega⟩
  · have hn : 0 < n := Nat.lt_of_le_of_lt (Nat.zero_le _) u₁.isLt
    have hx_iff : ∀ (u v : Fin n) (x : Fin (n * n)),
        x = isoVar n u v ↔ isoBlock n hn x = u ∧ isoCol n hn x = v := fun u v x =>
      ⟨fun hx => by rw [hx]; simp, fun ⟨h1, h2⟩ => by rw [← h1, ← h2, isoVar_block_col]⟩
    by_cases hu : u₁ = u₂
    · subst hu
      have hv : v₁ ≠ v₂ := fun h => hbad ⟨by subst h; exact ⟨fun _ => rfl, fun _ => rfl⟩,
        by subst h; rw [G.irrefl, H.irrefl]⟩
      let others := (List.finRange n).filter fun w => decide (w ≠ v₁ ∧ w ≠ v₂)
      let xs : List (Nat × CPLineq (n * n)) :=
        (1, rowSumLe n u₁) :: others.map fun w => (1, boxNonneg (n * n) (isoVar n u₁ w))
      have hax : ∀ t ∈ xs, IsMIsoAxiom G H t.2 := fun t ht =>
        (List.mem_cons.mp ht).elim (fun h => h ▸ Or.inl ⟨u₁, Or.inr rfl⟩) (fun h => by
          obtain ⟨w, _, rfl⟩ := List.mem_map.mp h
          exact Or.inr (Or.inr (Or.inr ⟨isoVar n u₁ w, Or.inl rfl⟩)))
      have heq : linCombList xs = isoForbidPair n u₁ v₁ u₁ v₂ := by
        refine CPLineq.ext (fun x => ?_) ?_
        · rw [linCombList_coeffs]; dsimp only [xs]
          rw [List.map_cons, List.sum_cons, List.map_map,
            sum_boxRow_coeffs hn others ((List.nodup_finRange n).filter _) u₁ 1 x]
          dsimp only [rowSumLe, isoForbidPair]; simp only [hn, ↓reduceDIte, hx_iff]
          by_cases hb : isoBlock n hn x = u₁ <;> by_cases h1 : isoCol n hn x = v₁ <;>
          by_cases h2 : isoCol n hn x = v₂
          all_goals try (exfalso; exact hv (h1.symm.trans h2))
          all_goals simp [others, hb, h1, h2, hv, Ne.symm hv, List.mem_filter, List.mem_finRange]
        · rw [linCombList_rhs]; dsimp only [xs]
          rw [List.map_cons, List.sum_cons, List.map_map, sum_boxNonneg_rhs]; rfl
      have hm := GeneralCPDeriv.ofAxiomLinComb_metrics xs hax
      have hsz : xs.length + 1 ≤ 2 * n + 3 := by
        dsimp only [xs]; rw [List.length_cons, List.length_map]
        have hfilt : others.length ≤ n := Nat.le_trans (List.length_filter_le _ _) (by simp)
        omega
      exact ⟨(GeneralCPDeriv.ofAxiomLinComb xs hax).cast heq, hm.1, hm.2.1, Nat.le_trans hm.2.2.le hsz⟩
    · by_cases hv : v₁ = v₂
      · subst hv
        let others := (List.finRange n).filter fun u => decide (u ≠ u₁ ∧ u ≠ u₂)
        let xs : List (Nat × CPLineq (n * n)) :=
          (1, colSumLe n v₁) :: others.map fun u => (1, boxNonneg (n * n) (isoVar n u v₁))
        have hax : ∀ t ∈ xs, IsMIsoAxiom G H t.2 := fun t ht =>
          (List.mem_cons.mp ht).elim (fun h => h ▸ Or.inr (Or.inl ⟨v₁, Or.inr rfl⟩)) (fun h => by
            obtain ⟨u, _, rfl⟩ := List.mem_map.mp h
            exact Or.inr (Or.inr (Or.inr ⟨isoVar n u v₁, Or.inl rfl⟩)))
        have heq : linCombList xs = isoForbidPair n u₁ v₁ u₂ v₁ := by
          refine CPLineq.ext (fun x => ?_) ?_
          · rw [linCombList_coeffs]; dsimp only [xs]
            rw [List.map_cons, List.sum_cons, List.map_map,
              sum_boxCol_coeffs hn others ((List.nodup_finRange n).filter _) v₁ 1 x]
            dsimp only [colSumLe, isoForbidPair]; simp only [hn, ↓reduceDIte, hx_iff]
            by_cases hc : isoCol n hn x = v₁ <;> by_cases h1 : isoBlock n hn x = u₁ <;>
            by_cases h2 : isoBlock n hn x = u₂
            all_goals try (exfalso; exact hu (h1.symm.trans h2))
            all_goals simp [others, hc, h1, h2, hu, Ne.symm hu, List.mem_filter, List.mem_finRange]
          · rw [linCombList_rhs]; dsimp only [xs]
            rw [List.map_cons, List.sum_cons, List.map_map, sum_boxNonneg_rhs]; rfl
        have hm := GeneralCPDeriv.ofAxiomLinComb_metrics xs hax
        have hsz : xs.length + 1 ≤ 2 * n + 3 := by
          dsimp only [xs]; rw [List.length_cons, List.length_map]
          have hfilt : others.length ≤ n := Nat.le_trans (List.length_filter_le _ _) (by simp)
          omega
        exact ⟨(GeneralCPDeriv.ofAxiomLinComb xs hax).cast heq, hm.1, hm.2.1, Nat.le_trans hm.2.2.le hsz⟩
      · have hadj_ne : G.adj u₁ u₂ ≠ H.adj v₁ v₂ := fun he =>
          hbad ⟨⟨fun h => False.elim (hu h), fun h => False.elim (hv h)⟩, he⟩
        cases hg : G.adj u₁ u₂ with
        | true =>
            have hh : H.adj v₁ v₂ = false := by cases h : H.adj v₁ v₂ <;> simp [hg, h] at hadj_ne ⊢
            let l1 := (nbrs G u₂).filter fun a => decide (a ≠ u₁)
            let l2 := (nonNbrs H v₁).filter fun b => decide (b ≠ v₂)
            let xs : List (Nat × CPLineq (n * n)) :=
              (1, mIsoCommLe G H u₂ v₁) :: (1, rowSumLe n u₂) ::
              (l1.map fun a => (1, boxNonneg (n * n) (isoVar n a v₁))) ++
              (l2.map fun b => (1, boxNonneg (n * n) (isoVar n u₂ b)))
            have hax : ∀ t ∈ xs, IsMIsoAxiom G H t.2 := fun t ht => by
              rcases List.mem_cons.mp ht with rfl | ht1
              · exact Or.inr (Or.inr (Or.inl ⟨u₂, v₁, Or.inr rfl⟩))
              · rcases List.mem_cons.mp ht1 with rfl | ht2
                · exact Or.inl ⟨u₂, Or.inr rfl⟩
                · rcases List.mem_append.mp ht2 with hA | hB
                  · obtain ⟨a, _, rfl⟩ := List.mem_map.mp hA
                    exact Or.inr (Or.inr (Or.inr ⟨isoVar n a v₁, Or.inl rfl⟩))
                  · obtain ⟨b, _, rfl⟩ := List.mem_map.mp hB
                    exact Or.inr (Or.inr (Or.inr ⟨isoVar n u₂ b, Or.inl rfl⟩))
            have heq : linCombList xs = isoForbidPair n u₁ v₁ u₂ v₂ := by
              refine CPLineq.ext (fun x => ?_) ?_
              · rw [linCombList_coeffs]; dsimp only [xs]
                simp only [List.map_cons, List.sum_cons, List.map_append, List.sum_append, List.map_map]
                rw [sum_boxCol_coeffs hn l1 ((nodup_nbrs G u₂).filter _) v₁ 1 x,
                    sum_boxRow_coeffs hn l2 ((nodup_nonNbrs H v₁).filter _) u₂ 1 x]
                dsimp only [mIsoCommLe, rowSumLe, isoForbidPair]
                simp only [hn, ↓reduceDIte, hx_iff, l1, l2, List.mem_filter, mem_nbrs_iff,
                  mem_nonNbrs_iff, decide_eq_true_eq]
                have hg' : G.adj u₂ u₁ = true := by rw [G.symm]; exact hg
                by_cases hb1 : isoBlock n hn x = u₁ <;> by_cases hb2 : isoBlock n hn x = u₂ <;>
                by_cases hc1 : isoCol n hn x = v₁ <;> by_cases hc2 : isoCol n hn x = v₂
                all_goals try (exfalso; exact hu (hb1.symm.trans hb2))
                all_goals try (exfalso; exact hv (hc1.symm.trans hc2))
                all_goals
                  cases hga : G.adj u₂ (isoBlock n hn x) <;>
                  cases hha : H.adj v₁ (isoCol n hn x) <;>
                  simp_all [G.irrefl, H.irrefl]
              · rw [linCombList_rhs]; dsimp only [xs]
                simp only [List.map_cons, List.sum_cons, List.map_append, List.sum_append,
                  List.map_map, sum_boxNonneg_rhs]
                rfl
            have hm := GeneralCPDeriv.ofAxiomLinComb_metrics xs hax
            have hsz : xs.length + 1 ≤ 2 * n + 3 := by
              dsimp only [xs]; simp only [List.length_cons, List.length_append, List.length_map]
              have h1 : l1.length ≤ n := Nat.le_trans (List.length_filter_le _ _)
                (Nat.le_trans (List.length_filter_le _ _) (by simp))
              have h2 : l2.length ≤ n := Nat.le_trans (List.length_filter_le _ _)
                (Nat.le_trans (List.length_filter_le _ _) (by simp))
              omega
            exact ⟨(GeneralCPDeriv.ofAxiomLinComb xs hax).cast heq, hm.1, hm.2.1, Nat.le_trans hm.2.2.le hsz⟩
        | false =>
            have hh : H.adj v₁ v₂ = true := by cases h : H.adj v₁ v₂ <;> simp [hg, h] at hadj_ne ⊢
            let l1 := (nbrs H v₂).filter fun b => decide (b ≠ v₁)
            let l2 := (nonNbrs G u₁).filter fun a => decide (a ≠ u₂)
            let xs : List (Nat × CPLineq (n * n)) :=
              (1, mIsoCommGe G H u₁ v₂) :: (1, colSumLe n v₂) ::
              (l1.map fun b => (1, boxNonneg (n * n) (isoVar n u₁ b))) ++
              (l2.map fun a => (1, boxNonneg (n * n) (isoVar n a v₂)))
            have hax : ∀ t ∈ xs, IsMIsoAxiom G H t.2 := fun t ht => by
              rcases List.mem_cons.mp ht with rfl | ht1
              · exact Or.inr (Or.inr (Or.inl ⟨u₁, v₂, Or.inl rfl⟩))
              · rcases List.mem_cons.mp ht1 with rfl | ht2
                · exact Or.inr (Or.inl ⟨v₂, Or.inr rfl⟩)
                · rcases List.mem_append.mp ht2 with hA | hB
                  · obtain ⟨b, _, rfl⟩ := List.mem_map.mp hA
                    exact Or.inr (Or.inr (Or.inr ⟨isoVar n u₁ b, Or.inl rfl⟩))
                  · obtain ⟨a, _, rfl⟩ := List.mem_map.mp hB
                    exact Or.inr (Or.inr (Or.inr ⟨isoVar n a v₂, Or.inl rfl⟩))
            have heq : linCombList xs = isoForbidPair n u₁ v₁ u₂ v₂ := by
              refine CPLineq.ext (fun x => ?_) ?_
              · rw [linCombList_coeffs]; dsimp only [xs]
                simp only [List.map_cons, List.sum_cons, List.map_append, List.sum_append, List.map_map]
                rw [sum_boxRow_coeffs hn l1 ((nodup_nbrs H v₂).filter _) u₁ 1 x,
                    sum_boxCol_coeffs hn l2 ((nodup_nonNbrs G u₁).filter _) v₂ 1 x]
                dsimp only [mIsoCommGe, colSumLe, isoForbidPair]
                simp only [hn, ↓reduceDIte, hx_iff, l1, l2, List.mem_filter, mem_nbrs_iff,
                  mem_nonNbrs_iff, decide_eq_true_eq]
                have hh' : H.adj v₂ v₁ = true := by rw [H.symm]; exact hh
                by_cases hb1 : isoBlock n hn x = u₁ <;> by_cases hb2 : isoBlock n hn x = u₂ <;>
                by_cases hc1 : isoCol n hn x = v₁ <;> by_cases hc2 : isoCol n hn x = v₂
                all_goals try (exfalso; exact hu (hb1.symm.trans hb2))
                all_goals try (exfalso; exact hv (hc1.symm.trans hc2))
                all_goals
                  cases hga : G.adj u₁ (isoBlock n hn x) <;>
                  cases hha : H.adj v₂ (isoCol n hn x) <;>
                  simp_all [G.irrefl, H.irrefl]
              · rw [linCombList_rhs]; dsimp only [xs]
                simp only [List.map_cons, List.sum_cons, List.map_append, List.sum_append,
                  List.map_map, sum_boxNonneg_rhs]
                rfl
            have hm := GeneralCPDeriv.ofAxiomLinComb_metrics xs hax
            have hsz : xs.length + 1 ≤ 2 * n + 3 := by
              dsimp only [xs]; simp only [List.length_cons, List.length_append, List.length_map]
              have h1 : l1.length ≤ n := Nat.le_trans (List.length_filter_le _ _)
                (Nat.le_trans (List.length_filter_le _ _) (by simp))
              have h2 : l2.length ≤ n := Nat.le_trans (List.length_filter_le _ _)
                (Nat.le_trans (List.length_filter_le _ _) (by simp))
              omega
            exact ⟨(GeneralCPDeriv.ofAxiomLinComb xs hax).cast heq, hm.1, hm.2.1, Nat.le_trans hm.2.2.le hsz⟩
  · exact ⟨.ofAxiom (Or.inr (Or.inr (Or.inr ⟨x, Or.inl rfl⟩))), rfl, rfl,
      by dsimp [GeneralCPDeriv.size, GeneralCPDeriv.ofAxiom]; omega⟩
  · exact ⟨.ofAxiom (Or.inr (Or.inr (Or.inr ⟨x, Or.inr rfl⟩))), rfl, rfl,
      by dsimp [GeneralCPDeriv.size, GeneralCPDeriv.ofAxiom]; omega⟩

/-- Corollary of `Lemma 9`: any `GeneralCPProof (IsIsoAxiom G H)` transfers to
`GeneralCPProof (IsMIsoAxiom G H)` preserving both rank and cutwidth identically. -/
theorem isoRefutation_to_mIsoRefutation {n : Nat} {G H : SimpleGraphSpec n}
    (π : GeneralCPProof (IsIsoAxiom G H)) :
    ∃ π' : GeneralCPProof (IsMIsoAxiom G H), π'.rank ≤ π.rank ∧ π'.cutwidth ≤ π.cutwidth := by
  have hsub : ∀ l, IsIsoAxiom G H l →
      ∃ d : GeneralCPDeriv (IsMIsoAxiom G H) l, d.rank ≤ 0 ∧ d.cutwidth ≤ 0 := fun l hl => by
    obtain ⟨d, hr, hw, _⟩ := tw23_lemma9_iso_from_mIso G H l hl
    exact ⟨d, by omega, by omega⟩
  obtain ⟨π', hr, hw⟩ := GeneralCPProof.compose hsub π
  exact ⟨π', by omega, by simpa using hw⟩

/-- Any `CPProof (graphIsoCNF G H)` transfers directly to `GeneralCPProof (IsMIsoAxiom G H)`
without increasing cutwidth. -/
theorem graphIsoCNF_cpProof_to_mIsoRefutation {n : Nat} {G H : SimpleGraphSpec n}
    (π : CPProof (graphIsoCNF G H)) :
    ∃ π' : GeneralCPProof (IsMIsoAxiom G H), π'.cutwidth ≤ cpProofCutwidth π := by
  have hsub : ∀ l, IsCNFAxiom (graphIsoCNF G H) l →
      ∃ d : GeneralCPDeriv (IsMIsoAxiom G H) l, d.rank ≤ 0 ∧ d.cutwidth ≤ 0 := fun l hl => by
    obtain ⟨d, hr, hw, _⟩ := tw23_lemma9_iso_from_mIso G H l (graphIsoCNF_subset_iso G H l hl)
    exact ⟨d, by omega, by omega⟩
  obtain ⟨π', _, hw⟩ := GeneralCPProof.compose hsub (cpProofToGeneral π)
  exact ⟨π', by simpa [cpProofCutwidth] using hw⟩

/-- Helper inequality for Step 1 of `Lemma 10`: `-x_{a, j} - ∑_{b ∈ N_H(j)} x_{i, b} ≥ -1`. -/
private def lemma10Step1Ineq {n : Nat} (H : SimpleGraphSpec n) (i j a : Fin n) :
    CPLineq (n * n) where
  coeffs := fun x =>
    if h : 0 < n then
      (if x = isoVar n a j then (-1 : Int) else 0) +
      (if isoBlock n h x = i ∧ H.adj j (isoCol n h x) = true then (-1 : Int) else 0)
    else 0
  rhs := -1

/-- Helper: Step 1 of repaired `Lemma 10` (`|N_H(j)| ≥ 1`) derives `lemma10Step1Ineq H i j a` from
`Iso(G, H)` at rank `≤ 1` and cutwidth `≤ 2 * d`. -/
private theorem lemma10_step1 {n d : Nat} {G H : SimpleGraphSpec n}
    (hdegH : HasMaxDeg H d) {i j a : Fin n} (ha : G.adj i a = false)
    (hq : 0 < (nbrs H j).length) :
    ∃ deriv : GeneralCPDeriv (IsIsoAxiom G H) (lemma10Step1Ineq H i j a),
      deriv.rank ≤ 1 ∧ deriv.cutwidth ≤ 2 * d := by
  have hn : 0 < n := Nat.lt_of_le_of_lt (Nat.zero_le _) i.isLt
  let q := (nbrs H j).length
  let axs : List (Nat × CPLineq (n * n)) :=
    ((nbrs H j).map fun b => (1, isoForbidPair n a j i b)) ++
    [(q - 1, rowSumLe n i)] ++
    ((nonNbrs H j).map fun b => (q - 1, boxNonneg (n * n) (isoVar n i b)))
  have hax : ∀ t ∈ axs, IsIsoAxiom G H t.2 := fun t ht => by
    rcases List.mem_append.mp ht with h12 | h3
    · rcases List.mem_append.mp h12 with h1 | h2
      · obtain ⟨b, hb, rfl⟩ := List.mem_map.mp h1
        have hjb : H.adj j b = true := (mem_nbrs_iff H j b).mp hb
        refine Or.inr (Or.inr (Or.inl ⟨a, j, i, b, fun ⟨heq, hadj⟩ => ?_, rfl⟩))
        by_cases hai : a = i
        · have hjb_eq : j = b := heq.mp hai; subst hjb_eq; rw [H.irrefl] at hjb; cases hjb
        · rw [G.symm] at hadj; rw [ha, hjb] at hadj; cases hadj
      · rw [List.mem_singleton.mp h2]; exact Or.inl ⟨i, Or.inr rfl⟩
    · obtain ⟨b, _, rfl⟩ := List.mem_map.mp h3
      exact Or.inr (Or.inr (Or.inr ⟨isoVar n i b, Or.inl rfl⟩))
  have hcoeff : ∀ x : Fin (n * n), (linCombList axs).coeffs x =
      (q : Int) * (lemma10Step1Ineq H i j a).coeffs x := fun x => by
    rw [linCombList_coeffs]; dsimp only [axs]
    simp only [List.map_append, List.sum_append, List.map_cons, List.map_nil, List.sum_cons,
      List.sum_nil, List.map_map, add_zero]
    rw [sum_boxRow_coeffs hn (nonNbrs H j) (nodup_nonNbrs H j) i (q - 1) x]
    have hp1 : ((nbrs H j).map ((fun t : Nat × CPLineq (n * n) => (t.1 : Int) * t.2.coeffs x) ∘
        fun b => (1, isoForbidPair n a j i b))).sum =
        (if x = isoVar n a j then -(q : Int) else 0) +
        (if isoBlock n hn x = i ∧ H.adj j (isoCol n hn x) = true then (-1 : Int) else 0) := by
      have hsplit : ((nbrs H j).map ((fun t : Nat × CPLineq (n * n) => (t.1 : Int) * t.2.coeffs x) ∘
          fun b => (1, isoForbidPair n a j i b))).sum =
          ((nbrs H j).map fun _ => if x = isoVar n a j then (-1 : Int) else 0).sum +
          ((nbrs H j).map fun b => if x = isoVar n i b then (-1 : Int) else 0).sum := by
        induction (nbrs H j) with
        | nil => simp
        | cons _ _ ih =>
            rw [List.map_cons, List.sum_cons, List.map_cons, List.sum_cons,
              List.map_cons, List.sum_cons, ih]
            dsimp only [Function.comp, isoForbidPair]; omega
      rw [hsplit]
      have hconst : ((nbrs H j).map fun _ => if x = isoVar n a j then (-1 : Int) else 0).sum =
          if x = isoVar n a j then -(q : Int) else 0 := by
        dsimp only [q]
        induction (nbrs H j) with
        | nil => simp
        | cons _ _ ih => simp only [List.map_cons, List.sum_cons, List.length_cons, ih]; split_ifs <;> omega
      rw [hconst]; congr 1
      by_cases hb : isoBlock n hn x = i
      · have h2 : ((nbrs H j).map fun b => if x = isoVar n i b then (-1 : Int) else 0) =
            (nbrs H j).map fun b => if isoCol n hn x = b then (-1 : Int) else 0 :=
          List.map_congr_left fun b _ => by
            have : x = isoVar n i b ↔ isoCol n hn x = b :=
              ⟨fun hx => by rw [hx, isoCol_isoVar], fun hc => by rw [← hb, ← hc, isoVar_block_col]⟩
            simp [this]
        rw [h2, list_sum_ite_eq (nbrs H j) (nodup_nbrs H j) (isoCol n hn x) (-1)]
        simp [hb, mem_nbrs_iff]
      · simp only [hb, false_and, ↓reduceIte]
        have h0 : ∀ b ∈ nbrs H j, (if x = isoVar n i b then (-1 : Int) else 0) = 0 := fun b _ =>
          by simp [show x ≠ isoVar n i b from fun hx => hb (by rw [hx, isoBlock_isoVar])]
        rw [List.map_congr_left h0]
        induction (nbrs H j) with | nil => rfl | cons _ _ _ => simp
    rw [hp1]
    dsimp only [rowSumLe, lemma10Step1Ineq]
    simp only [hn, ↓reduceDIte, mem_nonNbrs_iff]
    by_cases hx : x = isoVar n a j <;> by_cases hb : isoBlock n hn x = i <;>
    cases hh : H.adj j (isoCol n hn x) <;> simp_all <;> omega
  have hrhs : (linCombList axs).rhs = 1 - 2 * (q : Int) := by
    rw [linCombList_rhs]; dsimp only [axs]
    simp only [List.map_append, List.sum_append, List.map_cons, List.map_nil, List.sum_cons,
      List.sum_nil, List.map_map, add_zero, sum_boxNonneg_rhs]
    have h1 : ((nbrs H j).map ((fun t : Nat × CPLineq (n * n) => (t.1 : Int) * t.2.rhs) ∘
        fun b => (1, isoForbidPair n a j i b))).sum = -(q : Int) := by
      dsimp only [q]
      induction (nbrs H j) with
      | nil => simp
      | cons _ _ ih =>
          rw [List.map_cons, List.sum_cons, List.length_cons, ih]; simp [isoForbidPair]
    rw [h1]; dsimp only [rowSumLe]; omega
  have hdiv_eq : (linCombList axs).div q = lemma10Step1Ineq H i j a :=
    CPLineq.ext (fun x => by
      dsimp only [CPLineq.div]
      rw [hcoeff x, Int.mul_ediv_cancel_left _ (Int.natCast_ne_zero.mpr (Nat.ne_of_gt hq))])
      (by dsimp only [CPLineq.div, lemma10Step1Ineq]; rw [hrhs]
          exact ((eq_ceilDiv_iff (b := 1 - 2 * (q : Int)) (k := -1) hq).mpr
            ⟨by omega, by omega⟩).symm)
  have hwidth : lineqWidth (lemma10Step1Ineq H i j a) ≤ 2 * d := by
    have hsub : lineqSupport (lemma10Step1Ineq H i j a) ⊆
        insert (isoVar n a j) ((nbrs H j).map (isoVar n i)).toFinset := by
      intro x hx
      have hne := (Finset.mem_filter.mp hx).2
      dsimp only [lemma10Step1Ineq] at hne; simp only [hn, ↓reduceDIte] at hne
      rw [Finset.mem_insert, List.mem_toFinset, List.mem_map]
      by_cases h1 : x = isoVar n a j
      · exact Or.inl h1
      · refine Or.inr ⟨isoCol n hn x, ?_, ?_⟩
        · by_contra hnot
          have hh : H.adj j (isoCol n hn x) = false := by
            cases h : H.adj j (isoCol n hn x) with
            | false => rfl | true => exact False.elim (hnot ((mem_nbrs_iff H j _).mpr h))
          simp [h1, hh] at hne
        · have hb : isoBlock n hn x = i := by by_contra hnb; simp [h1, hnb] at hne
          rw [← hb, isoVar_block_col]
    have hc1 := Finset.card_le_card hsub
    have hc2 := Finset.card_insert_le (isoVar n a j) ((nbrs H j).map (isoVar n i)).toFinset
    have hc3 : ((nbrs H j).map (isoVar n i)).toFinset.card ≤ (nbrs H j).length := by
      simpa [List.length_map] using List.toFinset_card_le ((nbrs H j).map (isoVar n i))
    have hd_ge : (nbrs H j).length ≤ d := hdegH j
    dsimp only [lineqWidth]; omega
  have hdvd : ∀ x, (q : Int) ∣ (linCombList axs).coeffs x := fun x => ⟨_, hcoeff x⟩
  have hm := GeneralCPDeriv.ofAxiomCut_metrics axs hax q hq hdvd
  exact ⟨(GeneralCPDeriv.ofAxiomCut axs hax q hq hdvd).cast hdiv_eq, hm.1,
    by simp only [GeneralCPDeriv.cast_cutwidth, hm.2, hdiv_eq]; exact hwidth⟩

/-- Helper: Step 2 of repaired `Lemma 10` derives `mIsoCommGe G H i j` from `Iso(G, H)` at
rank `≤ 2` and cutwidth `≤ 2 * d` for ANY simple graphs `G, H` (connected or disconnected). -/
private theorem lemma10_commGe {n d : Nat} {G H : SimpleGraphSpec n}
    (hdegG : HasMaxDeg G d) (hdegH : HasMaxDeg H d) (i j : Fin n) :
    ∃ deriv : GeneralCPDeriv (IsIsoAxiom G H) (mIsoCommGe G H i j),
      deriv.rank ≤ 2 ∧ deriv.cutwidth ≤ 2 * d := by
  have hn : 0 < n := Nat.lt_of_le_of_lt (Nat.zero_le _) i.isLt
  by_cases hq : (nbrs H j).length = 0
  · -- Zero-degree repair (`|N_H(j)| = 0`): rank 0, cutwidth 0!
    have hnoH : ∀ b : Fin n, H.adj j b = false := fun b => by
      cases h : H.adj j b with
      | false => rfl
      | true => have := List.length_pos_of_mem ((mem_nbrs_iff H j b).mpr h); omega
    let xs : List (Nat × CPLineq (n * n)) :=
      (nbrs G i).map fun a => (1, boxNonneg (n * n) (isoVar n a j))
    have hax : ∀ t ∈ xs, IsIsoAxiom G H t.2 := fun t ht => by
      obtain ⟨a, _, rfl⟩ := List.mem_map.mp ht
      exact Or.inr (Or.inr (Or.inr ⟨isoVar n a j, Or.inl rfl⟩))
    have heq : linCombList xs = mIsoCommGe G H i j :=
      CPLineq.ext (fun x => by
        rw [linCombList_coeffs]; dsimp only [xs]; rw [List.map_map,
          sum_boxCol_coeffs hn (nbrs G i) (nodup_nbrs G i) j 1 x]
        dsimp only [mIsoCommGe]
        simp [hn, hnoH, mem_nbrs_iff])
        (by rw [linCombList_rhs]; dsimp only [xs]; rw [List.map_map, sum_boxNonneg_rhs]; rfl)
    have hm := GeneralCPDeriv.ofAxiomLinComb_metrics xs hax
    exact ⟨(GeneralCPDeriv.ofAxiomLinComb xs hax).cast heq,
      by simp only [GeneralCPDeriv.cast_rank, hm.1]; exact Nat.zero_le 2,
      by simp only [GeneralCPDeriv.cast_cutwidth, hm.2.1]; exact Nat.zero_le _⟩
  · have hq_pos : 0 < (nbrs H j).length := Nat.pos_of_ne_zero hq
    let p := (nonNbrs G i).length
    have hp_pos : 0 < p := nonNbrs_length_pos G i
    let AugAx : CPLineq (n * n) → Prop := fun l =>
      IsIsoAxiom G H l ∨ ∃ a : Fin n, G.adj i a = false ∧ l = lemma10Step1Ineq H i j a
    let axs : List (Nat × CPLineq (n * n)) :=
      ((nonNbrs G i).map fun a => (1, lemma10Step1Ineq H i j a)) ++
      [(1, colSumGe n j)] ++
      ((nbrs G i).map fun a => (p - 1, boxNonneg (n * n) (isoVar n a j)))
    have hax : ∀ t ∈ axs, AugAx t.2 := fun t ht => by
      rcases List.mem_append.mp ht with h12 | h3
      · rcases List.mem_append.mp h12 with h1 | h2
        · obtain ⟨a, ha, rfl⟩ := List.mem_map.mp h1
          exact Or.inr ⟨a, (mem_nonNbrs_iff G i a).mp ha, rfl⟩
        · rw [List.mem_singleton.mp h2]; exact Or.inl (Or.inr (Or.inl ⟨j, Or.inl rfl⟩))
      · obtain ⟨a, _, rfl⟩ := List.mem_map.mp h3
        exact Or.inl (Or.inr (Or.inr (Or.inr ⟨isoVar n a j, Or.inl rfl⟩)))
    have hcoeff : ∀ x : Fin (n * n), (linCombList axs).coeffs x =
        (p : Int) * (mIsoCommGe G H i j).coeffs x := fun x => by
      rw [linCombList_coeffs]; dsimp only [axs]
      simp only [List.map_append, List.sum_append, List.map_cons, List.map_nil, List.sum_cons,
        List.sum_nil, List.map_map, add_zero]
      rw [sum_boxCol_coeffs hn (nbrs G i) (nodup_nbrs G i) j (p - 1) x]
      have hp1 : ((nonNbrs G i).map ((fun t : Nat × CPLineq (n * n) => (t.1 : Int) * t.2.coeffs x) ∘
          fun a => (1, lemma10Step1Ineq H i j a))).sum =
          (if isoCol n hn x = j ∧ G.adj i (isoBlock n hn x) = false then (-1 : Int) else 0) +
          (if isoBlock n hn x = i ∧ H.adj j (isoCol n hn x) = true then -(p : Int) else 0) := by
        have hsplit : ((nonNbrs G i).map ((fun t : Nat × CPLineq (n * n) => (t.1 : Int) * t.2.coeffs x) ∘
            fun a => (1, lemma10Step1Ineq H i j a))).sum =
            ((nonNbrs G i).map fun a => if x = isoVar n a j then (-1 : Int) else 0).sum +
            ((nonNbrs G i).map fun _ =>
              if isoBlock n hn x = i ∧ H.adj j (isoCol n hn x) = true then (-1 : Int) else 0).sum := by
          induction (nonNbrs G i) with
          | nil => simp
          | cons _ _ ih =>
              rw [List.map_cons, List.sum_cons, List.map_cons, List.sum_cons,
                List.map_cons, List.sum_cons, ih]
              dsimp only [Function.comp, lemma10Step1Ineq]; simp only [hn, ↓reduceDIte]; omega
        rw [hsplit]; congr 1
        · by_cases hc : isoCol n hn x = j
          · have h2 : ((nonNbrs G i).map fun a => if x = isoVar n a j then (-1 : Int) else 0) =
                (nonNbrs G i).map fun a => if isoBlock n hn x = a then (-1 : Int) else 0 :=
              List.map_congr_left fun a _ => by
                have : x = isoVar n a j ↔ isoBlock n hn x = a :=
                  ⟨fun hx => by rw [hx, isoBlock_isoVar], fun hb => by rw [← hb, ← hc, isoVar_block_col]⟩
                simp [this]
            rw [h2, list_sum_ite_eq (nonNbrs G i) (nodup_nonNbrs G i) (isoBlock n hn x) (-1)]
            simp [hc, mem_nonNbrs_iff]
          · simp only [hc, false_and, ↓reduceIte]
            have h0 : ∀ a ∈ nonNbrs G i, (if x = isoVar n a j then (-1 : Int) else 0) = 0 := fun a _ =>
              by simp [show x ≠ isoVar n a j from fun hx => hc (by rw [hx, isoCol_isoVar])]
            rw [List.map_congr_left h0]
            induction (nonNbrs G i) with | nil => rfl | cons _ _ _ => simp
        · dsimp only [p]
          induction (nonNbrs G i) with
          | nil => simp
          | cons _ _ ih => simp only [List.map_cons, List.sum_cons, List.length_cons, ih]; split_ifs <;> omega
      rw [hp1]
      dsimp only [colSumGe, mIsoCommGe]; simp only [hn, ↓reduceDIte, mem_nbrs_iff]
      by_cases hb : isoBlock n hn x = i <;> by_cases hc : isoCol n hn x = j <;>
      cases hg : G.adj i (isoBlock n hn x) <;> cases hh : H.adj j (isoCol n hn x) <;>
      simp_all [G.irrefl, H.irrefl]
    have hrhs : (linCombList axs).rhs = 1 - (p : Int) := by
      rw [linCombList_rhs]; dsimp only [axs]
      simp only [List.map_append, List.sum_append, List.map_cons, List.map_nil, List.sum_cons,
        List.sum_nil, List.map_map, add_zero, sum_boxNonneg_rhs]
      have h1 : ((nonNbrs G i).map ((fun t : Nat × CPLineq (n * n) => (t.1 : Int) * t.2.rhs) ∘
          fun a => (1, lemma10Step1Ineq H i j a))).sum = -(p : Int) := by
        dsimp only [p]
        induction (nonNbrs G i) with
        | nil => simp
        | cons _ _ ih =>
            rw [List.map_cons, List.sum_cons, List.length_cons, ih]; simp [lemma10Step1Ineq]
      rw [h1]; dsimp only [colSumGe]; omega
    have hdiv_eq : (linCombList axs).div p = mIsoCommGe G H i j :=
      CPLineq.ext (fun x => by
        dsimp only [CPLineq.div]
        rw [hcoeff x, Int.mul_ediv_cancel_left _ (Int.natCast_ne_zero.mpr (Nat.ne_of_gt hp_pos))])
        (by dsimp only [CPLineq.div, mIsoCommGe]; rw [hrhs]
            exact ((eq_ceilDiv_iff (b := 1 - (p : Int)) (k := 0) hp_pos).mpr
              ⟨by omega, by omega⟩).symm)
    have hwidth : lineqWidth (mIsoCommGe G H i j) ≤ 2 * d := by
      have hsub : lineqSupport (mIsoCommGe G H i j) ⊆
          ((nbrs G i).map fun a => isoVar n a j).toFinset ∪
          ((nbrs H j).map fun b => isoVar n i b).toFinset := by
        intro x hx
        have hne := (Finset.mem_filter.mp hx).2
        dsimp only [mIsoCommGe] at hne; simp only [hn, ↓reduceDIte] at hne
        rw [Finset.mem_union, List.mem_toFinset, List.mem_toFinset, List.mem_map, List.mem_map]
        by_cases h1 : isoCol n hn x = j ∧ G.adj i (isoBlock n hn x) = true
        · exact Or.inl ⟨isoBlock n hn x, (mem_nbrs_iff G i _).mpr h1.2, by rw [← h1.1, isoVar_block_col]⟩
        · by_cases h2 : isoBlock n hn x = i ∧ H.adj j (isoCol n hn x) = true
          · exact Or.inr ⟨isoCol n hn x, (mem_nbrs_iff H j _).mpr h2.2, by rw [← h2.1, isoVar_block_col]⟩
          · simp [h1, h2] at hne
      have hc1 := Finset.card_le_card hsub
      have hc2 := Finset.card_union_le
        ((nbrs G i).map fun a => isoVar n a j).toFinset
        ((nbrs H j).map fun b => isoVar n i b).toFinset
      have hcG : ((nbrs G i).map fun a => isoVar n a j).toFinset.card ≤ (nbrs G i).length := by
        simpa [List.length_map] using List.toFinset_card_le ((nbrs G i).map fun a => isoVar n a j)
      have hcH : ((nbrs H j).map fun b => isoVar n i b).toFinset.card ≤ (nbrs H j).length := by
        simpa [List.length_map] using List.toFinset_card_le ((nbrs H j).map fun b => isoVar n i b)
      have hdG := hdegG i; have hdH := hdegH j
      dsimp only [lineqWidth]; omega
    have hdvd : ∀ x, (p : Int) ∣ (linCombList axs).coeffs x := fun x => ⟨_, hcoeff x⟩
    let dAug : GeneralCPDeriv AugAx (mIsoCommGe G H i j) :=
      (GeneralCPDeriv.ofAxiomCut axs hax p hp_pos hdvd).cast hdiv_eq
    have hmAug := GeneralCPDeriv.ofAxiomCut_metrics axs hax p hp_pos hdvd
    have hAugSub : ∀ l, AugAx l →
        ∃ d1 : GeneralCPDeriv (IsIsoAxiom G H) l, d1.rank ≤ 1 ∧ d1.cutwidth ≤ 2 * d := by
      rintro l (hiso | ⟨a, ha, rfl⟩)
      · exact ⟨.ofAxiom hiso, Nat.zero_le 1, Nat.zero_le _⟩
      · exact lemma10_step1 hdegH ha hq_pos
    obtain ⟨extra, idxMap, hv, hmatch, hw, hr⟩ :=
      gcSteps_compose hAugSub [] [] dAug.steps rfl dAug.valid [] [] [] [] rfl
        (fun _ hi => by cases hi)
    have hpos : 0 < dAug.steps.length := List.length_pos_of_ne_nil dAug.nonempty
    have hlt_last : dAug.steps.length - 1 < (gcRun [] dAug.steps).length := by
      rw [gcRun_length]; omega
    obtain ⟨hlt_idx, heq_last, _⟩ := hmatch (dAug.steps.length - 1) hlt_last
    rw [dAug.last_eq] at heq_last
    let finStep : GeneralCPStep (n * n) := .linComb [(1, idxMap.getD (dAug.steps.length - 1) 0)]
    have hfin_ineq : finStep.ineq (gcRun [] extra) = mIsoCommGe G H i j := by
      dsimp only [finStep, GeneralCPStep.ineq]
      rw [linCombTerms_singleton, CPLineq.scale_one, heq_last]
    refine ⟨{
      steps := extra ++ [finStep]
      valid := (gcStepsValid_append (IsIsoAxiom G H) [] extra [finStep]).mpr
        ⟨hv, fun t ht => by rw [List.mem_singleton.mp ht]; exact hlt_idx, trivial⟩
      nonempty := by simp
      last_eq := by
        rw [gcRun_append]
        have hlen : (extra ++ [finStep]).length - 1 = (gcRun [] extra).length := by
          rw [List.length_append, List.length_cons, List.length_nil, gcRun_length]; simp
        rw [hlen]
        simp only [gcRun, List.getD_eq_getElem?_getD, List.getElem?_append_right (Nat.le_refl _),
          Nat.sub_self, List.getElem?_cons_zero, Option.getD_some, hfin_ineq]
    }, ?_, ?_⟩
    · dsimp only [GeneralCPDeriv.rank]
      rw [gcRanks_append]; dsimp only [gcRanks, GeneralCPStep.stepRank, finStep]
      rw [listMax_append]
      simp only [listMax, Nat.zero_max] at hr
      have hrAug : listMax (gcRanks [] dAug.steps) ≤ 1 := hmAug.1
      have h1 : listMax (gcRanks [] extra) ≤ 2 := by omega
      have h2 : (gcRanks [] extra).getD (idxMap.getD (dAug.steps.length - 1) 0) 0 ≤
          listMax (gcRanks [] extra) := by
        have hlen_rk : idxMap.getD (dAug.steps.length - 1) 0 < (gcRanks [] extra).length := by
          rw [gcRanks_length]; rw [gcRun_length] at hlt_idx; exact hlt_idx
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlen_rk, Option.getD_some]
        exact le_listMax_of_mem (List.getElem_mem hlen_rk)
      simp only [List.map_cons, List.map_nil, listMax, Nat.max_zero]
      exact Nat.max_le.mpr ⟨h1, Nat.le_trans h2 h1⟩
    · dsimp only [GeneralCPDeriv.cutwidth]
      rw [gcWidths_append]; dsimp only [gcWidths, GeneralCPStep.stepWidth, finStep]
      rw [listMax_append]
      simp only [listMax, Nat.max_zero, Nat.zero_max] at hw ⊢
      have hwAug : listMax (gcWidths [] [] dAug.steps) ≤ 2 * d := by
        have : listMax (gcWidths [] [] dAug.steps) = lineqWidth ((linCombList axs).div p) := hmAug.2
        rw [this, hdiv_eq]; exact hwidth
      omega

/-- Transpose a `CPLineq (n * n)` by swapping row and column coordinates. -/
def transposeLineq {n : Nat} (l : CPLineq (n * n)) : CPLineq (n * n) where
  coeffs := fun x => if h : 0 < n then l.coeffs (isoVar n (isoCol n h x) (isoBlock n h x)) else 0
  rhs := l.rhs

/-- Transposing `mIsoCommGe H G j i` produces `mIsoCommLe G H i j`. -/
theorem transposeLineq_mIsoCommGe {n : Nat} (G H : SimpleGraphSpec n) (i j : Fin n) :
    transposeLineq (mIsoCommGe H G j i) = mIsoCommLe G H i j :=
  CPLineq.ext (fun x => by
    have hn : 0 < n := Nat.lt_of_le_of_lt (Nat.zero_le _) i.isLt
    simp only [transposeLineq, mIsoCommGe, mIsoCommLe, hn, ↓reduceDIte, isoBlock_isoVar,
      isoCol_isoVar]) rfl

/-- Transposing preserves `lineqWidth`. -/
theorem lineqWidth_transpose {n : Nat} (l : CPLineq (n * n)) :
    lineqWidth (transposeLineq l) = lineqWidth l := by
  by_cases hn : 0 < n
  · dsimp only [lineqWidth, lineqSupport]
    refine Finset.card_bij (fun x _ => isoVar n (isoCol n hn x) (isoBlock n hn x)) ?_ ?_ ?_
    · intro x hx
      have hne := (Finset.mem_filter.mp hx).2
      simp only [transposeLineq, hn, ↓reduceDIte] at hne
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne⟩
    · intro x₁ _ x₂ _ heq
      have h1 := congrArg (isoBlock n hn) heq; have h2 := congrArg (isoCol n hn) heq
      simp only [isoBlock_isoVar, isoCol_isoVar] at h1 h2
      rw [← isoVar_block_col hn x₁, ← isoVar_block_col hn x₂, h1, h2]
    · intro y hy
      refine ⟨isoVar n (isoCol n hn y) (isoBlock n hn y), ?_, by simp⟩
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
        simp [transposeLineq, hn, (Finset.mem_filter.mp hy).2]⟩
  · have hz : n = 0 := by omega
    subst hz; rfl

/-- Transposing maps `IsIsoAxiom H G` identically onto `IsIsoAxiom G H`. -/
theorem transposeLineq_isoAxiom {n : Nat} {G H : SimpleGraphSpec n} {l : CPLineq (n * n)}
    (hl : IsIsoAxiom H G l) : IsIsoAxiom G H (transposeLineq l) := by
  rcases hl with ⟨v, rfl | rfl⟩ | ⟨u, rfl | rfl⟩ | ⟨v₁, u₁, v₂, u₂, hbad, rfl⟩ | ⟨x, rfl | rfl⟩
  · have hn : 0 < n := Nat.lt_of_le_of_lt (Nat.zero_le _) v.isLt
    exact Or.inr (Or.inl ⟨v, Or.inl (CPLineq.ext (fun x => by simp [transposeLineq, rowSumGe, colSumGe, hn]) rfl)⟩)
  · have hn : 0 < n := Nat.lt_of_le_of_lt (Nat.zero_le _) v.isLt
    exact Or.inr (Or.inl ⟨v, Or.inr (CPLineq.ext (fun x => by simp [transposeLineq, rowSumLe, colSumLe, hn]) rfl)⟩)
  · have hn : 0 < n := Nat.lt_of_le_of_lt (Nat.zero_le _) u.isLt
    exact Or.inl ⟨u, Or.inl (CPLineq.ext (fun x => by simp [transposeLineq, rowSumGe, colSumGe, hn]) rfl)⟩
  · have hn : 0 < n := Nat.lt_of_le_of_lt (Nat.zero_le _) u.isLt
    exact Or.inl ⟨u, Or.inr (CPLineq.ext (fun x => by simp [transposeLineq, rowSumLe, colSumLe, hn]) rfl)⟩
  · refine Or.inr (Or.inr (Or.inl ⟨u₁, v₁, u₂, v₂, fun h => hbad ⟨h.1.symm, h.2.symm⟩, ?_⟩))
    have hn : 0 < n := Nat.lt_of_le_of_lt (Nat.zero_le _) u₁.isLt
    have hiff : ∀ (u v : Fin n) (x : Fin (n * n)),
        isoVar n (isoCol n hn x) (isoBlock n hn x) = isoVar n v u ↔ x = isoVar n u v := fun u v x =>
      ⟨fun heq => by
        have ha := congrArg (isoBlock n hn) heq; have hb := congrArg (isoCol n hn) heq
        simp only [isoBlock_isoVar, isoCol_isoVar] at ha hb
        rw [← isoVar_block_col hn x, ha, hb],
       fun h => by rw [h]; simp⟩
    exact CPLineq.ext (fun x => by simp [transposeLineq, isoForbidPair, hn, hiff]) rfl
  · have hn : 0 < n := Nat.pos_of_ne_zero fun hz => by subst hz; exact Fin.elim0 x
    refine Or.inr (Or.inr (Or.inr ⟨isoVar n (isoCol n hn x) (isoBlock n hn x), Or.inl ?_⟩))
    exact CPLineq.ext (fun y => by
      dsimp only [transposeLineq, boxNonneg]; simp only [hn, ↓reduceDIte, beq_iff_eq]
      have : isoVar n (isoCol n hn y) (isoBlock n hn y) = x ↔
          y = isoVar n (isoCol n hn x) (isoBlock n hn x) :=
        ⟨fun h => by rw [← h]; simp, fun h => by rw [h]; simp⟩
      simp [this]) rfl
  · have hn : 0 < n := Nat.pos_of_ne_zero fun hz => by subst hz; exact Fin.elim0 x
    refine Or.inr (Or.inr (Or.inr ⟨isoVar n (isoCol n hn x) (isoBlock n hn x), Or.inr ?_⟩))
    exact CPLineq.ext (fun y => by
      dsimp only [transposeLineq, boxUpper]; simp only [hn, ↓reduceDIte, beq_iff_eq]
      have : isoVar n (isoCol n hn y) (isoBlock n hn y) = x ↔
          y = isoVar n (isoCol n hn x) (isoBlock n hn x) :=
        ⟨fun h => by rw [← h]; simp, fun h => by rw [h]; simp⟩
      simp [this]) rfl

/-- Helper: `transposeLineq` commutes with `linCombTerms` and `CPLineq.div`. -/
private theorem transposeLineq_linComb_div {n : Nat} :
    (∀ (prev : List (CPLineq (n * n))) (terms : List (Nat × Nat)),
      linCombTerms (prev.map transposeLineq) terms = transposeLineq (linCombTerms prev terms)) ∧
    (∀ (q : CPLineq (n * n)) (k : Nat), (transposeLineq q).div k = transposeLineq (q.div k)) := by
  have htr_zero : transposeLineq (.zero (n * n)) = .zero (n * n) :=
    CPLineq.ext (fun x => by dsimp only [transposeLineq, CPLineq.zero]; split_ifs <;> rfl) rfl
  refine ⟨fun prev terms => CPLineq.ext (fun x => ?_) ?_,
    fun q k => CPLineq.ext (fun x => by dsimp only [CPLineq.div, transposeLineq]; split_ifs <;> simp) rfl⟩
  · rw [linCombTerms, linCombList_coeffs, transposeLineq]; dsimp only
    split_ifs with hn
    · rw [linCombTerms, linCombList_coeffs]
      induction terms with
      | nil => rfl
      | cons t rest ih =>
          simp only [List.map_cons, List.sum_cons, ih]; congr 1
          have hget : (prev.map transposeLineq).getD t.2 (.zero (n * n)) =
              transposeLineq (prev.getD t.2 (.zero (n * n))) := by
            rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getD_eq_getElem?_getD]
            cases prev[t.2]? with | none => exact htr_zero.symm | some q => rfl
          rw [hget]; simp [transposeLineq, hn]
    · have hz : n = 0 := by omega
      subst hz; exact Fin.elim0 x
  · rw [linCombTerms, linCombList_rhs, transposeLineq, linCombTerms, linCombList_rhs]
    induction terms with
    | nil => rfl
    | cons t rest ih =>
        simp only [List.map_cons, List.sum_cons, ih]; congr 1
        have hget : ((prev.map transposeLineq).getD t.2 (.zero (n * n))).rhs =
            (prev.getD t.2 (.zero (n * n))).rhs := by
          rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getD_eq_getElem?_getD]
          cases prev[t.2]? <;> rfl
        rw [hget]

/-- Transpose a `GeneralCPStep (n * n)` by transposing axiom inequalities. -/
def transposeStep {n : Nat} : GeneralCPStep (n * n) → GeneralCPStep (n * n)
  | .ax l => .ax (transposeLineq l)
  | .linComb terms => .linComb terms
  | .gcCut terms d => .gcCut terms d

/-- Helper preserving `gcRun` and `gcStepsValid` under `transposeStep`. -/
private theorem transposeStep_run_valid {n : Nat} {G H : SimpleGraphSpec n}
    (prev : List (CPLineq (n * n))) (ss : List (GeneralCPStep (n * n)))
    (hv : gcStepsValid (IsIsoAxiom H G) prev ss) :
    gcRun (prev.map transposeLineq) (ss.map transposeStep) = (gcRun prev ss).map transposeLineq ∧
    gcStepsValid (IsIsoAxiom G H) (prev.map transposeLineq) (ss.map transposeStep) := by
  obtain ⟨hlin, htr_div⟩ := transposeLineq_linComb_div (n := n)
  induction ss generalizing prev with
  | nil => exact ⟨rfl, trivial⟩
  | cons s ss ih =>
      obtain ⟨hs, hss⟩ := hv
      have hstep : (transposeStep s).ineq (prev.map transposeLineq) = transposeLineq (s.ineq prev) ∧
          (transposeStep s).Valid (IsIsoAxiom G H) (prev.map transposeLineq) := by
        cases s with
        | ax q => exact ⟨rfl, transposeLineq_isoAxiom hs⟩
        | linComb terms =>
            exact ⟨hlin prev terms, fun t ht => by rw [List.length_map]; exact hs t ht⟩
        | gcCut terms k =>
            refine ⟨by dsimp only [transposeStep, GeneralCPStep.ineq]; rw [hlin, htr_div],
              fun t ht => by rw [List.length_map]; exact hs.1 t ht, hs.2.1, fun x => ?_⟩
            rw [hlin]; dsimp only [transposeLineq]
            split_ifs with hn; exact hs.2.2 _; exact dvd_zero _
      have hrec := ih (prev ++ [s.ineq prev]) hss
      simp only [List.map_append, List.map_singleton] at hrec
      simp only [List.map_cons, gcRun, gcStepsValid, hstep.1] at hrec ⊢
      exact ⟨hrec.1, hstep.2, hrec.2⟩

/-- Transposing a `GeneralCPDeriv (IsIsoAxiom H G) l` produces a `GeneralCPDeriv (IsIsoAxiom G H)
(transposeLineq l)` with identical rank and cutwidth. -/
def transposeIsoDeriv {n : Nat} {G H : SimpleGraphSpec n} {l : CPLineq (n * n)}
    (d : GeneralCPDeriv (IsIsoAxiom H G) l) :
    GeneralCPDeriv (IsIsoAxiom G H) (transposeLineq l) where
  steps := d.steps.map transposeStep
  valid := (transposeStep_run_valid [] d.steps d.valid).2
  nonempty := by simp [d.nonempty]
  last_eq := by
    have hr := (transposeStep_run_valid [] d.steps d.valid).1
    simp only [List.map_nil] at hr
    rw [hr, List.length_map, List.getD_eq_getElem?_getD, List.getElem?_map]
    have hpos : 0 < d.steps.length := List.length_pos_of_ne_nil d.nonempty
    have hlt : d.steps.length - 1 < (gcRun [] d.steps).length := by rw [gcRun_length]; omega
    rw [List.getElem?_eq_getElem hlt]
    have hlast := d.last_eq
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt, Option.getD_some] at hlast
    simp [hlast]

/-- `transposeIsoDeriv` preserves both `rank` and `cutwidth` identically. -/
theorem transposeIsoDeriv_metrics {n : Nat} {G H : SimpleGraphSpec n} {l : CPLineq (n * n)}
    (d : GeneralCPDeriv (IsIsoAxiom H G) l) :
    (transposeIsoDeriv d).rank = d.rank ∧ (transposeIsoDeriv d).cutwidth = d.cutwidth := by
  obtain ⟨hlin, htr_div⟩ := transposeLineq_linComb_div (n := n)
  have hrk : ∀ (ranks : List Nat) (ss : List (GeneralCPStep (n * n))),
      gcRanks ranks (ss.map transposeStep) = gcRanks ranks ss := fun ranks ss => by
    induction ss generalizing ranks with
    | nil => rfl
    | cons s ss ih =>
        have hs : (transposeStep s).stepRank ranks = s.stepRank ranks := by cases s <;> rfl
        simp only [List.map_cons, gcRanks, hs, ih]
  have hwd : ∀ (prev : List (CPLineq (n * n))) (ws : List Nat) (ss : List (GeneralCPStep (n * n))),
      gcWidths (prev.map transposeLineq) ws (ss.map transposeStep) = gcWidths prev ws ss := by
    intro prev ws ss
    induction ss generalizing prev ws with
    | nil => rfl
    | cons s ss ih =>
        have hineq : (transposeStep s).ineq (prev.map transposeLineq) = transposeLineq (s.ineq prev) := by
          cases s with
          | ax q => rfl
          | linComb terms => exact hlin prev terms
          | gcCut terms k => dsimp only [transposeStep, GeneralCPStep.ineq]; rw [hlin, htr_div]
        have hw : (transposeStep s).stepWidth (prev.map transposeLineq) = s.stepWidth prev := by
          cases s with
          | ax _ => rfl
          | linComb _ => rfl
          | gcCut terms k =>
              dsimp only [transposeStep, GeneralCPStep.stepWidth]
              rw [hlin, htr_div, lineqWidth_transpose]
        have hrec := ih (prev ++ [s.ineq prev]) (ws ++ [s.stepWidth prev])
        simp only [List.map_append, List.map_singleton] at hrec
        simp only [List.map_cons, gcWidths, hineq, hw, hrec]
  exact ⟨by dsimp only [GeneralCPDeriv.rank, transposeIsoDeriv]; rw [hrk],
    by dsimp only [GeneralCPDeriv.cutwidth, transposeIsoDeriv]
       have h := hwd [] [] d.steps; simp only [List.map_nil] at h; rw [h]⟩

/-- **Repaired Connectedness-Free TW '23 `Lemma 10` (`tw23_lemma10_mIso_from_iso`):**
For ANY two simple graphs `G, H : SimpleGraphSpec n` with `HasMaxDeg G d` and `HasMaxDeg H d`
(connected or disconnected, including `d = 0` isolated vertices such as `K_1`), every inequality
`l ∈ MIso(G, H)` has a Cutting Planes derivation from `Iso(G, H)` of **rank `≤ 2`** and
**cutwidth `≤ 2 * d`**. -/
theorem tw23_lemma10_mIso_from_iso {n d : Nat} {G H : SimpleGraphSpec n}
    (hdegG : HasMaxDeg G d) (hdegH : HasMaxDeg H d) (l : CPLineq (n * n))
    (hl : IsMIsoAxiom G H l) :
    ∃ deriv : GeneralCPDeriv (IsIsoAxiom G H) l, deriv.rank ≤ 2 ∧ deriv.cutwidth ≤ 2 * d := by
  rcases hl with ⟨u, rfl | rfl⟩ | ⟨v, rfl | rfl⟩ | ⟨i, j, rfl | rfl⟩ | ⟨x, rfl | rfl⟩
  · exact ⟨.ofAxiom (Or.inl ⟨u, Or.inl rfl⟩), Nat.zero_le 2, Nat.zero_le _⟩
  · exact ⟨.ofAxiom (Or.inl ⟨u, Or.inr rfl⟩), Nat.zero_le 2, Nat.zero_le _⟩
  · exact ⟨.ofAxiom (Or.inr (Or.inl ⟨v, Or.inl rfl⟩)), Nat.zero_le 2, Nat.zero_le _⟩
  · exact ⟨.ofAxiom (Or.inr (Or.inl ⟨v, Or.inr rfl⟩)), Nat.zero_le 2, Nat.zero_le _⟩
  · exact lemma10_commGe hdegG hdegH i j
  · obtain ⟨deriv, hr, hw⟩ := lemma10_commGe hdegH hdegG j i
    have hm := transposeIsoDeriv_metrics (G := G) (H := H) deriv
    exact ⟨(transposeIsoDeriv deriv).cast (transposeLineq_mIsoCommGe G H i j),
      by simp only [GeneralCPDeriv.cast_rank, hm.1]; exact hr,
      by simp only [GeneralCPDeriv.cast_cutwidth, hm.2]; exact hw⟩
  · exact ⟨.ofAxiom (Or.inr (Or.inr (Or.inr ⟨x, Or.inl rfl⟩))), Nat.zero_le 2, Nat.zero_le _⟩
  · exact ⟨.ofAxiom (Or.inr (Or.inr (Or.inr ⟨x, Or.inr rfl⟩))), Nat.zero_le 2, Nat.zero_le _⟩

/-- Corollary of repaired `Lemma 10`: any `GeneralCPProof (IsMIsoAxiom G H)` lifts to a
`GeneralCPProof (IsIsoAxiom G H)` with `rank ≤ π.rank + 2` and `cutwidth ≤ max π.cutwidth (2 * d)`,
without any connectedness assumption on `G` or `H`. -/
theorem mIsoRefutation_to_isoRefutation {n d : Nat} {G H : SimpleGraphSpec n}
    (hdegG : HasMaxDeg G d) (hdegH : HasMaxDeg H d) (π : GeneralCPProof (IsMIsoAxiom G H)) :
    ∃ π' : GeneralCPProof (IsIsoAxiom G H),
      π'.rank ≤ π.rank + 2 ∧ π'.cutwidth ≤ max π.cutwidth (2 * d) :=
  GeneralCPProof.compose (tw23_lemma10_mIso_from_iso hdegG hdegH) π

/-- The 1-vertex edgeless graph `K_1` (`n = 1, d = 0`), witnessing the zero-degree division
edge case repaired in `tw23_lemma10_mIso_from_iso`. -/
def k1Graph : SimpleGraphSpec 1 where
  adj := fun _ _ => false
  symm := fun _ _ => rfl
  irrefl := fun _ => rfl

/-- Witness of the zero-degree repair on connected `K_1`: `|N(0)| = 0`, `HasMaxDeg k1Graph 0`,
and `mIsoCommGe k1Graph k1Graph 0 0` is derived from `Iso(K_1, K_1)` at rank `0`, cutwidth `0`. -/
theorem tw23_e3_k1_zero_degree_witness :
    (nbrs k1Graph 0).length = 0 ∧
    HasMaxDeg k1Graph 0 ∧
    ∃ deriv : GeneralCPDeriv (IsIsoAxiom k1Graph k1Graph) (mIsoCommGe k1Graph k1Graph 0 0),
      deriv.rank = 0 ∧ deriv.cutwidth = 0 := by
  have hlen : (nbrs k1Graph 0).length = 0 := by decide
  have hdeg : HasMaxDeg k1Graph 0 := fun u => by fin_cases u; exact Nat.le_of_eq hlen
  have heq : linCombList ([] : List (Nat × CPLineq (1 * 1))) = mIsoCommGe k1Graph k1Graph 0 0 :=
    CPLineq.ext (fun x => by fin_cases x; rfl) rfl
  have hm := GeneralCPDeriv.ofAxiomLinComb_metrics (Axiom := IsIsoAxiom k1Graph k1Graph) []
    (fun _ h => by cases h)
  exact ⟨hlen, hdeg, (GeneralCPDeriv.ofAxiomLinComb [] (fun _ h => by cases h)).cast heq,
    hm.1, hm.2.1⟩

/-! ## Section 4: Chvátal Width Protection for `P_{G, H}` (`Lemma 28`) -/

/-- Row projection `X|_I`: retains all rows `u ∈ I` and zeroes out all rows `u ∉ I`
(TW '23 Notation 26). -/
def matrixRowsProj {n : Nat} (X : Fin n → Fin n → ℚ) (I : Finset (Fin n)) :
    Fin n → Fin n → ℚ :=
  fun u v => if u ∈ I then X u v else 0

/-- Frobenius inner product `⟨A, X⟩_F := ∑_{u, v} A_{u, v} · X_{u, v}` (TW '23 Definition 27). -/
def frobInner {n : Nat} (A : Fin n → Fin n → Int) (X : Fin n → Fin n → ℚ) : ℚ :=
  ∑ u : Fin n, ∑ v : Fin n, (A u v : ℚ) * X u v

/-- Width-`w` Chvátal closure `P'_{G, H}(w)` of the fractional-isomorphism polytope `P_{G, H}`
(TW '23 Definition 27). -/
def IsInChvatalWidthClosure {n : Nat} (G H : SimpleGraphSpec n) (w : Nat)
    (X : Fin n → Fin n → ℚ) : Prop :=
  IsFractionalIso G H X ∧
  ∀ (A : Fin n → Fin n → Int) (b : ℚ) (I : Finset (Fin n)), I.card ≤ w →
    (∀ Y : Fin n → Fin n → ℚ, IsFractionalIso G H Y → b ≤ frobInner A (matrixRowsProj Y I)) →
    (Int.ceil b : ℚ) ≤ frobInner A (matrixRowsProj X I)

/-- `0-1` matrix entries on `Rows[I]` ensure `frobInner A (matrixRowsProj Y I)` is an exact
integer. -/
theorem frobInner_rowsProj_is_int {n : Nat} (A : Fin n → Fin n → Int)
    (Y : Fin n → Fin n → ℚ) (I : Finset (Fin n))
    (h01 : ∀ u ∈ I, ∀ v : Fin n, Y u v = 0 ∨ Y u v = 1) :
    ∃ z : Int, frobInner A (matrixRowsProj Y I) = (z : ℚ) := by
  let z : Int := ∑ u : Fin n, ∑ v : Fin n,
    if u ∈ I then if Y u v = 1 then A u v else 0 else 0
  refine ⟨z, ?_⟩
  dsimp only [frobInner, matrixRowsProj, z]; push_cast
  refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => ?_
  by_cases hu : u ∈ I
  · rcases h01 u hu v with h0 | h1
    · simp [hu, h0]
    · simp [hu, h1]
  · simp [hu]

/-- **Generalized Protection Lemma (`tw23_lemma28_general_protection`):**
For any family `ℱ` of rational `n × n` matrices and any row set `I : Finset (Fin n)`, if `X|_I`
is a finite convex combination of matrices `Y_t` satisfying `ℱ Y_t` and `0-1`-valued on `Rows[I]`,
then every integer linear inequality `⟨A, Y|_I⟩_F ≥ b` valid over `ℱ` survives Chvátal rounding at
`X`: `⟨A, X|_I⟩_F ≥ ⌈b⌉`. -/
theorem tw23_lemma28_general_protection {n : Nat}
    (ℱ : (Fin n → Fin n → ℚ) → Prop) (X : Fin n → Fin n → ℚ) (I : Finset (Fin n))
    {ι : Type*} (S : Finset ι) (wt : ι → ℚ) (Y : ι → Fin n → Fin n → ℚ)
    (hwt_nn : ∀ t ∈ S, 0 ≤ wt t)
    (hwt_sum : (∑ t ∈ S, wt t) = 1)
    (hY_mem : ∀ t ∈ S, ℱ (Y t))
    (hY_01 : ∀ t ∈ S, ∀ u ∈ I, ∀ v : Fin n, Y t u v = 0 ∨ Y t u v = 1)
    (hconv : ∀ u ∈ I, ∀ v : Fin n, X u v = ∑ t ∈ S, wt t * Y t u v)
    (A : Fin n → Fin n → Int) (b : ℚ)
    (hvalid : ∀ Z : Fin n → Fin n → ℚ, ℱ Z → b ≤ frobInner A (matrixRowsProj Z I)) :
    (Int.ceil b : ℚ) ≤ frobInner A (matrixRowsProj X I) := by
  have hY_ceil : ∀ t ∈ S, (Int.ceil b : ℚ) ≤ frobInner A (matrixRowsProj (Y t) I) := by
    intro t ht
    obtain ⟨z, hz⟩ := frobInner_rowsProj_is_int A (Y t) I (hY_01 t ht)
    have hle := hvalid (Y t) (hY_mem t ht)
    rw [hz] at hle ⊢; exact_mod_cast Int.ceil_le.mpr hle
  have hexp : frobInner A (matrixRowsProj X I) =
      ∑ t ∈ S, wt t * frobInner A (matrixRowsProj (Y t) I) := by
    dsimp only [frobInner, matrixRowsProj]
    calc ∑ u : Fin n, ∑ v : Fin n, (A u v : ℚ) * (if u ∈ I then X u v else 0)
        = ∑ u : Fin n, ∑ v : Fin n, ∑ t ∈ S,
            wt t * ((A u v : ℚ) * (if u ∈ I then Y t u v else 0)) := by
          refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => ?_
          by_cases hu : u ∈ I
          · simp only [hu, ↓reduceIte, hconv u hu v, Finset.mul_sum]
            exact Finset.sum_congr rfl fun t _ => by ring
          · simp [hu]
      _ = ∑ u : Fin n, ∑ t ∈ S, ∑ v : Fin n,
            wt t * ((A u v : ℚ) * (if u ∈ I then Y t u v else 0)) :=
          Finset.sum_congr rfl fun _ _ => Finset.sum_comm
      _ = ∑ t ∈ S, ∑ u : Fin n, ∑ v : Fin n,
            wt t * ((A u v : ℚ) * (if u ∈ I then Y t u v else 0)) := Finset.sum_comm
      _ = ∑ t ∈ S, wt t * ∑ u : Fin n, ∑ v : Fin n,
            (A u v : ℚ) * (if u ∈ I then Y t u v else 0) :=
          Finset.sum_congr rfl fun t _ => by
            rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun u _ => (Finset.mul_sum _ _ _).symm
  rw [hexp]
  calc (Int.ceil b : ℚ) = (∑ t ∈ S, wt t) * (Int.ceil b : ℚ) := by rw [hwt_sum, one_mul]
    _ = ∑ t ∈ S, wt t * (Int.ceil b : ℚ) := Finset.sum_mul S wt _
    _ ≤ ∑ t ∈ S, wt t * frobInner A (matrixRowsProj (Y t) I) :=
        Finset.sum_le_sum fun t ht => mul_le_mul_of_nonneg_left (hY_ceil t ht) (hwt_nn t ht)

/-- **TW '23 `Lemma 28` — Protection Lemma for Graph Isomorphism (`tw23_lemma28_protection_lemma`):**
If `X ∈ P_{G, H}` and for every row set `I ⊆ [n]` with `|I| ≤ w`, `X|_I` is a convex combination
of matrices `Y_t ∈ P_{G, H}` that are `0-1`-valued on `Rows[I]`, then `X ∈ P'_{G, H}(w)`. -/
theorem tw23_lemma28_protection_lemma {n w : Nat} {G H : SimpleGraphSpec n}
    (X : Fin n → Fin n → ℚ) (hX : IsFractionalIso G H X)
    (hprot : ∀ I : Finset (Fin n), I.card ≤ w →
      ∃ (s : Nat) (wt : Fin s → ℚ) (Y : Fin s → Fin n → Fin n → ℚ),
        (∀ t : Fin s, 0 ≤ wt t) ∧
        (∑ t : Fin s, wt t) = 1 ∧
        (∀ t : Fin s, IsFractionalIso G H (Y t)) ∧
        (∀ t : Fin s, ∀ u ∈ I, ∀ v : Fin n, Y t u v = 0 ∨ Y t u v = 1) ∧
        (∀ u ∈ I, ∀ v : Fin n, X u v = ∑ t : Fin s, wt t * Y t u v)) :
    IsInChvatalWidthClosure G H w X := by
  refine ⟨hX, fun A b I hI hvalid => ?_⟩
  obtain ⟨s, wt, Y, hnn, hsum, hmem, h01, hconv⟩ := hprot I hI
  exact tw23_lemma28_general_protection (IsFractionalIso G H) X I Finset.univ wt Y
    (fun t _ => hnn t) hsum (fun t _ => hmem t) (fun t _ => h01 t) hconv A b hvalid

/-- **Self-Protected Family Width Lower Bound (`no_cp_refutation_of_self_protected_mIso_family`):**
If `ℱ` is a nonempty family of fractional isomorphisms (`ℱ ⊆ P_{G, H}`) such that every `X ∈ ℱ`
admits width-`w` `0-1`-on-`Rows[I]` convex protection inside `ℱ`, then:
1. Every `GeneralCPProof (IsMIsoAxiom G H)` has `w < π.cutwidth`;
2. Every `GeneralCPProof (IsIsoAxiom G H)` has `w < π.cutwidth`;
3. Every `CPProof (graphIsoCNF G H)` has `w < cpProofCutwidth π`. -/
theorem no_cp_refutation_of_self_protected_mIso_family {n w : Nat} {G H : SimpleGraphSpec n}
    (ℱ : (Fin n → Fin n → ℚ) → Prop)
    (hne : ∃ X, ℱ X)
    (hsub : ∀ X, ℱ X → IsFractionalIso G H X)
    (hprot : ∀ X, ℱ X → ∀ I : Finset (Fin n), I.card ≤ w →
      ∃ (s : Nat) (wt : Fin s → ℚ) (Y : Fin s → Fin n → Fin n → ℚ),
        (∀ t : Fin s, 0 ≤ wt t) ∧
        (∑ t : Fin s, wt t) = 1 ∧
        (∀ t : Fin s, ℱ (Y t)) ∧
        (∀ t : Fin s, ∀ u ∈ I, ∀ v : Fin n, Y t u v = 0 ∨ Y t u v = 1) ∧
        (∀ u ∈ I, ∀ v : Fin n, X u v = ∑ t : Fin s, wt t * Y t u v)) :
    (∀ π : GeneralCPProof (IsMIsoAxiom G H), w < π.cutwidth) ∧
    (∀ π : GeneralCPProof (IsIsoAxiom G H), w < π.cutwidth) ∧
    (∀ π : CPProof (graphIsoCNF G H), w < cpProofCutwidth π) := by
  have hmIso : ∀ π : GeneralCPProof (IsMIsoAxiom G H), w < π.cutwidth := by
    intro π
    let ℱv : (Fin (n * n) → ℚ) → Prop := fun x => ℱ (vecToMat x)
    obtain ⟨X₀, hX₀⟩ := hne
    refine GeneralCPProof.cutwidth_gt_of_self_protected ℱv ⟨matToVec X₀, by simpa [ℱv] using hX₀⟩
      (fun x hx l hl => by
        have hsat := (isFractionalIso_iff_satRat_mIso G H (vecToMat x)).mp
          (hsub (vecToMat x) hx) l hl
        rwa [matToVec_vecToMat] at hsat)
      (fun x hx l hw b hb => ?_) π
    by_cases hn : 0 < n
    · let I : Finset (Fin n) := (lineqSupport l).image (isoBlock n hn)
      have hI_le : I.card ≤ w := Nat.le_trans Finset.card_image_le hw
      let A : Fin n → Fin n → Int := fun u v => l.coeffs (isoVar n u v)
      have heval_eq : ∀ Z : Fin n → Fin n → ℚ,
          frobInner A (matrixRowsProj Z I) = evalRat l (matToVec Z) := fun Z => by
        dsimp only [frobInner, matrixRowsProj, A, evalRat]
        rw [sum_fin_mul_eq_double_sum]
        refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => ?_
        have hmv : matToVec Z (isoVar n u v) = Z u v := by simp [matToVec, hn]
        rw [hmv]
        by_cases hu : u ∈ I
        · simp [hu]
        · have hc0 : l.coeffs (isoVar n u v) = 0 := by
            by_contra hne'
            exact hu (Finset.mem_image.mpr ⟨isoVar n u v,
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne'⟩, isoBlock_isoVar hn u v⟩)
          simp [hu, hc0]
      obtain ⟨s, wt, Y, hnn, hsum, hmem, h01, hconv⟩ := hprot (vecToMat x) hx I hI_le
      have hceil := tw23_lemma28_general_protection ℱ (vecToMat x) I Finset.univ wt Y
        (fun t _ => hnn t) hsum (fun t _ => hmem t) (fun t _ => h01 t) hconv A b
        (fun Z hZ => by rw [heval_eq Z]; exact hb (matToVec Z) (by simpa [ℱv] using hZ))
      rwa [heval_eq (vecToMat x), matToVec_vecToMat] at hceil
    · have hz : n = 0 := by omega
      subst hz
      have hx0 : evalRat l x = 0 := by simp [evalRat]
      have hb0 : b ≤ 0 := by have := hb x hx; rwa [hx0] at this
      rw [hx0]; exact_mod_cast Int.ceil_le.mpr hb0
  refine ⟨hmIso, fun π => ?_, fun π => ?_⟩
  · obtain ⟨π', _, hw⟩ := isoRefutation_to_mIsoRefutation π
    exact Nat.lt_of_lt_of_le (hmIso π') hw
  · obtain ⟨π', hw⟩ := graphIsoCNF_cpProof_to_mIsoRefutation π
    exact Nat.lt_of_lt_of_le (hmIso π') hw

end PNP.TW23GraphIsoCPFormulasCore
