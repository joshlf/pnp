/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Combinatorics.SimpleGraph.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Matrix.Mul
import Mathlib.Data.Nat.GCD.Basic
import Mathlib.Data.Nat.Log
import Mathlib.Data.Nat.ModEq
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import PNP.Brzoz64DoubleReversalMinTheorem
import PNP.MS72RegexSquaringExpSpaceTheorem
import PNP.AJMRSparseAndPlusMinusRegularNCPIT
import PNP.GJ78ThreePartitionReductionCore

/-!
# NFA Minimization `PSPACE`-Completeness, Unary `NP`-Hardness & `min-UFA` Complexity
Mechanizes the classical finite-automaton minimization hardness hierarchy:
1. **Jiang–Ravikumar (`1993`)** (`doi:10.1137/0222067`): `DFA → min-NFA` and `NFA → min-NFA`
   `PSPACE`-completeness via extended fooling-set vs. `(k - 2)`-state witness trichotomy, and
   unary `NFA → min-NFA` `NP`-hardness via Chrobak–CRT prime-cycle guard NFAs.
2. **Ravikumar–Ibarra (`1989`)** (`doi:10.1137/0218083`): polynomial-time `UFA` unambiguity &
   equivalence checking (`ufaCheckBool`, `ufaEquivDFACheck`) and `2^(n+1)` vs `n+2` separation.
3. **Malcher (`2004`)** (`doi:10.1016/j.tcs.2004.03.070`): `DFA → min-UFA` `NP`-completeness via
   `3-SAT ≤_p Vertex Cover ≤_p Disjoint Biclique Partition ≤_p` length-2 `min-UFA`.
-/
set_option autoImplicit false
namespace PNP.JiangRavikumarNFAMinimizationPSPACETheorem
open scoped BigOperators
open PNP.Brzoz64DoubleReversalMinTheorem PNP.Brzoz64ACIFinitenessAndDFACore
open PNP.MS72ExpSpaceTableauEncodingCore PNP.MS72RegexSquaringExpSpaceTheorem
open PNP.AJMRSparseAndPlusMinusRegularNCPIT PNP.GJ78StrongNP

/-! ## Section 1: State Complexity Measures (`nsc`, `dsc`) and Run Decomposition Helpers -/
section StateComplexity
/-- Nondeterministic state complexity `nsc(L)`: min states of a finite NFA accepting `L` (`0` if non-regular). -/
noncomputable def nsc {α : Type} (L : Language α) : ℕ :=
  sInf { m : ℕ | ∃ (σ : Type) (_ : Fintype σ) (_ : DecidableEq σ) (N : FinNFA α σ), N.accepts = L ∧ Fintype.card σ = m }
/-- Deterministic state complexity `dsc(L)`: min states of a finite DFA accepting `L` (`0` if non-regular). -/
noncomputable def dsc {α : Type} (L : Language α) : ℕ :=
  sInf { m : ℕ | ∃ (σ : Type) (_ : Fintype σ) (_ : DecidableEq σ) (D : FinDFA α σ), D.accepts = L ∧ Fintype.card σ = m }
/-- Upper bound on `nsc(L)` from any explicit `FinNFA` accepting `L`. -/
theorem nsc_le_of_finNFA {α σ : Type} [Fintype σ] [DecidableEq σ] (N : FinNFA α σ)
    {L : Language α} (hacc : N.accepts = L) : nsc L ≤ Fintype.card σ :=
  Nat.sInf_le ⟨σ, inferInstance, inferInstance, N, hacc, rfl⟩
/-- Upper bound on `dsc(L)` from any explicit `FinDFA` accepting `L`. -/
theorem dsc_le_of_finDFA {α σ : Type} [Fintype σ] [DecidableEq σ] (D : FinDFA α σ)
    {L : Language α} (hacc : D.accepts = L) : dsc L ≤ Fintype.card σ :=
  Nat.sInf_le ⟨σ, inferInstance, inferInstance, D, hacc, rfl⟩
/-- Lower bound on `nsc(L)` when `L` has a `FinNFA` and every `FinNFA` for `L` has `≥ m` states. -/
theorem le_nsc_of_exists_and_forall {α : Type} {L : Language α} {m : ℕ}
    (hex : ∃ (σ : Type) (_ : Fintype σ) (_ : DecidableEq σ) (N : FinNFA α σ), N.accepts = L)
    (hmin : ∀ (σ : Type) [Fintype σ] [DecidableEq σ] (N : FinNFA α σ), N.accepts = L → m ≤ Fintype.card σ) :
    m ≤ nsc L :=
  let ⟨σ₀, iF₀, iD₀, N₀, hN₀⟩ := hex
  le_csInf ⟨Fintype.card σ₀, σ₀, iF₀, iD₀, N₀, hN₀, rfl⟩ fun _ ⟨σ, _, _, N, hN, h⟩ => h ▸ hmin σ N hN
/-- Lower bound on `dsc(L)` when `L` has a `FinDFA` and every `FinDFA` for `L` has `≥ m` states. -/
theorem le_dsc_of_exists_and_forall {α : Type} {L : Language α} {m : ℕ}
    (hex : ∃ (σ : Type) (_ : Fintype σ) (_ : DecidableEq σ) (D : FinDFA α σ), D.accepts = L)
    (hmin : ∀ (σ : Type) [Fintype σ] [DecidableEq σ] (D : FinDFA α σ), D.accepts = L → m ≤ Fintype.card σ) :
    m ≤ dsc L :=
  let ⟨σ₀, iF₀, iD₀, D₀, hD₀⟩ := hex
  le_csInf ⟨Fintype.card σ₀, σ₀, iF₀, iD₀, D₀, hD₀, rfl⟩ fun _ ⟨σ, _, _, D, hD, h⟩ => h ▸ hmin σ D hD
/-- For every regular language witnessed by a `FinDFA`, `nsc L ≤ dsc L`. -/
theorem nsc_le_dsc {α : Type} {L : Language α}
    (hex : ∃ (σ : Type) (_ : Fintype σ) (_ : DecidableEq σ) (D : FinDFA α σ), D.accepts = L) : nsc L ≤ dsc L := by
  obtain ⟨σ₀, iF₀, iD₀, D₀, hD₀⟩ := hex
  exact le_csInf ⟨Fintype.card σ₀, σ₀, iF₀, iD₀, D₀, hD₀, rfl⟩ fun _ ⟨_, _, _, D, hD, h⟩ =>
    h ▸ nsc_le_of_finNFA D.toFinNFA (by rw [FinDFA.toFinNFA_accepts, hD])
/-- Midpoint decomposition of `FinNFA.evalFrom` across concatenated words `u ++ v`. -/
theorem finNFA_mem_evalFrom_append_iff {α σ : Type} [DecidableEq σ] (N : FinNFA α σ)
    (S : Finset σ) (u v : List α) (q : σ) : q ∈ N.evalFrom S (u ++ v) ↔ ∃ s ∈ N.evalFrom S u, q ∈ N.evalFrom {s} v := by
  rw [FinNFA.evalFrom_append, FinNFA.mem_evalFrom_iff]
/-- Midpoint decomposition of `FinNFA.accepts` across concatenated words `u ++ v`. -/
theorem finNFA_mem_accepts_append_iff {α σ : Type} [DecidableEq σ] (N : FinNFA α σ) (u v : List α) :
    u ++ v ∈ N.accepts ↔ ∃ s ∈ N.evalFrom N.start u, (N.evalFrom {s} v ∩ N.accept).Nonempty := by
  rw [FinNFA.accepts, FinNFA.acceptsFrom]; change (N.evalFrom N.start (u ++ v) ∩ N.accept).Nonempty ↔ _
  simp only [Finset.Nonempty, Finset.mem_inter]; constructor
  · rintro ⟨q, hq, hqa⟩; obtain ⟨s, hs, hsq⟩ := (finNFA_mem_evalFrom_append_iff N N.start u v q).mp hq
    exact ⟨s, hs, q, hsq, hqa⟩
  · rintro ⟨s, hs, q, hsq, hqa⟩; exact ⟨q, (finNFA_mem_evalFrom_append_iff N N.start u v q).mpr ⟨s, hs, hsq⟩, hqa⟩
/-- Left-step decomposition of `FinDFA.evalFrom` across `u ++ v`. -/
theorem finDFA_evalFrom_append {α σ : Type} (D : FinDFA α σ) (q : σ) (u v : List α) :
    D.evalFrom q (u ++ v) = D.evalFrom (D.evalFrom q u) v := by
  induction u generalizing q with
  | nil => rfl
  | cons a u ih =>
      change D.evalFrom (D.step q a) (u ++ v) = D.evalFrom (D.evalFrom (D.step q a) u) v; exact ih (D.step q a)
/-- Acceptance characterization of `FinDFA.accepts`. -/
theorem finDFA_mem_accepts_iff {α σ : Type} (D : FinDFA α σ) (w : List α) :
    w ∈ D.accepts ↔ D.accept (D.eval w) = true := by change D.eval w ∈ { q | D.accept q = true } ↔ _; rfl
/-- Empty evaluation on `FinDFA`. -/
@[simp] theorem finDFA_evalFrom_nil {α σ : Type} (D : FinDFA α σ) (q : σ) : D.evalFrom q [] = q := rfl
/-- Single-step evaluation on `FinDFA`. -/
@[simp] theorem finDFA_evalFrom_cons {α σ : Type} (D : FinDFA α σ) (q : σ) (a : α)
    (w : List α) : D.evalFrom q (a :: w) = D.evalFrom (D.step q a) w := rfl
/-- `D.eval w` equals `D.evalFrom D.start w`. -/
theorem finDFA_eval_eq {α σ : Type} (D : FinDFA α σ) (w : List α) : D.eval w = D.evalFrom D.start w := rfl
/-- Concatenation decomposition of `FinDFA.eval`. -/
theorem finDFA_eval_append {α σ : Type} (D : FinDFA α σ) (u v : List α) : D.eval (u ++ v) = D.evalFrom (D.eval u) v :=
  finDFA_evalFrom_append D D.start u v
/-- Relabel a `FinNFA` along an equivalence `τ ≃ Fin m` into `Fin k` (`m ≤ k`). -/
def relabelFinNFA {α τ : Type} [DecidableEq τ] {m k : ℕ} (N : FinNFA α τ) (e : τ ≃ Fin m)
    (hm : m ≤ k) : FinNFA α (Fin k) where
  step q a := if hq : q.1 < m then (N.step (e.symm ⟨q.1, hq⟩) a).image
    fun r => ⟨(e r).1, lt_of_lt_of_le (e r).isLt hm⟩ else ∅
  start := N.start.image fun r => ⟨(e r).1, lt_of_lt_of_le (e r).isLt hm⟩
  accept := N.accept.image fun r => ⟨(e r).1, lt_of_lt_of_le (e r).isLt hm⟩
/-- Relabeling preserves accepted languages (`(relabelFinNFA N e hm).accepts = N.accepts`). -/
theorem relabelFinNFA_accepts {α τ : Type} [DecidableEq τ] {m k : ℕ} (N : FinNFA α τ)
    (e : τ ≃ Fin m) (hm : m ≤ k) : (relabelFinNFA N e hm).accepts = N.accepts := by
  let f : τ → Fin k := fun r => ⟨(e r).1, lt_of_lt_of_le (e r).isLt hm⟩
  have hfinj : Function.Injective f := fun r₁ r₂ h => e.injective (Fin.ext (by simpa [f] using congrArg Fin.val h))
  have hstep : ∀ (S : Finset τ) (a : α), (relabelFinNFA N e hm).stepSet (S.image f) a = (N.stepSet S a).image f := by
    intro S a; ext q; simp only [FinNFA.stepSet, Finset.mem_biUnion, Finset.mem_image, relabelFinNFA]; constructor
    · rintro ⟨q₀, ⟨r₀, hr₀, rfl⟩, hq⟩; have hr_lt := (e r₀).isLt
      dsimp only [f] at hq; simp only [hr_lt, ↓reduceDIte, Finset.mem_image] at hq
      obtain ⟨r₁, hr₁, rfl⟩ := hq; rw [show e.symm ⟨(e r₀).1, hr_lt⟩ = r₀ from e.symm_apply_eq.mpr rfl] at hr₁
      exact ⟨r₁, ⟨r₀, hr₀, hr₁⟩, rfl⟩
    · rintro ⟨r₁, ⟨r₀, hr₀, hr₁⟩, rfl⟩; have hr_lt := (e r₀).isLt
      refine ⟨f r₀, ⟨r₀, hr₀, rfl⟩, ?_⟩; simp only [f, hr_lt, ↓reduceDIte, Finset.mem_image]
      exact ⟨r₁, (e.symm_apply_eq.mpr rfl : e.symm ⟨(e r₀).1, hr_lt⟩ = r₀).symm ▸ hr₁, rfl⟩
  have heval : ∀ (w : List α) (S : Finset τ), (relabelFinNFA N e hm).evalFrom (S.image f) w =
      (N.evalFrom S w).image f := by
    intro w; induction w with
    | nil => intro _; rfl | cons _ _ ih => intro S; rw [FinNFA.evalFrom, FinNFA.evalFrom, hstep, ih]
  ext w; change ((relabelFinNFA N e hm).evalFrom (N.start.image f) w ∩ N.accept.image f).Nonempty ↔
    (N.evalFrom N.start w ∩ N.accept).Nonempty
  rw [heval]; constructor
  · rintro ⟨q, hq⟩; rw [Finset.mem_inter, Finset.mem_image, Finset.mem_image] at hq
    obtain ⟨⟨r₁, hr₁, rfl⟩, ⟨r₂, hr₂, heq⟩⟩ := hq; exact ⟨r₁, Finset.mem_inter.mpr ⟨hr₁, hfinj heq.symm ▸ hr₂⟩⟩
  · rintro ⟨r, hr⟩; rw [Finset.mem_inter] at hr
    exact ⟨f r, Finset.mem_inter.mpr ⟨Finset.mem_image.mpr ⟨r, hr.1, rfl⟩, Finset.mem_image.mpr ⟨r, hr.2, rfl⟩⟩⟩
end StateComplexity
/-! ## Section 2: Glaister–Shallit (1996) Extended Fooling Sets & Dependency Graph `G_L` -/
section FoolingAndDependencyGraph
/-- Classical fooling set (`Birget '92`): every `(x_i, y_i) ∈ L`, and for `i ≠ j`, both `x_i ++ y_j, x_j ++ y_i ∉ L`. -/
def IsFoolingSet {α : Type} (L : Language α) {m : ℕ} (pairs : Fin m → List α × List α) : Prop :=
  (∀ i : Fin m, (pairs i).1 ++ (pairs i).2 ∈ L) ∧ (∀ i j : Fin m, i ≠ j →
    (pairs i).1 ++ (pairs j).2 ∉ L ∧ (pairs j).1 ++ (pairs i).2 ∉ L)
/-- Glaister–Shallit (`1996`) extended fooling set (`x_i ++ y_i ∈ L` and `x_i ++ y_j ∉ L ∨ x_j ++ y_i ∉ L`). -/
def IsExtFoolingSet {α : Type} (L : Language α) {m : ℕ} (pairs : Fin m → List α × List α) : Prop :=
  (∀ i : Fin m, (pairs i).1 ++ (pairs i).2 ∈ L) ∧ (∀ i j : Fin m, i ≠ j →
    (pairs i).1 ++ (pairs j).2 ∉ L ∨ (pairs j).1 ++ (pairs i).2 ∉ L)
/-- Every classical fooling set is an extended fooling set. -/
theorem IsFoolingSet.toExt {α : Type} {L : Language α} {m : ℕ}
    {pairs : Fin m → List α × List α} (h : IsFoolingSet L pairs) : IsExtFoolingSet L pairs :=
  ⟨h.1, fun i j hij => Or.inl (h.2 i j hij).1⟩
/-- Classical fooling-set number `FS(L)` (`0` if unbounded). -/
noncomputable def fsNum {α : Type} (L : Language α) : ℕ :=
  sSup { m : ℕ | ∃ p : Fin m → List α × List α, IsFoolingSet L p }
/-- Extended fooling-set number `EFS(L)` (`0` if unbounded). -/
noncomputable def efsNum {α : Type} (L : Language α) : ℕ :=
  sSup { m : ℕ | ∃ p : Fin m → List α × List α, IsExtFoolingSet L p }
/-- **Glaister–Shallit (1996) Extended Fooling Set LB:** any EFS `pairs : Fin m → _` for `N.accepts` gives `m ≤ |σ|`. -/
theorem extFoolingSet_card_le_finNFA {α σ : Type} [Fintype σ] [DecidableEq σ] (N : FinNFA α σ)
    {L : Language α} (hacc : N.accepts = L) {m : ℕ} {pairs : Fin m → List α × List α} (hefs : IsExtFoolingSet L pairs) :
    m ≤ Fintype.card σ := by
  classical
  have hmid : ∀ i : Fin m, ∃ s : σ,
      s ∈ N.evalFrom N.start (pairs i).1 ∧ (N.evalFrom {s} (pairs i).2 ∩ N.accept).Nonempty := by
    intro i; have hmem : (pairs i).1 ++ (pairs i).2 ∈ N.accepts := (by rw [hacc]; exact hefs.1 i)
    exact (finNFA_mem_accepts_append_iff N (pairs i).1 (pairs i).2).mp hmem
  let pick : Fin m → σ := fun i => Classical.choose (hmid i); have hinj : Function.Injective pick := by
    intro i j hij; by_contra hne; have hi := Classical.choose_spec (hmid i); have hj := Classical.choose_spec (hmid j)
    have hpij : (pairs i).1 ++ (pairs j).2 ∈ L := by
      rw [← hacc, finNFA_mem_accepts_append_iff]; refine ⟨pick i, hi.1, ?_⟩; simpa [pick, hij] using hj.2
    have hpji : (pairs j).1 ++ (pairs i).2 ∈ L := by
      rw [← hacc, finNFA_mem_accepts_append_iff]; refine ⟨pick j, hj.1, ?_⟩; simpa [pick, hij] using hi.2
    rcases hefs.2 i j hne with hno | hno <;> [exact hno hpij; exact hno hpji]
  simpa [Fintype.card_fin] using Fintype.card_le_of_injective pick hinj
/-- Left-quotient equivalence relation `u₁ ~_L u₂` on prefixes (`∀ v, u₁ ++ v ∈ L ↔ u₂ ++ v ∈ L`). -/
def leftEquiv {α : Type} (L : Language α) (u₁ u₂ : List α) : Prop := ∀ v : List α, u₁ ++ v ∈ L ↔ u₂ ++ v ∈ L
/-- Right-quotient equivalence relation `v₁ ≈_L v₂` on suffixes (`∀ u, u ++ v₁ ∈ L ↔ u ++ v₂ ∈ L`). -/
def rightEquiv {α : Type} (L : Language α) (v₁ v₂ : List α) : Prop := ∀ u : List α, u ++ v₁ ∈ L ↔ u ++ v₂ ∈ L
/-- Left vertex set of the canonical dependency graph `G_L` (left quotients). -/
def DepLeft {α : Type} (L : Language α) : Type := Quot (leftEquiv L)
/-- Right vertex set of the canonical dependency graph `G_L` (right quotients). -/
def DepRight {α : Type} (L : Language α) : Type := Quot (rightEquiv L)
/-- Canonical bipartite edge predicate `([u], [v]) ∈ E(G_L) ↔ u ++ v ∈ L`. -/
def depEdge {α : Type} (L : Language α) : DepLeft L → DepRight L → Prop := Quot.lift
    (fun u => Quot.lift (fun v => u ++ v ∈ L) (fun _ _ hv => propext (hv u)))
    (fun _ _ hu => funext fun q => Quot.inductionOn q fun v => propext (hu v))
/-- `depEdge L (Quot.mk _ u) (Quot.mk _ v)` simplifies to `u ++ v ∈ L`. -/
theorem depEdge_mk {α : Type} (L : Language α) (u v : List α) :
    depEdge L (Quot.mk (leftEquiv L) u) (Quot.mk (rightEquiv L) v) ↔ u ++ v ∈ L :=
  Iff.rfl
/-- A `k`-biclique edge cover of the canonical dependency graph `G_L`. -/
def IsDepBicliqueCover {α : Type} (L : Language α) (k : ℕ)
    (X : Fin k → DepLeft L → Prop) (Y : Fin k → DepRight L → Prop) : Prop :=
  (∀ r : Fin k, ∀ a b, X r a → Y r b → depEdge L a b) ∧ (∀ a b, depEdge L a b → ∃ r : Fin k, X r a ∧ Y r b)
/-- Minimum biclique cover dimension `d(G_L)` of dependency graph `G_L` (`0` if no finite cover exists). -/
noncomputable def depGraphDim {α : Type} (L : Language α) : ℕ := sInf { k : ℕ | ∃ X Y, IsDepBicliqueCover L k X Y }
/-- **Upper Bound `d(G_L) ≤ |σ|` from any `FinNFA` `N` for `L`:** each state `q` gives a biclique in `G_L`. -/
theorem depGraphDim_le_of_finNFA {α σ : Type} [DecidableEq σ] (N : FinNFA α σ)
    {L : Language α} (hacc : N.accepts = L) {k : ℕ} (e : σ ≃ Fin k) : depGraphDim L ≤ k := by
  let X : Fin k → DepLeft L → Prop := fun r a =>
    ∃ u : List α, Quot.mk (leftEquiv L) u = a ∧ e.symm r ∈ N.evalFrom N.start u
  let Y : Fin k → DepRight L → Prop := fun r b =>
    ∃ v : List α, Quot.mk (rightEquiv L) v = b ∧ (N.evalFrom {e.symm r} v ∩ N.accept).Nonempty
  apply Nat.sInf_le; refine ⟨X, Y, ?_, ?_⟩
  · rintro r a b ⟨u, rfl, hu⟩ ⟨v, rfl, hv⟩; rw [depEdge_mk, ← hacc, finNFA_mem_accepts_append_iff]
    exact ⟨e.symm r, hu, hv⟩
  · intro a b hab; refine Quot.inductionOn a (fun u => Quot.inductionOn b (fun v huv => ?_)) hab
    rw [depEdge_mk, ← hacc, finNFA_mem_accepts_append_iff] at huv; obtain ⟨s, hsu, hsv⟩ := huv
    refine ⟨e s, ⟨u, rfl, ?_⟩, ⟨v, rfl, ?_⟩⟩ <;> simpa using ‹_›
/-- **EFS ≤ Biclique Cover (`d(G_L)`):** each biclique `(X_r, Y_r)` contains at most one EFS pair `([x_i], [y_i])`. -/
theorem extFoolingSet_card_le_depBicliqueCover {α : Type} {L : Language α} {k : ℕ}
    {X : Fin k → DepLeft L → Prop} {Y : Fin k → DepRight L → Prop}
    (hcov : IsDepBicliqueCover L k X Y) {m : ℕ} {pairs : Fin m → List α × List α} (hefs : IsExtFoolingSet L pairs) :
    m ≤ k := by
  classical
  have hpick : ∀ i : Fin m, ∃ r : Fin k,
      X r (Quot.mk (leftEquiv L) (pairs i).1) ∧ Y r (Quot.mk (rightEquiv L) (pairs i).2) := by
    intro i; exact hcov.2 _ _ ((depEdge_mk L _ _).mpr (hefs.1 i))
  let f : Fin m → Fin k := fun i => Classical.choose (hpick i); have hinj : Function.Injective f := by
    intro i j hij; by_contra hne; have hi := Classical.choose_spec (hpick i); have hj := Classical.choose_spec (hpick j)
    have hrj : Y (f i) (Quot.mk (rightEquiv L) (pairs j).2) := hij ▸ hj.2
    have hri : X (f i) (Quot.mk (leftEquiv L) (pairs j).1) := hij ▸ hj.1
    have hpij : (pairs i).1 ++ (pairs j).2 ∈ L := (depEdge_mk L _ _).mp (hcov.1 (f i) _ _ hi.1 hrj)
    have hpji : (pairs j).1 ++ (pairs i).2 ∈ L := (depEdge_mk L _ _).mp (hcov.1 (f i) _ _ hri hi.2)
    rcases hefs.2 i j hne with hno | hno <;> [exact hno hpij; exact hno hpji]
  simpa [Fintype.card_fin] using Fintype.card_le_of_injective f hinj
/-- **Gruber–Holzer (2006) / Glaister–Shallit (1996) Hierarchy:** `fsNum L ≤ efsNum L ≤ depGraphDim L ≤ nsc L`. -/
theorem fs_le_efs_le_depGraphDim_le_nsc {α : Type} {L : Language α}
    (hex : ∃ (σ : Type) (_ : Fintype σ) (_ : DecidableEq σ) (N : FinNFA α σ), N.accepts = L) :
    fsNum L ≤ efsNum L ∧ efsNum L ≤ depGraphDim L ∧ depGraphDim L ≤ nsc L := by
  obtain ⟨σ₀, iF₀, iD₀, N₀, hN₀⟩ := hex
  have hBddEFS : BddAbove { m : ℕ | ∃ p : Fin m → List α × List α, IsExtFoolingSet L p } :=
    ⟨Fintype.card σ₀, fun _ ⟨_, hm⟩ => extFoolingSet_card_le_finNFA N₀ hN₀ hm⟩
  have hdep_ne : ({ k : ℕ | ∃ X Y, IsDepBicliqueCover L k X Y }).Nonempty := by
    let e := Fintype.equivFin σ₀
    exact ⟨Fintype.card σ₀, fun r a => ∃ u, Quot.mk _ u = a ∧ e.symm r ∈ N₀.evalFrom N₀.start u,
      fun r b => ∃ v, Quot.mk _ v = b ∧ (N₀.evalFrom {e.symm r} v ∩ N₀.accept).Nonempty,
      fun _ _ _ ⟨u, hu, h1⟩ ⟨v, hv, h2⟩ => by
        subst hu; subst hv; rw [depEdge_mk, ← hN₀, finNFA_mem_accepts_append_iff]; exact ⟨_, h1, h2⟩,
      fun a b => Quot.inductionOn a fun u => Quot.inductionOn b fun v huv => by
        rw [depEdge_mk, ← hN₀, finNFA_mem_accepts_append_iff] at huv; obtain ⟨s, h1, h2⟩ := huv
        exact ⟨e s, ⟨u, rfl, by simpa using h1⟩, ⟨v, rfl, by simpa using h2⟩⟩⟩
  exact ⟨csSup_le ⟨0, fun i => i.elim0, ⟨fun i => i.elim0, fun i => i.elim0⟩⟩
      fun _ ⟨_, hp⟩ => le_csSup hBddEFS ⟨_, hp.toExt⟩,
    csSup_le ⟨0, ⟨fun i => i.elim0, ⟨fun i => i.elim0, fun i => i.elim0⟩⟩⟩
      fun _ ⟨_, hefs⟩ => le_csInf hdep_ne fun _ ⟨_, _, hcov⟩ => extFoolingSet_card_le_depBicliqueCover hcov hefs,
    le_csInf ⟨Fintype.card σ₀, σ₀, iF₀, iD₀, N₀, hN₀, rfl⟩
      fun _ ⟨σ, _, _, N, hN, h⟩ => h ▸ depGraphDim_le_of_finNFA N hN (Fintype.equivFin σ)⟩
/-- Helper for deriving `m ≤ efsNum L` from an explicit extended fooling set when `L` is regular. -/
theorem le_efsNum_of_finNFA {α σ : Type} [Fintype σ] [DecidableEq σ] (N : FinNFA α σ)
    {L : Language α} (hacc : N.accepts = L) {m : ℕ} {pairs : Fin m → List α × List α} (hefs : IsExtFoolingSet L pairs) :
    m ≤ efsNum L := le_csSup ⟨Fintype.card σ, fun _ ⟨_, hk⟩ => extFoolingSet_card_le_finNFA N hacc hk⟩ ⟨pairs, hefs⟩
/-- Helper for deriving `m ≤ fsNum L` from an explicit classical fooling set when `L` is regular. -/
theorem le_fsNum_of_finNFA {α σ : Type} [Fintype σ] [DecidableEq σ] (N : FinNFA α σ)
    {L : Language α} (hacc : N.accepts = L) {m : ℕ} {pairs : Fin m → List α × List α} (hfs : IsFoolingSet L pairs) :
    m ≤ fsNum L := le_csSup ⟨Fintype.card σ, fun _ ⟨_, hk⟩ => extFoolingSet_card_le_finNFA N hacc hk.toExt⟩ ⟨pairs, hfs⟩
/-- Finite-rectangle helper: a `Fin k` rectangle cover of `{(u, v) | u ++ v ∈ L}` yields `depGraphDim L ≤ k`. -/
theorem depGraphDim_le_of_rectangles {α : Type} {L : Language α} {k : ℕ} (A B : Fin k → List α → Prop)
    (hsound : ∀ r u v, A r u → B r v → u ++ v ∈ L) (hcover : ∀ u v, u ++ v ∈ L → ∃ r : Fin k, A r u ∧ B r v) :
    depGraphDim L ≤ k := by
  let X : Fin k → DepLeft L → Prop := fun r a => ∃ u, Quot.mk (leftEquiv L) u = a ∧ A r u
  let Y : Fin k → DepRight L → Prop := fun r b => ∃ v, Quot.mk (rightEquiv L) v = b ∧ B r v; apply Nat.sInf_le
  refine ⟨X, Y, ?_, ?_⟩
  · rintro r a b ⟨u, rfl, hu⟩ ⟨v, rfl, hv⟩; exact (depEdge_mk L u v).mpr (hsound r u v hu hv)
  · intro a b hab; refine Quot.inductionOn a (fun u => Quot.inductionOn b (fun v huv => ?_)) hab
    obtain ⟨r, hu, hv⟩ := hcover u v ((depEdge_mk L u v).mp huv); exact ⟨r, ⟨u, rfl, hu⟩, ⟨v, rfl, hv⟩⟩
end FoolingAndDependencyGraph
/-! ## Section 3: Jiang–Ravikumar (`1993`) Shared Tableau Reduction Core -/
section JR93SharedReduction
/-- Branch tag unifying the four padded tableau branches (`STAR`, `NOACC`, `START`, `WIN`). -/
inductive JRBranch (W B : ℕ) where | star | noAcc | start | win (ph : Fin W) (bb : Fin B) deriving DecidableEq
private def jrBranchEquiv (W B : ℕ) : JRBranch W B ≃ (Unit ⊕ Unit ⊕ Unit ⊕ (Fin W × Fin B)) :=
  { toFun := fun | .star => .inl () | .noAcc => .inr (.inl ()) | .start => .inr (.inr (.inl ()))
                 | .win p b => .inr (.inr (.inr (p, b)))
    invFun := fun | .inl () => .star | .inr (.inl ()) => .noAcc | .inr (.inr (.inl ())) => .start
                  | .inr (.inr (.inr (p, b))) => .win p b
    left_inv := fun x => by cases x <;> rfl, right_inv := fun y => by rcases y with _ | _ | _ | ⟨_, _⟩ <;> rfl }
instance instFintypeJRBranch (W B : ℕ) : Fintype (JRBranch W B) := Fintype.ofEquiv _ (jrBranchEquiv W B).symm
/-- Shared reduction alphabet (`dollar`, `hash`, branch tags, and symbol codes `Fin S`). -/
inductive JRAlph (W B S : ℕ) where | dollar | hash | tag (br : JRBranch W B) | sym (s : Fin S) deriving DecidableEq
private def jrAlphEquiv (W B S : ℕ) : JRAlph W B S ≃ (Unit ⊕ Unit ⊕ JRBranch W B ⊕ Fin S) where
  toFun | .dollar => .inl () | .hash => .inr (.inl ()) | .tag b => .inr (.inr (.inl b)) | .sym s => .inr (.inr (.inr s))
  invFun | .inl () => .dollar | .inr (.inl ()) => .hash
         | .inr (.inr (.inl b)) => .tag b | .inr (.inr (.inr s)) => .sym s
  left_inv x := by cases x <;> rfl
  right_inv y := by rcases y with _ | _ | _ | _ <;> rfl
instance instFintypeJRAlph (W B S : ℕ) : Fintype (JRAlph W B S) := Fintype.ofEquiv _ (jrAlphEquiv W B S).symm
/-- Active fooling-set states indexed by reachable `winWT` keys `KW`. -/
inductive JRFState (W B K_pad : ℕ) (KW : Type) where
  | qStart | qTag (br : JRBranch W B) | pre (br : JRBranch W B) (r : Fin K_pad)
  | accTop | qEndAcc | noAcc (rem : Fin (W + 1)) | winMod (rem : Fin W) (bb : Fin B)
  | winWT (k : Fin (W - 2)) (w : KW) deriving DecidableEq
private def jrFStateEquiv (W B K_pad : ℕ) (KW : Type) : JRFState W B K_pad KW ≃
    (Unit ⊕ JRBranch W B ⊕ (JRBranch W B × Fin K_pad) ⊕ Unit ⊕ Unit ⊕ Fin (W + 1) ⊕
      (Fin W × Fin B) ⊕ (Fin (W - 2) × KW)) where
  toFun | .qStart => .inl () | .qTag br => .inr (.inl br) | .pre br r => .inr (.inr (.inl (br, r)))
        | .accTop => .inr (.inr (.inr (.inl ()))) | .qEndAcc => .inr (.inr (.inr (.inr (.inl ()))))
        | .noAcc rem => .inr (.inr (.inr (.inr (.inr (.inl rem)))))
        | .winMod rem bb => .inr (.inr (.inr (.inr (.inr (.inr (.inl (rem, bb)))))))
        | .winWT k w => .inr (.inr (.inr (.inr (.inr (.inr (.inr (k, w)))))))
  invFun | .inl () => .qStart | .inr (.inl br) => .qTag br | .inr (.inr (.inl (br, r))) => .pre br r
         | .inr (.inr (.inr (.inl ()))) => .accTop | .inr (.inr (.inr (.inr (.inl ())))) => .qEndAcc
         | .inr (.inr (.inr (.inr (.inr (.inl rem))))) => .noAcc rem
         | .inr (.inr (.inr (.inr (.inr (.inr (.inl (rem, bb))))))) => .winMod rem bb
         | .inr (.inr (.inr (.inr (.inr (.inr (.inr (k, w))))))) => .winWT k w
  left_inv x := by cases x <;> rfl
  right_inv y := by rcases y with _ | _ | ⟨_, _⟩ | _ | _ | _ | ⟨_, _⟩ | ⟨_, _⟩ <;> rfl
instance instFintypeJRFState (W B K_pad : ℕ) (KW : Type) [Fintype KW] :
    Fintype (JRFState W B K_pad KW) := Fintype.ofEquiv _ (jrFStateEquiv W B K_pad KW).symm
/-- Skipped intermediate states (`card = 2 * W + S * B + S * S * B = K_pad`). -/
inductive JRBState (W B S : ℕ) where
  | accRem (r : Fin W) | startQ (d : Fin W) | winGA (a : Fin S) (bb : Fin B) | winGAB (a b : Fin S) (bb : Fin B)
  deriving DecidableEq
private def jrBStateEquiv (W B S : ℕ) :
    JRBState W B S ≃ (Fin W ⊕ Fin W ⊕ (Fin S × Fin B) ⊕ (Fin S × Fin S × Fin B)) where
  toFun | .accRem r => .inl r | .startQ d => .inr (.inl d)
        | .winGA a b => .inr (.inr (.inl (a, b))) | .winGAB a b c => .inr (.inr (.inr (a, b, c)))
  invFun | .inl r => .accRem r | .inr (.inl d) => .startQ d
         | .inr (.inr (.inl (a, b))) => .winGA a b | .inr (.inr (.inr (a, b, c))) => .winGAB a b c
  left_inv x := by cases x <;> rfl
  right_inv y := by rcases y with _ | _ | ⟨_, _⟩ | ⟨_, _, _⟩ <;> rfl
instance instFintypeJRBState (W B S : ℕ) : Fintype (JRBState W B S) := Fintype.ofEquiv _ (jrBStateEquiv W B S).symm
/-- Exact state cardinality of skipped `JRBState` (`2 * W + S * B + S * S * B`). -/
theorem card_jrBState (W B S : ℕ) : Fintype.card (JRBState W B S) = 2 * W + S * B + S * S * B := by
  rw [Fintype.card_congr (jrBStateEquiv W B S)]; simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]; ring
/-- Full state type of `jrReductionDFA`: `none` is dead, `inl` active, `inr` skipped. -/
abbrev JRState (W B S K_pad : ℕ) (KW : Type) : Type := Option (JRFState W B K_pad KW ⊕ JRBState W B S)
/-- Bit-width `B ≥ 2` with `|TapeSym Q Γ| < 2 ^ B`. -/
def jrBits (Q Γ : Type) [Fintype Q] [Fintype Γ] : ℕ := max 2 (Nat.clog 2 (Fintype.card (TapeSym Q Γ)) + 1)
/-- Bit-width `jrBits Q Γ` is at least `2`. -/
theorem jrBits_ge_two (Q Γ : Type) [Fintype Q] [Fintype Γ] : 2 ≤ jrBits Q Γ := le_max_left _ _
/-- `TapeSym Q Γ` injects strictly into `Fin (2 ^ jrBits Q Γ)`. -/
theorem card_tapeSym_lt_pow (Q Γ : Type) [Fintype Q] [Fintype Γ] : Fintype.card (TapeSym Q Γ) < 2 ^ jrBits Q Γ := by
  have h2 := jrBits_ge_two Q Γ; have h1 : Nat.clog 2 (Fintype.card (TapeSym Q Γ)) ≤ jrBits Q Γ - 1 := by
    have := le_max_right 2 (Nat.clog 2 (Fintype.card (TapeSym Q Γ)) + 1)
    change Nat.clog 2 (Fintype.card (TapeSym Q Γ)) + 1 ≤ jrBits Q Γ at this; omega
  have hh := le_trans (Nat.le_pow_clog (by decide : 1 < 2) _) (Nat.pow_le_pow_right (by omega) h1)
  have hpow : 2 ^ jrBits Q Γ = 2 ^ (jrBits Q Γ - 1) * 2 := by
    conv_lhs => rw [show jrBits Q Γ = (jrBits Q Γ - 1) + 1 by omega, pow_succ]
  have hpos : 0 < 2 ^ (jrBits Q Γ - 1) := Nat.one_le_pow _ _ (by omega); omega
/-- Canonical injective encoding of `TapeSym Q Γ` into `Fin (2 ^ jrBits Q Γ)` sending `.delim ↦ 0`. -/
noncomputable def jrEncSym {Q Γ : Type} [Fintype Q] [Fintype Γ] (t : TapeSym Q Γ) : Fin (2 ^ jrBits Q Γ) :=
  let hlt := card_tapeSym_lt_pow Q Γ; let hcard := card_tapeSym Q Γ; match t with
  | .delim => ⟨0, Nat.one_le_pow _ _ (by omega)⟩
  | .cell a h =>
      ⟨1 + (Fintype.equivFin (Γ × Option Q) (a, h)).val, by
        have h0 := (Fintype.equivFin (Γ × Option Q) (a, h)).isLt
        have h1 : (Fintype.equivFin (Γ × Option Q) (a, h)).val < Fintype.card Γ * (1 + Fintype.card Q) :=
          lt_of_lt_of_eq h0 (by rw [Fintype.card_prod, Fintype.card_option, Nat.add_comm])
        rw [hcard] at hlt; omega⟩
/-- Partial inverse decoding `Fin (2 ^ jrBits Q Γ)` back into `Option (TapeSym Q Γ)`. -/
noncomputable def jrDecSym {Q Γ : Type} [Fintype Q] [Fintype Γ] (s : Fin (2 ^ jrBits Q Γ)) : Option (TapeSym Q Γ) :=
  if s.val = 0 then some .delim
  else if h : s.val - 1 < Fintype.card (Γ × Option Q) then
    let p := (Fintype.equivFin (Γ × Option Q)).symm ⟨s.val - 1, h⟩; some (.cell p.1 p.2)
  else none
/-- `jrDecSym` is a left inverse to `jrEncSym`. -/
theorem jrDecSym_encSym {Q Γ : Type} [Fintype Q] [Fintype Γ] (t : TapeSym Q Γ) : jrDecSym (jrEncSym t) = some t := by
  cases t with
  | delim => simp [jrEncSym, jrDecSym]
  | cell a h =>
      simp only [jrEncSym, jrDecSym]; have hne0 : 1 + (Fintype.equivFin (Γ × Option Q) (a, h)).val ≠ 0 := (by omega)
      have hlt : 1 + (Fintype.equivFin (Γ × Option Q) (a, h)).val - 1 < Fintype.card (Γ × Option Q) := by
        simpa using (Fintype.equivFin (Γ × Option Q) (a, h)).isLt
      simp only [hne0, ↓reduceIte, hlt, ↓reduceDIte]
      have hfin : (⟨1 + (Fintype.equivFin (Γ × Option Q) (a, h)).val - 1, hlt⟩ :
          Fin (Fintype.card (Γ × Option Q))) = Fintype.equivFin (Γ × Option Q) (a, h) := Fin.ext (by dsimp only; omega)
      rw [hfin, Equiv.symm_apply_apply]
/-- `jrEncSym` is injective on `TapeSym Q Γ`. -/
theorem jrEncSym_injective {Q Γ : Type} [Fintype Q] [Fintype Γ] :
    Function.Injective (jrEncSym (Q := Q) (Γ := Γ)) := fun _ _ h => by
  have := congrArg jrDecSym h; rw [jrDecSym_encSym, jrDecSym_encSym] at this; exact Option.some.inj this
/-- Accepting-symbol predicate lifted to `Fin (2 ^ B)`. -/
noncomputable def jrIsAccFin {Q Γ : Type} [Fintype Q] [Fintype Γ] [DecidableEq Q]
    (M : ExpSpaceTM Q Γ) (s : Fin (2 ^ jrBits Q Γ)) : Bool :=
  match jrDecSym s with | some (.cell _ (some q)) => decide (q = M.qAccept) | _ => false
/-- Local window step lifted to `Fin (2 ^ B)` (`0` whenever middle is `.delim` or dummy). -/
noncomputable def jrLocalNextFin {Q Γ : Type} [Fintype Q] [Fintype Γ]
    (M : ExpSpaceTM Q Γ) (a b c : Fin (2 ^ jrBits Q Γ)) : Fin (2 ^ jrBits Q Γ) :=
  match jrDecSym a, jrDecSym b, jrDecSym c with
  | some ta, some tb, some tc => jrEncSym (M.localNext ta tb tc) | _, _, _ => ⟨0, Nat.one_le_pow _ _ (by omega)⟩
/-- Boundary delimiter transition identity for `jrLocalNextFin`. -/
theorem jrLocalNextFin_delim {Q Γ : Type} [Fintype Q] [Fintype Γ] (M : ExpSpaceTM Q Γ) (a c : Fin (2 ^ jrBits Q Γ)) :
    jrLocalNextFin M a ⟨0, Nat.one_le_pow _ _ (by omega)⟩ c = ⟨0, Nat.one_le_pow _ _ (by omega)⟩ := by
  unfold jrLocalNextFin
  have hdec0 : jrDecSym (⟨0, Nat.one_le_pow _ _ (by omega)⟩ : Fin (2 ^ jrBits Q Γ)) = some .delim := by simp [jrDecSym]
  rw [hdec0]; cases jrDecSym a <;> cases jrDecSym c <;> simp [ExpSpaceTM.localNext, jrEncSym]
/-- Recursive little-endian bit-assembler `< 2 ^ b`. -/
def jrOfBits : ℕ → (ℕ → Bool) → ℕ
  | 0, _ => 0 | b + 1, f => (if f 0 then 1 else 0) + 2 * jrOfBits b (fun j => f (j + 1))
/-- `jrOfBits b f` is strictly less than `2 ^ b`. -/
theorem jrOfBits_lt (b : ℕ) (f : ℕ → Bool) : jrOfBits b f < 2 ^ b := by
  induction b generalizing f with
  | zero => exact Nat.zero_lt_one
  | succ b ih => have ih' := ih (fun j => f (j + 1)); rw [jrOfBits, Nat.pow_succ]; cases f 0 <;> simp <;> omega
/-- Exact bit-extraction identity for `jrOfBits`. -/
theorem jrOfBits_testBit (b : ℕ) (f : ℕ → Bool) (k : ℕ) (hk : k < b) : (jrOfBits b f).testBit k = f k := by
  induction b generalizing f k with
  | zero => omega
  | succ b ih =>
      rw [jrOfBits]; cases k with
      | zero => cases hb : f 0 <;> simp [Nat.testBit_zero]
      | succ k =>
          rw [Nat.testBit_succ]; cases hb : f 0
          · simp only [Bool.false_eq_true, ↓reduceIte, Nat.zero_add, Nat.mul_div_right _ (by decide : 0 < 2)]
            exact ih (fun j => f (j + 1)) k (by omega)
          · simp only [↓reduceIte, Nat.add_comm 1, Nat.mul_add_div (by decide : 0 < 2)]
            simpa using ih (fun j => f (j + 1)) k (by omega)
/-- Extensionality on `Fin (2 ^ B)` via `Nat.testBit`. -/
theorem fin_pow2_eq_of_testBit {B : ℕ} {x y : Fin (2 ^ B)}
    (h : ∀ j : Fin B, x.val.testBit j.val = y.val.testBit j.val) : x = y := by
  apply Fin.ext; apply Nat.eq_of_testBit_eq; intro k; by_cases hk : k < B
  · exact h ⟨k, hk⟩
  · have hle := Nat.pow_le_pow_right (by decide : 1 ≤ 2) (Nat.not_lt.mp hk)
    exact (Nat.testBit_lt_two_pow (lt_of_lt_of_le x.isLt hle)).trans
      (Nat.testBit_lt_two_pow (lt_of_lt_of_le y.isLt hle)).symm
/-- Bit predicate on `Fin (2 ^ B)`. -/
def jrBit {B : ℕ} (s : Fin (2 ^ B)) (bb : Fin B) : Bool := s.val.testBit bb.val
/-- Tournament symbol `vecF(B, bb)` (`bit j = decide (bb ≤ j)`). -/
def jrVecF (B : ℕ) (bb : Fin B) : Fin (2 ^ B) := ⟨jrOfBits B (fun j => decide (bb.val ≤ j)), jrOfBits_lt B _⟩
/-- Tournament symbol `vecT(B, bb)` (`bit j = decide (j < bb)`). -/
def jrVecT (B : ℕ) (bb : Fin B) : Fin (2 ^ B) := ⟨jrOfBits B (fun j => decide (j < bb.val)), jrOfBits_lt B _⟩
/-- All-`1`s symbol (`bit j = true` for all `j < B`). -/
def jrAllOnes (B : ℕ) : Fin (2 ^ B) := ⟨jrOfBits B (fun _ => true), jrOfBits_lt B _⟩
/-- Single-bit `1 << bb` symbol (`bit j = decide (j = bb)`). -/
def jrOneBit (B : ℕ) (bb : Fin B) : Fin (2 ^ B) := ⟨jrOfBits B (fun j => decide (j = bb.val)), jrOfBits_lt B _⟩
/-- Bit-level specification of `jrVecF`. -/
@[simp] theorem jrBit_jrVecF (B : ℕ) (bb j : Fin B) :
    jrBit (jrVecF B bb) j = decide (bb.val ≤ j.val) := jrOfBits_testBit B _ j.val j.isLt
/-- Bit-level specification of `jrVecT`. -/
@[simp] theorem jrBit_jrVecT (B : ℕ) (bb j : Fin B) :
    jrBit (jrVecT B bb) j = decide (j.val < bb.val) := jrOfBits_testBit B _ j.val j.isLt
/-- Bit-level specification of `jrAllOnes`. -/
@[simp] theorem jrBit_jrAllOnes (B : ℕ) (j : Fin B) : jrBit (jrAllOnes B) j = true := jrOfBits_testBit B _ j.val j.isLt
/-- Bit-level specification of `jrOneBit`. -/
@[simp] theorem jrBit_jrOneBit (B : ℕ) (bb j : Fin B) :
    jrBit (jrOneBit B bb) j = decide (j.val = bb.val) := jrOfBits_testBit B _ j.val j.isLt
/-- Reachable `(tb, bb)` keys for `winWT`: guaranteed reachable from `qStart` for any `M`. -/
noncomputable def jrWinWTKey {Q Γ : Type} [Fintype Q] [Fintype Γ] (M : ExpSpaceTM Q Γ) : Type :=
  { p : Bool × Fin (jrBits Q Γ) // ∃ a b c : Fin (2 ^ jrBits Q Γ), jrBit (jrLocalNextFin M a b c) p.2 = p.1 }
-- Fintype instance for `jrWinWTKey M`.
noncomputable instance instFintypeJRWinWTKey {Q Γ : Type} [Fintype Q] [Fintype Γ] (M : ExpSpaceTM Q Γ) :
    Fintype (jrWinWTKey M) := by classical exact Subtype.fintype _
-- DecidableEq instance for `jrWinWTKey M`.
noncomputable instance instDecidableEqJRWinWTKey {Q Γ : Type} [Fintype Q] [Fintype Γ] (M : ExpSpaceTM Q Γ) :
    DecidableEq (jrWinWTKey M) := fun a b => decidable_of_iff (a.1 = b.1) Subtype.ext_iff.symm
/-- Padding depth `K_pad = 2 * W + B * S + B * S^2` (exact cardinality of `JRBState W B S`). -/
def jrKPad (W B S : ℕ) : ℕ := 2 * W + S * B + S * S * B
private abbrev JRAlphM (Q Γ : Type) [Fintype Q] [Fintype Γ] (L : ℕ) := JRAlph (L + 2) (jrBits Q Γ) (2 ^ jrBits Q Γ)
private abbrev JRFStateM {Q Γ : Type} [Fintype Q] [Fintype Γ] (M : ExpSpaceTM Q Γ) (L : ℕ) :=
  JRFState (L + 2) (jrBits Q Γ) (jrKPad (L + 2) (jrBits Q Γ) (2 ^ jrBits Q Γ)) (jrWinWTKey M)
private abbrev JRBStateM (Q Γ : Type) [Fintype Q] [Fintype Γ] (L : ℕ) := JRBState (L + 2) (jrBits Q Γ) (2 ^ jrBits Q Γ)
/-- Branch target state reached after reading the `K_pad + 1` `.dollar` prefix. -/
def jrBranchTarget {Q Γ : Type} [Fintype Q] [Fintype Γ] (M : ExpSpaceTM Q Γ) (L : ℕ) (hL : 1 ≤ L) :
    JRBranch (L + 2) (jrBits Q Γ) →
      JRFState (L + 2) (jrBits Q Γ) (jrKPad (L + 2) (jrBits Q Γ) (2 ^ jrBits Q Γ)) (jrWinWTKey M) ⊕
        JRBState (L + 2) (jrBits Q Γ) (2 ^ jrBits Q Γ)
  | .star => .inl .accTop | .noAcc => .inl (.noAcc ⟨L + 2, Nat.lt_succ_self (L + 2)⟩)
  | .start => .inr (.startQ ⟨0, by omega⟩) | .win ph bb => .inl (.winMod ph bb)
/-- Transition function of `jrReductionDFA`. -/
noncomputable def jrStep {Q Γ : Type} [Fintype Q] [Fintype Γ] [DecidableEq Q]
    (M : ExpSpaceTM Q Γ) (x : List Γ) (L : ℕ) (hL : 1 ≤ L) (hx : x.length ≤ L)
    (q : JRState (L + 2) (jrBits Q Γ) (2 ^ jrBits Q Γ) (jrKPad (L + 2) (jrBits Q Γ) (2 ^ jrBits Q Γ)) (jrWinWTKey M))
    (a : JRAlph (L + 2) (jrBits Q Γ) (2 ^ jrBits Q Γ)) : JRState (L + 2) (jrBits Q Γ) (2 ^ jrBits Q Γ)
      (jrKPad (L + 2) (jrBits Q Γ) (2 ^ jrBits Q Γ)) (jrWinWTKey M) :=
  let W := L + 2; let B := jrBits Q Γ; let S := 2 ^ B; let K_pad := jrKPad W B S
  have hK : 0 < K_pad := (by dsimp [K_pad, jrKPad, W]; omega); match q, a with
  | some (.inl .qStart), .tag br => some (.inl (.qTag br))
  | some (.inl (.qTag br)), .dollar => some (.inl (.pre br ⟨K_pad - 1, Nat.sub_lt hK (by omega)⟩))
  | some (.inl (.pre br r)), .dollar =>
      if h0 : r.val = 0 then some (jrBranchTarget M L hL br) else some (.inl (.pre br ⟨r.val - 1, by omega⟩))
  | some (.inl .accTop), .sym _ => some (.inr (.accRem ⟨W - 1, by omega⟩))
  | some (.inr (.accRem rem)), .hash => if rem.val = 0 then some (.inl .qEndAcc) else none
  | some (.inr (.accRem rem)), .sym _ =>
      some (.inr (.accRem ⟨if rem.val = 0 then 0 else rem.val - 1, by split_ifs <;> omega⟩))
  | some (.inl (.noAcc rem)), .hash => if rem.val = 0 then some (.inl .qEndAcc) else none
  | some (.inl (.noAcc rem)), .sym s => if jrIsAccFin M s then none
      else some (.inl (.noAcc ⟨if rem.val = 0 then 0 else rem.val - 1, by split_ifs <;> omega⟩))
  | some (.inr (.startQ d)), .sym s =>
      let init := (initBlock M x L)[d.val]'(by rw [initBlock_length M x (by omega) hx]; exact d.isLt)
      if s ≠ jrEncSym init then if h0 : W - 1 - d.val < W then some (.inr (.accRem ⟨W - 1 - d.val, h0⟩)) else none
      else if hd : d.val + 1 < W then some (.inr (.startQ ⟨d.val + 1, hd⟩)) else none
  | some (.inl (.winMod rem bb)), .sym s =>
      if h0 : rem.val = 0 then some (.inr (.winGA s bb)) else some (.inl (.winMod ⟨rem.val - 1, by omega⟩ bb))
  | some (.inr (.winGA sa bb)), .sym sb => some (.inr (.winGAB sa sb bb))
  | some (.inr (.winGAB sa sb bb)), .sym sc =>
      some (.inl (.winWT ⟨0, by omega⟩ ⟨(jrBit (jrLocalNextFin M sa sb sc) bb, bb), ⟨sa, sb, sc, rfl⟩⟩))
  | some (.inl (.winWT k w)), .sym s =>
      if hk : k.val + 1 < W - 2 then some (.inl (.winWT ⟨k.val + 1, hk⟩ w))
      else if jrBit s w.1.2 ≠ w.1.1 then some (.inr (.accRem ⟨0, by omega⟩)) else some (.inr (.winGA s w.1.2))
  | _, _ => none
/-- Shared polynomial-size reduction DFA `D(M, x, L)` (`1 ≤ L`, `x.length ≤ L`). -/
noncomputable def jrReductionDFA {Q Γ : Type} [Fintype Q] [Fintype Γ] [DecidableEq Q]
    (M : ExpSpaceTM Q Γ) (x : List Γ) (L : ℕ) (hL : 1 ≤ L) (hx : x.length ≤ L) :
    FinDFA (JRAlph (L + 2) (jrBits Q Γ) (2 ^ jrBits Q Γ)) (JRState (L + 2) (jrBits Q Γ) (2 ^ jrBits Q Γ)
        (jrKPad (L + 2) (jrBits Q Γ) (2 ^ jrBits Q Γ)) (jrWinWTKey M)) :=
  { start := some (.inl .qStart), step := jrStep M x L hL hx, accept := fun q => decide (q = some (.inl .qEndAcc)) }
/-- Fresh start-state wrapper guaranteeing `qStart ≠ qAccept` for any `ExpSpaceTM`. -/
def withFreshStart {Q Γ : Type} (M : ExpSpaceTM Q Γ) : ExpSpaceTM (Option Q) Γ where
  qStart := none; qAccept := some M.qAccept; qReject := some M.qReject; blank := M.blank
  step | none, a => (some M.qStart, a, .stay) | some q₀, a => let res := M.step q₀ a; (some res.1, res.2.1, res.2.2)
/-- `withFreshStart M` guarantees distinct start and accept states. -/
theorem withFreshStart_qStart_ne_qAccept {Q Γ : Type} (M : ExpSpaceTM Q Γ) :
    (withFreshStart M).qStart ≠ (withFreshStart M).qAccept := by simp [withFreshStart]
private def liftFreshConfig {Q Γ : Type} {L : ℕ} (c : Config Q Γ L) : Config (Option Q) Γ L :=
  ⟨some c.state, c.head, c.tape⟩
private theorem withFreshStart_runConfig_succ {Q Γ : Type} (M : ExpSpaceTM Q Γ) {L : ℕ} (hL : 0 < L) (x : List Γ) :
    ∀ t : ℕ, (withFreshStart M).runConfig hL x (t + 1) = liftFreshConfig (M.runConfig hL x t)
  | 0 => by
      change (withFreshStart M).stepConfig ((withFreshStart M).initConfig hL x) = liftFreshConfig (M.initConfig hL x)
      dsimp only [ExpSpaceTM.stepConfig, ExpSpaceTM.initConfig, withFreshStart, liftFreshConfig]
      congr 1; funext i; split_ifs with h <;> simp [h]
  | t + 1 => by
      change (withFreshStart M).stepConfig ((withFreshStart M).runConfig hL x (t + 1)) =
        liftFreshConfig (M.stepConfig (M.runConfig hL x t))
      rw [withFreshStart_runConfig_succ M hL x t]
      cases hd : (M.step (M.runConfig hL x t).state ((M.runConfig hL x t).tape (M.runConfig hL x t).head)).2.2 <;>
        simp [ExpSpaceTM.stepConfig, withFreshStart, liftFreshConfig, hd] <;>
        try (split_ifs with h1 <;> simp [h1])
/-- `withFreshStart M` preserves space-bounded acceptance iff `M` accepts. -/
theorem withFreshStart_acceptsInSpace_iff {Q Γ : Type} (M : ExpSpaceTM Q Γ) (x : List Γ) (L : ℕ) :
    (withFreshStart M).acceptsInSpace x L ↔ M.acceptsInSpace x L := by
  constructor
  · rintro ⟨hL, t, ht⟩; cases t with
    | zero => simp [ExpSpaceTM.runConfig, ExpSpaceTM.initConfig, withFreshStart] at ht
    | succ t => rw [withFreshStart_runConfig_succ] at ht; exact ⟨hL, t, Option.some.inj ht⟩
  · rintro ⟨hL, t, ht⟩; refine ⟨hL, t + 1, ?_⟩; rw [withFreshStart_runConfig_succ]; exact congrArg some ht
/-- Boolean indicator picking out the `K_pad + 2` states of the `.star` branch chain. -/
def jrIsStarChain {W B K_pad : ℕ} {KW : Type} : JRFState W B K_pad KW → Bool
  | .qTag .star | .pre .star _ | .accTop => true | _ => false
/-- Reduced NFA state type dropping the `K_pad + 2` `.star`-chain states (`card = |JRFState| - 2`). -/
abbrev JRSmallState (W B K_pad : ℕ) (KW : Type) (S : ℕ) : Type :=
  { q : JRFState W B K_pad KW // jrIsStarChain q = false } ⊕ JRBState W B S
private abbrev JRSmallStateM {Q Γ : Type} [Fintype Q] [Fintype Γ] (M : ExpSpaceTM Q Γ) (L : ℕ) :=
  JRSmallState (L + 2) (jrBits Q Γ) (jrKPad (L + 2) (jrBits Q Γ) (2 ^ jrBits Q Γ)) (jrWinWTKey M) (2 ^ jrBits Q Γ)
private def jrStarChainEquiv (W B K_pad : ℕ) (KW : Type) :
    { q : JRFState W B K_pad KW // jrIsStarChain q = true } ≃ (Unit ⊕ Fin K_pad ⊕ Unit) where
  toFun s := match h : s.1 with
    | .qTag .star => .inl () | .pre .star r => .inr (.inl r) | .accTop => .inr (.inr ())
    | .qStart | .qTag .noAcc | .qTag .start | .qTag (.win _ _) | .pre .noAcc _
    | .pre .start _ | .pre (.win _ _) _ | .qEndAcc | .noAcc _ | .winMod _ _ | .winWT _ _ => by
        exfalso; have hp := s.2; simp [h, jrIsStarChain] at hp
  invFun | .inl () => ⟨.qTag .star, rfl⟩ | .inr (.inl r) => ⟨.pre .star r, rfl⟩ | .inr (.inr ()) => ⟨.accTop, rfl⟩
  left_inv s := by
    rcases s with ⟨q, hq⟩; cases q with
    | qTag br => cases br <;> simp [jrIsStarChain] at hq; all_goals rfl
    | pre br r => cases br <;> simp [jrIsStarChain] at hq; all_goals rfl
    | accTop => rfl | _ => simp [jrIsStarChain] at hq
  right_inv y := by rcases y with _ | _ | _ <;> rfl
/-- Cardinality of `JRSmallState` is strictly less than `JRFState` by at least `2`. -/
theorem card_jrSmallState_lt {Q Γ : Type} [Fintype Q] [Fintype Γ] (M : ExpSpaceTM Q Γ) (L : ℕ) :
    let W := L + 2; let B := jrBits Q Γ; let S := 2 ^ B; let K := jrKPad W B S
    Fintype.card (JRSmallState W B K (jrWinWTKey M) S) + 2 = Fintype.card (JRFState W B K (jrWinWTKey M)) := by
  classical
  let W := L + 2; let B := jrBits Q Γ; let S := 2 ^ B; let K := jrKPad W B S
  have hsplit : Fintype.card { q : JRFState W B K (jrWinWTKey M) // jrIsStarChain q = false } +
      Fintype.card { q : JRFState W B K (jrWinWTKey M) // jrIsStarChain q = true } =
      Fintype.card (JRFState W B K (jrWinWTKey M)) := by
    rw [← Fintype.card_sum]; exact Fintype.card_congr
      { toFun := fun | .inl x => x.1 | .inr y => y.1
        invFun := fun q => if h : jrIsStarChain q = false then .inl ⟨q, h⟩
          else .inr ⟨q, Bool.eq_true_of_not_eq_false h⟩
        left_inv := fun | .inl ⟨_, h⟩ => by simp [h] | .inr ⟨_, h⟩ => by simp [h]
        right_inv := fun q => by by_cases h : jrIsStarChain q = false <;> simp [h] }
  have hstar : Fintype.card { q : JRFState W B K (jrWinWTKey M) // jrIsStarChain q = true } = K + 2 := by
    rw [Fintype.card_congr (jrStarChainEquiv W B K (jrWinWTKey M))]
    simp only [Fintype.card_sum, Fintype.card_unit, Fintype.card_fin]; omega
  dsimp only [JRSmallState]; rw [Fintype.card_sum, card_jrBState]; rw [hstar] at hsplit
  dsimp only [K, jrKPad] at hsplit ⊢; omega
/-- Project a full reduction-DFA state into `JRSmallState`. -/
noncomputable def jrToSmall {Q Γ : Type} [Fintype Q] [Fintype Γ] (M : ExpSpaceTM Q Γ) (L : ℕ) :
    JRState (L + 2) (jrBits Q Γ) (2 ^ jrBits Q Γ) (jrKPad (L + 2) (jrBits Q Γ) (2 ^ jrBits Q Γ)) (jrWinWTKey M) →
    Finset (JRSmallState (L + 2) (jrBits Q Γ)
      (jrKPad (L + 2) (jrBits Q Γ) (2 ^ jrBits Q Γ)) (jrWinWTKey M) (2 ^ jrBits Q Γ))
  | none => ∅ | some (.inl q) => if h : jrIsStarChain q = false then { .inl ⟨q, h⟩ } else ∅
  | some (.inr b) => { .inr b }
/-- Embed `JRSmallState` back into active `JRState`. -/
def jrFromSmall {W B K_pad : ℕ} {KW : Type} {S : ℕ} :
    JRSmallState W B K_pad KW S → JRFState W B K_pad KW ⊕ JRBState W B S | .inl q => .inl q.1 | .inr b => .inr b
/-- Small `(|JRFState| - 2)`-state NFA branching `.tag .star` across `noAcc`, `start`, and `win`. -/
noncomputable def jrSmallNFA {Q Γ : Type} [Fintype Q] [Fintype Γ] [DecidableEq Q]
    (M : ExpSpaceTM Q Γ) (x : List Γ) (L : ℕ) (hL : 1 ≤ L) (hx : x.length ≤ L) :
    FinNFA (JRAlphM Q Γ L) (JRSmallStateM M L) :=
  { start := { .inl ⟨.qStart, rfl⟩ }, accept := { .inl ⟨.qEndAcc, rfl⟩ }, step := fun q a => match q, a with
      | .inl ⟨.qStart, _⟩, .tag .star => { .inl ⟨.qTag .noAcc, rfl⟩, .inl ⟨.qTag .start, rfl⟩ } ∪
          (Finset.univ.image fun p : Fin (L + 2) × Fin (jrBits Q Γ) => .inl ⟨.qTag (.win p.1 p.2), rfl⟩)
      | q, a => jrToSmall M L (jrStep M x L hL hx (some (jrFromSmall q)) a) }
/-! ### Soundness & Completeness of `jrReductionDFA` -/
private theorem list_take_succ_eq {α : Type} : ∀ (l : List α) {i : ℕ} (hi : i < l.length),
    l.take (i + 1) = l.take i ++ [l[i]'hi]
  | [], _, hi => by simp at hi
  | _ :: _, 0, _ => rfl
  | _ :: l, i + 1, hi => by rw [List.take_succ_cons, list_take_succ_eq l (Nat.succ_lt_succ_iff.mp hi)]; rfl
private theorem jrDFA_evalFrom_none {Q Γ : Type} [Fintype Q] [Fintype Γ] [DecidableEq Q]
    (M : ExpSpaceTM Q Γ) (x : List Γ) (L : ℕ) (hL : 1 ≤ L) (hx : x.length ≤ L) : ∀ v : List (JRAlphM Q Γ L),
      (jrReductionDFA M x L hL hx).evalFrom none v = none
  | [] => rfl | _ :: v => by rw [finDFA_evalFrom_cons]; exact jrDFA_evalFrom_none M x L hL hx v
private theorem jrDFA_evalFrom_qEndAcc_cons {Q Γ : Type} [Fintype Q] [Fintype Γ] [DecidableEq Q]
    (M : ExpSpaceTM Q Γ) (x : List Γ) (L : ℕ) (hL : 1 ≤ L) (hx : x.length ≤ L) (a : JRAlphM Q Γ L)
    (v : List (JRAlphM Q Γ L)) : (jrReductionDFA M x L hL hx).evalFrom (some (.inl .qEndAcc)) (a :: v) = none := by
  rw [finDFA_evalFrom_cons]; exact jrDFA_evalFrom_none M x L hL hx v
private theorem jr_evalFrom_dollars {Q Γ : Type} [Fintype Q] [Fintype Γ] [DecidableEq Q]
    (M : ExpSpaceTM Q Γ) (x : List Γ) (L : ℕ) (hL : 1 ≤ L) (hx : x.length ≤ L) (br : JRBranch (L + 2) (jrBits Q Γ)) :
    ∀ (r : ℕ) (hr : r < jrKPad (L + 2) (jrBits Q Γ) (2 ^ jrBits Q Γ)),
      (jrReductionDFA M x L hL hx).evalFrom (some (.inl (.pre br ⟨r, hr⟩)))
        (List.replicate (r + 1) .dollar) = some (jrBranchTarget M L hL br)
  | 0, hr => by
      rw [show List.replicate 1 JRAlph.dollar = [.dollar] from rfl, finDFA_evalFrom_cons, finDFA_evalFrom_nil]
      dsimp only [jrReductionDFA, jrStep]; simp
  | r + 1, hr => by
      rw [List.replicate_succ, finDFA_evalFrom_cons]
      have hstep : (jrReductionDFA M x L hL hx).step (some (.inl (.pre br ⟨r + 1, hr⟩))) .dollar =
          some (.inl (.pre br ⟨r, by omega⟩)) := by dsimp only [jrReductionDFA, jrStep]; simp
      rw [hstep]; exact jr_evalFrom_dollars M x L hL hx br r (by omega)
private theorem jr_evalFrom_qTag_dollars {Q Γ : Type} [Fintype Q] [Fintype Γ] [DecidableEq Q]
    (M : ExpSpaceTM Q Γ) (x : List Γ) (L : ℕ) (hL : 1 ≤ L) (hx : x.length ≤ L) (br : JRBranch (L + 2) (jrBits Q Γ)) :
    (jrReductionDFA M x L hL hx).evalFrom (some (.inl (.qTag br)))
      (List.replicate (jrKPad (L + 2) (jrBits Q Γ) (2 ^ jrBits Q Γ) + 1) .dollar) =
      some (jrBranchTarget M L hL br) := by
  let K := jrKPad (L + 2) (jrBits Q Γ) (2 ^ jrBits Q Γ); have hK : 0 < K := (by dsimp [K, jrKPad]; omega)
  rw [show K + 1 = (K - 1 + 1) + 1 by omega, List.replicate_succ, finDFA_evalFrom_cons]
  exact jr_evalFrom_dollars M x L hL hx br (K - 1) (Nat.sub_lt hK (by omega))
private theorem jr_evalFrom_accRem_syms {Q Γ : Type} [Fintype Q] [Fintype Γ] [DecidableEq Q]
    (M : ExpSpaceTM Q Γ) (x : List Γ) (L : ℕ) (hL : 1 ≤ L) (hx : x.length ≤ L) :
    ∀ (u : List (Fin (2 ^ jrBits Q Γ))) (r : ℕ) (hr : r < L + 2), r ≤ u.length →
      (jrReductionDFA M x L hL hx).evalFrom (some (.inr (.accRem ⟨r, hr⟩)))
        (u.map .sym ++ [.hash]) = some (.inl .qEndAcc)
  | [], 0, hr, _ => by rw [List.map_nil, List.nil_append, finDFA_evalFrom_cons, finDFA_evalFrom_nil]; rfl
  | [], r + 1, hr, hle => by simp at hle
  | s :: u, r, hr, hle => by
      rw [List.map_cons, List.cons_append, finDFA_evalFrom_cons]
      have hstep : (jrReductionDFA M x L hL hx).step (some (.inr (.accRem ⟨r, hr⟩))) (.sym s) =
          some (.inr (.accRem ⟨if r = 0 then 0 else r - 1, by split_ifs <;> omega⟩)) := rfl
      rw [hstep]; exact jr_evalFrom_accRem_syms M x L hL hx u _ (by split_ifs <;> omega)
        (by simp only [List.length_cons] at hle; split_ifs <;> omega)
private theorem jr_evalFrom_accTop_syms {Q Γ : Type} [Fintype Q] [Fintype Γ] [DecidableEq Q]
    (M : ExpSpaceTM Q Γ) (x : List Γ) (L : ℕ) (hL : 1 ≤ L) (hx : x.length ≤ L)
    {u : List (Fin (2 ^ jrBits Q Γ))} (hu : L + 2 ≤ u.length) :
    (jrReductionDFA M x L hL hx).evalFrom (some (.inl .accTop)) (u.map .sym ++ [.hash]) = some (.inl .qEndAcc) := by
  cases u with
  | nil => simp at hu
  | cons s u =>
      rw [List.map_cons, List.cons_append, finDFA_evalFrom_cons]
      exact jr_evalFrom_accRem_syms M x L hL hx u (L + 2 - 1) (by omega)
        (by simp only [List.length_cons] at hu; omega)
private theorem jr_evalFrom_noAcc_syms {Q Γ : Type} [Fintype Q] [Fintype Γ] [DecidableEq Q]
    (M : ExpSpaceTM Q Γ) (x : List Γ) (L : ℕ) (hL : 1 ≤ L) (hx : x.length ≤ L) :
    ∀ (u : List (Fin (2 ^ jrBits Q Γ))) (r : ℕ) (hr : r ≤ L + 2), r ≤ u.length → (∀ s ∈ u, jrIsAccFin M s = false) →
      (jrReductionDFA M x L hL hx).evalFrom (some (.inl (.noAcc ⟨r, by omega⟩)))
        (u.map .sym ++ [.hash]) = some (.inl .qEndAcc)
  | [], 0, hr, _, _ => by rw [List.map_nil, List.nil_append, finDFA_evalFrom_cons, finDFA_evalFrom_nil]; rfl
  | [], r + 1, hr, hle, _ => by simp at hle
  | s :: u, r, hr, hle, hacc => by
      rw [List.map_cons, List.cons_append, finDFA_evalFrom_cons]; have hs := hacc s List.mem_cons_self
      have hstep : (jrReductionDFA M x L hL hx).step (some (.inl (.noAcc ⟨r, by omega⟩))) (.sym s) =
          some (.inl (.noAcc ⟨if r = 0 then 0 else r - 1, by split_ifs <;> omega⟩)) := by
        dsimp only [jrReductionDFA, jrStep]; simp [hs]
      rw [hstep]; exact jr_evalFrom_noAcc_syms M x L hL hx u _ (by split_ifs <;> omega)
        (by simp only [List.length_cons] at hle; split_ifs <;> omega)
        fun t ht => hacc t (List.mem_cons_of_mem s ht)
private def jrTailMinLen (W : ℕ) {B K_pad S : ℕ} {KW : Type} : JRFState W B K_pad KW ⊕ JRBState W B S → Option ℕ
  | .inl .accTop => some W | .inr (.accRem r) => some r.1 | .inl (.noAcc r) => some r.1
  | .inr (.startQ d) => some (W - d.1) | .inl (.winMod rem _) => some (rem.1 + W + 1)
  | .inr (.winGA _ _) => some W | .inr (.winGAB _ _ _) => some (W - 1)
  | .inl (.winWT k _) => some (W - 2 - k.1) | _ => none
private theorem jrStep_sym_tailMinLen {Q Γ : Type} [Fintype Q] [Fintype Γ] [DecidableEq Q]
    (M : ExpSpaceTM Q Γ) (x : List Γ) (L : ℕ) (hL : 1 ≤ L) (hx : x.length ≤ L) (q q' : JRFStateM M L ⊕ JRBStateM Q Γ L)
    (s : Fin (2 ^ jrBits Q Γ)) {req : ℕ} (hmin : jrTailMinLen (L + 2) q = some req)
    (hs : (jrReductionDFA M x L hL hx).step (some q) (.sym s) = some q') :
    ∃ req', jrTailMinLen (L + 2) q' = some req' ∧ q' ≠ .inl .qEndAcc ∧ req ≤ req' + 1 := by
  dsimp only [jrReductionDFA, jrStep] at hs; rcases q with qf | qb
  · cases qf with
    | qStart | qTag _ | pre _ _ | qEndAcc => simp [jrTailMinLen] at hmin
    | accTop => cases hs; cases hmin; exact ⟨L + 2 - 1, rfl, by simp, by omega⟩
    | noAcc rem => by_cases ha : jrIsAccFin M s = true <;> [simp [ha] at hs;
        (simp only [ha, Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at hs; cases hs; cases hmin
         refine ⟨_, rfl, by simp, ?_⟩; dsimp only; split_ifs <;> omega)]
    | winMod rem bb => by_cases h0 : rem.1 = 0 <;> simp only [h0, ↓reduceDIte, Option.some.injEq] at hs <;>
        cases hs <;> cases hmin <;> [exact ⟨L + 2, rfl, by simp, by simp [h0]⟩;
        exact ⟨rem.1 - 1 + (L + 2) + 1, rfl, by simp, by omega⟩]
    | winWT k w =>
        by_cases hk : k.1 + 1 < L + 2 - 2 <;> simp only [hk, ↓reduceDIte, Option.some.injEq] at hs
        · cases hs; cases hmin; exact ⟨L + 2 - 2 - (k.1 + 1), rfl, by simp, by omega⟩
        · split_ifs at hs <;> cases hs <;> cases hmin <;> [exact ⟨0, rfl, by simp, by omega⟩; exact ⟨L + 2, rfl, by
            simp, by omega⟩]
  · cases qb with
    | accRem rem => cases hs; cases hmin; refine ⟨_, rfl, by simp, ?_⟩; dsimp only; split_ifs <;> omega
    | startQ d =>
        by_cases hm : s ≠ jrEncSym ((initBlock M x L)[d.1]'(by rw [initBlock_length M x (by omega) hx]; exact d.isLt))
        · simp only [hm, ne_eq, not_false_eq_true, ↓reduceIte] at hs
          by_cases h0 : L + 2 - 1 - d.1 < L + 2 <;> simp only [h0, ↓reduceDIte, Option.some.injEq] at hs <;> cases hs
          cases hmin; exact ⟨L + 2 - 1 - d.1, rfl, by simp, by omega⟩
        · simp only [hm, ↓reduceIte] at hs
          by_cases hd : d.1 + 1 < L + 2 <;> simp only [hd, ↓reduceDIte, Option.some.injEq] at hs <;> cases hs
          cases hmin; exact ⟨L + 2 - (d.1 + 1), rfl, by simp, by omega⟩
    | winGA _ _ => cases hs; cases hmin; exact ⟨L + 2 - 1, rfl, by simp, by omega⟩
    | winGAB _ _ _ => cases hs; cases hmin; exact ⟨L + 2 - 2 - 0, rfl, by simp, by omega⟩
private theorem jr_tail_shape {Q Γ : Type} [Fintype Q] [Fintype Γ] [DecidableEq Q]
    (M : ExpSpaceTM Q Γ) (x : List Γ) (L : ℕ) (hL : 1 ≤ L) (hx : x.length ≤ L) : ∀ (v : List (JRAlphM Q Γ L))
      (q : JRFStateM M L ⊕ JRBStateM Q Γ L) (req : ℕ), jrTailMinLen (L + 2) q = some req → q ≠ .inl .qEndAcc →
      (jrReductionDFA M x L hL hx).evalFrom (some q) v = some (.inl .qEndAcc) →
      ∃ u : List (Fin (2 ^ jrBits Q Γ)), req ≤ u.length ∧ v = u.map .sym ++ [.hash]
  | [], _, _, _, hne, h => by rw [finDFA_evalFrom_nil] at h; cases h; exact absurd rfl hne
  | a :: v, q, req, hmin, _, h => by rw [finDFA_evalFrom_cons] at h; cases a with
      | dollar =>
          have hnone : (jrReductionDFA M x L hL hx).step (some q) .dollar = none := by
            rcases q with qf | qb <;> [cases qf; cases qb] <;> simp [jrTailMinLen] at hmin <;> rfl
          rw [hnone, jrDFA_evalFrom_none] at h; cases h
      | tag t =>
          have hnone : (jrReductionDFA M x L hL hx).step (some q) (.tag t) = none := by
            rcases q with qf | qb <;> [cases qf; cases qb] <;> simp [jrTailMinLen] at hmin <;> rfl
          rw [hnone, jrDFA_evalFrom_none] at h; cases h
      | hash =>
          have hhash : ∀ q', (jrReductionDFA M x L hL hx).step (some q) .hash = some q' →
              q' = .inl .qEndAcc ∧ req = 0 := fun q' hs => by
            rcases q with qf | qb
            · cases qf with
              | noAcc rem => by_cases h0 : rem.1 = 0 <;> simp [jrReductionDFA, jrStep, h0] at hs; cases hs
                             simp [jrTailMinLen] at hmin; exact ⟨rfl, by omega⟩
              | qTag _ | pre _ _ => simp [jrTailMinLen] at hmin | _ => simp [jrReductionDFA, jrStep] at hs
            · cases qb with
              | accRem rem => by_cases h0 : rem.1 = 0 <;> simp [jrReductionDFA, jrStep, h0] at hs; cases hs
                              simp [jrTailMinLen] at hmin; exact ⟨rfl, by omega⟩
              | startQ _ | winGA _ _ | winGAB _ _ _ => simp [jrReductionDFA, jrStep] at hs
          cases hst : (jrReductionDFA M x L hL hx).step (some q) .hash with
          | none => rw [hst, jrDFA_evalFrom_none] at h; cases h
          | some q' => obtain ⟨rfl, rfl⟩ := hhash q' hst; rw [hst] at h; cases v with
              | nil => exact ⟨[], le_refl 0, rfl⟩ | cons _ _ => rw [jrDFA_evalFrom_qEndAcc_cons] at h; cases h
      | sym s => cases hst : (jrReductionDFA M x L hL hx).step (some q) (.sym s) with
          | none => rw [hst, jrDFA_evalFrom_none] at h; cases h
          | some q' =>
              obtain ⟨req', hmin', hne', _⟩ := jrStep_sym_tailMinLen M x L hL hx q q' s hmin hst; rw [hst] at h
              obtain ⟨u, _, rfl⟩ := jr_tail_shape M x L hL hx v q' req' hmin' hne' h
              exact ⟨s :: u, by simp only [List.length_cons]; omega, rfl⟩
private theorem jr_branchTarget_shape {Q Γ : Type} [Fintype Q] [Fintype Γ] [DecidableEq Q]
    (M : ExpSpaceTM Q Γ) (x : List Γ) (L : ℕ) (hL : 1 ≤ L) (hx : x.length ≤ L)
    (br : JRBranch (L + 2) (jrBits Q Γ)) (v : List (JRAlphM Q Γ L))
    (h : (jrReductionDFA M x L hL hx).evalFrom (some (jrBranchTarget M L hL br)) v = some (.inl .qEndAcc)) :
    ∃ u : List (Fin (2 ^ jrBits Q Γ)), L + 2 ≤ u.length ∧ v = u.map .sym ++ [.hash] := by
  have hge : ∃ req, jrTailMinLen (L + 2) (jrBranchTarget M L hL br) = some req ∧ L + 2 ≤ req := by
    cases br <;> (simp [jrBranchTarget, jrTailMinLen]; try omega)
  have hne : jrBranchTarget M L hL br ≠ .inl .qEndAcc := (by cases br <;> simp [jrBranchTarget])
  obtain ⟨req, hmin, hreq⟩ := hge; obtain ⟨u, hlen, rfl⟩ := jr_tail_shape M x L hL hx v _ req hmin hne h
  exact ⟨u, le_trans hreq hlen, rfl⟩
private theorem jrStep_pre_ne_dollar {Q Γ : Type} [Fintype Q] [Fintype Γ] [DecidableEq Q]
    (M : ExpSpaceTM Q Γ) (x : List Γ) (L : ℕ) (hL : 1 ≤ L) (hx : x.length ≤ L)
    (br : JRBranch (L + 2) (jrBits Q Γ)) (r : Fin (jrKPad (L + 2) (jrBits Q Γ) (2 ^ jrBits Q Γ)))
    (a : JRAlphM Q Γ L) (hne : a ≠ .dollar) : (jrReductionDFA M x L hL hx).step (some (.inl (.pre br r))) a = none := by
  cases a <;> first | exact absurd rfl hne | rfl
private theorem jr_qTag_exact_dollars {Q Γ : Type} [Fintype Q] [Fintype Γ] [DecidableEq Q]
    (M : ExpSpaceTM Q Γ) (x : List Γ) (L : ℕ) (hL : 1 ≤ L) (hx : x.length ≤ L) :
    ∀ (br : JRBranch (L + 2) (jrBits Q Γ)) (r : ℕ) (hr : r < jrKPad (L + 2) (jrBits Q Γ) (2 ^ jrBits Q Γ))
      (v : List (JRAlphM Q Γ L)),
      (jrReductionDFA M x L hL hx).evalFrom (some (.inl (.pre br ⟨r, hr⟩))) v = some (.inl .qEndAcc) →
      ∃ suf, v = List.replicate (r + 1) .dollar ++ suf ∧
        (jrReductionDFA M x L hL hx).evalFrom (some (jrBranchTarget M L hL br)) suf = some (.inl .qEndAcc)
  | _, _, _, [], h => by rw [finDFA_evalFrom_nil] at h; cases h
  | br, 0, hr, a :: v, h => by rw [finDFA_evalFrom_cons] at h; cases a with
      | dollar => exact ⟨v, rfl, by simpa [jrReductionDFA, jrStep] using h⟩
      | _ => rw [jrStep_pre_ne_dollar M x L hL hx br _ _ (by simp), jrDFA_evalFrom_none] at h; cases h
  | br, r + 1, hr, a :: v, h => by rw [finDFA_evalFrom_cons] at h; cases a with
      | dollar =>
          have hr' : r < jrKPad (L + 2) (jrBits Q Γ) (2 ^ jrBits Q Γ) := Nat.lt_of_succ_lt hr
          have hstep : (jrReductionDFA M x L hL hx).step (some (.inl (.pre br ⟨r + 1, hr⟩))) .dollar =
              some (.inl (.pre br ⟨r, hr'⟩)) := by dsimp only [jrReductionDFA, jrStep]; simp
          rw [hstep] at h; obtain ⟨suf, rfl, hsuf⟩ := jr_qTag_exact_dollars M x L hL hx br r hr' v h
          exact ⟨suf, rfl, hsuf⟩
      | _ => rw [jrStep_pre_ne_dollar M x L hL hx br _ _ (by simp), jrDFA_evalFrom_none] at h; cases h
private theorem jr_qTag_accept_shape {Q Γ : Type} [Fintype Q] [Fintype Γ] [DecidableEq Q]
    (M : ExpSpaceTM Q Γ) (x : List Γ) (L : ℕ) (hL : 1 ≤ L) (hx : x.length ≤ L)
    (br : JRBranch (L + 2) (jrBits Q Γ)) (v : List (JRAlphM Q Γ L))
    (h : (jrReductionDFA M x L hL hx).evalFrom (some (.inl (.qTag br))) v = some (.inl .qEndAcc)) :
    ∃ suf, v = List.replicate (jrKPad (L + 2) (jrBits Q Γ) (2 ^ jrBits Q Γ) + 1) .dollar ++ suf ∧
      (jrReductionDFA M x L hL hx).evalFrom (some (jrBranchTarget M L hL br)) suf = some (.inl .qEndAcc) := by
  let K := jrKPad (L + 2) (jrBits Q Γ) (2 ^ jrBits Q Γ); have hK : 0 < K := (by dsimp [K, jrKPad]; omega); cases v with
  | nil => rw [finDFA_evalFrom_nil] at h; cases h | cons a v' => rw [finDFA_evalFrom_cons] at h; cases a with
      | dollar =>
          obtain ⟨suf, hsuf_eq, hsuf⟩ := jr_qTag_exact_dollars M x L hL hx br (K - 1) (Nat.sub_lt hK (by omega)) v' h
          exact ⟨suf, by rw [hsuf_eq, show K + 1 = (K - 1 + 1) + 1 by omega]; rfl, hsuf⟩
      | hash | tag _ | sym _ =>
          rw [show (jrReductionDFA M x L hL hx).step (some (.inl (.qTag br))) _ = none from rfl, jrDFA_evalFrom_none]
            at h; cases h
private theorem jrStep_never_qStart {Q Γ : Type} [Fintype Q] [Fintype Γ] [DecidableEq Q]
    (M : ExpSpaceTM Q Γ) (x : List Γ) (L : ℕ) (hL : 1 ≤ L) (hx : x.length ≤ L) (q : JRFStateM M L ⊕
      JRBStateM Q Γ L) (a : JRAlphM Q Γ L) :
    jrStep M x L hL hx (some q) a ≠ some (.inl .qStart) := by
  rcases q with qf | qb
  · cases qf with
    | pre br r => cases a <;> simp [jrStep]; split_ifs <;> [cases br <;> simp [jrBranchTarget]; simp]
    | qStart | qTag _ | accTop | qEndAcc => cases a <;> simp [jrStep]
    | noAcc _ | winMod _ _ | winWT _ _ => cases a <;> simp [jrStep] <;> split_ifs <;> simp
  · cases qb <;> cases a <;> simp [jrStep]; all_goals try (split_ifs <;> simp)
private theorem jrSmall_to_dfa {Q Γ : Type} [Fintype Q] [Fintype Γ] [DecidableEq Q]
    (M : ExpSpaceTM Q Γ) (x : List Γ) (L : ℕ) (hL : 1 ≤ L) (hx : x.length ≤ L) : ∀ (v : List (JRAlphM Q Γ L))
      (q : JRSmallStateM M L),
      q ≠ .inl ⟨.qStart, rfl⟩ → (.inl ⟨.qEndAcc, rfl⟩) ∈ (jrSmallNFA M x L hL hx).evalFrom {q} v →
      (jrReductionDFA M x L hL hx).evalFrom (some (jrFromSmall q)) v = some (.inl .qEndAcc)
  | [], q, _, hmem => by simp only [FinNFA.evalFrom, Finset.mem_singleton] at hmem; subst hmem; rfl
  | a :: v, q, hns, hmem => by
      rw [FinNFA.evalFrom, FinNFA.mem_evalFrom_iff] at hmem; obtain ⟨q', hq'step, hq'mem⟩ := hmem
      have hq'st : (jrSmallNFA M x L hL hx).step q a = jrToSmall M L (jrStep M x L hL hx (some (jrFromSmall q)) a) := by
        rcases q with ⟨q0, _⟩ | _
        · have hne : q0 ≠ .qStart := fun h => hns (congrArg Sum.inl (Subtype.ext h))
          cases q0 with | qStart => exact absurd rfl hne | _ => rfl
        · rfl
      rw [FinNFA.stepSet, Finset.singleton_biUnion, hq'st] at hq'step
      have hfrom : some (jrFromSmall q') = jrStep M x L hL hx (some (jrFromSmall q)) a := by
        cases hstep : jrStep M x L hL hx (some (jrFromSmall q)) a with
        | none => simp [hstep, jrToSmall] at hq'step
        | some st =>
            rw [hstep] at hq'step; rcases st with q1 | b1
            · simp only [jrToSmall] at hq'step; split_ifs at hq'step <;> simp at hq'step; rw [hq'step]; rfl
            · simp only [jrToSmall, Finset.mem_singleton] at hq'step; rw [hq'step]; rfl
      have hq'ne : q' ≠ .inl ⟨.qStart, rfl⟩ := fun he =>
        jrStep_never_qStart M x L hL hx (jrFromSmall q) a (hfrom.symm.trans (by subst he; rfl))
      rw [finDFA_evalFrom_cons]; dsimp only [jrReductionDFA]; rw [← hfrom]
      exact jrSmall_to_dfa M x L hL hx v q' hq'ne hq'mem
private theorem jrStep_not_starChain {Q Γ : Type} [Fintype Q] [Fintype Γ] [DecidableEq Q]
    (M : ExpSpaceTM Q Γ) (x : List Γ) (L : ℕ) (hL : 1 ≤ L) (hx : x.length ≤ L) (q : JRSmallStateM M L)
    (hns : q ≠ .inl ⟨.qStart, rfl⟩) (a : JRAlphM Q Γ L) {q1 : JRFStateM M L}
    (hq1 : jrStep M x L hL hx (some (jrFromSmall q)) a = some (.inl q1)) : jrIsStarChain q1 = false := by
  rcases q with ⟨q0, hq0⟩ | b0
  · have hq0ne : q0 ≠ .qStart := fun he => hns (congrArg Sum.inl (Subtype.ext he)); cases q0 with
    | qStart => exact absurd rfl hq0ne | accTop => simp [jrIsStarChain] at hq0
    | qEndAcc => cases a <;> simp [jrFromSmall, jrStep] at hq1
    | qTag br =>
        cases a <;> simp only [jrFromSmall, jrStep, Option.some.injEq, Sum.inl.injEq, reduceCtorEq] at hq1
        subst hq1; cases br <;> simp [jrIsStarChain] at hq0 ⊢
    | pre br r => cases a with
        | dollar =>
            simp only [jrFromSmall, jrStep] at hq1; by_cases h0 : r.1 = 0
            · simp only [h0, ↓reduceDIte, Option.some.injEq] at hq1
              cases br <;> simp [jrBranchTarget, jrIsStarChain] at hq0 hq1 <;> (rcases hq1 with rfl; rfl)
            · simp only [h0, ↓reduceDIte, Option.some.injEq, Sum.inl.injEq] at hq1
              subst hq1; cases br <;> simp [jrIsStarChain] at hq0 ⊢
        | _ => simp [jrFromSmall, jrStep] at hq1
    | noAcc _ | winMod _ _ | winWT _ _ =>
        cases a <;> simp [jrFromSmall, jrStep] at hq1 <;> (try (split_ifs at hq1 <;> simp at hq1)) <;>
          (rcases hq1 with ⟨_, rfl⟩; rfl)
  · cases b0 <;> cases a <;> simp [jrFromSmall, jrStep] at hq1 <;> (try (split_ifs at hq1 <;> simp at hq1)) <;>
      (rcases hq1 with ⟨_, rfl⟩; rfl)
private theorem jr_evalFrom_no_star {Q Γ : Type} [Fintype Q] [Fintype Γ] [DecidableEq Q]
    (M : ExpSpaceTM Q Γ) (x : List Γ) (L : ℕ) (hL : 1 ≤ L) (hx : x.length ≤ L) : ∀ (v : List (JRAlphM Q Γ L))
      (q : JRSmallStateM M L), (jrReductionDFA M x L hL hx).evalFrom (some (jrFromSmall q)) v = some (.inl .qEndAcc) →
      q ≠ .inl ⟨.qStart, rfl⟩ → (.inl ⟨.qEndAcc, rfl⟩) ∈ (jrSmallNFA M x L hL hx).evalFrom {q} v
  | [], q, h, _ => by
      rw [finDFA_evalFrom_nil] at h; have hqeq : q = .inl ⟨.qEndAcc, rfl⟩ := by
        rcases q with ⟨q, hq⟩ | b
        · simp only [jrFromSmall, Option.some.injEq, Sum.inl.injEq] at h; exact congrArg Sum.inl (Subtype.ext h)
        · simp [jrFromSmall] at h
      subst hqeq; simp [FinNFA.evalFrom]
  | a :: v, q, h, hns => by
      rw [finDFA_evalFrom_cons] at h
      change (jrReductionDFA M x L hL hx).evalFrom (jrStep M x L hL hx (some (jrFromSmall q)) a) v =
        some (.inl .qEndAcc) at h
      cases hst : jrStep M x L hL hx (some (jrFromSmall q)) a with
      | none => rw [hst, jrDFA_evalFrom_none] at h; cases h
      | some st =>
          rw [hst] at h; have hns_st : ∀ q1, st = .inl q1 → jrIsStarChain q1 = false := fun q1 h1 =>
            jrStep_not_starChain M x L hL hx q hns a (hst.trans (congrArg some h1))
          let q' : JRSmallState _ _ _ _ _ := match hst2 : st with
            | .inl q1 => .inl ⟨q1, hns_st q1 hst2⟩ | .inr b1 => .inr b1
          have hfrom' : some (jrFromSmall q') = some st := (by cases st <;> rfl)
          have hstep' : q' ∈ (jrSmallNFA M x L hL hx).step q a := by
            have hstep_toSmall : jrToSmall M L (jrStep M x L hL hx (some (jrFromSmall q)) a) =
                (jrSmallNFA M x L hL hx).step q a := by
              rcases q with ⟨q0, _⟩ | _
              · have hq0ne : q0 ≠ .qStart := fun he => hns (congrArg Sum.inl (Subtype.ext he))
                cases q0 with | qStart => exact absurd rfl hq0ne | _ => rfl
              · rfl
            rw [← hstep_toSmall, hst]; cases st with
            | inl q1 => simp [jrToSmall, q', hns_st q1 rfl] | inr b1 => simp [jrToSmall, q']
          have hq'ns : q' ≠ .inl ⟨.qStart, rfl⟩ := fun he =>
            jrStep_never_qStart M x L hL hx (jrFromSmall q) a (hst.trans (hfrom'.symm.trans (by rw [he]; rfl)))
          rw [FinNFA.evalFrom, FinNFA.mem_evalFrom_iff]; refine ⟨q', by simpa [FinNFA.stepSet] using hstep',
            jr_evalFrom_no_star M x L hL hx v q' (by rwa [hfrom']) hq'ns⟩
private theorem list_take_cons_drop {α : Type*} (l : List α) (i : ℕ) (hi : i < l.length) :
    l.take i ++ (l[i] :: l.drop (i + 1)) = l := by rw [← List.drop_eq_getElem_cons hi, List.take_append_drop]
private theorem jrDFA_start {Q Γ : Type} [Fintype Q] [Fintype Γ] [DecidableEq Q]
    (M : ExpSpaceTM Q Γ) (x : List Γ) (L : ℕ) (hL : 1 ≤ L) (hx : x.length ≤ L) :
    (jrReductionDFA M x L hL hx).start = some (.inl .qStart) := rfl
private theorem jrEncSym_decSym {Q Γ : Type} [Fintype Q] [Fintype Γ]
    {s : Fin (2 ^ jrBits Q Γ)} {t : TapeSym Q Γ} (h : jrDecSym s = some t) : jrEncSym t = s := by
  by_cases hs0 : s.val = 0
  · simp [jrDecSym, hs0] at h; subst h; exact Fin.ext hs0.symm
  · simp only [jrDecSym, hs0, ↓reduceIte] at h; split_ifs at h with hlt
    obtain rfl := Option.some.inj h; apply Fin.ext; simp only [jrEncSym, Prod.mk.eta, Equiv.apply_symm_apply]; omega
private theorem jr_evalFrom_startQ_mismatch {Q Γ : Type} [Fintype Q] [Fintype Γ] [DecidableEq Q]
    (M : ExpSpaceTM Q Γ) (x : List Γ) (L : ℕ) (hL : 1 ≤ L) (hx : x.length ≤ L)
    (u : List (Fin (2 ^ jrBits Q Γ))) (hu : L + 2 ≤ u.length) (hmis : ∃ d : Fin (L + 2), u[d.1]'(by omega) ≠
      jrEncSym ((initBlock M x L)[d.1]'(by rw [initBlock_length M x (by omega) hx]; exact d.isLt))) :
    (jrReductionDFA M x L hL hx).evalFrom (some (.inr (.startQ ⟨0, by omega⟩)))
      (u.map .sym ++ [.hash]) = some (.inl .qEndAcc) := by
  classical
  have hexP : ∃ d : ℕ, ∃ hd : d < L + 2, u[d]'(by omega) ≠
      jrEncSym ((initBlock M x L)[d]'(by rw [initBlock_length M x (by omega) hx]; exact hd)) :=
    let ⟨d, hd⟩ := hmis; ⟨d.1, d.isLt, hd⟩
  let d₀ := Nat.find hexP; obtain ⟨hd₀_lt, hd₀_ne⟩ := Nat.find_spec hexP
  have hprefix : ∀ (j : ℕ) (hj : j ≤ d₀), (jrReductionDFA M x L hL hx).evalFrom (some (.inr (.startQ ⟨0, by omega⟩)))
        ((u.take j).map .sym) = some (.inr (.startQ ⟨j, by omega⟩)) := by
    intro j; induction j with
    | zero => intro _; rfl
    | succ j ih =>
        intro hj; have hjlt : j < d₀ := by omega
        have heq_j : u[j]'(by omega) =
            jrEncSym ((initBlock M x L)[j]'(by rw [initBlock_length M x (by omega) hx]; omega)) := by
          by_contra hne; exact Nat.find_min hexP hjlt ⟨by omega, hne⟩
        rw [list_take_succ_eq u (by omega), List.map_append, List.map_cons, List.map_nil, finDFA_evalFrom_append,
          ih (by omega), finDFA_evalFrom_cons, finDFA_evalFrom_nil]
        dsimp only [jrReductionDFA, jrStep]; simp [heq_j, show j + 1 < L + 2 by omega]
  have hsplit : u.map (@JRAlph.sym (L + 2) (jrBits Q Γ) (2 ^ jrBits Q Γ)) ++ [.hash] =
      (u.take d₀).map .sym ++ ((.sym (u[d₀]'(by omega)) :: (u.drop (d₀ + 1)).map .sym) ++ [.hash]) := by
    rw [← List.append_assoc, ← List.map_cons, ← List.map_append, list_take_cons_drop]
  rw [hsplit, finDFA_evalFrom_append, hprefix d₀ (le_refl _), List.cons_append, finDFA_evalFrom_cons]
  have hstep : (jrReductionDFA M x L hL hx).step (some (.inr (.startQ ⟨d₀, by omega⟩)))
      (.sym (u[d₀]'(by omega))) = some (.inr (.accRem ⟨L + 2 - 1 - d₀, by omega⟩)) := by
    dsimp only [jrReductionDFA, jrStep]; by_cases hne_eq : u[d₀]'(by omega) =
        jrEncSym ((initBlock M x L)[d₀]'(by rw [initBlock_length M x (by omega) hx]; exact hd₀_lt))
    · exact absurd hne_eq hd₀_ne
    · simp only [hne_eq, ne_eq, not_false_eq_true, ↓reduceIte, show L + 2 - 1 - d₀ < L + 2 by omega, ↓reduceDIte]
  rw [hstep]; exact jr_evalFrom_accRem_syms M x L hL hx (u.drop (d₀ + 1)) (L + 2 - 1 - d₀) (by omega)
    (by rw [List.length_drop]; omega)
private theorem jr_winGA_advance_block {Q Γ : Type} [Fintype Q] [Fintype Γ] [DecidableEq Q]
    (M : ExpSpaceTM Q Γ) (x : List Γ) (L : ℕ) (hL : 1 ≤ L) (hx : x.length ≤ L)
    (bb : Fin (jrBits Q Γ)) (u : List (Fin (2 ^ jrBits Q Γ))) (hu : L + 2 < u.length) :
    (jrReductionDFA M x L hL hx).evalFrom (some (.inr (.winGA (u[0]'(by omega)) bb))) ((u.drop 1).map .sym ++ [.hash]) =
      (jrReductionDFA M x L hL hx).evalFrom (some (if jrBit (u[L + 2]'hu) bb ≠
            jrBit (jrLocalNextFin M (u[0]'(by omega)) (u[1]'(by omega)) (u[2]'(by omega))) bb
          then .inr (.accRem ⟨0, by omega⟩) else .inr (.winGA (u[L + 2]'hu) bb)))
        ((u.drop (L + 3)).map .sym ++ [.hash]) := by
  let toA := @JRAlph.sym (L + 2) (jrBits Q Γ) (2 ^ jrBits Q Γ)
  let w0 : jrWinWTKey M := ⟨(jrBit (jrLocalNextFin M (u[0]'(by omega)) (u[1]'(by omega)) (u[2]'(by omega))) bb, bb),
      ⟨u[0]'(by omega), u[1]'(by omega), u[2]'(by omega), rfl⟩⟩
  have hdrop1 : (u.drop 1).map toA ++ [.hash] = [toA u[1], toA u[2]] ++ (u.drop 3).map toA ++ [.hash] := by
    rcases u with _ | ⟨_, _ | ⟨_, _ | ⟨_, _⟩⟩⟩ <;> simp at hu ⊢
  have hadvance : ∀ (k : ℕ) (hk : k ≤ L - 1) (w : jrWinWTKey M),
      (jrReductionDFA M x L hL hx).evalFrom (some (.inl (.winWT ⟨0, by omega⟩ w)))
        ((u.drop 3).take k |>.map toA) = some (.inl (.winWT ⟨k, by omega⟩ w)) := fun k => by
    induction k with | zero => intro _ _; rfl | succ k ihk =>
      intro hk w; rw [list_take_succ_eq (u.drop 3) (by rw [List.length_drop]; omega), List.map_append, List.map_cons,
        List.map_nil, finDFA_evalFrom_append, ihk (by omega) w, finDFA_evalFrom_cons, finDFA_evalFrom_nil]
      dsimp only [jrReductionDFA, jrStep, toA]; simp [show k + 1 < L by omega]
  have hsplit_wt : (u.drop 3).map toA ++ [.hash] =
      ((u.drop 3).take (L - 1)).map toA ++ ((toA u[L + 2] :: (u.drop (L + 3)).map toA) ++ [.hash]) := by
    have ht : ((u.drop 3).take (L - 1)) ++ (u[L + 2] :: u.drop (L + 3)) = u.drop 3 := by
      have h3 : (u.drop 3)[L - 1]'(by rw [List.length_drop]; omega) = u[L + 2] := by
        simp [show 3 + (L - 1) = L + 2 by omega]
      rw [← h3, show u.drop (L + 3) = (u.drop 3).drop ((L - 1) + 1) by
        rw [List.drop_drop, show 3 + (L - 1 + 1) = L + 3 by omega]]
      exact list_take_cons_drop (u.drop 3) (L - 1) (by rw [List.length_drop]; omega)
    rw [← List.append_assoc, ← List.map_cons, ← List.map_append, ht]
  have hstepWT : (jrReductionDFA M x L hL hx).evalFrom (some (.inr (.winGA u[0] bb))) [toA u[1], toA u[2]] =
      some (.inl (.winWT ⟨0, hL⟩ w0)) := by
    rw [finDFA_evalFrom_cons, finDFA_evalFrom_cons, finDFA_evalFrom_nil]; rfl
  rw [hdrop1, List.append_assoc, finDFA_evalFrom_append, hstepWT,
    hsplit_wt, finDFA_evalFrom_append, hadvance (L - 1) (le_refl _) w0, List.cons_append, finDFA_evalFrom_cons]
  dsimp only [jrReductionDFA, jrStep, toA, w0]; simp only [show ¬ (L - 1 + 1 < L + 2 - 2) by omega, ↓reduceDIte]
  split_ifs <;> rfl
private theorem jr_evalFrom_winGA_defect {Q Γ : Type} [Fintype Q] [Fintype Γ] [DecidableEq Q]
    (M : ExpSpaceTM Q Γ) (x : List Γ) (L : ℕ) (hL : 1 ≤ L) (hx : x.length ≤ L) (bb : Fin (jrBits Q Γ)) :
    ∀ (m : ℕ) (u : List (Fin (2 ^ jrBits Q Γ))) (hu : (m + 1) * (L + 2) < u.length),
      jrBit (u[m * (L + 2) + (L + 2)]'(by rw [Nat.succ_mul] at hu; omega)) bb ≠
        jrBit (jrLocalNextFin M (u[m * (L + 2)]'(by rw [Nat.succ_mul] at hu; omega))
          (u[m * (L + 2) + 1]'(by rw [Nat.succ_mul] at hu; omega))
          (u[m * (L + 2) + 2]'(by rw [Nat.succ_mul] at hu; omega))) bb →
      (jrReductionDFA M x L hL hx).evalFrom (some (.inr (.winGA (u[0]'(by
          have : L + 2 ≤ (m + 1) * (L + 2) := Nat.le_mul_of_pos_left _ (by omega); omega)) bb)))
        ((u.drop 1).map .sym ++ [.hash]) = some (.inl .qEndAcc)
  | 0, u, hu, hmis => by
      rw [jr_winGA_advance_block M x L hL hx bb u (by simpa using hu)]; split_ifs with hcond
      · exact jr_evalFrom_accRem_syms M x L hL hx (u.drop (L + 3)) 0 (by omega) (Nat.zero_le _)
      · exact absurd (by simpa using hmis) hcond
  | m + 1, u, hu, hmis => by
      have hwlen : L + 2 < u.length := by
        have : L + 2 ≤ (m + 1 + 1) * (L + 2) := Nat.le_mul_of_pos_left _ (by omega); omega
      rw [jr_winGA_advance_block M x L hL hx bb u hwlen]; split_ifs with hnow
      · exact jr_evalFrom_accRem_syms M x L hL hx (u.drop (L + 3)) 0 (by omega) (Nat.zero_le _)
      · let u' := u.drop (L + 2)
        have hu'0 : u'[0]'(by rw [List.length_drop]; omega) = u[L + 2] := by simp [u']
        have hu'drop1 : u.drop (L + 3) = u'.drop 1 := by simp [u', List.drop_drop]
        rw [← hu'0, hu'drop1]
        apply jr_evalFrom_winGA_defect M x L hL hx bb m u' (by rw [List.length_drop]; rw [Nat.succ_mul] at hu; omega)
        simp only [u', List.getElem_drop]
        simpa [Nat.succ_mul, Nat.add_assoc, Nat.add_left_comm, Nat.add_comm] using hmis
private theorem jr_evalFrom_winMod_defect {Q Γ : Type} [Fintype Q] [Fintype Γ] [DecidableEq Q]
    (M : ExpSpaceTM Q Γ) (x : List Γ) (L : ℕ) (hL : 1 ≤ L) (hx : x.length ≤ L)
    (u : List (Fin (2 ^ jrBits Q Γ))) {idx : ℕ} (hidx : idx + (L + 2) < u.length) (bb : Fin (jrBits Q Γ))
    (hmis : jrBit (u[idx + (L + 2)]'hidx) bb ≠
      jrBit (jrLocalNextFin M (u[idx]'(by omega)) (u[idx + 1]'(by omega)) (u[idx + 2]'(by omega))) bb) :
    (jrReductionDFA M x L hL hx).evalFrom (some (.inl (.winMod ⟨idx % (L + 2), Nat.mod_lt _ (by omega)⟩ bb)))
      (u.map .sym ++ [.hash]) = some (.inl .qEndAcc) := by
  let W := L + 2; let ph := idx % W; let m := idx / W; have hph_lt : ph < W := Nat.mod_lt _ (by omega)
  have hph_le : ph ≤ idx := Nat.mod_le _ _
  have hdiv : ph + m * W = idx := by rw [Nat.add_comm, Nat.mul_comm m W, Nat.div_add_mod]
  have hskip : ∀ (k : ℕ) (hk : k ≤ ph), (jrReductionDFA M x L hL hx).evalFrom (some (.inl (.winMod ⟨ph, hph_lt⟩ bb)))
        ((u.take k).map .sym) = some (.inl (.winMod ⟨ph - k, by omega⟩ bb)) := fun k => by
    induction k with | zero => intro _; rfl | succ k ih =>
      intro hk; rw [list_take_succ_eq u (by omega), List.map_append, List.map_cons, List.map_nil,
        finDFA_evalFrom_append, ih (by omega), finDFA_evalFrom_cons, finDFA_evalFrom_nil]
      dsimp only [jrReductionDFA, jrStep]; simp [show ph - k ≠ 0 by omega, show ph - k - 1 = ph - (k + 1) by omega]
  have hsplit : u.map (@JRAlph.sym (L + 2) (jrBits Q Γ) (2 ^ jrBits Q Γ)) ++ [.hash] =
      (u.take ph).map .sym ++ ((.sym (u[ph]'(by omega)) :: (u.drop (ph + 1)).map .sym) ++ [.hash]) := by
    rw [← List.append_assoc, ← List.map_cons, ← List.map_append, list_take_cons_drop]
  rw [hsplit, finDFA_evalFrom_append, hskip ph (le_refl _),
    show (⟨ph - ph, by omega⟩ : Fin (L + 2)) = ⟨0, by omega⟩ from Fin.ext (Nat.sub_self ph),
    List.cons_append, finDFA_evalFrom_cons,
    show (jrReductionDFA M x L hL hx).step (some (.inl (.winMod ⟨0, by omega⟩ bb))) (.sym (u[ph]'(by omega))) =
      some (.inr (.winGA (u[ph]'(by omega)) bb)) from rfl]
  let u' := u.drop ph; have hu'len : (m + 1) * W < u'.length := by
    rw [List.length_drop, Nat.succ_mul]; dsimp [W] at hdiv hidx ⊢; omega
  have hu'0 : u'[0]'(by rw [List.length_drop]; omega) = u[ph]'(by omega) := by simp [u']
  have hu'drop : u.drop (ph + 1) = u'.drop 1 := by simp [u', List.drop_drop]
  rw [← hu'0, hu'drop]; apply jr_evalFrom_winGA_defect M x L hL hx bb m u' hu'len
  simp only [u', List.getElem_drop]; simpa [W, hdiv, Nat.add_assoc, Nat.add_left_comm, Nat.add_comm] using hmis
private theorem jr_defective_syms_accepted_by_nonStar {Q Γ : Type} [Fintype Q] [Fintype Γ] [DecidableEq Q]
    (M : ExpSpaceTM Q Γ) (x : List Γ) (L : ℕ) (hL : 1 ≤ L) (hx : x.length ≤ L) (hnot : ¬ M.acceptsInSpace x L)
    (syms : List (Fin (2 ^ jrBits Q Γ))) (hsymlen : L + 2 ≤ syms.length) :
    ∃ br : JRBranch (L + 2) (jrBits Q Γ), br ≠ .star ∧ (jrReductionDFA M x L hL hx).evalFrom (some (.inl (.qTag br)))
        (List.replicate (jrKPad (L + 2) (jrBits Q Γ) (2 ^ jrBits Q Γ) + 1) .dollar ++ syms.map .sym ++ [.hash]) =
      some (.inl .qEndAcc) := by
  classical
  let K := jrKPad (L + 2) (jrBits Q Γ) (2 ^ jrBits Q Γ)
  have win_of_ne : ∀ idx (hidx : idx + (L + 2) < syms.length), syms[idx + (L + 2)]'hidx ≠
      jrLocalNextFin M (syms[idx]'(by omega)) (syms[idx + 1]'(by omega)) (syms[idx + 2]'(by omega)) →
      ∃ br : JRBranch (L + 2) (jrBits Q Γ), br ≠ .star ∧ (jrReductionDFA M x L hL hx).evalFrom
        (some (.inl (.qTag br))) (List.replicate (K + 1) .dollar ++ syms.map .sym ++ [.hash]) =
        some (.inl .qEndAcc) := fun idx hidx hloc_ne => by
      obtain ⟨bb, hbb⟩ : ∃ bb, jrBit (syms[idx + (L + 2)]'hidx) bb ≠
          jrBit (jrLocalNextFin M (syms[idx]'(by omega)) (syms[idx + 1]'(by omega)) (syms[idx + 2]'(by omega))) bb :=
        by by_contra hsame; push Not at hsame; exact hloc_ne (fin_pow2_eq_of_testBit hsame)
      refine ⟨.win ⟨idx % (L + 2), Nat.mod_lt _ (by omega)⟩ bb, by simp, ?_⟩
      rw [List.append_assoc, finDFA_evalFrom_append, jr_evalFrom_qTag_dollars]
      exact jr_evalFrom_winMod_defect M x L hL hx syms hidx bb hbb
  by_cases hbad_sym : ∃ j : Fin syms.length, jrDecSym syms[j.1] = none
  · let P (j : ℕ) : Prop := ∃ hj : j < syms.length, jrDecSym syms[j] = none
    have hexP : ∃ j, P j := let ⟨j, hj⟩ := hbad_sym; ⟨j.1, j.2, hj⟩
    let j₀ := Nat.find hexP; obtain ⟨hj₀, hj₀_none⟩ := Nat.find_spec hexP; by_cases hj₀_lt : j₀ < L + 2
    · refine ⟨.start, by simp, ?_⟩; rw [List.append_assoc, finDFA_evalFrom_append, jr_evalFrom_qTag_dollars]
      exact jr_evalFrom_startQ_mismatch M x L hL hx syms hsymlen ⟨⟨j₀, hj₀_lt⟩, fun h => by
        rw [h, jrDecSym_encSym] at hj₀_none; cases hj₀_none⟩
    · let idx := j₀ - (L + 2)
      have hdec_lt : ∀ d (hd : d < j₀), ∃ t : TapeSym Q Γ, jrDecSym (syms[d]'(lt_trans hd hj₀)) = some t :=
        fun d hd => match hv : jrDecSym (syms[d]'(lt_trans hd hj₀)) with
          | some t => ⟨t, rfl⟩ | none => absurd ⟨lt_trans hd hj₀, hv⟩ (Nat.find_min hexP hd)
      obtain ⟨ta, hta⟩ := hdec_lt idx (by omega); obtain ⟨tb, htb⟩ := hdec_lt (idx + 1) (by omega)
      obtain ⟨tc, htc⟩ := hdec_lt (idx + 2) (by omega); refine win_of_ne idx (by omega) fun heq => by
        unfold jrLocalNextFin at heq; rw [hta, htb, htc] at heq; have h1 := congrArg jrDecSym heq
        rw [show syms[idx + (L + 2)]'(by omega) = syms[j₀]'hj₀ from by congr 1; omega, hj₀_none, jrDecSym_encSym] at h1
        cases h1
  · push Not at hbad_sym; choose w hw_eq using fun j : Fin syms.length => Option.ne_none_iff_exists'.mp (hbad_sym j)
    let wL : List (TapeSym Q Γ) := List.ofFn w; have hwL_len : wL.length = syms.length := List.length_ofFn
    have hsym_eq : ∀ i (hi : i < syms.length), syms[i]'hi = jrEncSym (wL[i]'(hwL_len ▸ hi)) := fun i hi => by
      simp only [wL, List.getElem_ofFn]; exact (jrEncSym_decSym (hw_eq ⟨i, hi⟩)).symm
    have hwL_enc : wL.map jrEncSym = syms := by
      apply List.ext_getElem (by simp [hwL_len]); intro j _ hj2; rw [List.getElem_map]; exact (hsym_eq j hj2).symm
    by_cases hacc_bad : HasBadAccept M wL
    · refine ⟨.noAcc, by simp, ?_⟩; rw [List.append_assoc, finDFA_evalFrom_append, jr_evalFrom_qTag_dollars]
      apply jr_evalFrom_noAcc_syms M x L hL hx syms (L + 2) (le_refl _) hsymlen
      intro s hs; rw [← hwL_enc, List.mem_map] at hs; obtain ⟨t, ht_mem, rfl⟩ := hs; have hfalse := hacc_bad t ht_mem
      cases t with | delim => simp [jrIsAccFin, jrDecSym_encSym] | cell _ h => cases h with
        | none => simp [jrIsAccFin, jrDecSym_encSym]
        | some _ => simp only [jrIsAccFin, jrDecSym_encSym, decide_eq_false_iff_not]
                    simp only [isAcceptSym, decide_eq_false_iff_not] at hfalse; exact hfalse
    · by_cases hstart_bad : HasBadStart M x L wL
      · have hmis_w : ∃ d : Fin (L + 2), wL[d.1]'(by omega) ≠
            (initBlock M x L)[d.1]'(by rw [initBlock_length M x (by omega) hx]; exact d.isLt) := by
          by_contra hall; push Not at hall; apply hstart_bad; rw [List.prefix_iff_eq_take]; apply List.ext_getElem
          · simp [List.length_take, initBlock_length M x (by omega) hx]; omega
          · intro j hj1 _; rw [List.getElem_take]
            exact (hall ⟨j, by rw [initBlock_length M x (by omega) hx] at hj1; exact hj1⟩).symm
        obtain ⟨d, hd⟩ := hmis_w; refine ⟨.start, by simp, ?_⟩
        rw [List.append_assoc, finDFA_evalFrom_append, jr_evalFrom_qTag_dollars]
        exact jr_evalFrom_startQ_mismatch M x L hL hx syms hsymlen ⟨d, fun h => hd (jrEncSym_injective (hsym_eq d.1
          (by omega) ▸ h))⟩
      · have hwin_bad : HasBadWindow M L wL := by
          by_contra hno_win; have hpt := eq_trace_of_no_start_window_defect M x (by omega) hx hstart_bad hno_win
          apply hacc_bad; intro c hc; by_contra hct
          have hc_true : isAcceptSym M.qAccept c = true := Bool.eq_true_of_not_eq_false hct
          obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hc
          rw [hpt j hj] at hc_true; unfold ExpSpaceTM.trace at hc_true; dsimp only at hc_true
          split_ifs at hc_true with hr0
          · simp [isAcceptSym] at hc_true
          · simp only [cellSym] at hc_true; split_ifs at hc_true
            · simp only [isAcceptSym, decide_eq_true_eq] at hc_true; exact hnot ⟨by omega, j / (L + 1), hc_true⟩
            · simp [isAcceptSym] at hc_true
        obtain ⟨p, hp1, hhi, hne⟩ := hwin_bad; let idx := p - 1
        have hidx : idx + (L + 2) < syms.length := by rw [← hwL_len]; omega
        refine win_of_ne idx hidx fun heq => hne ?_
        rw [hsym_eq (idx + (L + 2)) hidx, hsym_eq idx (by omega), hsym_eq (idx + 1) (by omega),
          hsym_eq (idx + 2) (by omega)] at heq
        unfold jrLocalNextFin at heq; rw [jrDecSym_encSym, jrDecSym_encSym, jrDecSym_encSym] at heq
        simpa [idx, show p - 1 + (L + 2) = p + (L + 1) by omega, show p - 1 + 1 = p by omega,
          show p - 1 + 2 = p + 1 by omega] using jrEncSym_injective heq
/-- On non-accepting `(M, x, L)`, `jrSmallNFA` accepts the exact same language as `jrReductionDFA`. -/
theorem jrReduction_small_nfa_accepts {Q Γ : Type} [Fintype Q] [Fintype Γ] [DecidableEq Q]
    (M : ExpSpaceTM Q Γ) (x : List Γ) (L : ℕ) (hL : 1 ≤ L) (hx : x.length ≤ L) (hnot : ¬ M.acceptsInSpace x L) :
    (jrSmallNFA M x L hL hx).accepts = (jrReductionDFA M x L hL hx).accepts := by
  ext w; rw [FinNFA.mem_accepts_iff, finDFA_mem_accepts_iff, finDFA_eval_eq]
  simp only [jrSmallNFA, Finset.mem_singleton, exists_eq_left]; cases w with
  | nil => simp [jrReductionDFA, FinNFA.evalFrom]; rintro ⟨⟩
  | cons a v =>
      rw [FinNFA.evalFrom, FinNFA.mem_evalFrom_iff, finDFA_evalFrom_cons]; dsimp only [jrReductionDFA]
      change (∃ q' ∈ (jrSmallNFA M x L hL hx).stepSet {.inl ⟨.qStart, rfl⟩} a,
          (.inl ⟨.qEndAcc, rfl⟩) ∈ (jrSmallNFA M x L hL hx).evalFrom {q'} v) ↔
        decide ((jrReductionDFA M x L hL hx).evalFrom
          (jrStep M x L hL hx (some (.inl .qStart)) a) v = some (.inl .qEndAcc)) = true
      rw [decide_eq_true_eq]; have h_nonstar : ∀ (br : JRBranch (L + 2) (jrBits Q Γ)), br ≠ .star →
          ((∃ q' ∈ (jrSmallNFA M x L hL hx).stepSet {.inl ⟨.qStart, rfl⟩} (.tag br),
              (.inl ⟨.qEndAcc, rfl⟩) ∈ (jrSmallNFA M x L hL hx).evalFrom {q'} v) ↔
            (jrReductionDFA M x L hL hx).evalFrom
              (jrStep M x L hL hx (some (.inl .qStart)) (.tag br)) v = some (.inl .qEndAcc)) := by
        intro br hne; have hbrns : @jrIsStarChain (L + 2) (jrBits Q Γ)
            (jrKPad (L + 2) (jrBits Q Γ) (2 ^ jrBits Q Γ)) (jrWinWTKey M) (.qTag br) = false := by
          cases br <;> simp [jrIsStarChain] at hne ⊢
        have hstep_nfa : (jrSmallNFA M x L hL hx).stepSet {.inl ⟨.qStart, rfl⟩} (.tag br) =
            { .inl ⟨.qTag br, hbrns⟩ } := by
          cases br with | star => exact absurd rfl hne | _ => simp [FinNFA.stepSet]; rfl
        rw [hstep_nfa]; simp only [Finset.mem_singleton, exists_eq_left]
        rw [show jrStep M x L hL hx (some (.inl .qStart)) (.tag br) = some (.inl (.qTag br)) by cases br <;> rfl]
        exact ⟨fun hm => jrSmall_to_dfa M x L hL hx v _ (fun h => by cases h) hm,
          fun hd => jr_evalFrom_no_star M x L hL hx v _ hd (fun h => by cases h)⟩
      cases a with
      | dollar | hash | sym _ => simp [FinNFA.stepSet, jrSmallNFA, jrFromSmall, jrToSmall, jrStep, jrDFA_evalFrom_none]
      | tag br =>
          by_cases hstar : br = .star
          · subst hstar; simp only [FinNFA.stepSet, Finset.singleton_biUnion, jrSmallNFA, Finset.mem_union,
              Finset.mem_insert, Finset.mem_singleton, Finset.mem_image, Finset.mem_univ, true_and, Prod.exists]
            constructor
            · rintro ⟨q', hq', hmem⟩
              have hq'ne : q' ≠ .inl ⟨.qStart, rfl⟩ := by rcases hq' with (rfl | rfl) | ⟨ph, bb, rfl⟩ <;> intro h <;>
                cases h
              have hev := jrSmall_to_dfa M x L hL hx v q' hq'ne hmem
              obtain ⟨br', hbr'⟩ : ∃ br' : JRBranch (L + 2) (jrBits Q Γ),
                  (jrReductionDFA M x L hL hx).evalFrom (some (.inl (.qTag br'))) v = some (.inl .qEndAcc) := by
                rcases hq' with (rfl | rfl) | ⟨ph, bb, hq'⟩
                exacts [⟨.noAcc, hev⟩, ⟨.start, hev⟩, ⟨.win ph bb, by rwa [← hq'] at hev⟩]
              obtain ⟨suf, rfl, hsuf⟩ := jr_qTag_accept_shape M x L hL hx br' v hbr'
              obtain ⟨syms, hlen, rfl⟩ := jr_branchTarget_shape M x L hL hx br' suf hsuf
              rw [show jrStep M x L hL hx (some (.inl .qStart)) (.tag .star) = some (.inl (.qTag .star)) from rfl,
                finDFA_evalFrom_append, jr_evalFrom_qTag_dollars]
              exact jr_evalFrom_accTop_syms M x L hL hx hlen
            · intro hev
              rw [show jrStep M x L hL hx (some (.inl .qStart)) (.tag .star) = some (.inl (.qTag .star)) from rfl]
                at hev
              obtain ⟨suf, rfl, hsuf⟩ := jr_qTag_accept_shape M x L hL hx .star v hev
              obtain ⟨syms, hlen, rfl⟩ := jr_branchTarget_shape M x L hL hx .star suf hsuf
              obtain ⟨br', hbr'ne, hbr'ev⟩ := jr_defective_syms_accepted_by_nonStar M x L hL hx hnot syms hlen
              rw [List.append_assoc] at hbr'ev
              have hbr'ns : jrIsStarChain (.qTag br' : JRFStateM M L) = false := by cases br' <;> simp [jrIsStarChain]
                at hbr'ne ⊢
              refine ⟨.inl ⟨.qTag br', hbr'ns⟩, ?_, jr_evalFrom_no_star M x L hL hx _ (.inl ⟨.qTag br', hbr'ns⟩) hbr'ev
                (by intro h; cases h)⟩
              cases br' with
              | star => exact absurd rfl hbr'ne | noAcc => left; left; rfl
              | start => left; right; rfl | win ph bb => right; exact ⟨ph, bb, rfl⟩
          · exact h_nonstar br hstar
/-! ### Closed-Form Extended Fooling Set on Positive Instances -/
private noncomputable def jrReach {Q Γ : Type} [Fintype Q] [Fintype Γ] (M : ExpSpaceTM Q Γ)
    (x : List Γ) (L : ℕ) (hL : 1 ≤ L) (T : ℕ) : JRFStateM M L → List (JRAlphM Q Γ L)
  | .qStart => [] | .qTag br => [.tag br]
  | .pre br r => [.tag br] ++ List.replicate (jrKPad (L + 2) (jrBits Q Γ) (2 ^ jrBits Q Γ) - r.1) .dollar
  | .accTop => [.tag .star] ++ List.replicate (jrKPad (L + 2) (jrBits Q Γ) (2 ^ jrBits Q Γ) + 1) .dollar
  | .qEndAcc => [.tag .star] ++ List.replicate (jrKPad (L + 2) (jrBits Q Γ) (2 ^ jrBits Q Γ) + 1) .dollar ++
      ((M.historyWord (L := L) (by omega) x T).map jrEncSym).map .sym ++ [.hash]
  | .noAcc rem => [.tag .noAcc] ++ List.replicate (jrKPad (L + 2) (jrBits Q Γ) (2 ^ jrBits Q Γ) + 1) .dollar ++
      List.replicate ((L + 2) - rem.1) (.sym ⟨0, Nat.one_le_pow _ _ (by omega)⟩)
  | .winMod rem bb => [.tag (.win rem bb)] ++
      List.replicate (jrKPad (L + 2) (jrBits Q Γ) (2 ^ jrBits Q Γ) + 1) .dollar
  | .winWT k w => [.tag (.win ⟨0, by omega⟩ w.1.2)] ++
      List.replicate (jrKPad (L + 2) (jrBits Q Γ) (2 ^ jrBits Q Γ) + 1) .dollar ++
      [.sym (Classical.choose w.2), .sym (Classical.choose (Classical.choose_spec w.2)),
       .sym (Classical.choose (Classical.choose_spec (Classical.choose_spec w.2)))] ++
      List.replicate k.1 (.sym ⟨0, Nat.one_le_pow _ _ (by omega)⟩)
private noncomputable def jrTailOf {Q Γ : Type} [Fintype Q] [Fintype Γ] (M : ExpSpaceTM Q Γ)
    (x : List Γ) (L : ℕ) (hL : 1 ≤ L) (T : ℕ) : JRBranch (L + 2) (jrBits Q Γ) → List (JRAlphM Q Γ L)
  | .star => ((M.historyWord (L := L) (by omega) x T).map jrEncSym).map .sym ++ [.hash]
  | .noAcc => ((initBlock M x L).map jrEncSym).map .sym ++ [.hash]
  | .start => List.replicate (L + 2) (.sym (jrEncSym (.cell M.blank (some M.qAccept)))) ++ [.hash]
  | .win ph bb =>
      let z : JRAlphM Q Γ L := .sym ⟨0, Nat.one_le_pow _ _ (by omega)⟩
      List.replicate ph.1 z ++ [.sym (jrEncSym (.cell M.blank (some M.qAccept))), z, z] ++
        List.replicate (L - 1) z ++ [.sym (jrOneBit (jrBits Q Γ) bb), .hash]
private noncomputable def jrWitness {Q Γ : Type} [Fintype Q] [Fintype Γ] (M : ExpSpaceTM Q Γ)
    (x : List Γ) (L : ℕ) (hL : 1 ≤ L) (T : ℕ) : JRFStateM M L → List (JRAlphM Q Γ L)
  | .qStart => [.tag .star] ++ List.replicate (jrKPad (L + 2) (jrBits Q Γ) (2 ^ jrBits Q Γ) + 1) .dollar ++
      jrTailOf M x L hL T .star
  | .qTag br => List.replicate (jrKPad (L + 2) (jrBits Q Γ) (2 ^ jrBits Q Γ) + 1) .dollar ++ jrTailOf M x L hL T br
  | .pre br r => List.replicate (r.1 + 1) .dollar ++ jrTailOf M x L hL T br | .accTop => jrTailOf M x L hL T .star
  | .qEndAcc => [] | .noAcc rem => List.replicate rem.1 (.sym ⟨0, Nat.one_le_pow _ _ (by omega)⟩) ++ [.hash]
  | .winMod ph bb => jrTailOf M x L hL T (.win ph bb)
  | .winWT k w =>
      let B := jrBits Q Γ
      if w.1.1 = false then List.replicate (L - 1 - k.1) (.sym (jrAllOnes B)) ++ [.sym (jrVecF B w.1.2), .hash]
      else List.replicate (L - 1 - k.1) (.sym (jrAllOnes B)) ++
        [.sym (jrVecT B w.1.2), .sym (jrEncSym (.cell M.blank (some M.qAccept))), .hash]
private theorem jr_evalFrom_winWT_adv {Q Γ : Type} [Fintype Q] [Fintype Γ] [DecidableEq Q]
    (M : ExpSpaceTM Q Γ) (x : List Γ) (L : ℕ) (hL : 1 ≤ L) (hx : x.length ≤ L)
    (s : Fin (2 ^ jrBits Q Γ)) (w : jrWinWTKey M) : ∀ (k0 m : ℕ) (hk0 : k0 < L) (hm : k0 + m ≤ L - 1),
      (jrReductionDFA M x L hL hx).evalFrom (some (.inl (.winWT ⟨k0, hk0⟩ w)))
        (List.replicate m (.sym s)) = some (.inl (.winWT ⟨k0 + m, by omega⟩ w))
  | _, 0, _, _ => rfl
  | k0, m + 1, hk0, hm => by
      rw [show List.replicate (m + 1) (JRAlph.sym s) = List.replicate m (.sym s) ++ [.sym s] by
          rw [List.replicate_add]; rfl,
        finDFA_evalFrom_append, jr_evalFrom_winWT_adv M x L hL hx s w k0 m hk0 (by omega),
        finDFA_evalFrom_cons, finDFA_evalFrom_nil]
      dsimp only [jrReductionDFA, jrStep]; simp only [show k0 + m + 1 < L + 2 - 2 by omega, ↓reduceDIte]; congr 3
private theorem jrReach_eval {Q Γ : Type} [Fintype Q] [Fintype Γ] [DecidableEq Q]
    (M : ExpSpaceTM Q Γ) (x : List Γ) (L : ℕ) (hL : 1 ≤ L) (hx : x.length ≤ L) (T : ℕ) (q : JRFStateM M L) :
    (jrReductionDFA M x L hL hx).eval (jrReach M x L hL T q) = some (.inl q) := by
  let K := jrKPad (L + 2) (jrBits Q Γ) (2 ^ jrBits Q Γ); have hK : 0 < K := by dsimp [K, jrKPad]; omega
  cases q with
  | qStart => rfl | qTag br => rw [finDFA_eval_eq, jrDFA_start]; rfl
  | pre br r =>
      have hrep : ∀ (m : ℕ) (hm : m < K),
          (jrReductionDFA M x L hL hx).evalFrom (some (.inl (.pre br ⟨K - 1, Nat.sub_lt hK (by omega)⟩)))
            (List.replicate m .dollar) = some (.inl (.pre br ⟨K - 1 - m, by omega⟩)) := fun m => by
        induction m with | zero => intro _; rfl | succ m ih =>
          intro hm; rw [show List.replicate (m + 1) JRAlph.dollar = List.replicate m .dollar ++ [.dollar] by
              rw [List.replicate_add]; rfl,
            finDFA_evalFrom_append, ih (by omega), finDFA_evalFrom_cons, finDFA_evalFrom_nil]
          dsimp only [jrReductionDFA, jrStep]
          simp [show K - 1 - m ≠ 0 by omega, show K - 1 - m - 1 = K - 1 - (m + 1) by omega]
      dsimp only [jrReach]; rw [finDFA_eval_eq, jrDFA_start, show K - r.1 = 1 + (K - 1 - r.1) by omega,
        List.replicate_add, ← List.append_assoc, finDFA_evalFrom_append]
      rw [show (jrReductionDFA M x L hL hx).evalFrom (some (.inl .qStart)) ([.tag br] ++ List.replicate 1 .dollar) =
        some (.inl (.pre br ⟨K - 1, Nat.sub_lt hK (by omega)⟩)) from rfl]
      simpa [show K - 1 - (K - 1 - r.1) = r.1 by omega] using hrep (K - 1 - r.1) (by omega)
  | accTop =>
      dsimp only [jrReach]; rw [finDFA_eval_eq, jrDFA_start, finDFA_evalFrom_append]
      exact jr_evalFrom_qTag_dollars M x L hL hx .star
  | qEndAcc =>
      dsimp only [jrReach]; rw [finDFA_eval_eq, jrDFA_start, List.append_assoc, finDFA_evalFrom_append]
      have hpre : (jrReductionDFA M x L hL hx).evalFrom (some (.inl .qStart))
          ([.tag .star] ++ List.replicate (K + 1) .dollar) = some (.inl .accTop) := by
        rw [finDFA_evalFrom_append]; exact jr_evalFrom_qTag_dollars M x L hL hx .star
      change (jrReductionDFA M x L hL hx).evalFrom ((jrReductionDFA M x L hL hx).evalFrom
          (some (.inl .qStart)) ([.tag .star] ++ List.replicate (K + 1) .dollar)) _ = _
      rw [hpre]; apply jr_evalFrom_accTop_syms; rw [List.length_map, ExpSpaceTM.historyWord_length]
      have : L + 1 ≤ (T + 1) * (L + 1) := Nat.le_mul_of_pos_left _ (by omega); omega
  | noAcc rem =>
      dsimp only [jrReach]; rw [finDFA_eval_eq, jrDFA_start, finDFA_evalFrom_append, finDFA_evalFrom_append,
        show (jrReductionDFA M x L hL hx).evalFrom (some (.inl .qStart)) [.tag .noAcc] = some (.inl (.qTag .noAcc))
          from rfl, jr_evalFrom_qTag_dollars]
      have hstep : ∀ (m : ℕ) (hm : m ≤ L + 2), (jrReductionDFA M x L hL hx).evalFrom
          (some (.inl (.noAcc ⟨L + 2, Nat.lt_succ_self _⟩)))
          (List.replicate m (.sym ⟨0, Nat.one_le_pow _ _ (by omega)⟩)) = some (.inl (.noAcc ⟨L + 2 - m, by omega⟩)) :=
        fun m => by
        induction m with | zero => intro _; rfl | succ m ihm =>
          intro hm; rw [show List.replicate (m + 1) _ = List.replicate m _ ++ [_] by rw [List.replicate_add]; rfl,
            finDFA_evalFrom_append, ihm (by omega), finDFA_evalFrom_cons, finDFA_evalFrom_nil]
          have hacc0 : jrIsAccFin M 0 = false := by simp [jrIsAccFin, jrDecSym]
          dsimp only [jrReductionDFA, jrStep]; simp [hacc0, show L + 2 - m ≠ 0 by omega,
            show L + 2 - m - 1 = L + 2 - (m + 1) by omega]
      dsimp only [jrBranchTarget]
      simpa [show L + 2 - (L + 2 - rem.1) = rem.1 by omega] using hstep (L + 2 - rem.1) (by omega)
  | winMod rem bb =>
      dsimp only [jrReach]; rw [finDFA_eval_eq, jrDFA_start, finDFA_evalFrom_append]
      exact jr_evalFrom_qTag_dollars M x L hL hx (.win rem bb)
  | winWT k w =>
      rw [finDFA_eval_eq, jrDFA_start, show jrReach M x L hL T (.winWT k w) =
          ([.tag (.win ⟨0, by omega⟩ w.1.2)] ++ List.replicate (K + 1) .dollar) ++
          ([.sym (Classical.choose w.2), .sym (Classical.choose (Classical.choose_spec w.2)),
            .sym (Classical.choose (Classical.choose_spec (Classical.choose_spec w.2)))] ++
           List.replicate k.1 (.sym ⟨0, Nat.one_le_pow _ _ (by omega)⟩)) by simp [jrReach, K, List.append_assoc],
        finDFA_evalFrom_append,
        show (jrReductionDFA M x L hL hx).evalFrom (some (.inl .qStart))
            ([.tag (.win ⟨0, by omega⟩ w.1.2)] ++ List.replicate (K + 1) .dollar) =
          some (.inl (.winMod ⟨0, by omega⟩ w.1.2)) by
            rw [finDFA_evalFrom_append]; exact jr_evalFrom_qTag_dollars M x L hL hx (.win ⟨0, by omega⟩ w.1.2),
        finDFA_evalFrom_append]
      have habc : (jrReductionDFA M x L hL hx).evalFrom (some (.inl (.winMod ⟨0, by omega⟩ w.1.2)))
          [.sym (Classical.choose w.2), .sym (Classical.choose (Classical.choose_spec w.2)),
           .sym (Classical.choose (Classical.choose_spec (Classical.choose_spec w.2)))] =
          some (.inl (.winWT ⟨0, by omega⟩ w)) := by
        rw [finDFA_evalFrom_cons, finDFA_evalFrom_cons, finDFA_evalFrom_cons, finDFA_evalFrom_nil]
        dsimp only [jrReductionDFA, jrStep]; simp only [↓reduceDIte]
        exact congrArg (fun u : jrWinWTKey M => some (Sum.inl (JRFState.winWT ⟨0, by omega⟩ u)))
          (Subtype.ext (Prod.ext (Classical.choose_spec (Classical.choose_spec (Classical.choose_spec w.2))) rfl))
      rw [habc]; simpa using jr_evalFrom_winWT_adv M x L hL hx
        ⟨0, Nat.one_le_pow _ _ (by omega)⟩ w 0 k.1 (by omega) (by omega)
private theorem jrNoAcc_rejects_has_accFin {Q Γ : Type} [Fintype Q] [Fintype Γ] [DecidableEq Q]
    (M : ExpSpaceTM Q Γ) (x : List Γ) (L : ℕ) (hL : 1 ≤ L) (hx : x.length ≤ L)
    (s0 : Fin (2 ^ jrBits Q Γ)) (hs0 : jrIsAccFin M s0 = true) : ∀ (v : List (JRAlphM Q Γ L)) (rem : Fin (L + 3)),
      JRAlph.sym s0 ∈ v → (jrReductionDFA M x L hL hx).evalFrom (some (.inl (.noAcc rem))) v ≠ some (.inl .qEndAcc)
  | [], _, hmem => by simp at hmem
  | a :: v, rem, hmem => by
      rw [finDFA_evalFrom_cons]
      change (jrReductionDFA M x L hL hx).evalFrom (jrStep M x L hL hx (some (.inl (.noAcc rem))) a) v ≠
        some (.inl .qEndAcc)
      cases a with
      | dollar | tag _ => rw [show jrStep M x L hL hx (some (.inl (.noAcc rem))) _ = none from rfl,
          jrDFA_evalFrom_none]; simp
      | hash =>
          dsimp only [jrStep]; split_ifs
          · cases v with
            | nil => simp at hmem | cons _ _ => intro heq; rw [jrDFA_evalFrom_qEndAcc_cons] at heq; cases heq
          · rw [jrDFA_evalFrom_none]; simp
      | sym s =>
          by_cases hacc : jrIsAccFin M s = true
          · simp only [jrStep, hacc, ↓reduceIte]; rw [jrDFA_evalFrom_none]; simp
          · have hmem' : JRAlph.sym s0 ∈ v := by
              rcases List.mem_cons.mp hmem with heq | hv
              · rw [JRAlph.sym.injEq] at heq; exact absurd heq (fun h => hacc (h ▸ hs0))
              · exact hv
            simp only [jrStep, hacc, Bool.false_eq_true, ↓reduceIte]
            exact jrNoAcc_rejects_has_accFin M x L hL hx s0 hs0 v _ hmem'
private theorem jrStartQ_rejects_initBlock {Q Γ : Type} [Fintype Q] [Fintype Γ] [DecidableEq Q]
    (M : ExpSpaceTM Q Γ) (x : List Γ) (L : ℕ) (hL : 1 ≤ L) (hx : x.length ≤ L)
    (u : List (Fin (2 ^ jrBits Q Γ))) (hu : L + 2 ≤ u.length) (hmatch : ∀ (j : ℕ) (hj : j < L + 2),
      u[j]'(by omega) = jrEncSym ((initBlock M x L)[j]'(by rw [initBlock_length M x (by omega) hx]; exact hj))) :
    (jrReductionDFA M x L hL hx).evalFrom (some (.inr (.startQ ⟨0, by omega⟩))) (u.map .sym ++ [.hash]) = none := by
  have hwalk : ∀ (d : ℕ) (hd : d ≤ L + 1), (jrReductionDFA M x L hL hx).evalFrom (some (.inr (.startQ ⟨0, by omega⟩)))
        ((u.take d).map .sym) = some (.inr (.startQ ⟨d, by omega⟩)) := by
    intro d; induction d with
    | zero => intro _; rfl
    | succ d ih =>
        intro hd; rw [list_take_succ_eq u (by omega), List.map_append, List.map_cons, List.map_nil,
          finDFA_evalFrom_append, ih (by omega), finDFA_evalFrom_cons, finDFA_evalFrom_nil]
        dsimp only [jrReductionDFA, jrStep]; simp [hmatch d (by omega), show d + 1 < L + 2 by omega]
  have hsplit : u.map (@JRAlph.sym (L + 2) (jrBits Q Γ) (2 ^ jrBits Q Γ)) ++ [.hash] =
      (u.take (L + 1)).map .sym ++ ((.sym (u[L + 1]'(by omega)) :: (u.drop (L + 2)).map .sym) ++ [.hash]) := by
    rw [← List.append_assoc, ← List.map_cons, ← List.map_append, list_take_cons_drop]
  rw [hsplit, finDFA_evalFrom_append, hwalk (L + 1) (le_refl _), List.cons_append, finDFA_evalFrom_cons]
  dsimp only [jrReductionDFA, jrStep]
  simp only [hmatch (L + 1) (by omega), ne_eq, not_true_eq_false, ↓reduceDIte, show ¬ (L + 1 + 1 < L + 2) by omega]
  exact jrDFA_evalFrom_none M x L hL hx _
private def jrWinLoopValid {Q Γ : Type} [Fintype Q] [Fintype Γ] (M : ExpSpaceTM Q Γ)
    (L : ℕ) (u : List (Fin (2 ^ jrBits Q Γ))) (i : ℕ) : JRFStateM M L ⊕ JRBStateM Q Γ L → Prop
  | .inl (.winMod _ _) => True | .inr (.winGA sa _) => ∃ hi : 1 ≤ i ∧ i ≤ u.length, sa = u[i - 1]'(by omega)
  | .inr (.winGAB sa sb _) => ∃ hi : 2 ≤ i ∧ i ≤ u.length, sa = u[i - 2]'(by omega) ∧ sb = u[i - 1]'(by omega)
  | .inl (.winWT k w) => ∃ j₀ : ℕ, ∃ _ : j₀ + 3 + k.1 = i ∧ i ≤ u.length,
      w.1.1 = jrBit (jrLocalNextFin M (u[j₀]'(by omega)) (u[j₀ + 1]'(by omega)) (u[j₀ + 2]'(by omega))) w.1.2
  | _ => False
private theorem jrWin_rejects_no_defect {Q Γ : Type} [Fintype Q] [Fintype Γ] [DecidableEq Q]
    (M : ExpSpaceTM Q Γ) (x : List Γ) (L : ℕ) (hL : 1 ≤ L) (hx : x.length ≤ L) (u : List (Fin (2 ^ jrBits Q Γ)))
    (hok : ∀ (idx : ℕ) (hidx : idx + (L + 2) < u.length), u[idx + (L + 2)]'hidx =
      jrLocalNextFin M (u[idx]'(by omega)) (u[idx + 1]'(by omega)) (u[idx + 2]'(by omega)))
    (ph : Fin (L + 2)) (bb : Fin (jrBits Q Γ)) :
    (jrReductionDFA M x L hL hx).evalFrom (some (.inl (.winMod ph bb))) (u.map .sym ++ [.hash]) = none := by
  have hrun : ∀ (m i : ℕ) (hi : i + m = u.length) (q : JRFStateM M L ⊕ JRBStateM Q Γ L),
      jrWinLoopValid M L u i q →
      (jrReductionDFA M x L hL hx).evalFrom (some q) ((u.drop i).map .sym ++ [.hash]) = none := by
    intro m; induction m with
    | zero =>
        intro i hi q hval; rw [show i = u.length by omega, List.drop_length, List.map_nil, List.nil_append,
          finDFA_evalFrom_cons, finDFA_evalFrom_nil]; dsimp only [jrReductionDFA]
        rcases q with qf | qb <;> [cases qf; cases qb] <;> simp [jrWinLoopValid] at hval <;> rfl
    | succ m ih =>
        intro i hi q hval; have hilt : i < u.length := by omega
        have hdrop : (u.drop i).map (@JRAlph.sym (L + 2) (jrBits Q Γ) (2 ^ jrBits Q Γ)) ++ [.hash] =
            .sym u[i] :: ((u.drop (i + 1)).map .sym ++ [.hash]) := by
          rw [List.drop_eq_getElem_cons hilt, List.map_cons, List.cons_append]
        rw [hdrop, finDFA_evalFrom_cons]; dsimp only [jrReductionDFA]
        have hstep_valid : ∃ q', jrStep M x L hL hx (some q) (.sym u[i]) = some q' ∧
            jrWinLoopValid M L u (i + 1) q' := by
          rcases q with qf | qb
          · cases qf with
            | winMod rem bb0 =>
                dsimp only [jrStep]; split_ifs <;> [exact ⟨_, rfl, ⟨⟨by omega, by omega⟩, by simp⟩⟩; exact ⟨_, rfl,
                  trivial⟩]
            | winWT k w =>
                obtain ⟨j₀, ⟨hj0, _⟩, hw⟩ := hval; dsimp only [jrStep]; by_cases hk : k.1 + 1 < L + 2 - 2
                · simp only [hk, ↓reduceDIte]; exact ⟨_, rfl, j₀, ⟨by dsimp; omega, by omega⟩, hw⟩
                · simp only [hk, ↓reduceDIte]
                  have hmatch : jrBit u[i] w.1.2 = w.1.1 := by
                    rw [hw]; congr 1; simpa [show j₀ + (L + 2) = i by omega] using hok j₀ (by omega)
                  simp [hmatch, jrWinLoopValid, show 1 ≤ i + 1 ∧ i + 1 ≤ u.length by omega]
            | _ => simp [jrWinLoopValid] at hval
          · cases qb with
            | winGA sa bb0 => obtain ⟨_, hsa⟩ := hval; exact ⟨_, rfl, ⟨by omega, by omega⟩, by simp [hsa], by simp⟩
            | winGAB sa sb bb0 => obtain ⟨_, hsa, hsb⟩ := hval; exact ⟨_, rfl, i - 2, ⟨by dsimp; omega, by omega⟩,
                by simp [hsa, hsb, show i - 2 + 1 = i - 1 by omega, show i - 2 + 2 = i by omega]⟩
            | _ => simp [jrWinLoopValid] at hval
        obtain ⟨q', hq', hval'⟩ := hstep_valid; rw [hq']; exact ih (i + 1) (by omega) q' hval'
  simpa using hrun u.length 0 (Nat.zero_add _) (.inl (.winMod ph bb)) trivial
private theorem jrWinMod_rejects_winTail_samePh_diffBb {Q Γ : Type} [Fintype Q] [Fintype Γ]
    [DecidableEq Q] (M : ExpSpaceTM Q Γ) (x : List Γ) (L : ℕ) (hL : 1 ≤ L) (hx : x.length ≤ L)
    (ph : Fin (L + 2)) {bb₁ bb₂ : Fin (jrBits Q Γ)} (hne : bb₁ ≠ bb₂) :
    (jrReductionDFA M x L hL hx).evalFrom (some (.inl (.winMod ph bb₁)))
      (jrTailOf M x L hL 0 (.win ph bb₂)) = none := by
  let z : Fin (2 ^ jrBits Q Γ) := ⟨0, Nat.one_le_pow _ _ (by omega)⟩
  let qs : Fin (2 ^ jrBits Q Γ) := jrEncSym (.cell M.blank (some M.qAccept)); have hskip : ∀ (k : ℕ) (hk : k ≤ ph.1),
      (jrReductionDFA M x L hL hx).evalFrom (some (.inl (.winMod ph bb₁))) (List.replicate k (.sym z)) =
      some (.inl (.winMod ⟨ph.1 - k, by omega⟩ bb₁)) := by
    intro k; induction k with
    | zero => intro _; rfl
    | succ k ih =>
        intro hk; rw [show List.replicate (k + 1) (JRAlph.sym z) = List.replicate k (.sym z) ++ [.sym z] by
            rw [List.replicate_add]; rfl,
          finDFA_evalFrom_append, ih (by omega), finDFA_evalFrom_cons, finDFA_evalFrom_nil]
        dsimp only [jrReductionDFA, jrStep]
        simp [show ph.1 - k ≠ 0 by omega, show ph.1 - k - 1 = ph.1 - (k + 1) by omega]
  have hsub0 : (⟨ph.1 - ph.1, by omega⟩ : Fin (L + 2)) = ⟨0, by omega⟩ := Fin.ext (Nat.sub_self ph.1)
  dsimp only [jrTailOf]; simp only [List.append_assoc]; rw [finDFA_evalFrom_append, hskip ph.1 (le_refl _), hsub0]
  have hln : jrBit (jrLocalNextFin M qs z z) bb₁ = false := by
    have h := congrArg (fun t => jrBit t bb₁) (jrLocalNextFin_delim M qs z); simpa [z, jrBit] using h
  let wk : jrWinWTKey M := ⟨(false, bb₁), ⟨qs, z, z, hln⟩⟩
  have h1 : (jrReductionDFA M x L hL hx).evalFrom (some (.inl (.winMod ⟨0, by omega⟩ bb₁)))
      [.sym qs, .sym z, .sym z] = some (.inl (.winWT ⟨0, by omega⟩ wk)) := by
    rw [finDFA_evalFrom_cons, finDFA_evalFrom_cons, finDFA_evalFrom_cons, finDFA_evalFrom_nil]
    dsimp only [jrReductionDFA, jrStep]
    exact congrArg (fun u : jrWinWTKey M => some (Sum.inl (JRFState.winWT ⟨0, by omega⟩ u))) (Subtype.ext (Prod.ext hln
      rfl))
  have hadv := jr_evalFrom_winWT_adv M x L hL hx z wk 0 (L - 1) (by omega) (by omega)
  rw [finDFA_evalFrom_append, h1, finDFA_evalFrom_append, hadv,
    finDFA_evalFrom_cons, finDFA_evalFrom_cons, finDFA_evalFrom_nil]
  dsimp only [jrReductionDFA, jrStep]; have hbb : ¬ (bb₁.1 = bb₂.1) := fun h => hne (Fin.ext h)
  simp [wk, show ¬ (L - 1 + 1 < L) by omega, hbb]
private theorem jr_winWT_tournament {B : ℕ} (w₁ w₂ : Bool × Fin B) (hne : w₁ ≠ w₂) :
    jrBit (if w₂.1 then jrVecT B w₂.2 else jrVecF B w₂.2) w₁.2 = w₁.1 ∨
    jrBit (if w₁.1 then jrVecT B w₁.2 else jrVecF B w₁.2) w₂.2 = w₂.1 := by
  cases h1 : w₁.1 <;> cases h2 : w₂.1 <;> simp only [Bool.false_eq_true, ↓reduceIte, jrBit_jrVecF, jrBit_jrVecT]
  · rcases Nat.lt_or_gt_of_ne (fun h => hne (Prod.ext (h1.trans h2.symm) (Fin.ext h))) with h | h <;>
      [(left; simp [show ¬ w₂.2.1 ≤ w₁.2.1 by omega]); (right; simp [show ¬ w₁.2.1 ≤ w₂.2.1 by omega])]
  · rcases le_or_gt w₂.2.1 w₁.2.1 with h | h <;>
      [(left; simp [show ¬ w₁.2.1 < w₂.2.1 by omega]); (right; simp [show w₁.2.1 ≤ w₂.2.1 by omega])]
  · rcases le_or_gt w₂.2.1 w₁.2.1 with h | h <;> [(left; simp [h]); (right; simp [show ¬ w₂.2.1 < w₁.2.1 by omega])]
  · rcases Nat.lt_or_gt_of_ne (fun h => hne (Prod.ext (h1.trans h2.symm) (Fin.ext h))) with h | h <;>
      [(left; simp [h]); (right; simp [h])]
/-- **Closed-Form EFS Witness Theorem:** under `M.acceptsInSpace x L`, `JRFState` yields an EFS of size `|JRFState|`. -/
theorem jr_witness_isExtFoolingSet {Q Γ : Type} [Fintype Q] [Fintype Γ] [DecidableEq Q]
    (M : ExpSpaceTM Q Γ) (x : List Γ) (L : ℕ) (hL : 1 ≤ L) (hx : x.length ≤ L)
    (hacc : M.acceptsInSpace x L) (hne_sa : M.qStart ≠ M.qAccept) : Fintype.card (JRFState (L + 2) (jrBits Q Γ)
      (jrKPad (L + 2) (jrBits Q Γ) (2 ^ jrBits Q Γ)) (jrWinWTKey M)) ≤ efsNum (jrReductionDFA M x L hL hx).accepts := by
  classical
  obtain ⟨hLpos, T, hT⟩ := hacc; let W := L + 2; let B := jrBits Q Γ; let S := 2 ^ B; let K := jrKPad W B S
  let D := jrReductionDFA M x L hL hx; let z : Fin S := ⟨0, Nat.one_le_pow _ _ (by omega)⟩
  let qaccSym : Fin S := jrEncSym (.cell M.blank (some M.qAccept))
  let w0Syms : List (Fin S) := (M.historyWord hLpos x T).map jrEncSym; have hw0len : W ≤ w0Syms.length := by
    rw [List.length_map, ExpSpaceTM.historyWord_length]
    have : L + 1 ≤ (T + 1) * (L + 1) := Nat.le_mul_of_pos_left _ (by omega); omega
  have hacc_sym_mem : ∃ s0 : Fin S, jrIsAccFin M s0 = true ∧ JRAlph.sym s0 ∈ jrTailOf M x L hL T .star := by
    let jAcc := T * (L + 1) + 1 + (M.runConfig hLpos x T).head.val; have hhd := (M.runConfig hLpos x T).head.isLt
    have hj_lt : jAcc < (M.historyWord hLpos x T).length := by
      rw [ExpSpaceTM.historyWord_length]; have hmul : (T + 1) * (L + 1) = T * (L + 1) + L + 1 := by ring
      omega
    have htrace_eq : (M.historyWord hLpos x T)[jAcc]'hj_lt =
        .cell ((M.runConfig hLpos x T).tape (M.runConfig hLpos x T).head) (some M.qAccept) := by
      rw [ExpSpaceTM.historyWord_getElem]
      have h1 : jAcc = (1 + (M.runConfig hLpos x T).head.val) + (L + 1) * T := by dsimp [jAcc]; ring
      have hdiv : jAcc / (L + 1) = T := by
        rw [h1, Nat.add_mul_div_left _ _ (by omega), Nat.div_eq_of_lt (by omega), Nat.zero_add]
      have hmod : jAcc % (L + 1) = 1 + (M.runConfig hLpos x T).head.val := by
        rw [h1, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]
      simp [ExpSpaceTM.trace, hdiv, hmod, cellSym, hT]
    exact ⟨jrEncSym ((M.historyWord hLpos x T)[jAcc]'hj_lt), by rw [htrace_eq]; simp [jrIsAccFin, jrDecSym_encSym],
      List.mem_append_left _ (List.mem_map_of_mem (List.mem_map_of_mem (List.getElem_mem hj_lt)))⟩
  obtain ⟨sAccW0, hsAccW0, hmemW0⟩ := hacc_sym_mem
  have hsAccBlank : jrIsAccFin M qaccSym = true := (by simp [qaccSym, jrIsAccFin, jrDecSym_encSym])
  have hmemStart : JRAlph.sym qaccSym ∈ jrTailOf M x L hL T .start := by simp [jrTailOf]; omega
  have hmemWin : ∀ ph bb, JRAlph.sym qaccSym ∈ jrTailOf M x L hL T (.win ph bb) := fun _ _ => by
    simp [jrTailOf, qaccSym]
  have hw0_match_init : ∀ j (hj : j < W),
      w0Syms[j]'(by omega) = jrEncSym ((initBlock M x L)[j]'(by rw [initBlock_length M x hLpos hx]; exact hj)) := by
    intro j hj; rw [List.getElem_map, ExpSpaceTM.historyWord_getElem, initBlock_getElem_eq_trace M x hLpos hx j hj]
  have hw0_ok : ∀ idx (hidx : idx + W < w0Syms.length), w0Syms[idx + W]'hidx =
      jrLocalNextFin M (w0Syms[idx]'(by omega)) (w0Syms[idx + 1]'(by omega)) (w0Syms[idx + 2]'(by omega)) :=
    fun idx hidx => by
    simp only [w0Syms, List.getElem_map, ExpSpaceTM.historyWord_getElem, jrLocalNextFin, jrDecSym_encSym]; congr 1
    simpa [W, show idx + (L + 2) = (idx + 1) + (L + 1) by omega, show idx + 1 - 1 = idx by omega,
      show idx + 1 + 1 = idx + 2 by omega] using M.trace_shift_eq_localNext hLpos x (p := idx + 1) (by omega)
  have hnoAcc_init : ∀ s ∈ (initBlock M x L).map jrEncSym, jrIsAccFin M s = false := fun s hs => by
    rw [List.mem_map] at hs; obtain ⟨t, ht, rfl⟩ := hs; obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp ht
    rw [initBlock_getElem_eq_trace M x hLpos hx j (by rw [initBlock_length M x hLpos hx] at hj; exact hj)]
    unfold ExpSpaceTM.trace; dsimp only; split_ifs with h0
    · simp [jrIsAccFin, jrDecSym_encSym]
    · have hj1 : j < L + 1 := by
        rw [initBlock_length M x hLpos hx] at hj; have : j ≠ L + 1 := fun he => by subst he; simp at h0
        omega
      rw [Nat.div_eq_of_lt hj1]; dsimp only [cellSym, ExpSpaceTM.runConfig, ExpSpaceTM.initConfig, jrIsAccFin]
      rw [jrDecSym_encSym]; split_ifs <;> simp [hne_sa]
  have htail_acc : ∀ br : JRBranch W B,
      D.evalFrom (some (jrBranchTarget M L hL br)) (jrTailOf M x L hL T br) = some (.inl .qEndAcc) := by
    intro br; cases br with
    | star => exact jr_evalFrom_accTop_syms M x L hL hx hw0len
    | noAcc =>
        exact jr_evalFrom_noAcc_syms M x L hL hx _ W (le_refl _)
          (by rw [List.length_map, initBlock_length M x hLpos hx]) hnoAcc_init
    | start =>
        have hne0 : qaccSym ≠ jrEncSym ((initBlock M x L)[0]'(by rw [initBlock_length M x hLpos hx]; omega)) := fun h =>
          by have := jrEncSym_injective h; cases x <;> simp [initBlock, headPrefix] at this
        dsimp only [jrBranchTarget, jrTailOf]; rw [show List.replicate (L + 2) (JRAlph.sym qaccSym) =
            .sym qaccSym :: List.replicate (L + 1) (.sym qaccSym) from by
            rw [show L + 2 = 1 + (L + 1) by omega, List.replicate_add]; rfl,
          List.cons_append, finDFA_evalFrom_cons, show (jrReductionDFA M x L hL hx).step
            (some (.inr (.startQ ⟨0, by omega⟩))) (.sym qaccSym) = some (.inr (.accRem ⟨L + 1, by omega⟩)) by
            simp [jrReductionDFA, jrStep, hne0]]
        simpa [List.map_replicate] using
          jr_evalFrom_accRem_syms M x L hL hx (List.replicate (L + 1) qaccSym) (L + 1) (by omega) (by simp)
    | win ph bb =>
        dsimp only [jrBranchTarget, jrTailOf]; let suf := [qaccSym, z, z] ++ List.replicate (L - 1) z ++ [jrOneBit B bb]
        let u := List.replicate ph.1 z ++ suf
        have hmap : u.map (@JRAlph.sym (L + 2) (jrBits Q Γ) (2 ^ jrBits Q Γ)) ++ [JRAlph.hash] =
            List.replicate ph.1 (.sym z) ++ [.sym qaccSym, .sym z, .sym z] ++ List.replicate (L - 1) (.sym z) ++
              [.sym (jrOneBit B bb), .hash] := by
          simp [u, suf, List.map_append, List.map_replicate, List.append_assoc, z, qaccSym]
        rw [← hmap]; have hidx_lt : ph.1 + (L + 2) < u.length := (by simp [u, suf]; omega)
        have hu_get : ∀ j (hj : j < suf.length), u[ph.1 + j]'(by simp [u]; omega) = suf[j]'hj := fun j hj => by
          simp only [u, List.getElem_append, List.length_replicate, show ¬ (ph.1 + j < ph.1) by omega, ↓reduceDIte,
            Nat.add_sub_cancel_left]
        have hmis : jrBit (u[ph.1 + (L + 2)]'hidx_lt) bb ≠
            jrBit (jrLocalNextFin M (u[ph.1]'(by omega)) (u[ph.1 + 1]'(by omega)) (u[ph.1 + 2]'(by omega))) bb := by
          rw [show u[ph.1]'(by omega) = qaccSym by simpa [suf] using hu_get 0 (by simp [suf]),
            show u[ph.1 + 1]'(by omega) = z by simpa [suf] using hu_get 1 (by simp [suf]),
            show u[ph.1 + 2]'(by omega) = z by simpa [suf] using hu_get 2 (by simp [suf]),
            show u[ph.1 + (L + 2)]'hidx_lt = jrOneBit B bb from (hu_get (L + 2) (by simp [suf]; omega)).trans (by
              dsimp only [suf]; rw [List.getElem_append_right (by simp; omega)]; simp),
            jrLocalNextFin_delim M qaccSym z, jrBit_jrOneBit]; simp [jrBit]
        rw [show ph = ⟨ph.1 % (L + 2), Nat.mod_lt _ (by omega)⟩ from Fin.ext (Nat.mod_eq_of_lt ph.isLt).symm]
        exact jr_evalFrom_winMod_defect M x L hL hx u hidx_lt bb hmis
  have hwt_self : ∀ (k : Fin L) (w : jrWinWTKey M),
      D.evalFrom (some (.inl (.winWT k w))) (jrWitness M x L hL T (.winWT k w)) = some (.inl .qEndAcc) := fun k w => by
    dsimp only [D, jrWitness]
    have hadv := jr_evalFrom_winWT_adv M x L hL hx (jrAllOnes (jrBits Q Γ)) w k.1 (L - 1 - k.1) k.isLt (by omega)
    simp only [Fin.eta] at hadv; cases htb : w.1.1 <;> simp only [Bool.true_eq_false, ↓reduceIte] <;>
      rw [finDFA_evalFrom_append, hadv, finDFA_evalFrom_cons, finDFA_evalFrom_cons]
    · rw [finDFA_evalFrom_nil]
      simp [jrReductionDFA, jrStep, show ¬ ((k.1 + (L - 1 - k.1)) + 1 < L) by omega, jrBit_jrVecF, htb]
    · rw [finDFA_evalFrom_cons, finDFA_evalFrom_nil]
      simp [jrReductionDFA, jrStep, show ¬ ((k.1 + (L - 1 - k.1)) + 1 < L) by omega, jrBit_jrVecT, htb]
  let e := Fintype.equivFin (JRFState W B K (jrWinWTKey M))
  have hfeval : ∀ u v, D.eval (u ++ v) = D.evalFrom (D.eval u) v := fun u v => finDFA_evalFrom_append D D.start u v
  refine le_efsNum_of_finNFA D.toFinNFA D.toFinNFA_accepts
    (pairs := fun i => (jrReach M x L hL T (e.symm i), jrWitness M x L hL T (e.symm i))) ⟨fun i => ?_, fun i₁ i₂ hij =>
      ?_⟩
  · rw [finDFA_mem_accepts_iff, hfeval, jrReach_eval]
    rw [show D.accept = fun q => decide (q = some (.inl .qEndAcc)) from rfl]; simp only [decide_eq_true_eq]
    cases e.symm i with
    | qEndAcc => rfl | accTop => exact htail_acc .star | winMod ph bb => exact htail_acc (.win ph bb)
    | winWT k w => exact hwt_self k w
    | qTag br => dsimp only [jrWitness]; rw [finDFA_evalFrom_append, jr_evalFrom_qTag_dollars]; exact htail_acc br
    | pre br r => dsimp only [jrWitness]; rw [finDFA_evalFrom_append, jr_evalFrom_dollars]; exact htail_acc br
    | qStart => dsimp only [jrWitness]; rw [List.append_assoc, finDFA_evalFrom_append, finDFA_evalFrom_append,
        show D.evalFrom (some (.inl .qStart)) [.tag .star] = some (.inl (.qTag .star)) from rfl,
          jr_evalFrom_qTag_dollars]; exact htail_acc .star
    | noAcc rem =>
        simpa [jrWitness, List.map_replicate, z] using
          jr_evalFrom_noAcc_syms M x L hL hx (List.replicate rem.1 z) rem.1 (by omega) (by simp)
            fun s hs => by simp only [List.mem_replicate] at hs; rcases hs with ⟨_, rfl⟩; simp [jrIsAccFin, jrDecSym, z]
  · rw [finDFA_mem_accepts_iff, finDFA_mem_accepts_iff, hfeval, hfeval, jrReach_eval, jrReach_eval]
    rw [show D.accept = fun q => decide (q = some (.inl .qEndAcc)) from rfl]; simp only [decide_eq_true_eq]
    have hne : e.symm i₁ ≠ e.symm i₂ := fun h => hij (e.symm.injective h)
    generalize e.symm i₁ = q₁ at *; generalize e.symm i₂ = q₂ at *
    have htail_shape : ∀ br : JRBranch W B, ∃ u : List (Fin S), jrTailOf M x L hL T br = u.map .sym ++ [.hash]
      | .star => ⟨w0Syms, rfl⟩ | .noAcc => ⟨(initBlock M x L).map jrEncSym, rfl⟩
      | .start => ⟨List.replicate W qaccSym, by simp [jrTailOf, W, qaccSym]⟩
      | .win ph bb => ⟨List.replicate ph.1 z ++ [qaccSym, z, z] ++ List.replicate (L - 1) z ++ [jrOneBit B bb],
          by simp [jrTailOf, List.map_append, List.map_replicate, List.append_assoc, z, qaccSym, B]⟩
    have htail_hd_ne_dollar : ∀ (br : JRBranch W B) (d : ℕ) (suf : List (JRAlph W B S)),
        jrTailOf M x L hL T br = List.replicate (d + 1) .dollar ++ suf → False := fun br d suf h => by
      obtain ⟨u, hu⟩ := htail_shape br; rw [hu, List.replicate_succ] at h; cases u <;> simp at h
    have hlen_rej : ∀ (q : JRFState W B K (jrWinWTKey M) ⊕ JRBState W B S) (req : ℕ) (v : List (JRAlph W B S)),
        jrTailMinLen W q = some req → v.length < req + 1 →
        D.evalFrom (some q) v ≠ some (.inl .qEndAcc) := fun q req v hmin hvlen heq => by
      obtain ⟨u, hulen, rfl⟩ := jr_tail_shape M x L hL hx v q req hmin (fun h => by subst h; cases hmin) heq
      simp only [List.length_append, List.length_map, List.length_cons, List.length_nil] at hvlen; omega
    let brRank : JRBranch W B → ℕ | .star => 0 | .noAcc => 1 | .start => 2 | .win _ _ => 3
    have hbr_ord : ∀ br₁ br₂ : JRBranch W B, brRank br₁ ≤ brRank br₂ → br₁ ≠ br₂ →
        D.evalFrom (some (jrBranchTarget M L hL br₁)) (jrTailOf M x L hL T br₂) ≠ some (.inl .qEndAcc) ∨
        D.evalFrom (some (jrBranchTarget M L hL br₂)) (jrTailOf M x L hL T br₁) ≠ some (.inl .qEndAcc) :=
      fun br₁ br₂ hle hbrne => by
      cases br₁ <;> cases br₂ <;> simp [brRank] at hle
      exacts [absurd rfl hbrne, Or.inr (jrNoAcc_rejects_has_accFin M x L hL hx _ hsAccW0 _ _ hmemW0),
        (by right; dsimp only [jrBranchTarget, jrTailOf]
            rw [jrStartQ_rejects_initBlock M x L hL hx w0Syms hw0len hw0_match_init]; simp),
        (by right; dsimp only [jrBranchTarget, jrTailOf]
            rw [jrWin_rejects_no_defect M x L hL hx w0Syms hw0_ok _ _]; simp),
        absurd rfl hbrne, Or.inl (jrNoAcc_rejects_has_accFin M x L hL hx _ hsAccBlank _ _ hmemStart),
        Or.inl (jrNoAcc_rejects_has_accFin M x L hL hx _ hsAccBlank _ _ (hmemWin _ _)), absurd rfl hbrne,
        (by rename_i ph _; exact Or.inr (hlen_rej _ (ph.1 + W + 1) _ rfl (by simp [jrTailOf, W]))),
        (by rename_i ph₁ bb₁ ph₂ bb₂; by_cases hph : ph₁ = ph₂
            · subst hph; left; change (jrReductionDFA M x L hL hx).evalFrom (some (.inl (.winMod ph₁ bb₁)))
                (jrTailOf M x L hL 0 (.win ph₁ bb₂)) ≠ some (.inl .qEndAcc)
              rw [jrWinMod_rejects_winTail_samePh_diffBb M x L hL hx ph₁ (fun h => hbrne (by subst h; rfl))]; simp
            · rcases Nat.lt_or_gt_of_ne (fun h => hph (Fin.ext h)) with h | h <;>
                [right; left] <;> exact hlen_rej _ (_ + W + 1) _ rfl (by simp [jrTailOf, W]; omega))]
    have hbr_cross : ∀ br₁ br₂ : JRBranch W B, br₁ ≠ br₂ →
        D.evalFrom (some (jrBranchTarget M L hL br₁)) (jrTailOf M x L hL T br₂) ≠ some (.inl .qEndAcc) ∨
        D.evalFrom (some (jrBranchTarget M L hL br₂)) (jrTailOf M x L hL T br₁) ≠ some (.inl .qEndAcc) := fun b₁ b₂ h =>
      if hle : brRank b₁ ≤ brRank b₂ then hbr_ord b₁ b₂ hle h else (hbr_ord b₂ b₁ (Nat.le_of_not_ge hle) h.symm).symm
    have hwit_len_wt : ∀ (k : Fin L) (w : jrWinWTKey M), (jrWitness M x L hL T (.winWT k w)).length ≤ L - k.1 + 2 ∧
        (w.1.1 = false → (jrWitness M x L hL T (.winWT k w)).length = L - k.1 + 1) := fun k w => by
      dsimp only [jrWitness]; cases htb : w.1.1 <;> simp <;> omega
    let isSymQ : JRFState W B K (jrWinWTKey M) → Bool
      | .accTop | .noAcc _ | .winMod _ _ | .winWT _ _ => true | _ => false
    have hwit_sym_shape : ∀ q : JRFState W B K (jrWinWTKey M), isSymQ q = true →
        ∃ u : List (Fin S), jrWitness M x L hL T q = u.map .sym ++ [.hash] := fun q hq => by
      cases q with
      | accTop => exact htail_shape .star | winMod ph bb => exact htail_shape (.win ph bb)
      | noAcc rem => exact ⟨List.replicate rem.1 z, by simp [jrWitness, z]⟩
      | winWT k w => dsimp only [jrWitness]; split_ifs <;>
          [exact ⟨List.replicate (L - 1 - k.1) (jrAllOnes B) ++ [jrVecF B w.1.2],
             by simp [List.map_append, List.map_replicate, B]⟩;
           exact ⟨List.replicate (L - 1 - k.1) (jrAllOnes B) ++ [jrVecT B w.1.2, qaccSym],
             by simp [List.map_append, List.map_replicate, qaccSym, B]⟩]
      | _ => simp [isSymQ] at hq
    have hnoAcc_wt : ∀ (rem : Fin (L + 3)) (k : Fin L) (w : jrWinWTKey M),
        D.evalFrom (some (.inl (.noAcc rem))) (jrWitness M x L hL T (.winWT k w)) ≠ some (.inl .qEndAcc) ∨
        D.evalFrom (some (.inl (.winWT k w))) (jrWitness M x L hL T (.noAcc rem)) ≠ some (.inl .qEndAcc) :=
      fun rem k w => by
      cases htb : w.1.1 with
      | true => left; apply jrNoAcc_rejects_has_accFin M x L hL hx _ hsAccBlank; simp [jrWitness, htb, qaccSym]
      | false =>
          by_cases hrem : L - k.1 < rem.1
          · exact Or.inl (hlen_rej _ rem.1 _ rfl (by have := (hwit_len_wt k w).2 htb; omega))
          · by_cases hlt : rem.1 < L - k.1
            · exact Or.inr (hlen_rej _ (W - 2 - k.1) _ rfl (by simp [jrWitness, W]; omega))
            · right; dsimp only [jrWitness]
              rw [show rem.1 = (L - 1 - k.1) + 1 by omega, show List.replicate (L - 1 - k.1 + 1) (JRAlph.sym z) ++
                [JRAlph.hash] = List.replicate (L - 1 - k.1) (JRAlph.sym z) ++ [JRAlph.sym z, JRAlph.hash] from
                by rw [List.replicate_add, List.append_assoc]; rfl]
              have hadv := jr_evalFrom_winWT_adv M x L hL hx z w k.1 (L - 1 - k.1) k.isLt (by omega)
              simp only [Fin.eta] at hadv
              rw [finDFA_evalFrom_append, hadv, finDFA_evalFrom_cons, finDFA_evalFrom_cons, finDFA_evalFrom_nil]
              simp [D, jrReductionDFA, jrStep, show ¬ (k.1 + (L - 1 - k.1) + 1 < L) by omega,
                show jrBit z w.1.2 = false by simp [jrBit, z], htb]
    have hwt_bit_rej : ∀ (k : Fin L) (w w' : jrWinWTKey M),
        jrBit (if w'.1.1 then jrVecT B w'.1.2 else jrVecF B w'.1.2) w.1.2 = w.1.1 →
        D.evalFrom (some (.inl (.winWT k w))) (jrWitness M x L hL T (.winWT k w')) ≠ some (.inl .qEndAcc) :=
      fun k w w' hbit => by
      dsimp only [jrWitness]
      have hadvF := jr_evalFrom_winWT_adv M x L hL hx (jrAllOnes B) w k.1 (L - 1 - k.1) k.isLt (by omega)
      simp only [Fin.eta] at hadvF
      have hstep_ga : ∀ v0 : Fin (2 ^ B), jrBit v0 w.1.2 = w.1.1 → D.step (some (.inl (.winWT
          ⟨k.1 + (L - 1 - k.1), by omega⟩ w))) (.sym v0) = some (.inr (.winGA v0 w.1.2)) := fun v0 hv => by
        dsimp only [D, jrReductionDFA, jrStep]
        rw [dite_eq_right (fun h => absurd h (by omega)), ite_eq_right (fun h => absurd hv h)]
      cases htb' : w'.1.1 <;> simp only [Bool.true_eq_false, ↓reduceIte] <;>
        rw [finDFA_evalFrom_append, hadvF, finDFA_evalFrom_cons, finDFA_evalFrom_cons]
      · rw [finDFA_evalFrom_nil, hstep_ga _ (by simpa only [htb', Bool.false_eq_true, ↓reduceIte] using hbit)]
        intro h; cases h
      · rw [finDFA_evalFrom_cons, finDFA_evalFrom_nil, hstep_ga _ (by simpa only [htb', ↓reduceIte] using hbit)]
        intro h; cases h
    let symRank : JRFState W B K (jrWinWTKey M) → ℕ | .accTop => 0 | .noAcc _ => 1 | .winMod _ _ => 2 | _ => 3
    have hsym_ord : ∀ q₁ q₂ : JRFState W B K (jrWinWTKey M), symRank q₁ ≤ symRank q₂ → q₁ ≠ q₂ →
        isSymQ q₁ = true → isSymQ q₂ = true →
        D.evalFrom (some (.inl q₁)) (jrWitness M x L hL T q₂) ≠ some (.inl .qEndAcc) ∨
        D.evalFrom (some (.inl q₂)) (jrWitness M x L hL T q₁) ≠ some (.inl .qEndAcc) := fun q₁ q₂ hle hne h1 h2 => by
      cases q₁ <;> cases q₂ <;> simp [symRank, isSymQ] at hle h1 h2
      · exact absurd rfl hne
      · exact Or.inr (jrNoAcc_rejects_has_accFin M x L hL hx _ hsAccW0 _ _ hmemW0)
      · exact hbr_cross .star (.win _ _) (by simp)
      · rename_i k w; exact Or.inl (hlen_rej _ W _ rfl (by have := (hwit_len_wt k w).1; simp [W]; omega))
      · rename_i rem₁ rem₂; rcases Nat.lt_or_gt_of_ne fun h => hne (by congr 1; exact Fin.ext h) with h | h <;>
          [exact Or.inr (hlen_rej _ rem₂.1 _ rfl (by simp [jrWitness]; omega));
           exact Or.inl (hlen_rej _ rem₁.1 _ rfl (by simp [jrWitness]; omega))]
      · exact Or.inl (jrNoAcc_rejects_has_accFin M x L hL hx _ hsAccBlank _ _ (hmemWin _ _))
      · exact hnoAcc_wt _ _ _
      · exact hbr_cross (.win _ _) (.win _ _) (fun h => hne (by cases h; rfl))
      · rename_i ph _ k w; exact Or.inl (hlen_rej _ (ph.1 + W + 1) _ rfl
          (by have := (hwit_len_wt k w).1; simp [W]; omega))
      · rename_i k₁ w₁ k₂ w₂; by_cases hk : k₁ = k₂
        · subst hk; rcases jr_winWT_tournament w₁.1 w₂.1 (fun h => hne (by congr 1; exact Subtype.ext h)) with h | h <;>
            [exact Or.inl (hwt_bit_rej k₁ w₁ w₂ h); exact Or.inr (hwt_bit_rej k₁ w₂ w₁ h)]
        · have hk_diff : ∀ (ka kb : Fin L) (wa wb : jrWinWTKey M), ka.1 < kb.1 →
              D.evalFrom (some (.inl (.winWT ka wa))) (jrWitness M x L hL T (.winWT kb wb)) ≠ some (.inl .qEndAcc) ∨
              D.evalFrom (some (.inl (.winWT kb wb))) (jrWitness M x L hL T (.winWT ka wa)) ≠ some (.inl .qEndAcc) :=
                fun ka kb wa wb hkab => by
            cases htb : wb.1.1
            · exact Or.inl (hlen_rej _ (W - 2 - ka.1) _ rfl (by have := (hwit_len_wt kb wb).2 htb; simp [W]; omega))
            · right; dsimp only [jrWitness]
              have hadv_kb := jr_evalFrom_winWT_adv M x L hL hx (jrAllOnes B) wb kb.1 (L - 1 - kb.1) kb.isLt (by omega)
              simp only [Fin.eta] at hadv_kb; split_ifs <;> intro hsub <;>
                (rw [show L - 1 - ka.1 = (L - 1 - kb.1) + (1 + (kb.1 - ka.1 - 1)) by omega, List.replicate_add,
                  List.replicate_add, List.replicate_one, List.append_assoc, List.append_assoc, finDFA_evalFrom_append,
                  hadv_kb, List.singleton_append, finDFA_evalFrom_cons,
                  show D.step (some (.inl (.winWT ⟨kb.1 + (L - 1 - kb.1), by omega⟩ wb))) (.sym (jrAllOnes B)) =
                    some (.inr (.winGA (jrAllOnes B) wb.1.2)) by
                      simp [D, jrReductionDFA, jrStep, B, show ¬ (kb.1 + (L - 1 - kb.1) + 1 < L) by omega, htb]]
                  at hsub; exact hlen_rej _ W _ rfl (by simp [W]; omega) hsub)
          rcases Nat.lt_or_gt_of_ne (fun h => hk (Fin.ext h)) with h | h <;>
            [exact hk_diff k₁ k₂ w₁ w₂ h; exact (hk_diff k₂ k₁ w₂ w₁ h).symm]
    have hsym_cross : ∀ q₁ q₂ : JRFState W B K (jrWinWTKey M), q₁ ≠ q₂ → isSymQ q₁ = true → isSymQ q₂ = true →
        D.evalFrom (some (.inl q₁)) (jrWitness M x L hL T q₂) ≠ some (.inl .qEndAcc) ∨
        D.evalFrom (some (.inl q₂)) (jrWitness M x L hL T q₁) ≠ some (.inl .qEndAcc) := fun q₁ q₂ h h1 h2 =>
      if hle : symRank q₁ ≤ symRank q₂ then hsym_ord q₁ q₂ hle h h1 h2
      else (hsym_ord q₂ q₁ (Nat.le_of_not_ge hle) h.symm h2 h1).symm
    let dlen : JRFState W B K (jrWinWTKey M) → ℕ | .qTag _ => K + 1 | .pre _ r => r.1 + 1 | _ => 0
    let brOf : JRFState W B K (jrWinWTKey M) → JRBranch W B | .qTag br => br | .pre br _ => br | _ => .star
    have hdlen_pos : ∀ q, 0 < dlen q → (∀ suf, D.evalFrom (some (.inl q)) (List.replicate (dlen q) .dollar ++ suf) =
          D.evalFrom (some (jrBranchTarget M L hL (brOf q))) suf) ∧
        (∀ v, D.evalFrom (some (.inl q)) v = some (.inl .qEndAcc) → ∃ suf, v = List.replicate (dlen q) .dollar ++ suf ∧
            D.evalFrom (some (jrBranchTarget M L hL (brOf q))) suf = some (.inl .qEndAcc)) := fun q hpos => by
      cases q with
      | qTag br => dsimp only [dlen, brOf, K, W, B, S] at hpos ⊢; exact ⟨fun _ => by
          rw [finDFA_evalFrom_append, jr_evalFrom_qTag_dollars],
          fun _ hv => by simpa [K, W, B, S] using jr_qTag_accept_shape M x L hL hx br _ hv⟩
      | pre br r => dsimp only [dlen, brOf] at hpos ⊢; exact ⟨fun _ => by
          rw [finDFA_evalFrom_append, jr_evalFrom_dollars],
          fun _ hv => jr_qTag_exact_dollars M x L hL hx br r.1 r.isLt _ hv⟩
      | _ => simp [dlen] at hpos
    have hpre_wit : ∀ q, 0 < dlen q →
        jrWitness M x L hL T q = List.replicate (dlen q) .dollar ++ jrTailOf M x L hL T (brOf q) :=
      fun q hpos => by cases q <;> simp [dlen, brOf, jrWitness, K, W, B, S] at hpos ⊢
    by_cases h1e : q₁ = .qEndAcc; · subst h1e; right; simp [jrWitness, finDFA_evalFrom_nil]; exact hne.symm
    by_cases h2e : q₂ = .qEndAcc; · subst h2e; left; simp [jrWitness, finDFA_evalFrom_nil]; exact hne
    have hsym_q : ∀ q', isSymQ q' = true →
        D.evalFrom (some (.inl .qStart)) (jrWitness M x L hL T q') ≠ some (.inl .qEndAcc) := fun q' hq' => by
      obtain ⟨u, hu⟩ := hwit_sym_shape q' hq'; rw [hu]
      cases u <;> simp only [List.map_nil, List.nil_append, List.map_cons, List.cons_append] <;>
        (rw [finDFA_evalFrom_cons]; change D.evalFrom none _ ≠ _; rw [jrDFA_evalFrom_none]; simp)
    have hnot_qStart : ∀ q, q ≠ .qStart → q ≠ .qEndAcc →
        D.evalFrom (some (.inl .qStart)) (jrWitness M x L hL T q) ≠ some (.inl .qEndAcc) := fun q h1 h2 => by
      cases q with
      | qStart => exact absurd rfl h1 | qEndAcc => exact absurd rfl h2
      | qTag _ | pre _ _ => dsimp only [jrWitness]; rw [List.replicate_succ, List.cons_append, finDFA_evalFrom_cons]
                            change D.evalFrom none _ ≠ _; rw [jrDFA_evalFrom_none]; simp
      | accTop | noAcc _ | winMod _ _ | winWT _ _ => exact hsym_q _ rfl
    have hdsym : ∀ qa qb, 0 < dlen qa → isSymQ qb = true →
        D.evalFrom (some (.inl qa)) (jrWitness M x L hL T qb) ≠ some (.inl .qEndAcc) := fun qa qb ha hbs heq => by
      obtain ⟨u, hu⟩ := hwit_sym_shape qb hbs; obtain ⟨suf, hsuf, _⟩ := (hdlen_pos qa ha).2 _ (hu ▸ heq)
      rw [show List.replicate (dlen qa) JRAlph.dollar = .dollar :: List.replicate (dlen qa - 1) .dollar from
        by cases hdl : dlen qa with | zero => omega | succ _ => exact List.replicate_succ] at hsuf
      cases u <;> simp at hsuf
    by_cases h1s : q₁ = .qStart; · subst h1s; exact Or.inl (hnot_qStart q₂ hne.symm h2e)
    by_cases h2s : q₂ = .qStart; · subst h2s; exact Or.inr (hnot_qStart q₁ hne h1e)
    by_cases h1d : 0 < dlen q₁ <;> by_cases h2d : 0 < dlen q₂
    · by_cases hdeq : dlen q₁ = dlen q₂
      · have hbrne : brOf q₁ ≠ brOf q₂ := fun hbeq => hne (by
          cases q₁ <;> cases q₂ <;> simp [dlen, brOf] at h1d h2d hdeq hbeq ⊢ <;>
            first | exact hbeq | (exfalso; omega) | exact ⟨hbeq, Fin.ext (by omega)⟩)
        rw [hpre_wit q₁ h1d, hpre_wit q₂ h2d, ← hdeq, (hdlen_pos q₁ h1d).1 (jrTailOf M x L hL T (brOf q₂)), hdeq,
          (hdlen_pos q₂ h2d).1 (jrTailOf M x L hL T (brOf q₁))]; exact hbr_cross (brOf q₁) (brOf q₂) hbrne
      · have hlt_dlen : ∀ qa qb, 0 < dlen qa → 0 < dlen qb → dlen qa < dlen qb →
            D.evalFrom (some (.inl qb)) (jrWitness M x L hL T qa) ≠ some (.inl .qEndAcc) :=
          fun qa qb ha hb hlt heq => by
          obtain ⟨suf, hsuf, _⟩ := (hdlen_pos qb hb).2 _ heq; rw [hpre_wit qa ha] at hsuf
          have hdrop := congrArg (List.drop (dlen qa)) hsuf
          rw [List.drop_left' List.length_replicate, show List.replicate (dlen qb) JRAlph.dollar =
              List.replicate (dlen qa) .dollar ++ List.replicate (dlen qb - dlen qa) .dollar from
              by rw [← List.replicate_add]; congr 1; omega, List.append_assoc, List.drop_left' List.length_replicate,
            show dlen qb - dlen qa = (dlen qb - dlen qa - 1) + 1 by omega] at hdrop
          exact htail_hd_ne_dollar (brOf qa) _ suf hdrop
        rcases Nat.lt_or_gt_of_ne hdeq with hlt | hlt <;> [right; left] <;> exact hlt_dlen _ _ ‹_› ‹_› hlt
    · exact Or.inl (hdsym q₁ q₂ h1d (by cases q₂ <;> simp [dlen, isSymQ] at h2e h2s h2d ⊢))
    · exact Or.inr (hdsym q₂ q₁ h2d (by cases q₁ <;> simp [dlen, isSymQ] at h1e h1s h1d ⊢))
    · exact hsym_cross q₁ q₂ hne (by cases q₁ <;> simp [dlen, isSymQ] at h1e h1s h1d ⊢)
        (by cases q₂ <;> simp [dlen, isSymQ] at h2e h2s h2d ⊢)
/-- **Shared Trichotomy:** `k ≤ efs ≤ d(G) ≤ nsc` if `M.acceptsInSpace x L`, else `efs ≤ d(G) ≤ nsc ≤ k - 2`. -/
theorem jrReduction_efs_dep_nsc_iff {Q Γ : Type} [Fintype Q] [Fintype Γ] [DecidableEq Q]
    (M : ExpSpaceTM Q Γ) (x : List Γ) (L : ℕ) (hL : 1 ≤ L) (hx : x.length ≤ L) (hne_sa : M.qStart ≠ M.qAccept) :
    let W := L + 2; let B := jrBits Q Γ; let K := jrKPad W B (2 ^ B)
    let k := Fintype.card (JRFState W B K (jrWinWTKey M)); let D := jrReductionDFA M x L hL hx
    2 ≤ k ∧ k ≤ Fintype.card (JRState W B (2 ^ B) K (jrWinWTKey M)) ∧ (M.acceptsInSpace x L →
      k ≤ efsNum D.accepts ∧ k ≤ depGraphDim D.accepts ∧ k ≤ nsc D.accepts) ∧
    (¬ M.acceptsInSpace x L → efsNum D.accepts ≤ k - 2 ∧ depGraphDim D.accepts ≤ k - 2 ∧ nsc D.accepts ≤ k - 2) := by
  classical
  dsimp only; let W := L + 2; let B := jrBits Q Γ; let S := 2 ^ B; let K := jrKPad W B S
  let k := Fintype.card (JRFState W B K (jrWinWTKey M)); let D := jrReductionDFA M x L hL hx
  have hchain := fs_le_efs_le_depGraphDim_le_nsc ⟨_, inferInstance, inferInstance, D.toFinNFA, D.toFinNFA_accepts⟩
  have hsm := card_jrSmallState_lt M L; dsimp only at hsm; have hk_ge2 : 2 ≤ k := by
    dsimp [k]; rw [Fintype.card_congr (jrFStateEquiv W B K (jrWinWTKey M))]
    simp only [Fintype.card_sum, Fintype.card_unit]; omega
  have hk_le_card : k ≤ Fintype.card (JRState W B S K (jrWinWTKey M)) := by
    unfold JRState; rw [Fintype.card_option, Fintype.card_sum]; omega
  refine ⟨hk_ge2, hk_le_card, fun hacc => ?_, fun hnot => ?_⟩
  · have hefs := jr_witness_isExtFoolingSet M x L hL hx hacc hne_sa
    exact ⟨hefs, le_trans hefs hchain.2.1, le_trans hefs (le_trans hchain.2.1 hchain.2.2)⟩
  · have hnsc : nsc D.accepts ≤ k - 2 := by
      have hle : nsc D.accepts ≤ Fintype.card _ :=
        nsc_le_of_finNFA (jrSmallNFA M x L hL hx) (jrReduction_small_nfa_accepts M x L hL hx hnot)
      dsimp only [k, W, B, S, K, JRSmallStateM] at *; omega
    exact ⟨le_trans hchain.2.1 (le_trans hchain.2.2 hnsc), le_trans hchain.2.2 hnsc, hnsc⟩
/-- Polynomial upper bound on the combined alphabet and state cardinalities of `jrReductionDFA`. -/
theorem jrReduction_stateCard_poly {Q Γ : Type} [Fintype Q] [Fintype Γ] (M : ExpSpaceTM Q Γ) : ∃ C : ℕ, ∀ L : ℕ, 1 ≤ L →
      let W := L + 2; let B := jrBits Q Γ; let S := 2 ^ B; let K := jrKPad W B S
      Fintype.card (JRAlph W B S) + Fintype.card (JRState W B S K (jrWinWTKey M)) ≤ C * (L + 2) ^ 2 := by
  classical
  let B := jrBits Q Γ; let S := 2 ^ B; let C_K := 2 + S * B + S * S * B
  refine ⟨(5 + B + S) + (4 + (3 + B) * (1 + C_K) + 4 + 3 * B + C_K), fun L hL => ?_⟩
  dsimp only; let W := L + 2; let K := jrKPad W B S; have hW : 3 ≤ W := (by dsimp [W]; omega)
  have hK : K ≤ C_K * W := by
    have : S * B + S * S * B ≤ (S * B + S * S * B) * W := Nat.le_mul_of_pos_right _ (by omega)
    dsimp [K, jrKPad, C_K]; nlinarith
  have hbr : Fintype.card (JRBranch W B) = 3 + W * B := by
    rw [Fintype.card_congr (jrBranchEquiv W B)]
    simp only [Fintype.card_sum, Fintype.card_unit, Fintype.card_prod, Fintype.card_fin]; omega
  have hbr_le : Fintype.card (JRBranch W B) ≤ (3 + B) * W := (by rw [hbr]; nlinarith)
  have halph : Fintype.card (JRAlph W B S) = 2 + Fintype.card (JRBranch W B) + S := by
    rw [Fintype.card_congr (jrAlphEquiv W B S)]
    simp only [Fintype.card_sum, Fintype.card_unit, Fintype.card_fin]; omega
  have hkw : Fintype.card (jrWinWTKey M) ≤ 2 * B := by
    have hinj : Function.Injective (fun w : jrWinWTKey M => w.1) := fun _ _ h => Subtype.ext h
    simpa [Fintype.card_prod, Fintype.card_bool, Fintype.card_fin] using Fintype.card_le_of_injective _ hinj
  have hfstate : Fintype.card (JRFState W B K (jrWinWTKey M)) ≤
      3 + Fintype.card (JRBranch W B) * (1 + K) + (W + 1) + W * B + W * (2 * B) := by
    rw [Fintype.card_congr (jrFStateEquiv W B K (jrWinWTKey M))]
    simp only [Fintype.card_sum, Fintype.card_unit, Fintype.card_prod, Fintype.card_fin]
    have hmul : (W - 2) * Fintype.card (jrWinWTKey M) ≤ W * (2 * B) := Nat.mul_le_mul (by omega) hkw
    have hmulK : Fintype.card (JRBranch W B) + Fintype.card (JRBranch W B) * K =
        Fintype.card (JRBranch W B) * (1 + K) := (by ring); linarith
  have halph_le : Fintype.card (JRAlph W B S) ≤ (5 + B + S) * W ^ 2 := by
    have h1W : 1 ≤ W ^ 2 := (by nlinarith); have hWW : W ≤ W ^ 2 := (by nlinarith)
    have hS : S ≤ S * W ^ 2 := Nat.le_mul_of_pos_right _ (by omega)
    have hWB : W * B ≤ B * W ^ 2 := Nat.mul_le_mul_right _ hWW |>.trans_eq (Nat.mul_comm _ _)
    rw [halph, hbr]; nlinarith
  have hstate : Fintype.card (JRState W B S K (jrWinWTKey M)) =
      1 + Fintype.card (JRFState W B K (jrWinWTKey M)) + K := by
    unfold JRState; rw [Fintype.card_option, Fintype.card_sum, card_jrBState]; dsimp [K, jrKPad]; omega
  have hst_le : Fintype.card (JRState W B S K (jrWinWTKey M)) ≤
      (4 + (3 + B) * (1 + C_K) + 4 + 3 * B + C_K) * W ^ 2 := by
    have h1K : 1 + K ≤ (1 + C_K) * W := by nlinarith
    rw [hstate]; have hbrK : Fintype.card (JRBranch W B) * (1 + K) ≤ (3 + B) * (1 + C_K) * W ^ 2 :=
      (Nat.mul_le_mul hbr_le h1K).trans_eq (by ring)
    nlinarith
  rw [show (L + 2) ^ 2 = W ^ 2 from rfl]
  exact le_trans (Nat.add_le_add halph_le hst_le) (le_of_eq (Nat.add_mul _ _ _).symm)
/-- Shared polynomial-size `ExpSpaceTM → FinDFA` reduction bundle with trichotomy gap. -/
theorem jr_poly_reduction_pack {Γ Q : Type} [Fintype Γ] [DecidableEq Γ]
    [Fintype Q] [DecidableEq Q] (M' : ExpSpaceTM Q Γ) (hne : M'.qStart ≠ M'.qAccept)
    (p : ℕ → ℕ) (c d : ℕ) (hp : ∀ n, p n ≤ c * (n + 1) ^ d) (hlen : ∀ x : List Γ, max 1 x.length ≤ p x.length) :
    ∃ (C E : ℕ) (α σ : List Γ → Type) (_ : ∀ x, Fintype (α x)) (_ : ∀ x, Fintype (σ x)) (_ : ∀ x, DecidableEq (σ x))
      (D : ∀ x, FinDFA (α x) (σ x)) (k : List Γ → ℕ),
      (∀ x, Fintype.card (α x) + Fintype.card (σ x) ≤ C * (x.length + 1) ^ E) ∧
      (∀ x, 2 ≤ k x ∧ k x ≤ Fintype.card (σ x)) ∧ (∀ x, (M'.acceptsInSpace x (p x.length) →
          k x ≤ efsNum (D x).accepts ∧ k x ≤ depGraphDim (D x).accepts) ∧
        (¬ M'.acceptsInSpace x (p x.length) →
          efsNum (D x).accepts ≤ k x - 2 ∧ depGraphDim (D x).accepts ≤ k x - 2)) := by
  classical
  obtain ⟨C₀, hC₀⟩ := jrReduction_stateCard_poly M'
  have h1 : ∀ x : List Γ, 1 ≤ p x.length := fun x => le_trans (le_max_left 1 x.length) (hlen x)
  have hx : ∀ x : List Γ, x.length ≤ p x.length := fun x => le_trans (le_max_right 1 x.length) (hlen x)
  refine ⟨C₀ * (c + 2) ^ 2, 2 * d, fun x => JRAlph (p x.length + 2) (jrBits Q Γ) (2 ^ jrBits Q Γ),
    fun x => JRState (p x.length + 2) (jrBits Q Γ) (2 ^ jrBits Q Γ)
      (jrKPad (p x.length + 2) (jrBits Q Γ) (2 ^ jrBits Q Γ)) (jrWinWTKey M'),
    fun _ => inferInstance, fun _ => inferInstance, fun _ => inferInstance,
    fun x => jrReductionDFA M' x (p x.length) (h1 x) (hx x),
    fun x => Fintype.card (JRFState (p x.length + 2) (jrBits Q Γ)
      (jrKPad (p x.length + 2) (jrBits Q Γ) (2 ^ jrBits Q Γ)) (jrWinWTKey M')),
    fun x => ?_, fun x => ?_, fun x => ?_⟩
  · have hpow : 1 ≤ (x.length + 1) ^ d := Nat.one_le_pow d _ (by omega)
    have hfac : p x.length + 2 ≤ (c + 2) * (x.length + 1) ^ d := (by have := hp x.length; nlinarith)
    have hsq : C₀ * (p x.length + 2) ^ 2 ≤ (C₀ * (c + 2) ^ 2) * (x.length + 1) ^ (2 * d) :=
      (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hfac 2)).trans_eq
        (by rw [mul_pow, ← pow_mul, Nat.mul_comm d 2]; ring)
    exact le_trans (hC₀ (p x.length) (h1 x)) hsq
  · have ht := jrReduction_efs_dep_nsc_iff M' x (p x.length) (h1 x) (hx x) hne; exact ⟨ht.1, ht.2.1⟩
  · have ht := jrReduction_efs_dep_nsc_iff M' x (p x.length) (h1 x) (hx x) hne
    exact ⟨fun ha => ⟨(ht.2.2.1 ha).1, (ht.2.2.1 ha).2.1⟩, fun hn => ⟨(ht.2.2.2 hn).1, (ht.2.2.2 hn).2.1⟩⟩
end JR93SharedReduction
/-! ## Section 4: Jiang–Ravikumar (`1993`) `DFA / NFA → min-NFA` `PSPACE`-Completeness -/
section JR93PSPACE
/-- Forward DFA-pair / NFA-pair Savitch reachability in at most `2 ^ k` steps on `Finset σ₁ × Finset σ₂`. -/
noncomputable def nfaPairReach {α σ₁ σ₂ : Type} [Fintype α] [DecidableEq σ₁] [DecidableEq σ₂]
    (N₁ : FinNFA α σ₁) (N₂ : FinNFA α σ₂) : ℕ → Finset σ₁ × Finset σ₂ → Finset σ₁ × Finset σ₂ → Bool
  | 0, p₁, p₂ => by classical exact decide (p₁ = p₂) || decide (∃ a : α, (N₁.stepSet p₁.1 a, N₂.stepSet p₁.2 a) = p₂)
  | k + 1, p₁, p₂ => by
      classical exact decide (∃ m, nfaPairReach N₁ N₂ k p₁ m = true ∧ nfaPairReach N₁ N₂ k m p₂ = true)
/-- Exact correctness of `nfaPairReach`. -/
theorem nfaPairReach_iff {α σ₁ σ₂ : Type} [Fintype α] [DecidableEq σ₁] [DecidableEq σ₂]
    (N₁ : FinNFA α σ₁) (N₂ : FinNFA α σ₂) : ∀ (k : ℕ) (p₁ p₂ : Finset σ₁ × Finset σ₂),
      nfaPairReach N₁ N₂ k p₁ p₂ = true ↔ ∃ w : List α, w.length ≤ 2 ^ k ∧ (N₁.evalFrom p₁.1 w, N₂.evalFrom p₁.2 w) = p₂
  | 0, p₁, p₂ => by
      classical
      simp only [nfaPairReach, Bool.or_eq_true, decide_eq_true_eq, pow_zero]; constructor
      · rintro (rfl | ⟨a, ha⟩)
        · exact ⟨[], by simp, rfl⟩
        · exact ⟨[a], by simp, ha⟩
      · rintro ⟨w, hlen, hrun⟩; cases w with
        | nil => exact Or.inl hrun | cons a tl => cases tl with
          | nil => exact Or.inr ⟨a, hrun⟩ | cons _ _ => simp at hlen
  | k + 1, p₁, p₂ => by
      classical
      simp only [nfaPairReach, decide_eq_true_eq]; constructor
      · rintro ⟨m, h1, h2⟩; obtain ⟨w₁, hl1, hr1⟩ := (nfaPairReach_iff N₁ N₂ k p₁ m).mp h1
        obtain ⟨w₂, hl2, hr2⟩ := (nfaPairReach_iff N₁ N₂ k m p₂).mp h2
        refine ⟨w₁ ++ w₂, by simp only [List.length_append, pow_succ]; omega, ?_⟩
        simp only [FinNFA.evalFrom_append, Prod.ext_iff] at hr1 hr2 ⊢; exact ⟨hr1.1 ▸ hr2.1, hr1.2 ▸ hr2.2⟩
      · rintro ⟨w, hlen, hrun⟩; exact ⟨_, (nfaPairReach_iff N₁ N₂ k p₁ _).mpr ⟨w.take (2 ^ k), by simp, rfl⟩,
          (nfaPairReach_iff N₁ N₂ k _ p₂).mpr ⟨w.drop (2 ^ k), by simp; rw [pow_succ] at hlen; omega,
            by simpa [← FinNFA.evalFrom_append, List.take_append_drop] using hrun⟩⟩
private theorem nfaPair_short_reach {α σ₁ σ₂ : Type} [Fintype σ₁] [Fintype σ₂]
    [DecidableEq σ₁] [DecidableEq σ₂] (N₁ : FinNFA α σ₁) (N₂ : FinNFA α σ₂) (w : List α) :
    ∃ w' : List α, w'.length < 2 ^ (Fintype.card σ₁ + Fintype.card σ₂) ∧
      (N₁.evalFrom N₁.start w', N₂.evalFrom N₂.start w') = (N₁.evalFrom N₁.start w, N₂.evalFrom N₂.start w) := by
  classical
  let run (u : List α) : Finset σ₁ × Finset σ₂ := (N₁.evalFrom N₁.start u, N₂.evalFrom N₂.start u)
  have hex : ∃ n : ℕ, ∃ u : List α, u.length = n ∧ run u = run w := ⟨w.length, w, rfl, rfl⟩; let n₀ := Nat.find hex
  obtain ⟨w', hw'len, hw'run⟩ := Nat.find_spec hex; refine ⟨w', ?_, hw'run⟩
  by_contra hge; push Not at hge; have hcard : Fintype.card (Finset σ₁ × Finset σ₂) < Fintype.card (Fin (n₀ + 1)) := by
    simp only [Fintype.card_prod, Fintype.card_finset, Fintype.card_fin, ← pow_add]; omega
  obtain ⟨i, j, hij, heq⟩ := Fintype.exists_ne_map_eq_of_card_lt (fun t : Fin (n₀ + 1) => run (w'.take t.val)) hcard
  wlog hlt : i.val < j.val generalizing i j
  · exact this j i hij.symm heq.symm (by omega)
  let w'' := w'.take i.val ++ w'.drop j.val; have hw''run : run w'' = run w := by
    have h1 := congrArg Prod.fst heq; have h2 := congrArg Prod.snd heq; dsimp only [run] at h1 h2 ⊢; ext1
    · dsimp only; rw [FinNFA.evalFrom_append, h1, ← FinNFA.evalFrom_append, List.take_append_drop]
      exact congrArg Prod.fst hw'run
    · dsimp only; rw [FinNFA.evalFrom_append, h2, ← FinNFA.evalFrom_append, List.take_append_drop]
      exact congrArg Prod.snd hw'run
  exact Nat.find_min hex (show w''.length < n₀ by
    simp [w'', List.length_append, List.length_take, List.length_drop, hw'len]; omega) ⟨w'', rfl, hw''run⟩
/-- Savitch-space equivalence decider for two finite NFAs `N₁` and `N₂`. -/
noncomputable def nfaEquivSavitchCheck {α σ₁ σ₂ : Type} [Fintype α] [Fintype σ₁] [Fintype σ₂]
    [DecidableEq σ₁] [DecidableEq σ₂] (N₁ : FinNFA α σ₁) (N₂ : FinNFA α σ₂) : Bool := by
  classical exact decide (∀ p : Finset σ₁ × Finset σ₂,
    nfaPairReach N₁ N₂ (Fintype.card σ₁ + Fintype.card σ₂) (N₁.start, N₂.start) p = true →
      ((p.1 ∩ N₁.accept).Nonempty ↔ (p.2 ∩ N₂.accept).Nonempty))
/-- Exact correctness of `nfaEquivSavitchCheck`. -/
theorem nfaEquivSavitchCheck_iff {α σ₁ σ₂ : Type} [Fintype α] [Fintype σ₁] [Fintype σ₂]
    [DecidableEq σ₁] [DecidableEq σ₂] (N₁ : FinNFA α σ₁) (N₂ : FinNFA α σ₂) :
    nfaEquivSavitchCheck N₁ N₂ = true ↔ N₁.accepts = N₂.accepts := by
  classical unfold nfaEquivSavitchCheck; rw [decide_eq_true_eq]; constructor
  · intro h; ext w; obtain ⟨w', hlen, hw'⟩ := nfaPair_short_reach N₁ N₂ w
    exact h _ ((nfaPairReach_iff N₁ N₂ _ _ _).mpr ⟨w', hlen.le, hw'⟩)
  · intro heq p hp; obtain ⟨w, _, hw⟩ := (nfaPairReach_iff N₁ N₂ _ _ _).mp hp
    have hw1 : w ∈ N₁.accepts ↔ w ∈ N₂.accepts := by rw [heq]
    have hp1 := congrArg Prod.fst hw; have hp2 := congrArg Prod.snd hw; dsimp only at hp1 hp2
    change (N₁.evalFrom N₁.start w ∩ N₁.accept).Nonempty ↔ (N₂.evalFrom N₂.start w ∩ N₂.accept).Nonempty at hw1
    rwa [hp1, hp2] at hw1
/-- Savitch-space decision procedure for `nsc N.accepts ≤ k`. -/
noncomputable def nfaMinSavitchCheck {α σ : Type} [Fintype α] [Fintype σ] [DecidableEq σ]
    (N : FinNFA α σ) (k : ℕ) : Bool := by
  classical exact if Fintype.card σ ≤ k then true
    else decide (∃ N' : FinNFA α (Fin k), nfaEquivSavitchCheck N N' = true)
/-- Exact correctness of `nfaMinSavitchCheck`: `nfaMinSavitchCheck N k = true ↔ nsc N.accepts ≤ k`. -/
theorem nfaMinSavitchCheck_iff {α σ : Type} [Fintype α] [Fintype σ] [DecidableEq σ] (N : FinNFA α σ) (k : ℕ) :
    nfaMinSavitchCheck N k = true ↔ nsc N.accepts ≤ k := by
  classical unfold nfaMinSavitchCheck; by_cases hk : Fintype.card σ ≤ k
  · simp only [hk, ↓reduceIte, true_iff]; exact le_trans (nsc_le_of_finNFA N rfl) hk
  · simp only [hk, ↓reduceIte, decide_eq_true_eq]; constructor
    · rintro ⟨N', hN'⟩; simpa [Fintype.card_fin] using nsc_le_of_finNFA N' ((nfaEquivSavitchCheck_iff N N').mp hN').symm
    · intro hnsc; obtain ⟨τ, _, _, M, hM, hcard⟩ := Nat.sInf_mem (⟨Fintype.card σ, σ, inferInstance, inferInstance,
        N, rfl, rfl⟩ : { m : ℕ | ∃ (τ : Type) (_ : Fintype τ) (_ : DecidableEq τ) (M : FinNFA α τ),
          M.accepts = N.accepts ∧ Fintype.card τ = m }.Nonempty)
      exact ⟨relabelFinNFA M (Fintype.equivFin τ) (hcard ▸ hnsc), (nfaEquivSavitchCheck_iff N _).mpr
        ((relabelFinNFA_accepts M (Fintype.equivFin τ) (hcard ▸ hnsc)).trans hM).symm⟩
/-- Savitch space budget (in bits) for `nfaMinSavitchCheck N k`: `O((|σ| + |α|) · |σ|²)`. -/
def jrMinNFASavitchSpaceBits (αCard σCard k : ℕ) : ℕ :=
  (σCard + k + 1) * (2 * (σCard + k)) + αCard * (k + 1) ^ 2 + k + 1
/-- Polynomial bound `≤ 6 * (αCard + σCard + 1) ^ 2` on `jrMinNFASavitchSpaceBits` when `k ≤ σCard`. -/
theorem jrMinNFASavitchSpaceBits_le {αCard σCard k : ℕ} (hk : k ≤ σCard) :
    jrMinNFASavitchSpaceBits αCard σCard k ≤ 12 * (αCard + σCard + 1) ^ 3 := by
  unfold jrMinNFASavitchSpaceBits; have h1 : σCard + k + 1 ≤ 2 * (αCard + σCard + 1) := (by omega)
  have h2 : 2 * (σCard + k) ≤ 4 * (αCard + σCard + 1) := (by omega); have h3 : k + 1 ≤ αCard + σCard + 1 := (by omega)
  nlinarith [Nat.mul_le_mul h1 h2, Nat.mul_le_mul_left αCard (Nat.mul_le_mul h3 h3),
    show 1 ≤ αCard + σCard + 1 by omega, show (αCard + σCard + 1) ≤ (αCard + σCard + 1) ^ 3 by
      have : 1 ≤ (αCard + σCard + 1) ^ 2 := Nat.one_le_pow _ _ (by omega); nlinarith]
/-- **JR '93 Thm 2.1 (`DFA → min-NFA` `PSPACE`-c):** quadratic Savitch check `↔ nsc D ≤ k`, plus `InPSpace` hardness. -/
theorem jr93_dfa_min_nfa_pspace_complete :
    (∀ (α σ : Type) [Fintype α] [Fintype σ] [DecidableEq σ] (D : FinDFA α σ) (k : ℕ),
      (nfaMinSavitchCheck D.toFinNFA k = true ↔ nsc D.accepts ≤ k) ∧ (k ≤ Fintype.card σ →
        jrMinNFASavitchSpaceBits (Fintype.card α) (Fintype.card σ) k ≤
          12 * (Fintype.card α + Fintype.card σ + 1) ^ 3)) ∧
    (∀ (Γ : Type) [Fintype Γ] [DecidableEq Γ] (L : List Γ → Prop), InPSpace L → ∃ (C E : ℕ) (α σ : List Γ → Type)
        (_ : ∀ x, Fintype (α x)) (_ : ∀ x, Fintype (σ x)) (_ : ∀ x, DecidableEq (σ x)) (D : ∀ x, FinDFA (α x) (σ x))
        (m : List Γ → ℕ), (∀ x, Fintype.card (α x) + Fintype.card (σ x) ≤ C * (x.length + 1) ^ E) ∧
        (∀ x, 1 ≤ m x ∧ m x ≤ Fintype.card (σ x)) ∧ (∀ x, L x ↔ nsc (D x).accepts ≤ m x)) := by
  refine ⟨fun α σ _ _ _ D k => ⟨by simpa only [FinDFA.toFinNFA_accepts] using
      (nfaMinSavitchCheck_iff D.toFinNFA k), fun hk => jrMinNFASavitchSpaceBits_le hk⟩, ?_⟩
  intro Γ _ _ L hL; obtain ⟨Q, _, _, M, p, c, d, hp, hdec⟩ := hL; let M' := withFreshStart M.flipAccept
  have hne := withFreshStart_qStart_ne_qAccept M.flipAccept; obtain ⟨C₀, hC₀⟩ := jrReduction_stateCard_poly M'
  have h1 : ∀ x : List Γ, 1 ≤ p x.length := fun x => le_trans (le_max_left 1 x.length) (hdec.space_ge_input x)
  have hx : ∀ x : List Γ, x.length ≤ p x.length := fun x => le_trans (le_max_right 1 x.length) (hdec.space_ge_input x)
  refine ⟨C₀ * (c + 2) ^ 2, 2 * d, fun x => JRAlph (p x.length + 2) (jrBits (Option Q) Γ) (2 ^ jrBits (Option Q) Γ),
    fun x => JRState (p x.length + 2) (jrBits (Option Q) Γ) (2 ^ jrBits (Option Q) Γ)
      (jrKPad (p x.length + 2) (jrBits (Option Q) Γ) (2 ^ jrBits (Option Q) Γ)) (jrWinWTKey M'),
    fun _ => inferInstance, fun _ => inferInstance, fun _ => inferInstance,
    fun x => jrReductionDFA M' x (p x.length) (h1 x) (hx x),
    fun x => Fintype.card (JRFState (p x.length + 2) (jrBits (Option Q) Γ)
      (jrKPad (p x.length + 2) (jrBits (Option Q) Γ) (2 ^ jrBits (Option Q) Γ)) (jrWinWTKey M')) - 1,
    fun x => ?_, fun x => ?_, fun x => ?_⟩
  · have h1pow : 1 ≤ (x.length + 1) ^ d := Nat.one_le_pow _ _ (by omega)
    have hfac : p x.length + 2 ≤ (c + 2) * (x.length + 1) ^ d := (by nlinarith [hp x.length])
    exact (hC₀ (p x.length) (h1 x)).trans ((Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hfac 2)).trans_eq
      (by rw [mul_pow, ← pow_mul, Nat.mul_comm d 2]; ring))
  · have ht := jrReduction_efs_dep_nsc_iff M' x (p x.length) (h1 x) (hx x) hne; dsimp only; exact ⟨by omega, by omega⟩
  · have hnot : L x ↔ ¬ M'.acceptsInSpace x (p x.length) :=
      (hdec.not_flipAccept_iff x).symm.trans (not_congr (withFreshStart_acceptsInSpace_iff M.flipAccept x (p
        x.length))).symm
    have ht := jrReduction_efs_dep_nsc_iff M' x (p x.length) (h1 x) (hx x) hne
    exact ⟨fun hLx => by dsimp only; have := (ht.2.2.2 (hnot.mp hLx)).2.2; omega, fun hm => by
      dsimp only at hm; by_contra hn; have := (ht.2.2.1 (by simpa [hnot] using hn)).2.2; have := ht.1; omega⟩
/-- **JR '93 Thm 2.2 (`NFA → min-NFA` `PSPACE`-c):** quadratic Savitch check `↔ nsc N ≤ k`, plus `InPSpace` hardness. -/
theorem jr93_nfa_min_nfa_pspace_complete :
    (∀ (α σ : Type) [Fintype α] [Fintype σ] [DecidableEq σ] (N : FinNFA α σ) (k : ℕ),
      (nfaMinSavitchCheck N k = true ↔ nsc N.accepts ≤ k) ∧ (k ≤ Fintype.card σ →
        jrMinNFASavitchSpaceBits (Fintype.card α) (Fintype.card σ) k ≤
          12 * (Fintype.card α + Fintype.card σ + 1) ^ 3)) ∧
    (∀ (Γ : Type) [Fintype Γ] [DecidableEq Γ] (L : List Γ → Prop), InPSpace L → ∃ (C E : ℕ) (α σ : List Γ → Type)
        (_ : ∀ x, Fintype (α x)) (_ : ∀ x, Fintype (σ x)) (_ : ∀ x, DecidableEq (σ x)) (N : ∀ x, FinNFA (α x) (σ x))
        (m : List Γ → ℕ), (∀ x, Fintype.card (α x) + Fintype.card (σ x) ≤ C * (x.length + 1) ^ E) ∧
        (∀ x, 1 ≤ m x ∧ m x ≤ Fintype.card (σ x)) ∧ (∀ x, L x ↔ nsc (N x).accepts ≤ m x)) := by
  refine ⟨fun _ _ _ _ _ N k => ⟨nfaMinSavitchCheck_iff N k, fun hk => jrMinNFASavitchSpaceBits_le hk⟩,
    fun Γ _ _ L hL => ?_⟩
  obtain ⟨C, E, α, σ, fα, fσ, dσ, D, m, hsz, hbd, hiff⟩ := jr93_dfa_min_nfa_pspace_complete.2 Γ L hL
  exact ⟨C, E, α, σ, fα, fσ, dσ, fun x => (D x).toFinNFA, m, hsz, hbd,
    fun x => by simpa only [FinDFA.toFinNFA_accepts] using hiff x⟩
end JR93PSPACE
/-! ## Section 5: Jiang–Ravikumar (`1993`) Unary `NFA → min-NFA` `NP`-Hardness -/
section JR93UnaryNPHard
/-- Constructive sequence of `n + 1` distinct odd primes `≥ 3` bounded by `16 * (n + 2) ^ 2`. -/
def jrOddPrimesFin (n : ℕ) (i : Fin (n + 1)) : ℕ :=
  let P : Finset ℕ := ((Finset.range (16 * (n + 2) ^ 2 + 1)).filter Nat.Prime).erase 2
  have hgt : n + 1 < ((Finset.range (16 * (n + 2) ^ 2 + 1)).filter Nat.Prime).card := card_primes_le_gt (n + 1)
  have hcard : n + 1 ≤ P.card := by
    have hge : ((Finset.range (16 * (n + 2) ^ 2 + 1)).filter Nat.Prime).card - 1 ≤ P.card :=
      Finset.pred_card_le_card_erase
    omega
  (P.orderEmbOfFin rfl) ⟨i.1, lt_of_lt_of_le i.isLt hcard⟩
/-- Specification of `jrOddPrimesFin`: prime, `3 ≤ p i ≤ 16 * (n + 2)^2`, strictly monotone, and pairwise coprime. -/
theorem jrOddPrimesFin_spec (n : ℕ) : (∀ i, Nat.Prime (jrOddPrimesFin n i)) ∧
    (∀ i, 3 ≤ jrOddPrimesFin n i) ∧ (∀ i, jrOddPrimesFin n i ≤ 16 * (n + 2) ^ 2) ∧
    StrictMono (jrOddPrimesFin n) ∧ (∀ i j, i ≠ j → Nat.Coprime (jrOddPrimesFin n i) (jrOddPrimesFin n j)) := by
  let P : Finset ℕ := ((Finset.range (16 * (n + 2) ^ 2 + 1)).filter Nat.Prime).erase 2
  have hgt : n + 1 < ((Finset.range (16 * (n + 2) ^ 2 + 1)).filter Nat.Prime).card := card_primes_le_gt (n + 1)
  have hcard : n + 1 ≤ P.card := by
    have hge : ((Finset.range (16 * (n + 2) ^ 2 + 1)).filter Nat.Prime).card - 1 ≤ P.card :=
      Finset.pred_card_le_card_erase
    omega
  have hmem : ∀ i : Fin (n + 1), jrOddPrimesFin n i ∈ P :=
    fun i => Finset.orderEmbOfFin_mem P rfl ⟨i.1, lt_of_lt_of_le i.isLt hcard⟩
  have hpr : ∀ i, Nat.Prime (jrOddPrimesFin n i) := fun i => (Finset.mem_filter.mp (Finset.mem_erase.mp (hmem i)).2).2
  have hmono : StrictMono (jrOddPrimesFin n) := fun _ _ hij => (P.orderEmbOfFin rfl).strictMono (Fin.mk_lt_mk.mpr hij)
  refine ⟨hpr, fun i => by have := (hpr i).two_le; have := (Finset.mem_erase.mp (hmem i)).1; omega,
    fun i => by have := Finset.mem_range.mp (Finset.mem_filter.mp (Finset.mem_erase.mp (hmem i)).2).1; omega,
    hmono, fun i j hij => ((hpr i).coprime_iff_not_dvd).mpr fun hdvd =>
      (hmono.injective.ne hij) (((Nat.dvd_prime (hpr j)).mp hdvd).resolve_left (hpr i).ne_one)⟩
/-- Finite Chinese Remainder Theorem over pairwise coprime `p : Fin k → ℕ`. -/
private theorem nat_crt_fin {k : ℕ} (p a : Fin k → ℕ) (hcop : ∀ i j, i ≠ j → Nat.Coprime (p i) (p j)) :
    ∃ z : ℕ, ∀ i : Fin k, z ≡ a i [MOD p i] := by
  induction k with
  | zero => exact ⟨0, fun i => i.elim0⟩ | succ k ih =>
      obtain ⟨z0, hz0⟩ := ih (fun i => p i.castSucc) (fun i => a i.castSucc)
        (fun i j hij => hcop _ _ (fun h => hij (Fin.castSucc_inj.mp h)))
      let P : ℕ := ∏ i : Fin k, p i.castSucc; have hcopP : Nat.Coprime P (p ⟨k, Nat.lt_succ_self k⟩) :=
        Nat.Coprime.prod_left fun i _ => hcop _ _ (Fin.ne_of_lt i.isLt)
      let res := Nat.chineseRemainder hcopP z0 (a ⟨k, Nat.lt_succ_self k⟩)
      exact ⟨res.1, fun i => Fin.lastCases res.2.2
        (fun i' => (res.2.1.of_dvd (Finset.dvd_prod_of_mem _ (Finset.mem_univ _))).trans (hz0 i')) i⟩
/-- Deduplicated clause-modulus product `p(v₁) · p(v₂) · p(v₃)` so each `p v ∣ M_c`. -/
def unaryClauseMod (n : ℕ) (c : Clause3 n) : ℕ :=
  let v1 := jrOddPrimesFin n c.l1.var.castSucc
  let v2 := if c.l2.var = c.l1.var then 1 else jrOddPrimesFin n c.l2.var.castSucc
  let v3 := if c.l3.var = c.l1.var ∨ c.l3.var = c.l2.var then 1
    else jrOddPrimesFin n c.l3.var.castSucc
  v1 * v2 * v3
/-- `unaryClauseMod` is positive, bounded by `(16 * (n + 2)^2)^3`, and divisible by every variable's prime in `c`. -/
theorem unaryClauseMod_spec (n : ℕ) (c : Clause3 n) : 1 ≤ unaryClauseMod n c ∧
    unaryClauseMod n c ≤ (16 * (n + 2) ^ 2) ^ 3 ∧ jrOddPrimesFin n c.l1.var.castSucc ∣ unaryClauseMod n c ∧
    jrOddPrimesFin n c.l2.var.castSucc ∣ unaryClauseMod n c ∧
    jrOddPrimesFin n c.l3.var.castSucc ∣ unaryClauseMod n c := by
  have hs := jrOddPrimesFin_spec n; have h1 := hs.2.1 c.l1.var.castSucc; have h2 := hs.2.1 c.l2.var.castSucc
  have h3 := hs.2.1 c.l3.var.castSucc; have hb1 := hs.2.2.1 c.l1.var.castSucc; have hb2 := hs.2.2.1 c.l2.var.castSucc
  have hb3 := hs.2.2.1 c.l3.var.castSucc; unfold unaryClauseMod; dsimp only
  have hle_b : ∀ a b₁ b₂, a ≤ 16 * (n + 2) ^ 2 → b₁ ≤ 16 * (n + 2) ^ 2 → b₂ ≤ 16 * (n + 2) ^ 2 →
      a * b₁ * b₂ ≤ (16 * (n + 2) ^ 2) ^ 3 := fun _ _ _ ha hb hc =>
    (Nat.mul_le_mul (Nat.mul_le_mul ha hb) hc).trans_eq (by ring)
  refine ⟨by split_ifs <;> exact Nat.mul_pos (Nat.mul_pos (by omega) (by omega)) (by omega),
    by split_ifs <;> refine hle_b _ _ _ hb1 ?_ ?_ <;> first | exact hb2 | exact hb3 | omega,
    dvd_mul_of_dvd_left (dvd_mul_right _ _) _, ?_, ?_⟩
  · by_cases h21 : c.l2.var = c.l1.var <;> simp only [h21, ↓reduceIte] <;>
      [exact dvd_mul_of_dvd_left (dvd_mul_right _ _) _; exact dvd_mul_of_dvd_left (dvd_mul_left _ _) _]
  · by_cases h31 : c.l3.var = c.l1.var <;> by_cases h32 : c.l3.var = c.l2.var <;>
      simp only [h31, h32, true_or, or_true, or_self, ↓reduceIte]
    exacts [dvd_mul_of_dvd_left (dvd_mul_right _ _) _, dvd_mul_of_dvd_left (dvd_mul_right _ _) _,
      (by by_cases h21 : c.l2.var = c.l1.var <;> [exact absurd (h32.trans h21) h31;
          (simp only [h21, ↓reduceIte]; exact dvd_mul_of_dvd_left (dvd_mul_left _ _) _)]),
      dvd_mul_left _ _]
private def unaryPFin (n k : ℕ) (i : Fin (n + 1)) : Fin (16 * (n + 2) ^ 2 + 1) :=
  ⟨k % jrOddPrimesFin n i, lt_of_lt_of_le (Nat.mod_lt _ (by have := (jrOddPrimesFin_spec n).2.1 i; omega))
    (le_trans ((jrOddPrimesFin_spec n).2.2.1 i) (Nat.le_succ _))⟩
private def unaryCFin (φ : Formula3SAT) (k : ℕ) (j : Fin φ.clauses.length) : Fin ((16 * (φ.numVars + 2) ^ 2) ^ 3 + 1) :=
  ⟨k % unaryClauseMod φ.numVars φ.clauses[j], lt_of_lt_of_le (Nat.mod_lt _ (unaryClauseMod_spec φ.numVars
    φ.clauses[j]).1) (le_trans (unaryClauseMod_spec φ.numVars φ.clauses[j]).2.1 (Nat.le_succ _))⟩
/-- Polynomial-size unary cyclic NFA `unarySatGuardNFA φ` accepting `Univ` iff `¬ Satisfiable3SAT φ`. -/
def unarySatGuardNFA (φ : Formula3SAT) : FinNFA Unit (Unit ⊕
      (Fin (φ.numVars + 1) × Fin (16 * (φ.numVars + 2) ^ 2 + 1)) ⊕
      (Fin φ.clauses.length × Fin ((16 * (φ.numVars + 2) ^ 2) ^ 3 + 1))) where
  start := {.inl ()}
  accept :=
    let B := 16 * (φ.numVars + 2) ^ 2; let p := jrOddPrimesFin φ.numVars
    let guardAccept : Finset (Fin (φ.numVars + 1) × Fin (B + 1)) := Finset.univ.filter fun q => 2 ≤ q.2.1 ∧ q.2.1 < p
      q.1
    let clsAccept : Finset (Fin φ.clauses.length × Fin (B ^ 3 + 1)) := Finset.univ.filter fun q =>
      q.2.1 < unaryClauseMod φ.numVars φ.clauses[q.1] ∧
        evalClause3 (fun v => decide (q.2.1 % p v.castSucc = 0)) φ.clauses[q.1] = false
    (if φ.clauses.all (evalClause3 (fun _ => true)) then ∅ else {.inl ()}) ∪
      guardAccept.image (fun q => .inr (.inl q)) ∪ clsAccept.image (fun q => .inr (.inr q))
  step q _ := match q with
    | .inl () => (Finset.univ.image fun i => .inr (.inl (i, unaryPFin φ.numVars 1 i))) ∪
        (Finset.univ.image fun j => .inr (.inr (j, unaryCFin φ 1 j)))
    | .inr (.inl (i, r)) => {.inr (.inl (i, unaryPFin φ.numVars (r.1 + 1) i))}
    | .inr (.inr (j, r)) => {.inr (.inr (j, unaryCFin φ (r.1 + 1) j))}
private theorem unarySatGuardNFA_evalFrom_pos (φ : Formula3SAT) : ∀ (k : ℕ), 1 ≤ k →
      (unarySatGuardNFA φ).evalFrom {.inl ()} (List.replicate k ()) =
        (Finset.univ.image fun i => .inr (.inl (i, unaryPFin φ.numVars k i))) ∪
        (Finset.univ.image fun j => .inr (.inr (j, unaryCFin φ k j)))
  | 0, hk => by omega
  | 1, _ => by simp only [List.replicate_one, FinNFA.evalFrom, FinNFA.stepSet, Finset.singleton_biUnion]; rfl
  | k + 2, _ => by
      rw [List.replicate_succ', FinNFA.evalFrom_append, unarySatGuardNFA_evalFrom_pos φ (k + 1) (by omega),
        FinNFA.evalFrom, FinNFA.evalFrom, FinNFA.stepSet, Finset.union_biUnion]
      ext q; simp only [Finset.mem_union, Finset.mem_biUnion, Finset.mem_image, Finset.mem_univ, true_and]; constructor
      · rintro (⟨_, ⟨i, rfl⟩, hq⟩ | ⟨_, ⟨j, rfl⟩, hq⟩) <;>
          simp only [unarySatGuardNFA, Finset.mem_singleton] at hq <;> subst hq
        · left; exact ⟨i, by congr 3; exact Fin.ext (by simp [unaryPFin, Nat.mod_add_mod])⟩
        · right; exact ⟨j, by congr 3; exact Fin.ext (by simp [unaryCFin, Nat.mod_add_mod])⟩
      · rintro (⟨i, rfl⟩ | ⟨j, rfl⟩) <;> [exact Or.inl ⟨_, ⟨i, rfl⟩, by simp [unarySatGuardNFA, unaryPFin,
          Nat.mod_add_mod]⟩; exact Or.inr ⟨_, ⟨j, rfl⟩, by simp [unarySatGuardNFA, unaryCFin, Nat.mod_add_mod]⟩]
private theorem unaryClauseMod_evalClause (n : ℕ) (c : Clause3 n) (m : ℕ) :
    evalClause3 (fun v => decide ((m % unaryClauseMod n c) % jrOddPrimesFin n v.castSucc = 0)) c =
      evalClause3 (fun v => decide (m % jrOddPrimesFin n v.castSucc = 0)) c := by
  have hs := unaryClauseMod_spec n c
  simp [evalClause3, evalLit3, Nat.mod_mod_of_dvd _ hs.2.2.1, Nat.mod_mod_of_dvd _ hs.2.2.2.1,
    Nat.mod_mod_of_dvd _ hs.2.2.2.2]
/-- Exact characterization of acceptance for `unarySatGuardNFA φ`. -/
theorem unarySatGuardNFA_accepts_iff (φ : Formula3SAT) (k : ℕ) : List.replicate k () ∈ (unarySatGuardNFA φ).accepts ↔
      (∃ i : Fin (φ.numVars + 1), 2 ≤ k % jrOddPrimesFin φ.numVars i) ∨
      (∃ c ∈ φ.clauses, evalClause3 (fun v => decide (k % jrOddPrimesFin φ.numVars v.castSucc = 0)) c = false) := by
  let p := jrOddPrimesFin φ.numVars; cases k with
  | zero =>
      simp only [List.replicate_zero]; change (({Sum.inl ()} : Finset _) ∩ (unarySatGuardNFA φ).accept).Nonempty ↔ _
      have hsin : (({Sum.inl ()} : Finset _) ∩ (unarySatGuardNFA φ).accept).Nonempty ↔
          Sum.inl () ∈ (unarySatGuardNFA φ).accept := by simp [Finset.Nonempty]
      rw [hsin]; simp only [unarySatGuardNFA, Finset.mem_union, Finset.mem_image]; constructor
      · rintro ((h0 | ⟨_, _, heq⟩) | ⟨_, _, heq⟩) <;> [skip; cases heq; cases heq]
        right; split_ifs at h0 with hall
        · simp at h0
        · simp only [List.all_eq_true, Bool.not_eq_true, not_forall] at hall; obtain ⟨c, hc, hcf⟩ := hall
          exact ⟨c, hc, by simpa [Nat.zero_mod] using hcf⟩
      · rintro (⟨i, hi⟩ | ⟨c, hc, hcf⟩)
        · simp at hi
        · have hall : ¬ (φ.clauses.all (evalClause3 (fun _ => true)) = true) := by
            simp only [List.all_eq_true, not_forall]; exact ⟨c, hc, by simpa [Nat.zero_mod] using hcf⟩
          left; left; simp [hall]
  | succ k' =>
      change ((unarySatGuardNFA φ).evalFrom {.inl ()} (List.replicate (k' + 1) ()) ∩
        (unarySatGuardNFA φ).accept).Nonempty ↔ _
      rw [unarySatGuardNFA_evalFrom_pos φ (k' + 1) (by omega)]
      simp only [Finset.Nonempty, Finset.mem_inter, Finset.mem_union, Finset.mem_image,
        Finset.mem_univ, true_and, unarySatGuardNFA]
      constructor
      · rintro ⟨q, (⟨i, rfl⟩ | ⟨j, rfl⟩), hacc⟩
        · rcases hacc with (h0 | ⟨x, hx, heq⟩) | ⟨_, _, heq⟩ <;> [split_ifs at h0 <;> simp at h0; skip; cases heq]
          cases heq; rw [Finset.mem_filter] at hx; exact Or.inl ⟨i, hx.2.1⟩
        · rcases hacc with (h0 | ⟨_, _, heq⟩) | ⟨x, hx, heq⟩ <;> [split_ifs at h0 <;> simp at h0; cases heq; skip]
          cases heq; rw [Finset.mem_filter] at hx; exact Or.inr ⟨φ.clauses[j], List.getElem_mem _, by
            have h' : evalClause3 (fun v => decide (((k' + 1) % unaryClauseMod φ.numVars φ.clauses[j]) %
                jrOddPrimesFin φ.numVars v.castSucc = 0)) φ.clauses[j] = false := (by convert hx.2.2; rfl)
            rwa [unaryClauseMod_evalClause] at h'⟩
      · rintro (⟨i, hi⟩ | ⟨c, hc, hcf⟩)
        · have hp3 : 3 ≤ p i := (jrOddPrimesFin_spec φ.numVars).2.1 i
          exact ⟨.inr (.inl (i, unaryPFin φ.numVars (k' + 1) i)), Or.inl ⟨i, rfl⟩, Or.inl (Or.inr
            ⟨_, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi,
              by dsimp [unaryPFin]; exact Nat.mod_lt _ (by dsimp only [p] at hp3; omega)⟩, rfl⟩)⟩
        · obtain ⟨j, hj_lt, rfl⟩ := List.mem_iff_getElem.mp hc; let j' : Fin φ.clauses.length := ⟨j, hj_lt⟩
          refine ⟨.inr (.inr (j', unaryCFin φ (k' + 1) j')), Or.inr ⟨j', rfl⟩, Or.inr ⟨(j', _),
            Finset.mem_filter.mpr ⟨Finset.mem_univ _,
              Nat.mod_lt _ (unaryClauseMod_spec φ.numVars φ.clauses[j']).1, ?_⟩, rfl⟩⟩
          change evalClause3 (fun v => decide (((k' + 1) % unaryClauseMod φ.numVars φ.clauses[j']) %
            jrOddPrimesFin φ.numVars v.castSucc = 0)) φ.clauses[j'] = false
          rw [unaryClauseMod_evalClause]; exact hcf
/-- **JR '93 Unary `NFA → min-NFA` `NP`-Hardness:** poly-state `unarySatGuardNFA φ` has `nsc ≤ 1 ↔ ¬ Sat φ`. -/
theorem jr93_unary_nfa_min_nfa_np_hard (φ : Formula3SAT) : Fintype.card (Unit ⊕
      (Fin (φ.numVars + 1) × Fin (16 * (φ.numVars + 2) ^ 2 + 1)) ⊕
      (Fin φ.clauses.length × Fin ((16 * (φ.numVars + 2) ^ 2) ^ 3 + 1))) ≤
      1 + (φ.numVars + 1) * (16 * (φ.numVars + 2) ^ 2 + 1) + φ.clauses.length * ((16 * (φ.numVars + 2) ^ 2) ^ 3 + 1) ∧
    (¬ Satisfiable3SAT φ ↔ nsc (unarySatGuardNFA φ).accepts ≤ 1) := by
  constructor
  · simp only [Fintype.card_sum, Fintype.card_unit, Fintype.card_prod, Fintype.card_fin]; omega
  · have htwo : List.replicate 2 () ∈ (unarySatGuardNFA φ).accepts := by
      rw [unarySatGuardNFA_accepts_iff]; left; refine ⟨⟨0, Nat.zero_lt_succ _⟩, ?_⟩
      have h3 := (jrOddPrimesFin_spec φ.numVars).2.1 ⟨0, Nat.zero_lt_succ _⟩; rw [Nat.mod_eq_of_lt (by omega)]
    constructor
    · intro hunsat; have huniv : (unarySatGuardNFA φ).accepts = Set.univ := by
        ext w; refine ⟨fun _ => trivial, fun _ => ?_⟩
        obtain ⟨k, rfl⟩ : ∃ k, w = List.replicate k () := ⟨w.length, List.eq_replicate_iff.mpr ⟨rfl, fun _ _ => rfl⟩⟩
        rw [unarySatGuardNFA_accepts_iff]; by_contra hnone; push Not at hnone; apply hunsat
        refine ⟨fun v => decide (k % jrOddPrimesFin φ.numVars v.castSucc = 0), fun c hc => ?_⟩
        exact Bool.eq_true_of_not_eq_false (hnone.2 c hc)
      let N1 : FinNFA Unit Unit := { step := fun _ _ => {()}, start := {()}, accept := {()} }
      have hacc1 : N1.accepts = Set.univ := by
        have hreach : ∀ u : List Unit, () ∈ N1.evalFrom {()} u := fun u => by induction u with
          | nil => exact Finset.mem_singleton_self _ | cons _ _ ih =>
            rw [FinNFA.evalFrom]; exact (FinNFA.mem_evalFrom_iff N1 _ _ _).mpr ⟨(), by simp [N1, FinNFA.stepSet], ih⟩
        ext w; exact ⟨fun _ => trivial, fun _ => (FinNFA.mem_accepts_iff _ _).mpr
          ⟨(), Finset.mem_singleton_self _, (), Finset.mem_singleton_self _, hreach w⟩⟩
      exact le_trans (nsc_le_of_finNFA N1 (hacc1.trans huniv.symm)) (by simp)
    · intro hnsc ⟨a, ha⟩; obtain ⟨σ, _, _, N, hN, hcard⟩ := Nat.sInf_mem
        (⟨Fintype.card _, _, inferInstance, inferInstance, unarySatGuardNFA φ, rfl, rfl⟩ :
          { m : ℕ | ∃ (σ : Type) (_ : Fintype σ) (_ : DecidableEq σ) (N : FinNFA Unit σ),
            N.accepts = (unarySatGuardNFA φ).accepts ∧ Fintype.card σ = m }.Nonempty)
      have hcard1 : Fintype.card σ ≤ 1 := hcard ▸ hnsc
      obtain ⟨s₀, hs₀, qf, hqf, hreach2⟩ := (FinNFA.mem_accepts_iff _ _).mp (hN ▸ htwo)
      obtain rfl : s₀ = qf := Fintype.card_le_one_iff.mp hcard1 s₀ qf; have hstep_self : s₀ ∈ N.step s₀ () := by
        rw [List.replicate_succ, FinNFA.evalFrom, FinNFA.stepSet, Finset.singleton_biUnion, FinNFA.mem_evalFrom_iff]
          at hreach2
        obtain ⟨q1, hq1, _⟩ := hreach2; rwa [Fintype.card_le_one_iff.mp hcard1 q1 s₀] at hq1
      have hN_univ : ∀ w : List Unit, w ∈ N.accepts := fun w => (FinNFA.mem_accepts_iff _ _).mpr ⟨s₀, hs₀, s₀, hqf, by
        induction w with | nil => exact Finset.mem_singleton_self _ | cons _ _ ih =>
          rw [FinNFA.evalFrom]; exact (FinNFA.mem_evalFrom_iff N _ _ _).mpr
            ⟨s₀, by simpa [FinNFA.stepSet] using hstep_self, ih⟩⟩
      let p := jrOddPrimesFin φ.numVars
      let rem : Fin (φ.numVars + 1) → ℕ := Fin.lastCases 0 (fun i => if a i then 0 else 1)
      obtain ⟨z, hz⟩ := nat_crt_fin p rem (jrOddPrimesFin_spec φ.numVars).2.2.2.2
      have hmem := hN_univ (List.replicate z ()); rw [hN, unarySatGuardNFA_accepts_iff] at hmem
      rcases hmem with ⟨i, hi⟩ | ⟨c, hc, hcf⟩
      · have hzi := hz i; rw [Nat.ModEq] at hzi; have hrem_lt : rem i < 2 := Fin.lastCases (by simp [rem])
          (fun i' => by simp only [rem, Fin.lastCases_castSucc]; split_ifs <;> omega) i
        have hp3 : 3 ≤ p i := (jrOddPrimesFin_spec φ.numVars).2.1 i; rw [hzi, Nat.mod_eq_of_lt (by omega)] at hi; omega
      · have heq : (fun v : Fin φ.numVars => decide (z % p v.castSucc = 0)) = a := funext fun v => by
          have hzv := hz v.castSucc; rw [Nat.ModEq] at hzv
          have hp3 : 3 ≤ p v.castSucc := (jrOddPrimesFin_spec φ.numVars).2.1 v.castSucc
          have hrv : rem v.castSucc = (if a v then 0 else 1) := Fin.lastCases_castSucc (i := v); rw [hzv, hrv]
          cases ha_v : a v <;> simp [Nat.mod_eq_of_lt (by omega : 1 < p v.castSucc)]
        rw [heq, ha c hc] at hcf; cases hcf
end JR93UnaryNPHard
/-! ## Section 6: Ravikumar–Ibarra (`1989`) Unambiguous Finite Automata (`UFA`) Theory -/
section RavikumarIbarra89
/-- Number of accepting runs of `N` on `w` starting at state `q`. -/
def nfaRunCountFrom {α σ : Type} [DecidableEq σ] (N : FinNFA α σ) (q : σ) : List α → ℕ
  | [] => if q ∈ N.accept then 1 else 0 | a :: w => ∑ q' ∈ N.step q a, nfaRunCountFrom N q' w
/-- Total number of accepting runs of `N` on `w`. -/
def nfaRunCount {α σ : Type} [DecidableEq σ] (N : FinNFA α σ) (w : List α) : ℕ := ∑ s ∈ N.start, nfaRunCountFrom N s w
/-- Single-step multiplicity pushforward on `σ → ℕ`. -/
def nfaVecStep {α σ : Type} [Fintype σ] [DecidableEq σ] (N : FinNFA α σ) (a : α) (μ : σ → ℕ) (q' : σ) : ℕ :=
  ∑ q : σ, if q' ∈ N.step q a then μ q else 0
/-- Multi-step multiplicity pushforward along `u : List α`. -/
def nfaRunVec {α σ : Type} [Fintype σ] [DecidableEq σ] (N : FinNFA α σ) (μ : σ → ℕ) : List α → σ → ℕ
  | [] => μ | a :: u => nfaRunVec N (nfaVecStep N a μ) u
/-- Single-step adjoint identity between `nfaRunCountFrom` and `nfaVecStep`. -/
theorem nfaRunCountFrom_step_sum {α σ : Type} [Fintype σ] [DecidableEq σ]
    (N : FinNFA α σ) (μ : σ → ℕ) (a : α) (v : List α) : ∑ q : σ, μ q * nfaRunCountFrom N q (a :: v) =
      ∑ q' : σ, nfaVecStep N a μ q' * nfaRunCountFrom N q' v := by
  simp only [nfaRunCountFrom, nfaVecStep]; have h1 : ∀ q : σ, μ q * ∑ q' ∈ N.step q a, nfaRunCountFrom N q' v =
      ∑ q' : σ, (if q' ∈ N.step q a then μ q else 0) * nfaRunCountFrom N q' v := by
    intro q; rw [Finset.mul_sum]
    have hswap : (∑ q' : σ, (if q' ∈ N.step q a then μ q else 0) * nfaRunCountFrom N q' v) =
        ∑ q' : σ, if q' ∈ N.step q a then μ q * nfaRunCountFrom N q' v else 0 :=
      Finset.sum_congr rfl fun q' _ => by split_ifs <;> ring
    rw [hswap, Finset.sum_ite_mem, Finset.univ_inter]
  simp_rw [h1, Finset.sum_mul]; exact Finset.sum_comm
/-- Exact midpoint factorization of accepting-run counts across `u ++ v`. -/
theorem nfaRunCount_vec_append {α σ : Type} [Fintype σ] [DecidableEq σ] (N : FinNFA α σ) (u v : List α) (μ : σ → ℕ) :
    ∑ q : σ, μ q * nfaRunCountFrom N q (u ++ v) = ∑ q : σ, nfaRunVec N μ u q * nfaRunCountFrom N q v := by
  induction u generalizing μ with
  | nil => rfl | cons a u ih => rw [List.cons_append, nfaRunCountFrom_step_sum, ih, nfaRunVec]
/-- Positivity of `nfaRunCountFrom` equals reachability of `N.accept`. -/
theorem nfaRunCountFrom_pos_iff {α σ : Type} [DecidableEq σ] (N : FinNFA α σ) (q : σ) (w : List α) :
    1 ≤ nfaRunCountFrom N q w ↔ (N.evalFrom {q} w ∩ N.accept).Nonempty := by
  induction w generalizing q with
  | nil =>
      simp only [nfaRunCountFrom, FinNFA.evalFrom, Finset.Nonempty, Finset.mem_inter, Finset.mem_singleton]
      by_cases h : q ∈ N.accept <;> simp [h]
  | cons a w ih =>
      simp only [nfaRunCountFrom, FinNFA.evalFrom, FinNFA.stepSet, Finset.singleton_biUnion]; constructor
      · intro h; by_contra hnone; simp only [Finset.Nonempty, Finset.mem_inter, not_exists, not_and] at hnone
        have h0 : ∑ q' ∈ N.step q a, nfaRunCountFrom N q' w = 0 := Finset.sum_eq_zero fun q' hq' => by
          by_contra hne; obtain ⟨qf, hqf⟩ := (ih q').mp (Nat.pos_of_ne_zero hne); rw [Finset.mem_inter] at hqf
          exact hnone qf ((FinNFA.mem_evalFrom_iff N _ _ _).mpr ⟨q', hq', hqf.1⟩) hqf.2
        omega
      · rintro ⟨qf, hqf⟩; rw [Finset.mem_inter, FinNFA.mem_evalFrom_iff] at hqf; obtain ⟨⟨q', hq', hq'f⟩, hqfa⟩ := hqf
        exact le_trans ((ih q').mpr ⟨qf, Finset.mem_inter.mpr ⟨hq'f, hqfa⟩⟩)
          (Finset.single_le_sum (f := fun r => nfaRunCountFrom N r w) (fun _ _ => Nat.zero_le _) hq')
/-- `1 ≤ nfaRunCount N w ↔ w ∈ N.accepts`. -/
theorem nfaRunCount_pos_iff_mem_accepts {α σ : Type} [DecidableEq σ] (N : FinNFA α σ) (w : List α) :
    1 ≤ nfaRunCount N w ↔ w ∈ N.accepts := by
  rw [FinNFA.mem_accepts_iff]; unfold nfaRunCount; constructor
  · intro h; by_contra hnone; push Not at hnone
    have h0 : ∑ s ∈ N.start, nfaRunCountFrom N s w = 0 := Finset.sum_eq_zero fun s hs => by
      by_contra hne; obtain ⟨qf, hqf⟩ := (nfaRunCountFrom_pos_iff N s w).mp (Nat.pos_of_ne_zero hne)
      rw [Finset.mem_inter] at hqf; exact hnone s hs qf hqf.2 hqf.1
    omega
  · rintro ⟨s, hs, qf, hqf, hreach⟩
    exact le_trans ((nfaRunCountFrom_pos_iff N s w).mpr ⟨qf, Finset.mem_inter.mpr ⟨hreach, hqf⟩⟩)
      (Finset.single_le_sum (f := fun r => nfaRunCountFrom N r w) (fun _ _ => Nat.zero_le _) hs)
/-- Unambiguous finite automaton (`UFA`): every input word has at most one accepting run. -/
def IsUnambiguousNFA {α σ : Type} [DecidableEq σ] (N : FinNFA α σ) : Prop := ∀ w : List α, nfaRunCount N w ≤ 1
/-- Unambiguous state complexity `usc(L)`: min states of a UFA accepting `L` (`0` if none). -/
noncomputable def usc {α : Type} (L : Language α) : ℕ :=
  sInf { m : ℕ | ∃ (σ : Type) (_ : Fintype σ) (_ : DecidableEq σ) (N : FinNFA α σ),
    N.accepts = L ∧ IsUnambiguousNFA N ∧ Fintype.card σ = m }
/-- Upper bound `usc L ≤ |σ|` from any unambiguous `FinNFA` accepting `L`. -/
theorem usc_le_of_finNFA {α σ : Type} [Fintype σ] [DecidableEq σ] (N : FinNFA α σ)
    {L : Language α} (hacc : N.accepts = L) (hu : IsUnambiguousNFA N) : usc L ≤ Fintype.card σ :=
  Nat.sInf_le ⟨σ, inferInstance, inferInstance, N, hacc, hu, rfl⟩
/-- Lower bound `m ≤ usc L` when every UFA accepting `L` has at least `m` states. -/
theorem le_usc_of_exists_and_forall {α : Type} {L : Language α} {m : ℕ}
    (hex : ∃ (σ : Type) (_ : Fintype σ) (_ : DecidableEq σ) (N : FinNFA α σ), N.accepts = L ∧ IsUnambiguousNFA N)
    (hmin : ∀ (σ : Type) [Fintype σ] [DecidableEq σ] (N : FinNFA α σ),
      N.accepts = L → IsUnambiguousNFA N → m ≤ Fintype.card σ) : m ≤ usc L :=
  let ⟨σ₀, iF₀, iD₀, N₀, hN₀, hu₀⟩ := hex
  le_csInf ⟨Fintype.card σ₀, σ₀, iF₀, iD₀, N₀, hN₀, hu₀, rfl⟩ fun _ ⟨σ, _, _, N, hN, hu, h⟩ => h ▸ hmin σ N hN hu
/-- Every `FinDFA` embeds as a `UFA`. -/
theorem finDFA_isUnambiguousNFA {α σ : Type} [Fintype σ] [DecidableEq σ] (D : FinDFA α σ) :
    IsUnambiguousNFA D.toFinNFA := by
  have hfrom : ∀ (w : List α) (q : σ),
      nfaRunCountFrom D.toFinNFA q w = if D.accept (D.evalFrom q w) then 1 else 0 := fun w => by
    induction w with
    | nil => intro q; rw [nfaRunCountFrom, finDFA_evalFrom_nil]; exact if_congr (by simp [FinDFA.toFinNFA]) rfl rfl
    | cons a w ih =>
        intro q; rw [nfaRunCountFrom]; simp only [FinDFA.toFinNFA, Finset.sum_singleton]
        have ih' := ih (D.step q a); dsimp only [FinDFA.toFinNFA] at ih'; rw [ih', finDFA_evalFrom_cons]
  intro w; unfold nfaRunCount; rw [show D.toFinNFA.start = {D.start} from rfl, Finset.sum_singleton, hfrom]
  split_ifs <;> omega
/-- Hierarchy `nsc L ≤ usc L ≤ dsc L` for every regular language `L`. -/
theorem nsc_le_usc_le_dsc {α : Type} {L : Language α}
    (hex : ∃ (σ : Type) (_ : Fintype σ) (_ : DecidableEq σ) (D : FinDFA α σ), D.accepts = L) :
    nsc L ≤ usc L ∧ usc L ≤ dsc L :=
  let ⟨σ₀, iF₀, iD₀, D₀, hD₀⟩ := hex
  ⟨le_csInf ⟨Fintype.card σ₀, σ₀, iF₀, iD₀, D₀.toFinNFA, by rw [FinDFA.toFinNFA_accepts, hD₀],
      finDFA_isUnambiguousNFA D₀, rfl⟩ fun _ ⟨_, _, _, N, hN, _, h⟩ => h ▸ nsc_le_of_finNFA N hN,
   le_csInf ⟨Fintype.card σ₀, σ₀, iF₀, iD₀, D₀, hD₀, rfl⟩ fun _ ⟨_, _, _, D, hD, h⟩ =>
      h ▸ usc_le_of_finNFA D.toFinNFA (by rw [FinDFA.toFinNFA_accepts, hD]) (finDFA_isUnambiguousNFA D)⟩
/-- Exact correspondence between `nfaRunVec` on indicator of `S` and `N.evalFrom S u`. -/
theorem nfaRunVec_pos_iff_mem_evalFrom {α σ : Type} [Fintype σ] [DecidableEq σ]
    (N : FinNFA α σ) (S : Finset σ) (u : List α) (q : σ) :
    1 ≤ nfaRunVec N (fun s => if s ∈ S then 1 else 0) u q ↔ q ∈ N.evalFrom S u := by
  suffices ∀ (μ : σ → ℕ) (T : Finset σ), (∀ s, 1 ≤ μ s ↔ s ∈ T) →
      ∀ (w : List α) (q : σ), 1 ≤ nfaRunVec N μ w q ↔ q ∈ N.evalFrom T w from
    this _ S (fun s => by split_ifs with h <;> simp [h]) u q
  intro μ T hμ w; induction w generalizing μ T with
  | nil => intro q; simpa [nfaRunVec, FinNFA.evalFrom] using hμ q
  | cons a w ih =>
      intro q; rw [nfaRunVec, FinNFA.evalFrom]; refine ih (nfaVecStep N a μ) (N.stepSet T a) (fun q' => ?_) q
      simp only [nfaVecStep, FinNFA.stepSet, Finset.mem_biUnion]; constructor
      · intro hpos; by_contra hnone; push Not at hnone
        have h0 : ∑ q₀ : σ, (if q' ∈ N.step q₀ a then μ q₀ else 0) = 0 := Finset.sum_eq_zero fun q₀ _ => by
            split_ifs with hstep
            · by_contra hne; exact hnone q₀ ((hμ q₀).mp (Nat.pos_of_ne_zero hne)) hstep
            · rfl
        omega
      · rintro ⟨q₀, hq₀, hstep⟩; exact le_trans ((hμ q₀).mpr hq₀)
          (le_trans (by simp [hstep]) (Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ q₀)))
private def finsetBFSStep {τ : Type} [DecidableEq τ] (next : τ → Finset τ) (W : Finset τ) :
    Finset τ := W ∪ W.biUnion next
private def finsetBFS {τ : Type} [Fintype τ] [DecidableEq τ] (next : τ → Finset τ) (init : Finset τ) : Finset τ :=
  reachFixpoint (finsetBFSStep next) (Fintype.card τ) init
private theorem finsetBFS_init {τ : Type} [Fintype τ] [DecidableEq τ] (next : τ → Finset τ)
    (init : Finset τ) : init ⊆ finsetBFS next init :=
  subset_reachFixpoint (finsetBFSStep next) (fun _ => Finset.subset_union_left) _ _
private theorem finsetBFS_closed {τ : Type} [Fintype τ] [DecidableEq τ] (next : τ → Finset τ)
    (init : Finset τ) {p q : τ} (hp : p ∈ finsetBFS next init) (hq : q ∈ next p) : q ∈ finsetBFS next init := by
  by_cases hne : init.Nonempty
  · have hfix : finsetBFSStep next (finsetBFS next init) = finsetBFS next init :=
      (reachFixpoint_spec_ge (finsetBFSStep next) Finset.univ init (by rw [Finset.card_univ])
        (fun _ => Finset.subset_union_left) (fun _ _ => Finset.subset_univ _) (Finset.subset_univ _) hne).2
    rw [← hfix]; exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨p, hp, hq⟩)
  · rw [Finset.not_nonempty_iff_eq_empty.mp hne] at hp
    have h0 : ∀ n, reachFixpoint (finsetBFSStep next) n ∅ = ∅ := fun n => by
      rw [reachFixpoint_eq_iterate]; induction n with
      | zero => rfl
      | succ _ ih => rw [Function.iterate_succ_apply', ih, finsetBFSStep, Finset.empty_union, Finset.biUnion_empty]
    rw [finsetBFS, h0] at hp; cases hp
private theorem finsetBFS_ind {τ : Type} [Fintype τ] [DecidableEq τ] (next : τ → Finset τ) (init : Finset τ)
    (P : τ → Prop) (hinit : ∀ p ∈ init, P p) (hstep : ∀ p q, P p → q ∈ next p → P q) :
    ∀ p ∈ finsetBFS next init, P p := fun p hp => by
  rw [finsetBFS, reachFixpoint_eq_iterate] at hp
  suffices ∀ k p', p' ∈ (finsetBFSStep next)^[k] init → P p' from this _ p hp; intro k; induction k with
  | zero => intro p' hp'; rw [Function.iterate_zero_apply] at hp'; exact hinit p' hp'
  | succ _ ih =>
      intro p' hp'; rw [Function.iterate_succ_apply'] at hp'; rcases Finset.mem_union.mp hp' with h1 | h2
      · exact ih p' h1
      · obtain ⟨q, hq, hqn⟩ := Finset.mem_biUnion.mp h2; exact hstep q p' (ih q hq) hqn
/-- Exact set of forward-reachable state pairs from `N.start ×ˢ N.start`. -/
def ufaPairFwd {α σ : Type} [Fintype α] [Fintype σ] [DecidableEq σ] (N : FinNFA α σ) : Finset (σ × σ) :=
  finsetBFS (fun p => Finset.univ.biUnion fun a => N.step p.1 a ×ˢ N.step p.2 a) (N.start ×ˢ N.start)
/-- Exact characterization of `ufaPairFwd N`. -/
theorem mem_ufaPairFwd_iff {α σ : Type} [Fintype α] [Fintype σ] [DecidableEq σ] (N : FinNFA α σ) (p : σ × σ) :
    p ∈ ufaPairFwd N ↔ ∃ u : List α, p.1 ∈ N.evalFrom N.start u ∧ p.2 ∈ N.evalFrom N.start u := by
  constructor
  · refine finsetBFS_ind _ _ (fun q => ∃ u, q.1 ∈ N.evalFrom N.start u ∧ q.2 ∈ N.evalFrom N.start u)
      (fun q hq => by rw [Finset.mem_product] at hq; exact ⟨[], hq.1, hq.2⟩)
      (fun q r ⟨u, hu1, hu2⟩ hqr => ?_) p
    obtain ⟨a, _, ha⟩ := Finset.mem_biUnion.mp hqr; rw [Finset.mem_product] at ha
    refine ⟨u ++ [a], ?_, ?_⟩ <;> rw [FinNFA.evalFrom_append, FinNFA.evalFrom, FinNFA.stepSet] <;>
      [exact Finset.mem_biUnion.mpr ⟨q.1, hu1, ha.1⟩; exact Finset.mem_biUnion.mpr ⟨q.2, hu2, ha.2⟩]
  · rintro ⟨u, hu1, hu2⟩; suffices ∀ (w : List α) (q₁ q₂ : σ), q₁ ∈ N.evalFrom N.start w → q₂ ∈ N.evalFrom N.start w →
        (q₁, q₂) ∈ ufaPairFwd N from this u p.1 p.2 hu1 hu2
    intro w; induction w using List.reverseRecOn with
    | nil => intro q₁ q₂ h1 h2; exact finsetBFS_init _ _ (Finset.mem_product.mpr ⟨h1, h2⟩)
    | append_singleton w a ih =>
        intro q₁ q₂ h1 h2; rw [FinNFA.evalFrom_append, FinNFA.evalFrom, FinNFA.stepSet] at h1 h2
        obtain ⟨r₁, hr₁, hs₁⟩ := Finset.mem_biUnion.mp h1; obtain ⟨r₂, hr₂, hs₂⟩ := Finset.mem_biUnion.mp h2
        exact finsetBFS_closed _ _ (ih r₁ r₂ hr₁ hr₂)
          (Finset.mem_biUnion.mpr ⟨a, Finset.mem_univ a, Finset.mem_product.mpr ⟨hs₁, hs₂⟩⟩)
/-- Exact set of state pairs that can jointly reach `N.accept ×ˢ N.accept`. -/
def ufaPairBwd {α σ : Type} [Fintype α] [Fintype σ] [DecidableEq σ] (N : FinNFA α σ) : Finset (σ × σ) :=
  finsetBFS (fun q => (Finset.univ : Finset (σ × σ)).filter fun p =>
    ∃ a : α, q.1 ∈ N.step p.1 a ∧ q.2 ∈ N.step p.2 a) (N.accept ×ˢ N.accept)
/-- Exact characterization of `ufaPairBwd N`. -/
theorem mem_ufaPairBwd_iff {α σ : Type} [Fintype α] [Fintype σ] [DecidableEq σ] (N : FinNFA α σ) (p : σ × σ) :
    p ∈ ufaPairBwd N ↔
      ∃ v : List α, (N.evalFrom {p.1} v ∩ N.accept).Nonempty ∧ (N.evalFrom {p.2} v ∩ N.accept).Nonempty := by
  constructor
  · refine finsetBFS_ind _ _ (fun q => ∃ v, (N.evalFrom {q.1} v ∩ N.accept).Nonempty ∧
        (N.evalFrom {q.2} v ∩ N.accept).Nonempty)
      (fun q hq => by rw [Finset.mem_product] at hq; exact ⟨[], ⟨q.1, Finset.mem_inter.mpr ⟨Finset.mem_singleton_self _,
        hq.1⟩⟩, ⟨q.2, Finset.mem_inter.mpr ⟨Finset.mem_singleton_self _, hq.2⟩⟩⟩)
      (fun q r ⟨v, ⟨qf1, hqf1⟩, ⟨qf2, hqf2⟩⟩ hqr => ?_) p
    obtain ⟨_, a, h1, h2⟩ := Finset.mem_filter.mp hqr; rw [Finset.mem_inter] at hqf1 hqf2
    have mkmem : ∀ {p0 q0 qf : σ}, q0 ∈ N.step p0 a → qf ∈ N.evalFrom {q0} v → qf ∈ N.evalFrom {p0} (a :: v) :=
      fun hst hv => by rw [FinNFA.evalFrom, FinNFA.mem_evalFrom_iff]; exact ⟨_, by simpa [FinNFA.stepSet] using hst, hv⟩
    exact ⟨a :: v, ⟨qf1, Finset.mem_inter.mpr ⟨mkmem h1 hqf1.1, hqf1.2⟩⟩,
      ⟨qf2, Finset.mem_inter.mpr ⟨mkmem h2 hqf2.1, hqf2.2⟩⟩⟩
  · rintro ⟨v, hv1, hv2⟩; suffices ∀ (w : List α) (p₁ p₂ : σ), (N.evalFrom {p₁} w ∩ N.accept).Nonempty →
        (N.evalFrom {p₂} w ∩ N.accept).Nonempty → (p₁, p₂) ∈ ufaPairBwd N from this v p.1 p.2 hv1 hv2
    intro w; induction w with
    | nil =>
        intro p₁ p₂ h1 h2; simp only [FinNFA.evalFrom, Finset.Nonempty, Finset.mem_inter, Finset.mem_singleton] at h1 h2
        obtain ⟨_, rfl, ha1⟩ := h1; obtain ⟨_, rfl, ha2⟩ := h2
        exact finsetBFS_init _ _ (Finset.mem_product.mpr ⟨ha1, ha2⟩)
    | cons a w ih =>
        intro p₁ p₂ h1 h2; obtain ⟨qf1, hqf1⟩ := h1; rw [Finset.mem_inter, FinNFA.evalFrom, FinNFA.stepSet,
          Finset.singleton_biUnion, FinNFA.mem_evalFrom_iff] at hqf1; obtain ⟨⟨q₁, hq1, hq1f⟩, hqa1⟩ := hqf1
        obtain ⟨qf2, hqf2⟩ := h2; rw [Finset.mem_inter, FinNFA.evalFrom, FinNFA.stepSet,
          Finset.singleton_biUnion, FinNFA.mem_evalFrom_iff] at hqf2; obtain ⟨⟨q₂, hq2, hq2f⟩, hqa2⟩ := hqf2
        exact finsetBFS_closed _ _ (ih q₁ q₂ ⟨qf1, Finset.mem_inter.mpr ⟨hq1f, hqa1⟩⟩
          ⟨qf2, Finset.mem_inter.mpr ⟨hq2f, hqa2⟩⟩)
          (Finset.mem_filter.mpr ⟨Finset.mem_univ _, a, hq1, hq2⟩)
/-- **RI '89 Unambiguity Decider (`ufaCheckBool`):** `O(|α|·|σ|²)` BFS checking no joint distinct reachable pair. -/
def ufaCheckBool {α σ : Type} [Fintype α] [Fintype σ] [DecidableEq σ] (N : FinNFA α σ) : Bool :=
  decide (∀ p ∈ ufaPairFwd N, p ∈ ufaPairBwd N → p.1 = p.2)
/-- Exact correctness of `ufaCheckBool` (`ufaCheckBool N = true ↔ IsUnambiguousNFA N`). -/
theorem ufaCheckBool_iff {α σ : Type} [Fintype α] [Fintype σ] [DecidableEq σ] (N : FinNFA α σ) :
    ufaCheckBool N = true ↔ IsUnambiguousNFA N := by
  unfold ufaCheckBool IsUnambiguousNFA; rw [decide_eq_true_eq]; have hchar : ∀ w : List α, 2 ≤ nfaRunCount N w →
      ∃ u v q₁ q₂, w = u ++ v ∧ q₁ ≠ q₂ ∧ q₁ ∈ N.evalFrom N.start u ∧ q₂ ∈ N.evalFrom N.start u ∧
        (N.evalFrom {q₁} v ∩ N.accept).Nonempty ∧ (N.evalFrom {q₂} v ∩ N.accept).Nonempty := by
    suffices ∀ (w : List α) (S : Finset σ), 2 ≤ ∑ q ∈ S, nfaRunCountFrom N q w →
        ∃ u v q₁ q₂, w = u ++ v ∧ q₁ ≠ q₂ ∧ q₁ ∈ N.evalFrom S u ∧ q₂ ∈ N.evalFrom S u ∧
          (N.evalFrom {q₁} v ∩ N.accept).Nonempty ∧ (N.evalFrom {q₂} v ∩ N.accept).Nonempty from
      fun w hw => this w N.start hw
    intro w; induction w with
    | nil =>
        intro S h; have hcard : 2 ≤ (S ∩ N.accept).card := by
          simpa [nfaRunCountFrom, Finset.sum_boole, Finset.filter_mem_eq_inter] using h
        obtain ⟨q₁, hq₁, q₂, hq₂, hne⟩ := Finset.one_lt_card.mp hcard; rw [Finset.mem_inter] at hq₁ hq₂
        exact ⟨[], [], q₁, q₂, rfl, hne, hq₁.1, hq₂.1, ⟨q₁, Finset.mem_inter.mpr ⟨Finset.mem_singleton_self _, hq₁.2⟩⟩,
          ⟨q₂, Finset.mem_inter.mpr ⟨Finset.mem_singleton_self _, hq₂.2⟩⟩⟩
    | cons a w ih =>
        intro S h; by_cases hex : ∃ q ∈ S, 2 ≤ nfaRunCountFrom N q (a :: w)
        · obtain ⟨q, hqS, hq2⟩ := hex; obtain ⟨u, v, q₁, q₂, rfl, hne, hu1, hu2, hv1, hv2⟩ := ih (N.step q a) hq2
          have hsub : N.step q a ⊆ N.evalFrom S [a] := fun x hx =>
            by rw [FinNFA.evalFrom, FinNFA.stepSet]; exact Finset.mem_biUnion.mpr ⟨q, hqS, hx⟩
          have hev_mono : ∀ {A B : Finset σ} (u : List α), A ⊆ B → N.evalFrom A u ⊆ N.evalFrom B u := by
            intro A B u; induction u generalizing A B with | nil => exact id | cons _ _ ihu =>
              exact fun hAB => ihu (Finset.biUnion_subset_biUnion_of_subset_left _ hAB)
          exact ⟨a :: u, v, q₁, q₂, rfl, hne, hev_mono u hsub hu1, hev_mono u hsub hu2, hv1, hv2⟩
        · push Not at hex
          have hle1 : ∀ q ∈ S, nfaRunCountFrom N q (a :: w) ≤ 1 := fun q hq => Nat.lt_succ_iff.mp (hex q hq)
          have hcard : 2 ≤ (S.filter fun q => 1 ≤ nfaRunCountFrom N q (a :: w)).card := by
            have hle := calc ∑ q ∈ S, nfaRunCountFrom N q (a :: w)
                = ∑ q ∈ S.filter (fun q => 1 ≤ nfaRunCountFrom N q (a :: w)), nfaRunCountFrom N q (a :: w) :=
                  (Finset.sum_subset (Finset.filter_subset _ _) fun q hq hnf => by
                    simp only [Finset.mem_filter, hq, true_and, not_le] at hnf; omega).symm
              _ ≤ (S.filter fun q => 1 ≤ nfaRunCountFrom N q (a :: w)).card := by
                  rw [Finset.card_eq_sum_ones]; exact Finset.sum_le_sum fun q hq => hle1 q (Finset.filter_subset _ _ hq)
            omega
          obtain ⟨q₁, hq₁, q₂, hq₂, hne⟩ := Finset.one_lt_card.mp hcard; simp only [Finset.mem_filter] at hq₁ hq₂
          exact ⟨[], a :: w, q₁, q₂, rfl, hne, hq₁.1, hq₂.1, (nfaRunCountFrom_pos_iff N q₁ (a :: w)).mp hq₁.2,
            (nfaRunCountFrom_pos_iff N q₂ (a :: w)).mp hq₂.2⟩
  refine ⟨fun hchk w => by
      by_contra hlt; push Not at hlt; obtain ⟨u, v, q₁, q₂, _, hne, hu1, hu2, hv1, hv2⟩ := hchar w hlt
      exact hne (hchk (q₁, q₂) ((mem_ufaPairFwd_iff N _).mpr ⟨u, hu1, hu2⟩)
        ((mem_ufaPairBwd_iff N _).mpr ⟨v, hv1, hv2⟩)),
    fun hu p hfwd hbwd => by
      obtain ⟨u, hu1, hu2⟩ := (mem_ufaPairFwd_iff N p).mp hfwd
      obtain ⟨v, hv1, hv2⟩ := (mem_ufaPairBwd_iff N p).mp hbwd; by_contra hne
      have hcount := hu (u ++ v); let μ := fun s => if s ∈ N.start then 1 else 0
      have hsum' : nfaRunCount N (u ++ v) = ∑ q : σ, nfaRunVec N μ u q * nfaRunCountFrom N q v := by
        rw [← nfaRunCount_vec_append]; unfold nfaRunCount
        rw [← Finset.sum_subset (Finset.subset_univ N.start) (fun s _ hs => by simp [μ, hs])]
        exact Finset.sum_congr rfl fun s hs => by simp [μ, hs]
      have hq1 := Nat.mul_pos ((nfaRunVec_pos_iff_mem_evalFrom N N.start u p.1).mpr hu1)
        ((nfaRunCountFrom_pos_iff N p.1 v).mpr hv1)
      have hq2 := Nat.mul_pos ((nfaRunVec_pos_iff_mem_evalFrom N N.start u p.2).mpr hu2)
        ((nfaRunCountFrom_pos_iff N p.2 v).mpr hv2)
      have hge2 : 2 ≤ nfaRunCount N (u ++ v) := by
        rw [hsum']; have hp := Finset.sum_le_sum_of_subset (f := fun q => nfaRunVec N μ u q * nfaRunCountFrom N q v)
          (Finset.subset_univ ({p.1, p.2} : Finset σ))
        rw [Finset.sum_pair hne] at hp; exact le_trans (Nat.add_le_add hq1 hq2) hp
      omega⟩
/-- Exact set of reachable `(q_N, q_D)` product states. -/
def ufaSubReach {α σ₁ σ₂ : Type} [Fintype α] [Fintype σ₁] [Fintype σ₂] [DecidableEq σ₁] [DecidableEq σ₂]
    (N : FinNFA α σ₁) (D : FinDFA α σ₂) : Finset (σ₁ × σ₂) :=
  finsetBFS (fun p => Finset.univ.biUnion fun a => (N.step p.1 a).image (fun q => (q, D.step p.2 a)))
    (N.start ×ˢ {D.start})
/-- Polynomial-time decider for `N.accepts ⊆ D.accepts` (`O(|α| · |σ₁| · |σ₂|)`). -/
def ufaSubsetDFACheck {α σ₁ σ₂ : Type} [Fintype α] [Fintype σ₁] [Fintype σ₂]
    [DecidableEq σ₁] [DecidableEq σ₂] (N : FinNFA α σ₁) (D : FinDFA α σ₂) : Bool :=
  decide (∀ p ∈ ufaSubReach N D, p.1 ∈ N.accept → D.accept p.2 = true)
/-- Exact correctness of `ufaSubsetDFACheck`. -/
theorem ufaSubsetDFACheck_iff {α σ₁ σ₂ : Type} [Fintype α] [Fintype σ₁] [Fintype σ₂]
    [DecidableEq σ₁] [DecidableEq σ₂] (N : FinNFA α σ₁) (D : FinDFA α σ₂) :
    ufaSubsetDFACheck N D = true ↔ ∀ w, w ∈ N.accepts → w ∈ D.accepts := by
  have hmem : ∀ p, p ∈ ufaSubReach N D ↔ ∃ w : List α, p.1 ∈ N.evalFrom N.start w ∧ D.eval w = p.2 := by
    intro p; constructor
    · refine finsetBFS_ind _ (N.start ×ˢ {D.start}) (fun q => ∃ w, q.1 ∈ N.evalFrom N.start w ∧ D.eval w = q.2)
        (fun q hq => by rw [Finset.mem_product, Finset.mem_singleton] at hq; exact ⟨[], hq.1, hq.2.symm⟩)
        (fun q r ⟨w, hw1, hw2⟩ hqr => ?_) p
      obtain ⟨a, _, hi⟩ := Finset.mem_biUnion.mp hqr; obtain ⟨q', hq', rfl⟩ := Finset.mem_image.mp hi
      refine ⟨w ++ [a], ?_, by rw [finDFA_eval_append, hw2]; rfl⟩
      rw [FinNFA.evalFrom_append, FinNFA.evalFrom, FinNFA.stepSet]; exact Finset.mem_biUnion.mpr ⟨q.1, hw1, hq'⟩
    · rintro ⟨w, hw1, hw2⟩
      suffices ∀ (u : List α) (q₁ : σ₁), q₁ ∈ N.evalFrom N.start u → (q₁, D.eval u) ∈ ufaSubReach N D by
        rw [← Prod.eta (p := p), ← hw2]; exact this w p.1 hw1
      intro u; induction u using List.reverseRecOn with
      | nil => intro q₁ h1; exact finsetBFS_init _ _ (Finset.mem_product.mpr ⟨h1, Finset.mem_singleton_self _⟩)
      | append_singleton u a ih =>
          intro q₁ h1; rw [FinNFA.evalFrom_append, FinNFA.evalFrom, FinNFA.stepSet] at h1
          obtain ⟨r, hr, hstep⟩ := Finset.mem_biUnion.mp h1; rw [finDFA_eval_append]
          exact finsetBFS_closed _ _ (ih r hr)
            (Finset.mem_biUnion.mpr ⟨a, Finset.mem_univ a, Finset.mem_image.mpr ⟨q₁, hstep, rfl⟩⟩)
  unfold ufaSubsetDFACheck; rw [decide_eq_true_eq]; constructor
  · intro h w hw; rw [FinNFA.mem_accepts_iff] at hw; obtain ⟨s, hs, qf, hqf, hreach⟩ := hw
    have hq : (qf, D.eval w) ∈ ufaSubReach N D := (hmem _).mpr
      ⟨w, (FinNFA.mem_evalFrom_iff N _ _ _).mpr ⟨s, hs, by simpa using hreach⟩, rfl⟩
    rw [finDFA_mem_accepts_iff]; exact h _ hq hqf
  · intro hsub_acc p hp hacc; obtain ⟨w, hw1, hw2⟩ := (hmem p).mp hp
    rw [← hw2, ← finDFA_mem_accepts_iff]; apply hsub_acc; rw [FinNFA.mem_accepts_iff]
    obtain ⟨s, hs, hreach⟩ := (FinNFA.mem_evalFrom_iff N _ _ _).mp hw1; exact ⟨s, hs, p.1, hacc, hreach⟩
/-- `ℤ`-valued transition matrix of `N : FinNFA α σ`: `(T)_{q, q'} = #{a | q' ∈ N.step q a}`. -/
def nfaTransMat {α σ : Type} [Fintype α] [DecidableEq σ] (N : FinNFA α σ) : Matrix σ σ ℤ :=
  Matrix.of fun q q' => ((Finset.univ.filter fun a : α => q' ∈ N.step q a).card : ℤ)
/-- Word-sum of `nfaRunCountFrom N q` over `Fin ℓ → α` equals `∑ q', (nfaTransMat N ^ ℓ) q q' * [q' ∈ N.accept]`. -/
theorem sum_nfaRunCountFrom_eq_matPow {α σ : Type} [Fintype α] [Fintype σ] [DecidableEq σ] (N : FinNFA α σ) :
    ∀ (ℓ : ℕ) (q : σ), (∑ w : Fin ℓ → α, (nfaRunCountFrom N q (List.ofFn w) : ℤ)) =
        ∑ q' : σ, (nfaTransMat N ^ ℓ) q q' * (if q' ∈ N.accept then 1 else 0)
  | 0, q => by
      simp only [pow_zero, Matrix.one_apply, mul_ite, mul_one, mul_zero]
      rw [Finset.sum_eq_single q (fun _ _ hne => by simp [hne.symm]) (fun h => absurd (Finset.mem_univ _) h)]
      simp [nfaRunCountFrom]
  | ℓ + 1, q => by
      let e : (Fin (ℓ + 1) → α) ≃ α × (Fin ℓ → α) :=
        { toFun := fun w => (w 0, fun i => w i.succ)
          invFun := fun p => Fin.cons p.1 p.2
          left_inv := fun w => by ext i; exact Fin.cases rfl (fun _ => rfl) i
          right_inv := fun ⟨_, _⟩ => by ext <;> simp }
      rw [Fintype.sum_equiv e _ (fun p => (nfaRunCountFrom N q (p.1 :: List.ofFn p.2) : ℤ))
        (fun w => by simp [e, List.ofFn_succ]), Fintype.sum_prod_type]
      simp_rw [nfaRunCountFrom, Nat.cast_sum]
      have hmid : ∀ a : α, (∑ x : Fin ℓ → α, ∑ q' ∈ N.step q a, (nfaRunCountFrom N q' (List.ofFn x) : ℤ)) =
          ∑ q' ∈ N.step q a, ∑ t : σ, (nfaTransMat N ^ ℓ) q' t * (if t ∈ N.accept then 1 else 0) := by
        intro a; rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun q' _ => sum_nfaRunCountFrom_eq_matPow N ℓ q'
      simp_rw [hmid]
      have hswap : (∑ a : α, ∑ q' ∈ N.step q a, ∑ t : σ, (nfaTransMat N ^ ℓ) q' t * (if t ∈ N.accept then 1 else 0)) =
          ∑ q' : σ, nfaTransMat N q q' * ∑ t : σ, (nfaTransMat N ^ ℓ) q' t * (if t ∈ N.accept then 1 else 0) := by
        have hstep : ∀ a : α, (∑ q' ∈ N.step q a, ∑ t : σ, (nfaTransMat N ^ ℓ) q' t * (if t ∈ N.accept then 1 else 0)) =
            ∑ q' : σ, (if q' ∈ N.step q a then (1 : ℤ) else 0) *
              ∑ t : σ, (nfaTransMat N ^ ℓ) q' t * (if t ∈ N.accept then 1 else 0) := by
          intro a; symm; simp only [ite_mul, one_mul, zero_mul]; rw [Finset.sum_ite_mem, Finset.univ_inter]
        simp_rw [hstep]; rw [Finset.sum_comm]; simp_rw [← Finset.sum_mul]
        refine Finset.sum_congr rfl fun q' _ => ?_; congr 1; simp only [nfaTransMat, Matrix.of_apply, Finset.sum_boole]
      rw [hswap, pow_succ']; simp only [Matrix.mul_apply, Finset.sum_mul]
      rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun q' _ => ?_
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun t _ => by ring
/-- **RI '89 / SH '85 Poly-Time `UFA ≡ DFA` Decider:** checks `U ⊆ D` and exact word counts up to `|σ₁| + |σ₂|`. -/
def ufaEquivDFACheck {α σ₁ σ₂ : Type} [Fintype α] [Fintype σ₁] [Fintype σ₂]
    [DecidableEq σ₁] [DecidableEq σ₂] (U : FinNFA α σ₁) (D : FinDFA α σ₂) : Bool :=
  ufaSubsetDFACheck U D && decide (∀ ℓ < Fintype.card σ₁ + Fintype.card σ₂,
    (∑ s ∈ U.start, ∑ q : σ₁, (nfaTransMat U ^ ℓ) s q * (if q ∈ U.accept then 1 else 0)) =
    ∑ q : σ₂, (nfaTransMat D.toFinNFA ^ ℓ) D.start q * (if D.accept q then 1 else 0))
/-- Exact correctness of `ufaEquivDFACheck` whenever `U` is unambiguous. -/
theorem ufaEquivDFACheck_iff {α σ₁ σ₂ : Type} [Fintype α] [Fintype σ₁] [Fintype σ₂]
    [DecidableEq σ₁] [DecidableEq σ₂] (U : FinNFA α σ₁) (D : FinDFA α σ₂) (hu : IsUnambiguousNFA U) :
    ufaEquivDFACheck U D = true ↔ U.accepts = D.accepts := by
  classical
  have hcount_ufa : ∀ {τ : Type} [Fintype τ] [DecidableEq τ] (N : FinNFA α τ) (_ : IsUnambiguousNFA N) (ℓ : ℕ),
      ((Finset.univ.filter fun w : Fin ℓ → α => List.ofFn w ∈ N.accepts).card : ℤ) =
        ∑ s ∈ N.start, ∑ q : τ, (nfaTransMat N ^ ℓ) s q * (if q ∈ N.accept then 1 else 0) := fun N hNu ℓ => by
    have h1 : ((Finset.univ.filter fun w : Fin ℓ → α => List.ofFn w ∈ N.accepts).card : ℤ) =
        ∑ w : Fin ℓ → α, (nfaRunCount N (List.ofFn w) : ℤ) := by
      rw [Finset.card_eq_sum_ones, Nat.cast_sum, Finset.sum_filter]; push_cast
      refine Finset.sum_congr rfl fun w _ => ?_; have hc := hNu (List.ofFn w); split_ifs with h
      · have hp := (nfaRunCount_pos_iff_mem_accepts N (List.ofFn w)).mpr h; omega
      · by_contra hne; exact h ((nfaRunCount_pos_iff_mem_accepts N (List.ofFn w)).mp
          (Nat.pos_of_ne_zero (by exact_mod_cast fun h0 => hne (by simp [h0]))))
    rw [h1]; unfold nfaRunCount; simp_rw [Nat.cast_sum]; rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun s _ => sum_nfaRunCountFrom_eq_matPow N ℓ s
  have hcountU := hcount_ufa U hu
  have hcountD : ∀ ℓ : ℕ, ((Finset.univ.filter fun w : Fin ℓ → α => List.ofFn w ∈ D.accepts).card : ℤ) =
        ∑ q : σ₂, (nfaTransMat D.toFinNFA ^ ℓ) D.start q * (if D.accept q then 1 else 0) := fun ℓ => by
    have h0 := hcount_ufa D.toFinNFA (finDFA_isUnambiguousNFA D) ℓ
    rw [FinDFA.toFinNFA_accepts] at h0; rw [h0]; change ∑ s ∈ ({D.start} : Finset σ₂), _ = _
    simp_rw [Finset.sum_singleton]; simp only [FinDFA.toFinNFA, Finset.mem_filter, Finset.mem_univ, true_and]
  unfold ufaEquivDFACheck; rw [Bool.and_eq_true, ufaSubsetDFACheck_iff, decide_eq_true_eq]; constructor
  · rintro ⟨hsub, hinit⟩
    have hall : ∀ ℓ : ℕ, (∑ s ∈ U.start, ∑ q : σ₁, (nfaTransMat U ^ ℓ) s q * (if q ∈ U.accept then 1 else 0)) =
        ∑ q : σ₂, (nfaTransMat D.toFinNFA ^ ℓ) D.start q * (if D.accept q then 1 else 0) := by
      let M : Matrix (σ₁ ⊕ σ₂) (σ₁ ⊕ σ₂) ℤ := Matrix.fromBlocks (nfaTransMat U) 0 0 (nfaTransMat D.toFinNFA)
      let uVec : σ₁ ⊕ σ₂ → ℤ :=
        Sum.elim (fun s => if s ∈ U.start then 1 else 0) (fun d => if d = D.start then -1 else 0)
      let vVec : σ₁ ⊕ σ₂ → ℤ := Sum.elim (fun q => if q ∈ U.accept then 1 else 0) (fun q => if D.accept q then 1 else 0)
      have hpow_block : ∀ ℓ : ℕ,
          M ^ ℓ = Matrix.fromBlocks (nfaTransMat U ^ ℓ) 0 0 (nfaTransMat D.toFinNFA ^ ℓ) := fun ℓ => by
        induction ℓ with
        | zero => ext i j; rcases i with _ | _ <;> rcases j with _ | _ <;> simp [M, Matrix.one_apply]
        | succ _ ih =>
            rw [pow_succ, ih]; ext i j; rcases i with i | i <;> rcases j with j | j <;>
              simp [M, Matrix.mul_apply, Fintype.sum_sum_type, pow_succ]
      have hdiff : ∀ ℓ : ℕ, (∑ x : σ₁ ⊕ σ₂, ∑ y : σ₁ ⊕ σ₂, uVec x * (M ^ ℓ) x y * vVec y) =
          (∑ s ∈ U.start, ∑ q : σ₁, (nfaTransMat U ^ ℓ) s q * (if q ∈ U.accept then 1 else 0)) -
          ∑ q : σ₂, (nfaTransMat D.toFinNFA ^ ℓ) D.start q * (if D.accept q then 1 else 0) := fun ℓ => by
        rw [hpow_block ℓ]; simp only [Fintype.sum_sum_type, uVec, vVec, Matrix.fromBlocks_apply₁₁,
          Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂,
          Matrix.zero_apply, mul_zero, zero_mul, Finset.sum_const_zero, add_zero, zero_add]
        have hL : (∑ x : σ₁, ∑ y : σ₁, (if x ∈ U.start then (1 : ℤ) else 0) * (nfaTransMat U ^ ℓ) x y *
            (if y ∈ U.accept then 1 else 0)) = ∑ s ∈ U.start, ∑ q : σ₁, (nfaTransMat U ^ ℓ) s q *
              (if q ∈ U.accept then 1 else 0) := by
          rw [← Finset.sum_subset (Finset.subset_univ U.start) (fun x _ hx => by simp [hx])]
          exact Finset.sum_congr rfl fun s hs => by simp [hs]
        have hR : (∑ x : σ₂, ∑ y : σ₂, (if x = D.start then (-1 : ℤ) else 0) * (nfaTransMat D.toFinNFA ^ ℓ) x y *
            (if D.accept y then 1 else 0)) = - ∑ q : σ₂, (nfaTransMat D.toFinNFA ^ ℓ) D.start q *
              (if D.accept q then 1 else 0) := by
          rw [Finset.sum_eq_single D.start (fun _ _ hx => by simp [hx]) (fun h => absurd (Finset.mem_univ _) h)]
          simp only [↓reduceIte, neg_one_mul, ← Finset.sum_neg_distrib]; congr 1; ext q; ring
        erw [hL, hR]; ring
      let d := Fintype.card σ₁ + Fintype.card σ₂
      have hdeg : M.charpoly.natDegree = d := (Matrix.charpoly_natDegree_eq_dim M).trans (by simp [Fintype.card_sum, d])
      have hlead : M.charpoly.coeff d = 1 := by
        have hm := M.charpoly_monic.leadingCoeff; rwa [Polynomial.leadingCoeff, hdeg] at hm
      have hch := Matrix.aeval_self_charpoly M
      rw [Polynomial.aeval_eq_sum_range, hdeg, Finset.sum_range_succ, hlead, one_smul] at hch
      have hpow_d : M ^ d = - ∑ i ∈ Finset.range d, M.charpoly.coeff i • M ^ i := eq_neg_of_add_eq_zero_right hch
      have hzero : ∀ ℓ : ℕ, (∑ x : σ₁ ⊕ σ₂, ∑ y : σ₁ ⊕ σ₂, uVec x * (M ^ ℓ) x y * vVec y) = 0 := fun ℓ => by
        induction ℓ using Nat.strong_induction_on with | _ ℓ ih =>
        by_cases hlt : ℓ < d
        · rw [hdiff ℓ]; exact sub_eq_zero.mpr (hinit ℓ hlt)
        · have hpow_rec : M ^ ℓ = - ∑ i ∈ Finset.range d, M.charpoly.coeff i • M ^ ((ℓ - d) + i) := by
            conv_lhs => rw [show ℓ = (ℓ - d) + d by omega, pow_add, hpow_d]
            rw [Matrix.mul_neg, Matrix.mul_sum]; exact congrArg Neg.neg (Finset.sum_congr rfl fun i _ => by
              rw [Matrix.mul_smul, ← pow_add])
          rw [hpow_rec]; simp only [Matrix.neg_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul,
            mul_neg, Finset.mul_sum, Finset.sum_mul, ← Finset.sum_neg_distrib]
          simp_rw [fun x => (Finset.sum_comm (s := Finset.univ) (t := Finset.range d)
            (f := fun y i => -(uVec x * (M.charpoly.coeff i * (M ^ ((ℓ - d) + i)) x y)) * vVec y))]
          rw [Finset.sum_comm]; exact Finset.sum_eq_zero fun i hi => by
            have hprev := ih ((ℓ - d) + i) (by have := Finset.mem_range.mp hi; omega)
            have h0 : (- M.charpoly.coeff i * ∑ x : σ₁ ⊕ σ₂, ∑ y : σ₁ ⊕ σ₂,
                uVec x * (M ^ ((ℓ - d) + i)) x y * vVec y) = 0 := by rw [hprev, mul_zero]
            rw [← h0, Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ => ?_
            rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring
      exact fun ℓ => sub_eq_zero.mp ((hdiff ℓ).symm.trans (hzero ℓ))
    ext w; have hcard_eq : (Finset.univ.filter fun u : Fin w.length → α => List.ofFn u ∈ U.accepts).card =
        (Finset.univ.filter fun u : Fin w.length → α => List.ofFn u ∈ D.accepts).card := by
      exact_mod_cast (hcountU w.length).trans (hall w.length) |>.trans (hcountD w.length).symm
    have hfin_eq : (Finset.univ.filter fun u : Fin w.length → α => List.ofFn u ∈ U.accepts) =
        Finset.univ.filter fun u : Fin w.length → α => List.ofFn u ∈ D.accepts := Finset.eq_of_subset_of_card_le
        (fun u hu => Finset.mem_filter.mpr ⟨Finset.mem_univ _, hsub _ ((Finset.mem_filter.mp hu).2)⟩) hcard_eq.ge
    let idx : Fin w.length → α := fun i => w[i.1]; have hof : List.ofFn idx = w := List.ofFn_getElem
    simpa only [Finset.mem_filter, Finset.mem_univ, true_and, hof, eq_iff_iff] using congrArg (fun S => idx ∈ S) hfin_eq
  · intro heq; refine ⟨fun _ hw => heq ▸ hw, fun ℓ _ => ?_⟩; rw [← hcountU ℓ, ← hcountD ℓ]
    exact congrArg (fun L => ((Finset.univ.filter fun w : Fin ℓ → α => List.ofFn w ∈ L).card : ℤ)) heq
/-- Exponential UFA-vs-DFA separation language `{ u ++ [true] ++ v | v.length = n }`. -/
def riSepLang (n : ℕ) : Language Bool := { w | ∃ u v : List Bool, v.length = n ∧ w = u ++ [true] ++ v }
/-- `(n + 2)`-state unambiguous NFA accepting `riSepLang n`. -/
def riSepUFA (n : ℕ) : FinNFA Bool (Fin (n + 2)) where
  start := {⟨0, Nat.zero_lt_succ _⟩}
  accept := {⟨n + 1, Nat.lt_succ_self _⟩}
  step q b :=
    if q.1 = 0 then if b then {⟨0, Nat.zero_lt_succ _⟩, ⟨1, by omega⟩} else {⟨0, Nat.zero_lt_succ _⟩}
    else if hq : q.1 ≤ n then {⟨q.1 + 1, by omega⟩}
    else ∅
/-- **RI '89 Exponential Separation:** `usc (riSepLang n) ≤ n + 2` while `2 ^ (n + 1) ≤ dsc (riSepLang n)`. -/
theorem ri89_ufa_vs_dfa_exponential_separation (n : ℕ) :
    usc (riSepLang n) ≤ n + 2 ∧ 2 ^ (n + 1) ≤ dsc (riSepLang n) := by
  have hrun_from : ∀ (k : ℕ) (hk : 1 ≤ k ∧ k ≤ n + 1) (w : List Bool),
      nfaRunCountFrom (riSepUFA n) ⟨k, by omega⟩ w = if w.length = n + 1 - k then 1 else 0 := fun k hk w => by
    induction w generalizing k with
    | nil => simp only [nfaRunCountFrom, riSepUFA, Finset.mem_singleton, Fin.ext_iff, List.length_nil]
             split_ifs <;> first | rfl | omega
    | cons b w ih =>
        by_cases hkn : k ≤ n
        · simp only [nfaRunCountFrom, show (riSepUFA n).step ⟨k, by omega⟩ b = {⟨k + 1, by omega⟩} by
            simp [riSepUFA, show k ≠ 0 by omega, hkn], Finset.sum_singleton, ih (k + 1) ⟨by omega, by omega⟩,
            List.length_cons]; split_ifs <;> first | rfl | omega
        · simp only [nfaRunCountFrom, show (riSepUFA n).step ⟨k, by omega⟩ b = ∅ by
            simp [riSepUFA, show k ≠ 0 by omega, hkn], Finset.sum_empty, List.length_cons]
          split_ifs <;> first | rfl | omega
  let P (w : List Bool) : Bool := if h : n + 1 ≤ w.length then w[w.length - 1 - n] else false
  have hP_lt : ∀ w : List Bool, ¬ n + 1 ≤ w.length → P w = false := fun w hw => by
    dsimp [P]; rw [dite_eq_right_iff]; exact fun h => absurd h hw
  have hP_cons_ge : ∀ b (w : List Bool), n + 1 ≤ w.length → P (b :: w) = P w := fun b w hw => by
    dsimp [P]; rw [dite_eq_left_of_eq_true (eq_true (by simp; omega)), dite_eq_left_of_eq_true (eq_true hw)]
    exact (fun k hk heq => by subst heq; rfl :
      ∀ k hk, k = (w.length - 1 - n) + 1 → (b :: w)[k]'hk = w[w.length - 1 - n]'(by omega)) _ _ (by omega)
  have hP_cons_eq : ∀ b (w : List Bool), w.length = n → P (b :: w) = b := fun b w hwn => by simp [P, hwn]
  have hrun0 : ∀ w : List Bool,
      nfaRunCountFrom (riSepUFA n) ⟨0, Nat.zero_lt_succ _⟩ w = if P w then 1 else 0 := fun w => by
    induction w with | nil => simp [nfaRunCountFrom, riSepUFA, P] | cons b w ih =>
      rw [nfaRunCountFrom, show (riSepUFA n).step ⟨0, Nat.zero_lt_succ _⟩ b =
        if b then {⟨0, Nat.zero_lt_succ _⟩, ⟨1, by omega⟩} else {⟨0, Nat.zero_lt_succ _⟩} from by simp [riSepUFA]]
      cases b
      · simp only [Bool.false_eq_true, ↓reduceIte, Finset.sum_singleton, ih]
        by_cases hw : n + 1 ≤ w.length; · rw [hP_cons_ge false w hw]
        · by_cases hwn : w.length = n <;>
            [rw [hP_cons_eq false w hwn, hP_lt w hw]; rw [hP_lt (false :: w) (by simp; omega), hP_lt w hw]]
      · have hne01 : (⟨0, Nat.zero_lt_succ (n + 1)⟩ : Fin (n + 2)) ≠ ⟨1, by omega⟩ := fun h => by cases Fin.ext_iff.mp h
        simp only [↓reduceIte, Finset.sum_pair hne01, ih, hrun_from 1 ⟨le_refl _, by omega⟩ w, Nat.add_sub_cancel]
        by_cases hwn : w.length = n; · rw [hP_cons_eq true w hwn, hP_lt w (by omega)]; simp [hwn]
        · by_cases hw : n + 1 ≤ w.length <;>
            [rw [hP_cons_ge true w hw]; rw [hP_lt (true :: w) (by simp; omega), hP_lt w hw]] <;> simp [hwn]
  have hu : IsUnambiguousNFA (riSepUFA n) := fun w => by
    unfold nfaRunCount; change ∑ s ∈ ({⟨0, Nat.zero_lt_succ _⟩} : Finset (Fin (n + 2))), _ ≤ 1
    rw [Finset.sum_singleton, hrun0]; split_ifs <;> omega
  have hacc : (riSepUFA n).accepts = riSepLang n := by
    ext w; rw [← nfaRunCount_pos_iff_mem_accepts]; unfold nfaRunCount
    change 1 ≤ ∑ s ∈ ({⟨0, Nat.zero_lt_succ _⟩} : Finset (Fin (n + 2))), _ ↔ _; rw [Finset.sum_singleton, hrun0]
    simp only [riSepLang]; constructor
    · intro hpos; have hPt : P w = true := by by_contra hf; simp [hf] at hpos
      have hw : n + 1 ≤ w.length := by by_contra hnw; rw [hP_lt w hnw] at hPt; cases hPt
      have htrue : w[w.length - 1 - n]'(by omega) = true := by
        dsimp [P] at hPt; rwa [dite_eq_left_of_eq_true (eq_true hw)] at hPt
      refine ⟨w.take (w.length - 1 - n), w.drop (w.length - n), by simp [List.length_drop]; omega, ?_⟩
      have hdrop : w.drop (w.length - 1 - n) = true :: w.drop (w.length - n) := by
        rw [List.drop_eq_getElem_cons (by omega), htrue, show w.length - 1 - n + 1 = w.length - n by omega]
      conv_lhs => rw [← List.take_append_drop (w.length - 1 - n) w, hdrop]
      simp [List.append_assoc]
    · rintro ⟨u, v, hv, rfl⟩; have hPt : P (u ++ true :: v) = true := by
        dsimp [P]; rw [dite_eq_left_of_eq_true (eq_true (by simp [hv]))]
        exact (fun k hk heq => by subst heq; simp : ∀ k (hk : k < (u ++ true :: v).length),
          k = u.length → (u ++ true :: v)[k]'hk = true) _ _ (by simp [List.length_append, List.length_cons, hv])
      rw [(by simpa [List.append_assoc] using hPt : P (u ++ [true] ++ v) = true)]; simp
  refine ⟨by simpa [Fintype.card_fin] using usc_le_of_finNFA (riSepUFA n) hacc hu,
    le_dsc_of_exists_and_forall ⟨_, inferInstance, inferInstance, reachDet (riSepUFA n), by rw [reachDet_accepts, hacc]⟩
      fun σ _ _ D hD => ?_⟩
  let f : (Fin (n + 1) → Bool) → σ := fun g => D.eval (List.ofFn g); have hinj : Function.Injective f := by
    intro g₁ g₂ heq; by_contra hne; obtain ⟨i, hi⟩ : ∃ i : Fin (n + 1), g₁ i ≠ g₂ i := by
      by_contra hall; push Not at hall; exact hne (funext hall)
    let suf := List.replicate i.1 false
    have h_iff : ∀ g : Fin (n + 1) → Bool, List.ofFn g ++ suf ∈ riSepLang n ↔ g i = true := fun g => by
      constructor
      · rintro ⟨u, v, hv, heqw⟩; have h1 := congrArg List.length heqw
        simp only [List.length_append, List.length_ofFn, List.length_replicate, List.length_singleton, hv, suf] at h1
        have hget := congrArg (fun l => l[u.length]?) heqw
        rw [List.getElem?_append_left (by simp [List.length_ofFn]; omega), List.getElem?_eq_getElem (by simp; omega),
          List.getElem_ofFn, List.append_assoc, List.getElem?_append_right (by omega), Nat.sub_self] at hget
        simpa [show u.length = i.1 by omega] using hget
      · intro hgi; refine ⟨(List.ofFn g).take i.1, (List.ofFn g).drop (i.1 + 1) ++ suf,
          by simp [List.length_drop, suf, Nat.lt_succ_iff.mp i.isLt], ?_⟩
        have hdrop : (List.ofFn g).drop i.1 = true :: (List.ofFn g).drop (i.1 + 1) := by
          rw [List.drop_eq_getElem_cons (by simp; exact Nat.lt_succ_iff.mp i.isLt), List.getElem_ofFn, hgi]
        conv_lhs => rw [← List.take_append_drop i.1 (List.ofFn g), hdrop]
        simp [List.append_assoc]
    have hsame : List.ofFn g₁ ++ suf ∈ riSepLang n ↔ List.ofFn g₂ ++ suf ∈ riSepLang n := by
      rw [← hD, finDFA_mem_accepts_iff, finDFA_mem_accepts_iff, finDFA_eval_append, finDFA_eval_append]
      change D.accept (D.evalFrom (f g₁) suf) = true ↔ D.accept (D.evalFrom (f g₂) suf) = true; rw [heq]
    rw [h_iff g₁, h_iff g₂] at hsame; cases hg1 : g₁ i <;> cases hg2 : g₂ i <;> simp_all
  simpa [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin] using Fintype.card_le_of_injective f hinj
/-- Relabeling preserves `nfaRunCount` and unambiguity (`IsUnambiguousNFA`). -/
theorem relabelFinNFA_isUnambiguous {α τ : Type} [DecidableEq τ] {m k : ℕ} (N : FinNFA α τ)
    (e : τ ≃ Fin m) (hm : m ≤ k) (hu : IsUnambiguousNFA N) : IsUnambiguousNFA (relabelFinNFA N e hm) := by
  let f : τ → Fin k := fun r => ⟨(e r).1, lt_of_lt_of_le (e r).isLt hm⟩
  have hfinj : Function.Injective f := fun r₁ r₂ h =>
    e.injective (Fin.ext (by simpa [f] using congrArg Fin.val h))
  have hfrom : ∀ (w : List α) (r : τ), nfaRunCountFrom (relabelFinNFA N e hm) (f r) w = nfaRunCountFrom N r w := by
    intro w; induction w with
    | nil =>
        intro r; simp only [nfaRunCountFrom, relabelFinNFA]; exact if_congr (Finset.mem_image.trans
          ⟨fun ⟨x, hx, he⟩ => by simpa [hfinj (Fin.ext (by simpa [f] using congrArg Fin.val he))] using hx,
           fun hr => ⟨r, hr, rfl⟩⟩) rfl rfl
    | cons a w ih =>
        intro r; rw [nfaRunCountFrom, nfaRunCountFrom]
        have hstep : (relabelFinNFA N e hm).step (f r) a = (N.step r a).image f := by
          have hr_lt := (e r).isLt; have he : e.symm ⟨(e r).1, hr_lt⟩ = r := e.symm_apply_eq.mpr rfl
          simp [relabelFinNFA, f, hr_lt, he]
        rw [hstep, Finset.sum_image (fun x _ y _ h => hfinj h)]; exact Finset.sum_congr rfl fun r' _ => ih r'
  intro w; unfold nfaRunCount; rw [show (relabelFinNFA N e hm).start = N.start.image f from rfl,
    Finset.sum_image (fun x _ y _ h => hfinj h), Finset.sum_congr rfl fun x _ => hfrom w x]; exact hu w
end RavikumarIbarra89
/-! ## Section 7: Malcher (`2004`) `DFA → min-UFA` `NP`-Completeness -/
section Malcher04MinUFA
/-- Poly-time `NP` verifier for `usc D.accepts ≤ k` using `ufaCheckBool` and `ufaEquivDFACheck` on `Fin k`. -/
noncomputable def ufaMinNPCheck {α σ : Type} [Fintype α] [Fintype σ] [DecidableEq σ]
    (D : FinDFA α σ) (k : ℕ) : Bool := by
  classical
  exact if Fintype.card σ ≤ k then true else
    decide (∃ U : FinNFA α (Fin k), ufaCheckBool U = true ∧ ufaEquivDFACheck U D = true)
/-- **Malcher '04 `NP` Membership:** `ufaMinNPCheck D k = true ↔ usc D.accepts ≤ k`. -/
theorem malcher04_min_ufa_in_np {α σ : Type} [Fintype α] [Fintype σ] [DecidableEq σ] (D : FinDFA α σ) (k : ℕ) :
    ufaMinNPCheck D k = true ↔ usc D.accepts ≤ k := by
  classical
  unfold ufaMinNPCheck; by_cases hk : Fintype.card σ ≤ k
  · simp only [hk, ↓reduceIte, true_iff]
    exact le_trans (usc_le_of_finNFA D.toFinNFA D.toFinNFA_accepts (finDFA_isUnambiguousNFA D)) hk
  · simp only [hk, ↓reduceIte, decide_eq_true_eq]; constructor
    · rintro ⟨U, hchk, heq⟩; have hu := (ufaCheckBool_iff U).mp hchk
      have hacc := (ufaEquivDFACheck_iff U D hu).mp heq; simpa [Fintype.card_fin] using usc_le_of_finNFA U hacc hu
    · intro husc; have hne : { m : ℕ | ∃ (τ : Type) (_ : Fintype τ) (_ : DecidableEq τ) (N : FinNFA α τ),
          N.accepts = D.accepts ∧ IsUnambiguousNFA N ∧ Fintype.card τ = m }.Nonempty :=
        ⟨Fintype.card σ, σ, inferInstance, inferInstance, D.toFinNFA, D.toFinNFA_accepts,
          finDFA_isUnambiguousNFA D, rfl⟩
      obtain ⟨τ, _, _, M, hM, hMu, hcard⟩ := Nat.sInf_mem hne
      have hm_le : Fintype.card τ ≤ k := (by rw [hcard]; exact husc)
      let M' := relabelFinNFA M (Fintype.equivFin τ) hm_le
      have hMu' := relabelFinNFA_isUnambiguous M (Fintype.equivFin τ) hm_le hMu
      have hacc' := (relabelFinNFA_accepts M (Fintype.equivFin τ) hm_le).trans hM
      exact ⟨M', (ufaCheckBool_iff M').mpr hMu', (ufaEquivDFACheck_iff M' D hMu').mpr hacc'⟩
/-- Finite undirected loopless graph on vertex type `V`. -/
structure FinGraph (V : Type) where
  adj : V → V → Bool
  symm : ∀ u v, adj u v = adj v u
  loopless : ∀ u, adj u u = false
/-- `G` has a vertex cover of cardinality at most `k`. -/
def HasVertexCover {V : Type} (G : FinGraph V) (k : ℕ) : Prop :=
  ∃ S : Finset V, S.card ≤ k ∧ ∀ u v, G.adj u v = true → u ∈ S ∨ v ∈ S
/-- Clause literal selector for `j : Fin φ.clauses.length` and `t : Fin 3`. -/
def threeSATClauseLit (φ : Formula3SAT) (j : Fin φ.clauses.length) : Fin 3 → Lit3 φ.numVars
  | 0 => φ.clauses[j].l1 | 1 => φ.clauses[j].l2 | 2 => φ.clauses[j].l3
/-- Vertex type for the `3-SAT → Vertex Cover` graph (plus one isolated dummy vertex for nonemptiness). -/
abbrev ThreeSATVCVert (φ : Formula3SAT) : Type := (Fin φ.numVars × Bool) ⊕ (Fin φ.clauses.length × Fin 3) ⊕ Unit
private def threeSATVCAdj (φ : Formula3SAT) : ThreeSATVCVert φ → ThreeSATVCVert φ → Bool
  | .inl (v₁, b₁), .inl (v₂, b₂) => decide (v₁ = v₂ ∧ b₁ ≠ b₂)
  | .inr (.inl (j₁, t₁)), .inr (.inl (j₂, t₂)) => decide (j₁ = j₂ ∧ t₁ ≠ t₂)
  | .inl (v, b), .inr (.inl (j, t)) => let l := threeSATClauseLit φ j t; decide (l.var = v ∧ l.pos = b)
  | .inr (.inl (j, t)), .inl (v, b) => let l := threeSATClauseLit φ j t; decide (l.var = v ∧ l.pos = b) | _, _ => false
/-- Polynomial-time `3-SAT → Vertex Cover` reduction graph `threeSATToVC φ`. -/
def threeSATToVC (φ : Formula3SAT) : FinGraph (ThreeSATVCVert φ) where
  adj := threeSATVCAdj φ
  symm u v := by
    rcases u with ⟨v₁, b₁⟩ | ⟨j₁, t₁⟩ | _ <;> rcases v with ⟨v₂, b₂⟩ | ⟨j₂, t₂⟩ | _ <;> simp [threeSATVCAdj, eq_comm]
  loopless u := by rcases u with ⟨v, b⟩ | ⟨j, t⟩ | _ <;> simp [threeSATVCAdj]
/-- Correctness of `threeSATToVC`: `Satisfiable3SAT φ ↔ HasVertexCover (threeSATToVC φ) (n + 2 * m)`. -/
theorem threeSATToVC_iff (φ : Formula3SAT) :
    Satisfiable3SAT φ ↔ HasVertexCover (threeSATToVC φ) (φ.numVars + 2 * φ.clauses.length) := by
  constructor
  · rintro ⟨a, ha⟩; let winIdx (j : Fin φ.clauses.length) : Fin 3 :=
      if evalLit3 a (threeSATClauseLit φ j 0) then 0 else if evalLit3 a (threeSATClauseLit φ j 1) then 1 else 2
    have hwin : ∀ j, evalLit3 a (threeSATClauseLit φ j (winIdx j)) = true := fun j => by
      have hc := (evalClause3_eq_true_iff _ _).mp (ha _ (List.getElem_mem j.isLt)); dsimp only [winIdx]
      split_ifs with h0 h1 <;> first | exact h0 | exact h1 | exact (hc.resolve_left h0).resolve_left h1
    let SV : Finset (ThreeSATVCVert φ) := Finset.univ.image fun v => Sum.inl (v, a v)
    let SC : Finset (ThreeSATVCVert φ) := Finset.univ.biUnion fun j : Fin φ.clauses.length =>
      ((Finset.univ : Finset (Fin 3)).erase (winIdx j)).image fun t => Sum.inr (.inl (j, t))
    refine ⟨SV ∪ SC, (Finset.card_union_le _ _).trans (Nat.add_le_add (le_trans Finset.card_image_le (by simp))
      (Finset.card_biUnion_le.trans <| (Finset.sum_le_sum fun j _ => Finset.card_image_le.trans
        (by rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_fin])).trans (by simp [Nat.mul_comm]))),
      fun u v huv => ?_⟩
    have h_vc : ∀ v b j t, (threeSATClauseLit φ j t).var = v → (threeSATClauseLit φ j t).pos = b →
        Sum.inl (v, b) ∈ SV ∪ SC ∨ Sum.inr (.inl (j, t)) ∈ SV ∪ SC := fun v b j t h1 h2 => by
      by_cases ht : t = winIdx j
      · exact Or.inl (Finset.mem_union_left _ (Finset.mem_image.mpr ⟨v, Finset.mem_univ _,
          by have hw := hwin j; rw [← ht, evalLit3_eq_true_iff] at hw; rw [← h1, ← h2, hw]⟩))
      · exact Or.inr (Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ _,
          Finset.mem_image.mpr ⟨t, Finset.mem_erase.mpr ⟨ht, Finset.mem_univ _⟩, rfl⟩⟩))
    rcases u with ⟨v₁, b₁⟩ | ⟨j₁, t₁⟩ | ⟨⟩ <;> rcases v with ⟨v₂, b₂⟩ | ⟨j₂, t₂⟩ | ⟨⟩ <;>
      simp only [threeSATToVC, threeSATVCAdj, decide_eq_true_eq] at huv <;>
        first | exact absurd huv Bool.false_ne_true | skip
    · rcases huv with ⟨rfl, _⟩; cases hb : b₁ <;> cases hb2 : b₂ <;> cases ha : a v₁ <;> simp_all [SV]
    · exact h_vc v₁ b₁ j₂ t₂ huv.1 huv.2
    · exact (h_vc v₂ b₂ j₁ t₁ huv.1 huv.2).symm
    · rcases huv with ⟨rfl, hne⟩; by_cases ht1 : t₁ = winIdx j₁ <;> [right; left] <;>
        exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨j₁, Finset.mem_univ _,
          Finset.mem_image.mpr ⟨_, Finset.mem_erase.mpr ⟨by first | exact ht1 | exact fun h => hne (ht1.trans h.symm),
            Finset.mem_univ _⟩, rfl⟩⟩)
  · rintro ⟨S, hcard, hcov⟩
    let pair (v : Fin φ.numVars) : Finset (ThreeSATVCVert φ) := {Sum.inl (v, false), Sum.inl (v, true)}
    let tri (j : Fin φ.clauses.length) : Finset (ThreeSATVCVert φ) :=
      {Sum.inr (.inl (j, 0)), Sum.inr (.inl (j, 1)), Sum.inr (.inl (j, 2))}
    have hp1 : ∀ v, 1 ≤ (S ∩ pair v).card := fun v => Finset.one_le_card.mpr <| by
      rcases hcov (.inl (v, false)) (.inl (v, true)) (by simp [threeSATToVC, threeSATVCAdj]) with h | h <;>
        exact ⟨_, Finset.mem_inter.mpr ⟨h, by simp [pair]⟩⟩
    have ht2 : ∀ j, 2 ≤ (S ∩ tri j).card := fun j => by
      by_contra hlt; push Not at hlt
      have hall : ∀ t₁ t₂ : Fin 3, t₁ ≠ t₂ → Sum.inr (.inl (j, t₁)) ∈ S ∨ Sum.inr (.inl (j, t₂)) ∈ S :=
        fun t₁ t₂ hne => hcov _ _ (by simp [threeSATToVC, threeSATVCAdj, hne])
      have hge2 : ∀ t₁ t₂ : Fin 3, t₁ ≠ t₂ →
          Sum.inr (.inl (j, t₁)) ∈ S → Sum.inr (.inl (j, t₂)) ∈ S → False := fun t₁ t₂ hne h1 h2 => by
        have := Finset.card_le_card (show ({Sum.inr (.inl (j, t₁)), Sum.inr (.inl (j, t₂))} : Finset _) ⊆ S ∩ tri j by
          intro z hz; rcases Finset.mem_insert.mp hz with rfl | hz <;>
            [exact Finset.mem_inter.mpr ⟨h1, by fin_cases t₁ <;> simp [tri]⟩;
             (rw [Finset.mem_singleton.mp hz]; exact Finset.mem_inter.mpr ⟨h2, by fin_cases t₂ <;> simp [tri]⟩)])
        rw [Finset.card_pair (by simp [hne])] at this; omega
      rcases hall 0 1 (by decide) with h0 | h1 <;>
        [rcases hall 1 2 (by decide) with h1 | h2; rcases hall 0 2 (by decide) with h0 | h2] <;> first
        | exact hge2 0 1 (by decide) h0 h1 | exact hge2 0 2 (by decide) h0 h2 | exact hge2 1 2 (by decide) h1 h2
    let U1 := Finset.univ.biUnion fun v => S ∩ pair v; let U2 := Finset.univ.biUnion fun j => S ∩ tri j
    have hU1 : U1.card = ∑ v : Fin φ.numVars, (S ∩ pair v).card := Finset.card_biUnion fun _ _ _ _ hne =>
      Finset.disjoint_left.mpr fun _ h1 _ => by
        rcases Finset.mem_insert.mp (Finset.mem_inter.mp h1).2 with rfl | _ <;> simp_all [pair]
    have hU2 : U2.card = ∑ j : Fin φ.clauses.length, (S ∩ tri j).card := Finset.card_biUnion fun _ _ _ _ hne =>
      Finset.disjoint_left.mpr fun _ h1 h2 => by
        have a1 := (Finset.mem_inter.mp h1).2; have a2 := (Finset.mem_inter.mp h2).2
        simp only [tri, Finset.mem_insert, Finset.mem_singleton] at a1 a2; rcases a1 with rfl | rfl | rfl <;> simp_all
    have hdisj : Disjoint U1 U2 := Finset.disjoint_left.mpr fun _ hx1 hx2 => by
      obtain ⟨_, _, hv⟩ := Finset.mem_biUnion.mp hx1; obtain ⟨_, _, hj⟩ := Finset.mem_biUnion.mp hx2
      have a1 := (Finset.mem_inter.mp hv).2; have a2 := (Finset.mem_inter.mp hj).2
      simp only [pair, tri, Finset.mem_insert, Finset.mem_singleton] at a1 a2; rcases a1 with rfl | rfl <;> simp_all
    have hsum_le : U1.card + U2.card ≤ φ.numVars + 2 * φ.clauses.length :=
      (Finset.card_union_of_disjoint hdisj).symm.trans_le ((Finset.card_le_card (Finset.union_subset
        (Finset.biUnion_subset.mpr fun _ _ => Finset.inter_subset_left)
        (Finset.biUnion_subset.mpr fun _ _ => Finset.inter_subset_left))).trans hcard)
    have hp_ge : φ.numVars ≤ U1.card := by
      have h := Finset.sum_le_sum fun v (_ : v ∈ Finset.univ) => hp1 v; simp at h; omega
    have ht_ge : 2 * φ.clauses.length ≤ U2.card := by
      have h := Finset.sum_le_sum fun j (_ : j ∈ Finset.univ) => ht2 j; simp [Nat.mul_comm] at h; omega
    have hsum_const : ∀ {ι : Type} [Fintype ι] [DecidableEq ι] (f : ι → ℕ) (lb : ℕ), (∀ x, lb ≤ f x) →
        (∑ x : ι, f x) ≤ Fintype.card ι * lb → ∀ x, f x = lb := @fun ι _ _ f lb hlb hle x => by
      by_contra hne; have hgt : lb + 1 ≤ f x := by have := hlb x; omega
      have hs := Nat.add_le_add (Finset.sum_le_sum (s := Finset.univ.erase x) fun y _ => hlb y) hgt
      rw [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ x), Finset.card_univ, smul_eq_mul] at hs
      have hsum := (Finset.add_sum_erase Finset.univ f (Finset.mem_univ x)).symm.trans (add_comm _ _)
      have : 0 < Fintype.card ι := Fintype.card_pos_iff.mpr ⟨x⟩
      have : (Fintype.card ι - 1) * lb + lb = Fintype.card ι * lb := by
        cases hc : Fintype.card ι <;> simp_all [Nat.succ_mul]
      omega
    have hp_eq : ∀ v, (S ∩ pair v).card = 1 := hsum_const _ 1 hp1 (by rw [← hU1]; simp; omega)
    have ht_eq : ∀ j, (S ∩ tri j).card = 2 := hsum_const _ 2 ht2 (by rw [← hU2]; simp [Nat.mul_comm]; omega)
    refine ⟨fun v => decide (Sum.inl (v, true) ∈ S), fun c hc => ?_⟩; obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hc
    let j' : Fin φ.clauses.length := ⟨j, hj⟩; have hex_out : ∃ t : Fin 3, Sum.inr (.inl (j', t)) ∉ S := by
      by_contra hall; push Not at hall; have hsub3 : tri j' ⊆ S ∩ tri j' := fun x hx => Finset.mem_inter.mpr
        ⟨by simp only [tri, Finset.mem_insert, Finset.mem_singleton] at hx
            rcases hx with rfl | rfl | rfl <;> exact hall _, hx⟩
      have hcard3 : (tri j').card = 3 := by simp [tri, Finset.card_insert_of_notMem]
      have := (ht_eq j') ▸ (hcard3 ▸ Finset.card_le_card hsub3); omega
    obtain ⟨t, ht⟩ := hex_out; let l := threeSATClauseLit φ j' t
    have hl_in : Sum.inl (l.var, l.pos) ∈ S := (hcov _ _ (by simp [threeSATToVC, threeSATVCAdj, l])).resolve_right ht
    have hsat_l : evalLit3 (fun v => decide (Sum.inl (v, true) ∈ S)) l = true := by
      rw [evalLit3_eq_true_iff]; cases hpos : l.pos with
      | true => simpa [hpos] using hl_in
      | false => rw [decide_eq_false_iff_not]; intro htrue
                 have hsub2 : pair l.var ⊆ S ∩ pair l.var := fun x hx => Finset.mem_inter.mpr
                   ⟨by rcases Finset.mem_insert.mp hx with rfl | h <;> [simpa [hpos] using hl_in;
                     (rw [Finset.mem_singleton.mp h]; exact htrue)], hx⟩
                 have := (hp_eq l.var) ▸ ((Finset.card_pair (by simp) : (pair l.var).card = 2) ▸
                   Finset.card_le_card hsub2); omega
    rw [evalClause3_eq_true_iff]
    fin_cases t <;> [exact Or.inl hsat_l; exact Or.inr (Or.inl hsat_l); exact Or.inr (Or.inr hsat_l)]
/-- Disjoint biclique partition (`bp_disjoint(M) ≤ K`): `K` all-`1` rectangles partitioning all `1`-entries of `M`. -/
def HasDisjointBicliquePart {R C : Type} (M : R → C → Bool) (K : ℕ) : Prop :=
  ∃ (A : Fin K → Finset R) (B : Fin K → Finset C), (∀ i r c, r ∈ A i → c ∈ B i → M r c = true) ∧
    (∀ r c, M r c = true → ∃! i : Fin K, r ∈ A i ∧ c ∈ B i)
/-- Canonical ordered edge list of `G : FinGraph V` (`(e u).1 < (e v).1`). -/
noncomputable def graphEdges {V : Type} [Fintype V] [DecidableEq V] (G : FinGraph V) : List (V × V) :=
  (Finset.univ.filter fun p : V × V =>
    (Fintype.equivFin V p.1).1 < (Fintype.equivFin V p.2).1 ∧ G.adj p.1 p.2 = true).toList
/-- Bipartite matrix `vcBipMat G` encoding `Vertex Cover` (`bp_disjoint(vcBipMat G) = |V| + 4·|E| + vc(G)`). -/
noncomputable def vcBipMat {V : Type} [Fintype V] [DecidableEq V] (G : FinGraph V) :
    (V ⊕ (Fin (graphEdges G).length × Fin 5)) → ((V × Bool) ⊕ (Fin (graphEdges G).length × Fin 4)) → Bool
  | .inl v, .inl (v', _) => decide (v = v') | .inr (ei, k), .inl (v, b) => let e := (graphEdges G)[ei]; match k with
      | 0 => decide (v = e.1 ∧ b = false) | 1 => decide (v = e.1 ∧ b = true)
      | 2 => decide (v = e.2 ∧ b = false) | 3 => decide (v = e.2 ∧ b = true) | 4 => false
  | .inr (ei, k), .inr (ei', j) =>
      if ei ≠ ei' then false else
      match k, j with
      | 0, 0 | 0, 1 | 1, 2 | 1, 3 | 2, 0 | 2, 2 | 3, 1 | 3, 3 | 4, _ => true | _, _ => false
  | .inl _, .inr _ => false
private def vcSubMat : Fin 4 → Fin 4 → Bool
  | 0, 0 | 0, 1 | 1, 2 | 1, 3 | 2, 0 | 2, 2 | 3, 1 | 3, 3 => true | _, _ => false
private theorem vcSubMat_rect_le_two (R C : Finset (Fin 4))
    (h : ∀ r ∈ R, ∀ c ∈ C, vcSubMat r c = true) : (R ×ˢ C).card ≤ 2 := by
  rw [Finset.card_product]; by_cases hC0 : C.card = 0; · simp [hC0]
  by_cases hR0 : R.card = 0; · simp [hR0]
  by_cases hC1 : C.card ≤ 1
  · obtain ⟨c, hc⟩ := Finset.card_pos.mp (Nat.pos_of_ne_zero hC0)
    have hR2 : R.card ≤ 2 := le_trans (Finset.card_le_card fun r hr => Finset.mem_filter.mpr
      ⟨Finset.mem_univ _, h r hr c hc⟩)
      ((by decide : ∀ c' : Fin 4, (Finset.univ.filter fun r => vcSubMat r c' = true).card ≤ 2) c)
    exact le_trans (Nat.mul_le_mul hR2 hC1) (by omega)
  · obtain ⟨c₀, hc₀, c₁, hc₁, hne⟩ := Finset.one_lt_card.mp (by omega : 1 < C.card)
    obtain ⟨r₀, hr₀⟩ := Finset.card_pos.mp (Nat.pos_of_ne_zero hR0)
    have hR1 : R.card ≤ 1 := le_trans (Finset.card_le_card fun r hr => Finset.mem_filter.mpr
      ⟨Finset.mem_univ _, h r hr c₀ hc₀, h r hr c₁ hc₁⟩)
      ((by decide : ∀ c₀' c₁' : Fin 4, c₀' ≠ c₁' →
        (Finset.univ.filter fun r => vcSubMat r c₀' = true ∧ vcSubMat r c₁' = true).card ≤ 1) c₀ c₁ hne)
    have hC2 : C.card ≤ 2 := le_trans (Finset.card_le_card fun c hc => Finset.mem_filter.mpr
      ⟨Finset.mem_univ _, h r₀ hr₀ c hc⟩)
      ((by decide : ∀ r' : Fin 4, (Finset.univ.filter fun c => vcSubMat r' c = true).card ≤ 2) r₀)
    exact le_trans (Nat.mul_le_mul hR1 hC2) (by omega)
private def vcEdgeMat54 : Fin 5 → Fin 4 → Bool
  | 0, 0 | 0, 1 | 1, 2 | 1, 3 | 2, 0 | 2, 2 | 3, 1 | 3, 3 | 4, _ => true | _, _ => false
private def vcEdgeRows (inS1 : Bool) (j : Fin 4) (r : Fin 5) : Bool :=
  match inS1, j with
  | true, 0 => r == 0 || r == 4 | true, 1 => r == 1 || r == 4 | true, 2 => r == 2 | true, 3 => r == 3
  | false, 0 => r == 0 | false, 1 => r == 1 | false, 2 => r == 2 || r == 4 | false, 3 => r == 3 || r == 4
private def vcEdgeCols (j c : Fin 4) : Bool :=
  match j with
  | 0 => c == 0 || c == 1 | 1 => c == 2 || c == 3 | 2 => c == 0 || c == 2 | 3 => c == 1 || c == 3
private theorem vcEdge_exists_unique : ∀ (inS1 : Bool) (r : Fin 5) (c : Fin 4), vcEdgeMat54 r c = true →
      ∃ jw : Fin 4, (vcEdgeRows inS1 jw r = true ∧ vcEdgeCols jw c = true) ∧
        ∀ j' : Fin 4, vcEdgeRows inS1 j' r = true → vcEdgeCols j' c = true → j' = jw := by decide
/-- Exact equivalence between `Vertex Cover` on `G` and `Disjoint Biclique Partition` on `vcBipMat G`. -/
theorem vc_iff_hasDisjointBicliquePart {V : Type} [Fintype V] [DecidableEq V] (G : FinGraph V) (k : ℕ) :
    HasVertexCover G k ↔ HasDisjointBicliquePart (vcBipMat G) (Fintype.card V + 4 * (graphEdges G).length + k) := by
  classical
  let E := (graphEdges G).length; let N := Fintype.card V
  let R := V ⊕ (Fin E × Fin 5); let C := (V × Bool) ⊕ (Fin E × Fin 4)
  have hedge_ne : ∀ ei : Fin E, (graphEdges G)[ei].1 ≠ (graphEdges G)[ei].2 := fun ei heq => by
    have hlt := (Finset.mem_filter.mp (Finset.mem_toList.mp (List.getElem_mem ei.isLt))).2.1
    rw [show (graphEdges G)[ei.1].1 = (graphEdges G)[ei.1].2 from heq] at hlt; exact Nat.lt_irrefl _ hlt
  constructor
  · rintro ⟨S, hScard, hScov⟩; have hedge_cov : ∀ ei : Fin E, (graphEdges G)[ei].1 ∈ S ∨ (graphEdges G)[ei].2 ∈ S :=
      fun ei => hScov _ _ (Finset.mem_filter.mp (Finset.mem_toList.mp (List.getElem_mem ei.isLt))).2.2
    let eV : Fin N ≃ V := (Fintype.equivFin V).symm
    let eE : Fin (4 * E) ≃ Fin E × Fin 4 := finProdFinEquiv.symm.trans (Equiv.prodComm (Fin 4) (Fin E))
    let eS : S ≃ Fin S.card := (Fintype.equivFin S).trans (Fin.castOrderIso (Fintype.card_coe S)).toEquiv
    let idxEquiv : (Fin N ⊕ (Fin E × Fin 4)) ⊕ Fin S.card ≃ Fin (N + 4 * E + S.card) :=
      ((Equiv.sumCongr (Equiv.refl _) eE.symm).trans finSumFinEquiv).sumCongr (Equiv.refl _) |>.trans finSumFinEquiv
    let rectA : (Fin N ⊕ (Fin E × Fin 4)) ⊕ Fin S.card → Finset R
      | .inl (.inl iv) => if eV iv ∈ S then Finset.univ.filter fun r => vcBipMat G r (.inl (eV iv, false)) = true
          else {.inl (eV iv)}
      | .inr is => Finset.univ.filter fun r => vcBipMat G r (.inl ((eS.symm is).1, true)) = true
      | .inl (.inr (ei, j)) => if (graphEdges G)[ei].1 ∈ S then match j with
          | 0 => {.inr (ei, 0), .inr (ei, 4)} | 1 => {.inr (ei, 1), .inr (ei, 4)}
          | 2 => {.inr (ei, 2)} | 3 => {.inr (ei, 3)}
        else match j with
          | 0 => {.inr (ei, 0)} | 1 => {.inr (ei, 1)}
          | 2 => {.inr (ei, 2), .inr (ei, 4)} | 3 => {.inr (ei, 3), .inr (ei, 4)}
    let rectB : (Fin N ⊕ (Fin E × Fin 4)) ⊕ Fin S.card → Finset C
      | .inl (.inl iv) => if eV iv ∈ S then {.inl (eV iv, false)} else {.inl (eV iv, false), .inl (eV iv, true)}
      | .inr is => {.inl ((eS.symm is).1, true)}
      | .inl (.inr (ei, j)) => let ed := (graphEdges G)[ei]; if ed.1 ∈ S then match j with
          | 0 => {.inr (ei, 0), .inr (ei, 1)} | 1 => {.inr (ei, 2), .inr (ei, 3)}
          | 2 => if ed.2 ∈ S then {.inr (ei, 0), .inr (ei, 2)} else {.inl (ed.2, false), .inr (ei, 0), .inr (ei, 2)}
          | 3 => if ed.2 ∈ S then {.inr (ei, 1), .inr (ei, 3)} else {.inl (ed.2, true), .inr (ei, 1), .inr (ei, 3)}
        else match j with
          | 0 => {.inl (ed.1, false), .inr (ei, 0), .inr (ei, 1)} | 1 => {.inl (ed.1, true), .inr (ei, 2), .inr (ei, 3)}
          | 2 => {.inr (ei, 0), .inr (ei, 2)} | 3 => {.inr (ei, 1), .inr (ei, 3)}
    let emb : Fin (N + 4 * E + S.card) → Fin (N + 4 * E + k) := fun x => ⟨x.1, by omega⟩
    let A (m : Fin (N + 4 * E + k)) : Finset R :=
      if hm : m.1 < N + 4 * E + S.card then rectA (idxEquiv.symm ⟨m.1, hm⟩) else ∅
    let B (m : Fin (N + 4 * E + k)) : Finset C :=
      if hm : m.1 < N + 4 * E + S.card then rectB (idxEquiv.symm ⟨m.1, hm⟩) else ∅
    refine ⟨A, B, fun m r c hr hc => ?_, fun r c hrc => ?_⟩
    · by_cases hm : m.1 < N + 4 * E + S.card
      · dsimp only [A, B] at hr hc; simp only [hm, ↓reduceDIte] at hr hc
        generalize idxEquiv.symm ⟨m.1, hm⟩ = t at hr hc; rcases t with (iv | ⟨ei, j⟩) | is
        · dsimp only [rectA, rectB] at hr hc; split_ifs at hr hc <;>
            [ (simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton] at hr hc; subst hc;
               exact hr) ;
              (simp only [Finset.mem_singleton, Finset.mem_insert] at hr hc; subst hr
               rcases hc with rfl | rfl <;> simp [vcBipMat]) ]
        · dsimp only [rectA, rectB] at hr hc; split_ifs at hr hc <;> fin_cases j <;> simp only [Finset.mem_insert,
            Finset.mem_singleton] at hr hc <;> rcases hr with rfl | rfl <;> rcases hc with rfl | rfl | rfl <;>
            simp [vcBipMat]
        · simp only [rectA, rectB, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton] at hr hc
          subst hc; exact hr
      · dsimp only [A] at hr; simp [hm] at hr
    · have hrectA_rk : ∀ (ei ei' : Fin E) (rk : Fin 5) (_hrk : rk.1 < 4) (j' : Fin 4),
          .inr (ei, rk) ∈ rectA (.inl (.inr (ei', j'))) → ei' = ei ∧ j'.1 = rk.1 := fun ei ei' rk hrk j' hA => by
        dsimp only [rectA] at hA; split_ifs at hA <;> fin_cases j' <;>
          simp only [Finset.mem_insert, Finset.mem_singleton] at hA <;>
          first | (rcases hA with h | h <;> cases h <;> first | exact ⟨rfl, rfl⟩ | simp at hrk)
                | (cases hA; exact ⟨rfl, rfl⟩)
      have hB_not_edge : ∀ {v : V} {b : Bool} {ei' : Fin E} {j' : Fin 4},
          v ∈ S → .inl (v, b) ∉ rectB (.inl (.inr (ei', j'))) := fun {v b ei' j'} hvS hB => by
        dsimp only [rectB] at hB; split_ifs at hB <;> fin_cases j' <;>
          simp only [Finset.mem_insert, Finset.mem_singleton] at hB <;>
          rcases hB with h | h | h <;> cases h <;> contradiction
      have hrc_of_t : ∃! t, r ∈ rectA t ∧ c ∈ rectB t := by
        have huniq_vb : ∀ v b, vcBipMat G r (.inl (v, b)) = true →
            ∃! t, r ∈ rectA t ∧ .inl (v, b) ∈ rectB t := fun v b hvb => by
          by_cases hv : v ∈ S
          · cases b
            · refine ⟨.inl (.inl (eV.symm v)), ⟨by simp [rectA, hv, hvb], by simp [rectB, hv]⟩, fun t ⟨_, hB⟩ => ?_⟩
              rcases t with (iv' | ⟨ei', j'⟩) | is'
              · dsimp only [rectB] at hB; split_ifs at hB with hv'
                · rw [Finset.mem_singleton] at hB; exact congrArg (fun x => Sum.inl (Sum.inl x))
                    ((eV.symm_apply_eq.mpr (Prod.mk.inj (Sum.inl.inj hB)).1).symm)
                · simp only [Finset.mem_insert, Finset.mem_singleton] at hB
                  rcases hB with hB | hB <;> have hB' := Prod.mk.inj (Sum.inl.inj hB)
                  · exact absurd (hB'.1 ▸ hv) hv'
                  · cases hB'.2
              exacts [absurd hB (hB_not_edge hv), (by simp only [rectB, Finset.mem_singleton] at hB; cases hB)]
            · refine ⟨.inr (eS ⟨v, hv⟩), ⟨by simp [rectA, hvb], by simp [rectB]⟩, fun t ⟨_, hB⟩ => ?_⟩
              rcases t with (iv' | ⟨ei', j'⟩) | is'
              · dsimp only [rectB] at hB; split_ifs at hB with hv'
                · rw [Finset.mem_singleton] at hB; cases (Prod.mk.inj (Sum.inl.inj hB)).2
                · simp only [Finset.mem_insert, Finset.mem_singleton] at hB
                  rcases hB with hB | hB <;> have hB' := Prod.mk.inj (Sum.inl.inj hB)
                  · cases hB'.2
                  · exact absurd (hB'.1 ▸ hv) hv'
              · exact absurd hB (hB_not_edge hv)
              · simp only [rectB, Finset.mem_singleton] at hB
                exact congrArg Sum.inr (eS.symm_apply_eq.mp (Subtype.ext (Prod.mk.inj (Sum.inl.inj hB)).1.symm))
          · have hnot_other : ∀ t (ei : Fin E) (rk : Fin 5), .inr (ei, rk) ∈ rectA t → .inl (v, b) ∈ rectB t →
                ∃ ei' j', t = .inl (.inr (ei', j')) := fun t ei rk hA hB => by
              rcases t with (iv' | ⟨ei', j'⟩) | is'
              · dsimp only [rectB] at hB; split_ifs at hB with hv'
                · rw [Finset.mem_singleton] at hB; exact absurd ((Prod.mk.inj (Sum.inl.inj hB)).1.symm ▸ hv') hv
                · simp [rectA, hv'] at hA
              · exact ⟨ei', j', rfl⟩
              · simp only [rectB, Finset.mem_singleton] at hB
                exact absurd ((Prod.mk.inj (Sum.inl.inj hB)).1.symm ▸ (eS.symm is').2) hv
            rcases r with v' | ⟨ei, rk⟩
            · simp only [vcBipMat, decide_eq_true_eq] at hvb; subst hvb
              refine ⟨.inl (.inl (eV.symm v')),
                ⟨by simp [rectA, hv], by cases b <;> simp [rectB, hv]⟩, fun t ⟨hA, hB⟩ => ?_⟩
              rcases t with (iv' | ⟨ei', j'⟩) | is'
              · dsimp only [rectA] at hA; split_ifs at hA with hv'
                · simp only [rectB, hv', ↓reduceIte, Finset.mem_singleton] at hB
                  exact absurd ((Prod.mk.inj (Sum.inl.inj hB)).1.symm ▸ hv') hv
                · simp only [Finset.mem_singleton] at hA
                  exact congrArg (fun x => Sum.inl (Sum.inl x)) ((eV.symm_apply_eq.mpr (Sum.inl.inj hA)).symm)
              · dsimp only [rectA] at hA; split_ifs at hA <;> fin_cases j' <;> simp at hA
              · simp only [rectB, Finset.mem_singleton] at hB
                exact absurd ((Prod.mk.inj (Sum.inl.inj hB)).1.symm ▸ (eS.symm is').2) hv
            · have hed : (graphEdges G)[ei].1 = v ∧ rk = (if b then 1 else 0) ∨
                  (graphEdges G)[ei].2 = v ∧ rk = (if b then 3 else 2) := by
                fin_cases rk <;> cases b <;> simp [vcBipMat] at hvb <;>
                  [left; left; right; right] <;> exact ⟨hvb.symm, rfl⟩
              have hunq : ∀ (j₀ : Fin 4) (rk' : Fin 5) (hrk : rk'.1 < 4), (j₀.1 = rk'.1) →
                  (.inr (ei, rk') ∈ rectA (.inl (.inr (ei, j₀))) ∧ .inl (v, b) ∈ rectB (.inl (.inr (ei, j₀)))) →
                  ∃! t, .inr (ei, rk') ∈ rectA t ∧ .inl (v, b) ∈ rectB t := fun j₀ rk' hrk hj₀ hmem =>
                ⟨.inl (.inr (ei, j₀)), hmem, fun t ⟨hA, hB⟩ => by
                  obtain ⟨ei', j', rfl⟩ := hnot_other t ei rk' hA hB
                  obtain ⟨hei_eq, hj⟩ := hrectA_rk ei ei' rk' hrk j' hA
                  exact congrArg (fun x => Sum.inl (Sum.inr x)) (Prod.ext hei_eq (Fin.ext (hj.trans hj₀.symm)))⟩
              rcases hed with ⟨hev, rfl⟩ | ⟨hev, rfl⟩
              · have hv1 : (graphEdges G)[ei].1 ∉ S := hev ▸ hv
                refine hunq (if b then 1 else 0) _ (by cases b <;> decide) (by cases b <;> rfl)
                  ⟨by cases b <;> dsimp only [rectA] <;> split_ifs <;> simp,
                    by cases b <;> simp only [Bool.false_eq_true, ↓reduceIte, rectB] <;>
                        split_ifs with hS <;> first | exact absurd hS hv1 | (rw [hev]; simp)⟩
              · have hv2 : (graphEdges G)[ei].2 ∉ S := hev ▸ hv
                have hu1 : (graphEdges G)[ei].1 ∈ S := (hedge_cov ei).resolve_right hv2
                refine hunq (if b then 3 else 2) _ (by cases b <;> decide) (by cases b <;> rfl)
                  ⟨by cases b <;> dsimp only [rectA] <;> split_ifs <;> simp,
                    by cases b <;> simp only [Bool.false_eq_true, ↓reduceIte, rectB] <;>
                        (by_cases hS1 : (graphEdges G)[ei].1 ∈ S <;>
                        [(simp only [hS1, ↓reduceIte]; split_ifs with hS2 <;>
                          [exact absurd hS2 hv2; (rw [hev]; simp)]); exact absurd hu1 hS1])⟩
        rcases c with ⟨v, b⟩ | ⟨ei, cj⟩
        · exact huniq_vb v b hrc
        · rcases r with _ | ⟨ei', rk⟩; · simp [vcBipMat] at hrc
          · have hee : ei' = ei := by
              by_contra hne; have : vcBipMat G (.inr (ei', rk)) (.inr (ei, cj)) = false := by simp [vcBipMat, hne]
              rw [this] at hrc; cases hrc
            subst hee
            have hrow2 : ∀ (x : Fin E) (r' a b : Fin 5), (.inr (x, r') : R) ∈
                ({.inr (x, a), .inr (x, b)} : Finset R) ↔ (r' == a || r' == b) = true := fun _ _ _ _ => by
              simp [beq_iff_eq]
            have hrow1 : ∀ (x : Fin E) (r' a : Fin 5), (.inr (x, r') : R) ∈ ({.inr (x, a)} : Finset R) ↔
                (r' == a) = true := fun _ _ _ => by simp [beq_iff_eq]
            have hrow_iff : ∀ (j' : Fin 4) (r' : Fin 5), .inr (ei', r') ∈ rectA (.inl (.inr (ei', j'))) ↔
                vcEdgeRows (decide ((graphEdges G)[ei'].1 ∈ S)) j' r' = true := fun j' r' => by
              dsimp only [rectA]; by_cases hS1 : (graphEdges G)[ei'].1 ∈ S <;>
                simp only [hS1, ↓reduceIte, decide_true, decide_false] <;> fin_cases j' <;>
                first | (rw [hrow2]; rfl) | (rw [hrow1]; rfl)
            have hcol2 : ∀ (x : Fin E) (a b c' : Fin 4), (.inr (x, c') : C) ∈
                ({.inr (x, a), .inr (x, b)} : Finset C) ↔ (c' == a || c' == b) = true := fun _ _ _ _ => by
              simp [beq_iff_eq]
            have hcol3 : ∀ (v : V) (vb : Bool) (x : Fin E) (a b c' : Fin 4), (.inr (x, c') : C) ∈
                ({.inl (v, vb), .inr (x, a), .inr (x, b)} : Finset C) ↔ (c' == a || c' == b) = true :=
              fun _ _ _ _ _ _ => by simp [beq_iff_eq]
            have hcol_iff : ∀ (j' c' : Fin 4),
                .inr (ei', c') ∈ rectB (.inl (.inr (ei', j'))) ↔ vcEdgeCols j' c' = true := fun j' c' => by
              dsimp only [rectB]; fin_cases j' <;> split_ifs <;> first | (rw [hcol2]; rfl) | (rw [hcol3]; rfl)
            have hmat54 : vcEdgeMat54 rk cj = true := by
              have hmeq : vcBipMat G (.inr (ei', rk)) (.inr (ei', cj)) = vcEdgeMat54 rk cj := by
                fin_cases rk <;> fin_cases cj <;> simp [vcBipMat, vcEdgeMat54]
              exact hmeq ▸ hrc
            obtain ⟨jw, ⟨hjwA, hjwB⟩, hjw_uniq⟩ :=
              vcEdge_exists_unique (decide ((graphEdges G)[ei'].1 ∈ S)) rk cj hmat54
            refine ⟨.inl (.inr (ei', jw)), ⟨(hrow_iff jw rk).mpr hjwA, (hcol_iff jw cj).mpr hjwB⟩, ?_⟩
            rintro ((iv' | ⟨ei'', j'⟩) | is') ⟨hA, hB⟩
            · dsimp only [rectB] at hB; split_ifs at hB <;> simp at hB
            · have hei : ei'' = ei' := by
                dsimp only [rectA] at hA; split_ifs at hA <;> fin_cases j' <;>
                  simp only [Finset.mem_insert, Finset.mem_singleton] at hA <;>
                  first | (rcases hA with h | h <;> cases h <;> rfl) | (cases hA; rfl)
              rw [hei] at hA hB; have hj' := hjw_uniq j' ((hrow_iff j' rk).mp hA) ((hcol_iff j' cj).mp hB)
              exact congrArg (fun x => Sum.inl (Sum.inr x)) (Prod.ext hei hj')
            · dsimp only [rectB] at hB; simp at hB
      obtain ⟨t, ⟨hAt, hBt⟩, huniq⟩ := hrc_of_t
      have heq_t : idxEquiv.symm ⟨(idxEquiv t).1, (idxEquiv t).isLt⟩ = t := by
        rw [show (⟨(idxEquiv t).1, (idxEquiv t).isLt⟩ : Fin _) = idxEquiv t from Fin.ext rfl, idxEquiv.symm_apply_apply]
      refine ⟨emb (idxEquiv t), ⟨by simpa [A, emb, (idxEquiv t).isLt, heq_t] using hAt,
        by simpa [B, emb, (idxEquiv t).isLt, heq_t] using hBt⟩, fun m ⟨hmA, hmB⟩ => by
        by_cases hm : m.1 < N + 4 * E + S.card
        · dsimp only [A, B] at hmA hmB; simp only [hm, ↓reduceDIte] at hmA hmB
          ext; simpa [emb] using congrArg (fun u => (idxEquiv u).1) (huniq _ ⟨hmA, hmB⟩)
        · dsimp only [A] at hmA; simp [hm] at hmA⟩
  · rintro ⟨A, B, hrect, hcov⟩; let K := N + 4 * E + k
    let IV (v : V) : Finset (Fin K) := Finset.univ.filter fun i =>
      (A i).Nonempty ∧ (B i).Nonempty ∧ ∀ c ∈ B i, c = .inl (v, false) ∨ c = .inl (v, true)
    let IE (ei : Fin E) : Finset (Fin K) := Finset.univ.filter fun i => (A i).Nonempty ∧ ∃ j : Fin 4, .inr (ei, j) ∈ B i
    have hIV_disj : ∀ v₁ v₂, v₁ ≠ v₂ → Disjoint (IV v₁) (IV v₂) := fun _ _ hne =>
      Finset.disjoint_left.mpr fun _ h1 h2 => by
        simp only [IV, Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2; obtain ⟨c, hc⟩ := h1.2.1
        rcases h1.2.2 c hc with rfl | rfl <;> rcases h2.2.2 _ hc with h | h <;> cases h <;> exact hne rfl
    have hIE_disj : ∀ ei₁ ei₂, ei₁ ≠ ei₂ → Disjoint (IE ei₁) (IE ei₂) := fun _ _ hne =>
      Finset.disjoint_left.mpr fun i h1 h2 => by
      simp only [IE, Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2; obtain ⟨r, hr⟩ := h1.1
      obtain ⟨_, hj₁⟩ := h1.2; obtain ⟨_, hj₂⟩ := h2.2; have p1 := hrect i r _ hr hj₁; have p2 := hrect i r _ hr hj₂
      rcases r with _ | ⟨ei, _⟩; · simp [vcBipMat] at p1
      · exact hne ((by by_contra hn; simp [vcBipMat, hn] at p1 : ei = _).symm.trans
          (by by_contra hn; simp [vcBipMat, hn] at p2 : ei = _))
    have hIVE_disj : ∀ v ei, Disjoint (IV v) (IE ei) := fun _ _ => Finset.disjoint_left.mpr fun _ h1 h2 => by
      simp only [IV, IE, Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
      obtain ⟨_, hj⟩ := h2.2; rcases h1.2.2 _ hj with h | h <;> cases h
    have hIV_of_v_mem : ∀ v b' i', .inl v ∈ A i' → .inl (v, b') ∈ B i' → i' ∈ IV v := fun v b' i' hA' hB' =>
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨_, hA'⟩, ⟨_, hB'⟩, fun c hc => by
        have hm := hrect i' _ _ hA' hc; rcases c with ⟨_, b''⟩ | ⟨_, _⟩
        · simp only [vcBipMat, decide_eq_true_eq] at hm; subst hm; cases b'' <;> simp
        · simp [vcBipMat] at hm⟩
    have hIV_ge1 : ∀ v, 1 ≤ (IV v).card := fun v => by
      obtain ⟨i, ⟨hAi, hBi⟩, _⟩ := hcov (.inl v) (.inl (v, false)) (by simp [vcBipMat])
      exact Finset.card_pos.mpr ⟨i, hIV_of_v_mem v false i hAi hBi⟩
    have hIE_ge4 : ∀ ei : Fin E, 4 ≤ (IE ei).card := fun ei => by
      have hvc_sub : ∀ (r c : Fin 4), vcBipMat G (.inr (ei, r.castSucc)) (.inr (ei, c)) = vcSubMat r c :=
        fun r c => by fin_cases r <;> fin_cases c <;> simp [vcBipMat, vcSubMat]
      let S8 : Finset (Fin 4 × Fin 4) := Finset.univ.filter fun p => vcSubMat p.1 p.2 = true
      have hS8_sub : S8 ⊆ (IE ei).biUnion fun i =>
          S8.filter fun p => .inr (ei, p.1.castSucc) ∈ A i ∧ .inr (ei, p.2) ∈ B i := fun p hp => by
        obtain ⟨i, ⟨hA, hB⟩, _⟩ := hcov _ _ (hvc_sub p.1 p.2 ▸ (Finset.mem_filter.mp hp).2)
        exact Finset.mem_biUnion.mpr
          ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨_, hA⟩, ⟨p.2, hB⟩⟩, Finset.mem_filter.mpr ⟨hp, hA, hB⟩⟩
      have hle2 : ∀ i ∈ IE ei,
          (S8.filter fun p => .inr (ei, p.1.castSucc) ∈ A i ∧ .inr (ei, p.2) ∈ B i).card ≤ 2 := fun i _ =>
        (Finset.card_le_card fun p hp => Finset.mem_product.mpr
          ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hp).2.1⟩,
           Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hp).2.2⟩⟩).trans
          (vcSubMat_rect_le_two _ _ fun r hr c hc => by
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hr hc
            rw [← hvc_sub r c]; exact hrect i _ _ hr hc)
      have h8 := (by decide : 8 ≤ S8.card).trans ((Finset.card_le_card hS8_sub).trans Finset.card_biUnion_le)
      have hsum2 := (Finset.sum_le_sum hle2).trans_eq (by simp [Nat.mul_comm] : (∑ _ ∈ IE ei, 2) = 2 * (IE ei).card)
      omega
    let S : Finset V := Finset.univ.filter fun v => 2 ≤ (IV v).card
    have hIE_ge5 : ∀ ei : Fin E, (graphEdges G)[ei].1 ∉ S → (graphEdges G)[ei].2 ∉ S → 5 ≤ (IE ei).card := by
      intro ei hu hw; let u := (graphEdges G)[ei].1; let w := (graphEdges G)[ei].2; have huw : u ≠ w := hedge_ne ei
      have h_in_IE : ∀ (rk : Fin 5) (v : V) (b : Bool), v ∉ S → vcBipMat G (.inr (ei, rk)) (.inl (v, b)) = true →
          ∀ i, .inr (ei, rk) ∈ A i → .inl (v, b) ∈ B i → i ∈ IE ei := fun rk v b hv hmat i hAi hBi => by
        by_contra hnot; have hno_edge : ∀ j : Fin 4, .inr (ei, j) ∉ B i := fun j hj =>
          hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨_, hAi⟩, j, hj⟩)
        have hiV : i ∈ IV v := Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨_, hAi⟩, ⟨_, hBi⟩, fun c hc => by
          have hm := hrect i _ _ hAi hc; rcases c with ⟨v', b'⟩ | ⟨ei', j'⟩
          · fin_cases rk <;> cases b <;> cases b' <;> simp [vcBipMat] at hmat hm <;>
              [left; right; left; right] <;> simp [← hmat, hm]
          · have hee : ei' = ei := by
              by_contra hn; simp only [vcBipMat] at hm; split_ifs at hm with h; exact h fun heq => hn heq.symm
            exact absurd hc (hee ▸ hno_edge j')⟩
        obtain ⟨iu0, ⟨hAu0, hBu0⟩, _⟩ := hcov (.inl v) (.inl (v, false)) (by simp [vcBipMat])
        obtain ⟨iu1, ⟨hAu1, hBu1⟩, _⟩ := hcov (.inl v) (.inl (v, true)) (by simp [vcBipMat])
        have hle1 : (IV v).card ≤ 1 := by simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hv; omega
        have hfalse := hrect i (.inr (ei, rk)) (.inl (v, false)) hAi
          (Finset.card_le_one.mp hle1 i hiV iu0 (hIV_of_v_mem v false iu0 hAu0 hBu0) ▸ hBu0)
        have htrue := hrect i (.inr (ei, rk)) (.inl (v, true)) hAi
          (Finset.card_le_one.mp hle1 i hiV iu1 (hIV_of_v_mem v true iu1 hAu1 hBu1) ▸ hBu1)
        fin_cases rk <;> simp [vcBipMat] at hfalse htrue
      let r5 : Fin 5 → R := ![.inr (ei, 0), .inr (ei, 1), .inr (ei, 2), .inr (ei, 3), .inr (ei, 4)]
      let c5 : Fin 5 → C := ![.inl (u, false), .inl (u, true), .inl (w, false), .inl (w, true), .inr (ei, 0)]
      have hm5 : ∀ a : Fin 5, vcBipMat G (r5 a) (c5 a) = true := fun a => by
        fin_cases a <;> simp [r5, c5, vcBipMat, u, w]
      let i5 : Fin 5 → Fin K := fun a => (hcov (r5 a) (c5 a) (hm5 a)).choose
      have hi5_mem : ∀ a : Fin 5, r5 a ∈ A (i5 a) ∧ c5 a ∈ B (i5 a) := fun a => (hcov _ _ (hm5 a)).choose_spec.1
      have hnot_both : ∀ a b : Fin 5, a ≠ b →
          vcBipMat G (r5 a) (c5 b) = false ∨ vcBipMat G (r5 b) (c5 a) = false := fun a b hne => by
        fin_cases a <;> fin_cases b <;> first
          | exact absurd rfl hne
          | (left; simp [r5, c5, vcBipMat, u, w] <;> (first | exact huw | exact huw.symm))
          | (right; simp [r5, c5, vcBipMat, u, w])
      have hinj5 : Function.Injective i5 := fun a b hab => by
        by_contra hne; rcases hnot_both a b hne with hfa | hfb <;>
          [have heq := hrect (i5 b) (r5 a) (c5 b) (hab ▸ (hi5_mem a).1) (hi5_mem b).2;
           have heq := hrect (i5 a) (r5 b) (c5 a) (hab.symm ▸ (hi5_mem b).1) (hi5_mem a).2] <;>
          cases (by first | exact hfa.symm.trans heq | exact hfb.symm.trans heq : false = true)
      have hsub5 : Finset.univ.image i5 ⊆ IE ei := Finset.image_subset_iff.mpr fun a _ => by
        rcases hi5_mem a with ⟨hA, hB⟩; fin_cases a
        · exact h_in_IE 0 u false hu (by simp [vcBipMat, u]) _ hA hB
        · exact h_in_IE 1 u true hu (by simp [vcBipMat, u]) _ hA hB
        · exact h_in_IE 2 w false hw (by simp [vcBipMat, w]) _ hA hB
        · exact h_in_IE 3 w true hw (by simp [vcBipMat, w]) _ hA hB
        · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨_, hA⟩, 0, hB⟩
      simpa [Finset.card_image_of_injective Finset.univ hinj5] using Finset.card_le_card hsub5
    let uncovE : Finset (Fin E) := Finset.univ.filter fun ei => (graphEdges G)[ei].1 ∉ S ∧ (graphEdges G)[ei].2 ∉ S
    let cov : Finset V := S ∪ uncovE.image fun ei => (graphEdges G)[ei].1; refine ⟨cov, ?_, ?_⟩
    · have hD : Disjoint (Finset.univ.biUnion IV) (Finset.univ.biUnion IE) := Finset.disjoint_left.mpr fun i h1 h2 => by
        obtain ⟨v, _, hv⟩ := Finset.mem_biUnion.mp h1; obtain ⟨ei, _, hei⟩ := Finset.mem_biUnion.mp h2
        exact Finset.disjoint_left.mp (hIVE_disj v ei) hv hei
      have htot : (∑ v : V, (IV v).card) + (∑ ei : Fin E, (IE ei).card) ≤ K := by
        rw [← Finset.card_biUnion fun v₁ _ v₂ _ h => hIV_disj v₁ v₂ h,
          ← Finset.card_biUnion fun e₁ _ e₂ _ h => hIE_disj e₁ e₂ h, ← Finset.card_union_of_disjoint hD]
        exact (Finset.card_le_card (Finset.subset_univ _)).trans (by simp [K])
      have hV_lb : N + S.card ≤ ∑ v : V, (IV v).card := le_of_eq_of_le (by
          rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_one,
            Finset.sum_boole, Finset.filter_mem_eq_inter, Finset.univ_inter]; rfl :
          N + S.card = ∑ v : V, (1 + if v ∈ S then 1 else 0)) (Finset.sum_le_sum fun v _ => by
          by_cases hv : v ∈ S <;> [ (simp only [hv, ↓reduceIte]; exact (Finset.mem_filter.mp hv).2);
            (simp only [hv, ↓reduceIte, add_zero]; exact hIV_ge1 v) ])
      have hE_lb : 4 * E + uncovE.card ≤ ∑ ei : Fin E, (IE ei).card := le_of_eq_of_le (by
          rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul,
            Finset.sum_boole, Finset.filter_mem_eq_inter, Finset.univ_inter, Nat.mul_comm]; rfl :
          4 * E + uncovE.card = ∑ ei : Fin E, (4 + if ei ∈ uncovE then 1 else 0)) (Finset.sum_le_sum fun ei _ => by
          by_cases hei : ei ∈ uncovE
          · simp only [hei, ↓reduceIte]; exact hIE_ge5 ei (Finset.mem_filter.mp hei).2.1 (Finset.mem_filter.mp hei).2.2
          · simp only [hei, ↓reduceIte, add_zero]; exact hIE_ge4 ei)
      have hcov_card : cov.card ≤ S.card + uncovE.card :=
        (Finset.card_union_le _ _).trans (Nat.add_le_add_left Finset.card_image_le _)
      omega
    · intro u v huv; have hne : u ≠ v := fun h => by subst h; rw [G.loopless] at huv; cases huv
      have hlt_or : (u, v) ∈ graphEdges G ∨ (v, u) ∈ graphEdges G := by
        rcases Nat.lt_or_gt_of_ne fun h => hne ((Fintype.equivFin V).injective (Fin.ext h)) with h | h <;>
          [left; right] <;>
          exact Finset.mem_toList.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h, by simp [huv, G.symm]⟩)
      have hcov_pair : ∀ a b, (a, b) ∈ graphEdges G → a ∈ cov ∨ b ∈ cov := fun a b hm => by
        obtain ⟨ei, hei, heq⟩ := List.mem_iff_getElem.mp hm
        by_cases h1 : a ∈ S; · exact Or.inl (Finset.mem_union_left _ h1)
        · by_cases h2 : b ∈ S; · exact Or.inr (Finset.mem_union_left _ h2)
          · exact Or.inl (Finset.mem_union_right S (Finset.mem_image.mpr ⟨⟨ei, hei⟩, Finset.mem_filter.mpr
              ⟨Finset.mem_univ _, (congrArg Prod.fst heq).symm ▸ h1, (congrArg Prod.snd heq).symm ▸ h2⟩,
              congrArg Prod.fst heq⟩))
      rcases hlt_or with hm | hm <;> [exact hcov_pair u v hm; exact (hcov_pair v u hm).symm]
/-- Alphabet of the length-2 bipartite-matrix language `L_M = { [.inl r, .inr c] | M r c = true }`. -/
abbrev BipMatAlph (R C : Type) : Type := R ⊕ C
/-- Polynomial-size DFA `bipartiteMatrixDFA M` accepting `{ [.inl r, .inr c] | M r c = true }`. -/
def bipartiteMatrixDFA {R C : Type} [DecidableEq R] (M : R → C → Bool) : FinDFA (R ⊕ C) (Option (Unit ⊕ R ⊕ Unit)) :=
  { start := some (.inl ()), accept := fun q => decide (q = some (.inr (.inr ()))), step := fun q a => match q, a with
      | some (.inl ()), .inl r => some (.inr (.inl r))
      | some (.inr (.inl r)), .inr c => if M r c then some (.inr (.inr ())) else none | _, _ => none }
/-- Exact accepted language of `bipartiteMatrixDFA M`. -/
theorem bipartiteMatrixDFA_accepts_iff {R C : Type} [DecidableEq R] (M : R → C → Bool) (w : List (R ⊕ C)) :
    w ∈ (bipartiteMatrixDFA M).accepts ↔ ∃ r c, M r c = true ∧ w = [.inl r, .inr c] := by
  have heval_none : ∀ u, (bipartiteMatrixDFA M).evalFrom none u = none := fun u => by
    induction u with | nil => rfl | cons _ _ ih => rw [finDFA_evalFrom_cons]; exact ih
  rw [finDFA_mem_accepts_iff]; rcases w with _ | ⟨a, _ | ⟨b, _ | ⟨c', w'⟩⟩⟩
  · simp [finDFA_eval_eq, finDFA_evalFrom_nil, bipartiteMatrixDFA]
  · cases a <;> simp [finDFA_eval_eq, finDFA_evalFrom_cons, finDFA_evalFrom_nil, bipartiteMatrixDFA]
  · cases a <;> [cases b; simp [finDFA_eval_eq, finDFA_evalFrom_cons, finDFA_evalFrom_nil, bipartiteMatrixDFA]]
    · simp [finDFA_eval_eq, finDFA_evalFrom_cons, finDFA_evalFrom_nil, bipartiteMatrixDFA]
    · simp only [finDFA_eval_eq, finDFA_evalFrom_cons, finDFA_evalFrom_nil, bipartiteMatrixDFA, decide_eq_true_eq]
      exact ⟨fun h => by split_ifs at h with hm; exact ⟨_, _, hm, rfl⟩,
        fun ⟨_, _, hm, heq⟩ => by cases heq; simp [hm]⟩
  · have hstep_none : ∀ x : R ⊕ C, (bipartiteMatrixDFA M).step none x = none := fun _ => rfl
    simp only [finDFA_eval_eq, finDFA_evalFrom_cons]; cases a with
    | inr a' => rw [show (bipartiteMatrixDFA M).step (bipartiteMatrixDFA M).start (Sum.inr a') = none from rfl,
        hstep_none, hstep_none, heval_none]; simp [bipartiteMatrixDFA]
    | inl r => cases b with
      | inl b' => rw [show (bipartiteMatrixDFA M).step
            ((bipartiteMatrixDFA M).step (bipartiteMatrixDFA M).start (.inl r)) (.inl b') = none from rfl,
          hstep_none, heval_none]; simp [bipartiteMatrixDFA]
      | inr c =>
          have hst : (bipartiteMatrixDFA M).step (if M r c then some (.inr (.inr ())) else none) c' = none := by
            split_ifs <;> rfl
          change decide ((bipartiteMatrixDFA M).evalFrom ((bipartiteMatrixDFA M).step
              (if M r c then some (.inr (.inr ())) else none) c') w' = some (.inr (.inr ()))) = true ↔ _
          rw [hst, heval_none]; simp
/-- **Malcher '04 Normal-Set-Basis Bridge:** for nonempty `M`, `HasDisjointBicliquePart M K ↔ usc L_M ≤ K + 2`. -/
theorem usc_bipartiteMatrixDFA_iff {R C : Type} [Fintype R] [Fintype C] [DecidableEq R]
    (M : R → C → Bool) (hne : ∃ r₀ c₀, M r₀ c₀ = true) (K : ℕ) :
    HasDisjointBicliquePart M K ↔ usc (bipartiteMatrixDFA M).accepts ≤ K + 2 := by
  classical
  constructor
  · rintro ⟨A, B, hrect, hcov⟩; let U : FinNFA (R ⊕ C) (Unit ⊕ Fin K ⊕ Unit) :=
      { start := {.inl ()}, accept := {.inr (.inr ())}
        step q a := match q, a with
          | .inl (), .inl r => (Finset.univ.filter fun i => r ∈ A i).image (fun i => .inr (.inl i))
          | .inr (.inl i), .inr c => if c ∈ B i then {.inr (.inr ())} else ∅ | _, _ => ∅ }
    have hcnt : ∀ w, nfaRunCount U w = ∑ i : Fin K, match w with
          | [.inl r, .inr c] => if r ∈ A i ∧ c ∈ B i then 1 else 0 | _ => 0 := fun w => by
      unfold nfaRunCount; rw [show U.start = {.inl ()} from rfl, Finset.sum_singleton]
      have hstU : ∀ r : R, U.step (.inl ()) (.inl r) =
          (Finset.univ.filter fun i => r ∈ A i).image (fun i => .inr (.inl i)) := fun _ => rfl
      rcases w with _ | ⟨a, _ | ⟨b, _ | ⟨c', w'⟩⟩⟩
      · simp [nfaRunCountFrom, U]
      · cases a with | inr _ => simp [nfaRunCountFrom, U] | inl r =>
          rw [nfaRunCountFrom, hstU, Finset.sum_image (by intro _ _ _ _ h; cases h; rfl)]; simp [nfaRunCountFrom, U]
      · cases a with | inr _ => simp [nfaRunCountFrom, U] | inl r => cases b with
          | inl _ => simp [nfaRunCountFrom, U]
          | inr c =>
              rw [nfaRunCountFrom, hstU, Finset.sum_image (by intro _ _ _ _ h; cases h; rfl)]
              have hrow : ∀ i : Fin K, nfaRunCountFrom U (.inr (.inl i)) [.inr c] = if c ∈ B i then 1 else 0 :=
                fun i => by rw [nfaRunCountFrom]; dsimp only [U]; split_ifs <;> simp [nfaRunCountFrom]
              simp_rw [hrow]; rw [Finset.sum_filter]
              exact Finset.sum_congr rfl fun i _ => by by_cases r ∈ A i <;> by_cases c ∈ B i <;> simp [*]
      · simp; cases a with | inr _ => simp [nfaRunCountFrom, U] | inl r =>
          rw [nfaRunCountFrom]; apply Finset.sum_eq_zero; intro q' hq'; obtain ⟨_, _, rfl⟩ := Finset.mem_image.mp hq'
          cases b with | inl _ => simp [nfaRunCountFrom, U] | inr c =>
            rw [nfaRunCountFrom]; dsimp only [U]; split_ifs <;> simp [nfaRunCountFrom]
    have hz : ∀ r c, M r c ≠ true → (∑ i : Fin K, if r ∈ A i ∧ c ∈ B i then 1 else 0) = 0 := fun r c hm =>
      Finset.sum_eq_zero fun i _ => by
        simp only [ite_eq_right_iff]; exact fun ⟨hr, hc⟩ => absurd (hrect i r c hr hc) hm
    have hu : IsUnambiguousNFA U := fun w => by
      rw [hcnt w]; rcases w with _ | ⟨a, _ | ⟨b, _ | ⟨c', w'⟩⟩⟩ <;> try simp
      cases a with | inr _ => simp | inl r => cases b with | inl _ => simp | inr c =>
        by_cases hm : M r c = true
        · obtain ⟨i₀, hi₀, huniq⟩ := hcov r c hm
          rw [Finset.sum_eq_single i₀
            (fun i _ hne => by simp only [ite_eq_right_iff]; exact fun hc => absurd (huniq i hc) hne)
            (fun h => absurd (Finset.mem_univ _) h)]; simp [hi₀]
        · rw [hz r c hm]; omega
    have hacc : U.accepts = (bipartiteMatrixDFA M).accepts := by
      ext w; rw [← nfaRunCount_pos_iff_mem_accepts, bipartiteMatrixDFA_accepts_iff, hcnt w]
      rcases w with _ | ⟨a, _ | ⟨b, _ | ⟨c', w'⟩⟩⟩ <;> try simp
      cases a with | inr _ => simp | inl r => cases b with | inl _ => simp | inr c =>
        dsimp only; refine ⟨fun _ => ?_, fun ⟨_, _, hm, hr, hc⟩ => ?_⟩
        · by_contra hno; have h0 := hz r c fun h => hno ⟨r, c, h, rfl, rfl⟩; omega
        · cases hr; cases hc; obtain ⟨i₀, hi₀, _⟩ := hcov r c hm; exact (by simp [hi₀] : 1 ≤ _).trans
            (Finset.single_le_sum (f := fun i => if r ∈ A i ∧ c ∈ B i then 1 else 0) (fun _ _ => Nat.zero_le _)
              (Finset.mem_univ i₀))
    exact le_trans (usc_le_of_finNFA U hacc hu) (by simp [Fintype.card_sum, Fintype.card_fin]; omega)
  · intro husc; obtain ⟨r₀, c₀, hr₀c₀⟩ := hne
    have hne_set : { m : ℕ | ∃ (τ : Type) (_ : Fintype τ) (_ : DecidableEq τ) (N : FinNFA (R ⊕ C) τ),
        N.accepts = (bipartiteMatrixDFA M).accepts ∧ IsUnambiguousNFA N ∧ Fintype.card τ = m }.Nonempty :=
      ⟨Fintype.card (Option (Unit ⊕ R ⊕ Unit)), Option (Unit ⊕ R ⊕ Unit), inferInstance, inferInstance,
        (bipartiteMatrixDFA M).toFinNFA, (bipartiteMatrixDFA M).toFinNFA_accepts, finDFA_isUnambiguousNFA _, rfl⟩
    obtain ⟨τ, _, _, N, hN, hu, hcard⟩ := Nat.sInf_mem hne_set
    have hcard_le : Fintype.card τ ≤ K + 2 := by rw [hcard]; exact husc
    have hlen_acc : ∀ s qf, s ∈ N.start → qf ∈ N.accept → ∀ w, qf ∈ N.evalFrom {s} w → w.length = 2 := fun s qf hs
        hqf w hw => by
      obtain ⟨r, c, _, rfl⟩ := (bipartiteMatrixDFA_accepts_iff M w).mp (hN ▸ (FinNFA.mem_accepts_iff _ _).mpr
        ⟨s, hs, qf, hqf, hw⟩); rfl
    let S1 : Finset τ := Finset.univ.filter fun q =>
      (∃ r : R, q ∈ N.stepSet N.start (.inl r)) ∧ (∃ c : C, (N.step q (.inr c) ∩ N.accept).Nonempty)
    have hdisj_sa : Disjoint N.start N.accept := Finset.disjoint_left.mpr fun q hs ha =>
      absurd (hlen_acc q q hs ha [] (Finset.mem_singleton_self _)) (by simp)
    have hdisj_s1s : Disjoint S1 N.start := Finset.disjoint_left.mpr fun q hs1 hst => by
      obtain ⟨_, c, qf, hqf⟩ := (Finset.mem_filter.mp hs1).2; rw [Finset.mem_inter] at hqf
      exact absurd (hlen_acc q qf hst hqf.2 [.inr c] (by simpa [FinNFA.evalFrom, FinNFA.stepSet] using hqf.1)) (by simp)
    have hdisj_s1a : Disjoint S1 N.accept := Finset.disjoint_left.mpr fun q hs1 ha => by
      obtain ⟨⟨r, hr⟩, _⟩ := (Finset.mem_filter.mp hs1).2; obtain ⟨s, hs, hsq⟩ := Finset.mem_biUnion.mp hr
      exact absurd (hlen_acc s q hs ha [.inl r] (by simpa [FinNFA.evalFrom, FinNFA.stepSet] using hsq)) (by simp)
    obtain ⟨s₀, hs₀, qf₀, hqf₀, _⟩ :=
      (FinNFA.mem_accepts_iff _ _).mp (hN ▸ (bipartiteMatrixDFA_accepts_iff M _).mpr ⟨r₀, c₀, hr₀c₀, rfl⟩)
    have hS1_card : S1.card ≤ K := by
      have h1 : 1 ≤ N.start.card := Finset.card_pos.mpr ⟨s₀, hs₀⟩
      have h2 : 1 ≤ N.accept.card := Finset.card_pos.mpr ⟨qf₀, hqf₀⟩
      have hu1 := (Finset.card_le_card (Finset.subset_univ (S1 ∪ (N.start ∪ N.accept)))).trans
        (by simp : _ ≤ Fintype.card τ)
      rw [Finset.card_union_of_disjoint (Finset.disjoint_union_right.mpr ⟨hdisj_s1s, hdisj_s1a⟩),
        Finset.card_union_of_disjoint hdisj_sa] at hu1; omega
    let eS : S1 ≃ Fin S1.card := (Fintype.equivFin S1).trans (Fin.castOrderIso (Fintype.card_coe S1)).toEquiv
    let A (i : Fin K) : Finset R := if hi : i.1 < S1.card then
      Finset.univ.filter fun r => (eS.symm ⟨i.1, hi⟩).1 ∈ N.stepSet N.start (.inl r) else ∅
    let B (i : Fin K) : Finset C := if hi : i.1 < S1.card then
      Finset.univ.filter fun c => (N.step (eS.symm ⟨i.1, hi⟩).1 (.inr c) ∩ N.accept).Nonempty else ∅
    have hsplit : ∀ r c, nfaRunCount N [.inl r, .inr c] = ∑ q : τ,
        (∑ s ∈ N.start, if q ∈ N.step s (.inl r) then 1 else 0) * (N.step q (.inr c) ∩ N.accept).card := fun r c => by
      unfold nfaRunCount; have h1 : ∀ s,
          nfaRunCountFrom N s [.inl r, .inr c] = ∑ q ∈ N.step s (.inl r), (N.step q (.inr c) ∩ N.accept).card :=
        fun s => by
          rw [nfaRunCountFrom]; refine Finset.sum_congr rfl fun q _ => ?_
          rw [nfaRunCountFrom]; simp_rw [nfaRunCountFrom]
          rw [Finset.sum_boole, Finset.filter_mem_eq_inter, Nat.cast_id]
      have h2 : ∀ s, (∑ q ∈ N.step s (.inl r), (N.step q (.inr c) ∩ N.accept).card) =
          ∑ q : τ, (if q ∈ N.step s (.inl r) then 1 else 0) * (N.step q (.inr c) ∩ N.accept).card := fun s => by
        symm; simp_rw [ite_mul, one_mul, zero_mul, ← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter]
      simp_rw [h1, h2]; rw [Finset.sum_comm]; simp_rw [← Finset.sum_mul]
    refine ⟨A, B, fun i r c hr hc => ?_, fun r c hrc => ?_⟩
    · by_cases hi : i.1 < S1.card <;> [skip; (dsimp only [A] at hr; simp [hi] at hr)]
      dsimp only [A, B] at hr hc; simp only [hi, ↓reduceDIte, Finset.mem_filter, Finset.mem_univ, true_and] at hr hc
      rw [FinNFA.stepSet, Finset.mem_biUnion] at hr; obtain ⟨s, hs, hsq⟩ := hr; obtain ⟨qf, hqf⟩ := hc
      rw [Finset.mem_inter] at hqf
      have hw : [.inl r, .inr c] ∈ N.accepts := (FinNFA.mem_accepts_iff _ _).mpr ⟨s, hs, qf, hqf.2, by
        rw [FinNFA.evalFrom, FinNFA.mem_evalFrom_iff]; exact ⟨_, by simpa [FinNFA.stepSet] using hsq,
          by simpa [FinNFA.evalFrom, FinNFA.stepSet] using hqf.1⟩⟩
      rw [hN, bipartiteMatrixDFA_accepts_iff] at hw; obtain ⟨r', c', hm, heq⟩ := hw; cases heq; exact hm
    · have heq1 : nfaRunCount N [.inl r, .inr c] = 1 := Nat.le_antisymm (hu _)
        ((nfaRunCount_pos_iff_mem_accepts N _).mpr (by rw [hN, bipartiteMatrixDFA_accepts_iff]; exact ⟨r, c, hrc, rfl⟩))
      rw [hsplit] at heq1; obtain ⟨q₀, hq₀⟩ : ∃ q : τ,
          1 ≤ (∑ s ∈ N.start, if q ∈ N.step s (.inl r) then 1 else 0) * (N.step q (.inr c) ∩ N.accept).card := by
        by_contra hall; push Not at hall; have h0 : ∑ q : τ, (∑ s ∈ N.start, if q ∈ N.step s (.inl r) then 1 else 0) *
            (N.step q (.inr c) ∩ N.accept).card = 0 := Finset.sum_eq_zero fun q _ => by have := hall q; omega
        omega
      have huniq_q : ∀ q : τ, 1 ≤ (∑ s ∈ N.start, if q ∈ N.step s (.inl r) then 1 else 0) *
          (N.step q (.inr c) ∩ N.accept).card → q = q₀ := fun q hq => by
        by_contra hne; have h2 := Finset.sum_le_sum_of_subset (f := fun x =>
            (∑ s ∈ N.start, if x ∈ N.step s (.inl r) then 1 else 0) * (N.step x (.inr c) ∩ N.accept).card)
          (Finset.subset_univ ({q, q₀} : Finset τ))
        rw [Finset.sum_pair hne] at h2; omega
      have hm1 : q₀ ∈ N.stepSet N.start (.inl r) := by
        by_contra hn; have h0 : (∑ s ∈ N.start, if q₀ ∈ N.step s (.inl r) then 1 else 0) = 0 :=
          Finset.sum_eq_zero fun s hs => by
            simp only [ite_eq_right_iff]; exact fun h => absurd (Finset.mem_biUnion.mpr ⟨s, hs, h⟩) hn
        simp [h0] at hq₀
      have hacc_q₀ : (N.step q₀ (.inr c) ∩ N.accept).Nonempty :=
        Finset.card_pos.mp (Nat.pos_of_ne_zero fun h => by simp [h] at hq₀)
      have hq₀_S1 : q₀ ∈ S1 := Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨r, hm1⟩, ⟨c, hacc_q₀⟩⟩
      let i₀ : Fin K := ⟨(eS ⟨q₀, hq₀_S1⟩).1, lt_of_lt_of_le (eS _).isLt hS1_card⟩; have hilt := (eS ⟨q₀, hq₀_S1⟩).isLt
      have he : eS.symm ⟨(eS ⟨q₀, hq₀_S1⟩).1, hilt⟩ = ⟨q₀, hq₀_S1⟩ := eS.symm_apply_eq.mpr (Fin.ext rfl)
      refine ⟨i₀, ⟨by simpa [A, i₀, hilt, he] using hm1, by simpa [B, i₀, hilt, he] using hacc_q₀⟩,
          fun i ⟨hiA, hiB⟩ => by
        by_cases hi : i.1 < S1.card <;> [skip; (dsimp only [A] at hiA; simp [hi] at hiA)]
        dsimp only [A, B] at hiA hiB
        simp only [hi, ↓reduceDIte, Finset.mem_filter, Finset.mem_univ, true_and] at hiA hiB
        obtain ⟨s, hs, hsq⟩ := Finset.mem_biUnion.mp hiA
        have hpq : 1 ≤ (∑ s' ∈ N.start, if (eS.symm ⟨i.1, hi⟩).1 ∈ N.step s' (.inl r) then 1 else 0) *
            (N.step (eS.symm ⟨i.1, hi⟩).1 (.inr c) ∩ N.accept).card := Nat.mul_pos
          (Nat.lt_of_lt_of_le (by simp [hsq]) (Finset.single_le_sum (fun _ _ => Nat.zero_le _) hs))
          (Finset.card_pos.mpr hiB)
        have heq_sub : eS.symm ⟨i.1, hi⟩ = ⟨q₀, hq₀_S1⟩ := Subtype.ext (huniq_q _ hpq)
        exact Fin.ext (by have := congrArg (fun x => (eS x).1) heq_sub; rwa [eS.apply_symm_apply] at this)⟩
/-- **Malcher '04 `DFA → min-UFA` `NP`-Completeness:** `NP` membership plus `3-SAT ≤_p DFA → min-UFA`. -/
theorem malcher04_min_ufa_np_complete :
    (∀ (α σ : Type) [Fintype α] [Fintype σ] [DecidableEq σ] (D : FinDFA α σ) (k : ℕ), ufaMinNPCheck D k = true ↔
      usc D.accepts ≤ k) ∧ (∀ φ : Formula3SAT, let G := threeSATToVC φ; let M := vcBipMat G
      let K := Fintype.card (ThreeSATVCVert φ) + 4 * (graphEdges G).length + (φ.numVars + 2 * φ.clauses.length) + 2
      Satisfiable3SAT φ ↔ usc (bipartiteMatrixDFA M).accepts ≤ K) := by
  refine ⟨fun α σ _ _ _ D k => malcher04_min_ufa_in_np D k, fun φ => ?_⟩; dsimp only
  have hne : ∃ r₀ c₀, vcBipMat (threeSATToVC φ) r₀ c₀ = true :=
    ⟨.inl (.inr (.inr ())), .inl (.inr (.inr ()), false), by simp [vcBipMat]⟩
  exact (threeSATToVC_iff φ).trans
    (vc_iff_hasDisjointBicliquePart (threeSATToVC φ) (φ.numVars + 2 * φ.clauses.length) |>.trans
      (usc_bipartiteMatrixDFA_iff (vcBipMat (threeSATToVC φ)) hne _))
end Malcher04MinUFA
end PNP.JiangRavikumarNFAMinimizationPSPACETheorem
