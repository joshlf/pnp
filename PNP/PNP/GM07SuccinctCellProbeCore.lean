/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Field.ZMod
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Nat.Log
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Succinct & Systematic Cell-Probe Data Structures (Gál & Miltersen, 2007)

This module formalizes the static cell-probe model for **succinct** (general, non-systematic) and
**systematic** data structures introduced in:
- Anna Gál and Peter Bro Miltersen, *The cell probe complexity of succinct data structures*,
  Theoretical Computer Science 379(3):405–417, 2007, `doi:10.1016/j.tcs.2007.02.047`
  (preliminary version: ICALP 2003).

## Contents

1. **Adaptive Cell-Probe Decision Trees (`CellProbeTree`):**
   - Fully adaptive deterministic cell-probe query trees over `s` memory cells of alphabet `W`,
     depth predicate `HasDepthLe`, and exact execution trace `probedCells`.
   - **Adaptivity Invariance (`probedCells_eq_of_agrees_on_probed`,
     `eval_eq_of_agrees_on_probed`):** if a query's probed cells on `mem₁` all lie inside a
     subset `C` on which `mem₁` and `mem₂` agree, then the adaptive decision tree follows the
     exact same execution path on `mem₂`, probes the exact same cells, and returns the exact
     same answer.
   - **Partial Simulator (`evalPartial`):** deterministic simulation given only memory values
     outside an unfixed set `U`, with exact characterization `evalPartial_eq_some_iff`.
2. **General (Non-Systematic) Succinct Data Structures (`SuccinctDS` & `ApproxSuccinctDS`):**
   - Arbitrary static encoding `encode : D → (Fin s → W)` with redundancy predicate
     `HasRedundancyBits D s W r` (`|W|^s ≤ |D| · 2^r`).
   - Information-theoretic counting bounds and zero-redundancy bijection theorem
     (`zero_redundancy_bijective`): when `|W|^s = |D|` and queries separate inputs, `encode`
     is necessarily a bijection.
   - Finite randomized ensembles (`RandSuccinctDS`) for Monte Carlo cell-probe lower bounds.
3. **Systematic Cell-Probe Data Structures (`FullSystematicDS` & `SystematicDS`):**
   - `FullSystematicDS` models a systematic table storing the raw `n`-cell input verbatim plus
     `s_aux` auxiliary cells, where each adaptive query tree (`SysCellProbeTree`) may probe both
     raw and auxiliary cells.
   - Constructive specialization (`FullSystematicDS.toSystematicDS`) partially evaluates every
     auxiliary probe against the fixed auxiliary table, producing a `SystematicDS` that gives
     free unrestricted access to the entire auxiliary state and charges only raw input probes.
   - Embedding (`SystematicDS.toSuccinctDS`) into the general cell-probe model.
4. **Error-Correcting Code Uniqueness & Reed–Solomon Polynomial Evaluation:**
   - Abstract code distance (`HasMinDistance`) and agreement threshold (`HasAgreementThreshold`).
   - Degree-`< n` polynomial evaluation `polyEvalTarget n p` over `ZMod p` (for prime `p`),
     with a self-contained root-counting proof (`polyEval_agreement_threshold`) establishing
     that distinct degree-`< n` polynomials agree on fewer than `n` points.
-/

namespace PNP.GM07SuccinctCellProbeCore

open scoped BigOperators

/-! ### Section 1: Adaptive Cell-Probe Decision Trees -/

/-- A deterministic adaptive cell-probe decision tree over `s` memory cells of alphabet `W`,
returning an answer in `A`. Each internal node probes a cell `cell : Fin s` and branches
arbitrarily on its content `W`. -/
inductive CellProbeTree (s : Nat) (W A : Type) where
  | leaf (ans : A) : CellProbeTree s W A
  | branch (cell : Fin s) (next : W → CellProbeTree s W A) : CellProbeTree s W A

/-- Evaluate an adaptive cell-probe tree `T` on a memory configuration `mem : Fin s → W`. -/
def CellProbeTree.eval {s : Nat} {W A : Type} :
    CellProbeTree s W A → (Fin s → W) → A
  | .leaf ans, _ => ans
  | .branch c next, mem => (next (mem c)).eval mem

/-- Predicate stating that every root-to-leaf path in `T` makes at most `t` cell probes. -/
inductive CellProbeTree.HasDepthLe {s : Nat} {W A : Type} :
    CellProbeTree s W A → Nat → Prop where
  | leaf (ans : A) (t : Nat) : HasDepthLe (.leaf ans) t
  | branch (c : Fin s) (next : W → CellProbeTree s W A) (t : Nat)
      (hnext : ∀ v : W, HasDepthLe (next v) t) :
      HasDepthLe (.branch c next) (t + 1)

/-- Monotonicity of the depth bound `HasDepthLe` in the probe budget `t`. -/
theorem CellProbeTree.HasDepthLe.mono {s : Nat} {W A : Type}
    {T : CellProbeTree s W A} {t₁ t₂ : Nat} (h : T.HasDepthLe t₁) (hle : t₁ ≤ t₂) :
    T.HasDepthLe t₂ := by
  induction h generalizing t₂ with
  | leaf ans _ => exact .leaf ans t₂
  | branch c next t _ ih =>
      obtain ⟨t₂', rfl⟩ := Nat.exists_eq_add_of_le' (Nat.lt_of_lt_of_le (Nat.succ_pos t) hle)
      exact .branch c next t₂' (fun v => ih v (Nat.le_of_succ_le_succ hle))

/-- Post-compose the leaves of a cell-probe tree with a function `f : A → B`. -/
def CellProbeTree.map {s : Nat} {W A B : Type} (f : A → B) :
    CellProbeTree s W A → CellProbeTree s W B
  | .leaf ans => .leaf (f ans)
  | .branch c next => .branch c (fun v => (next v).map f)

/-- Evaluating a mapped cell-probe tree applies `f` to the leaf answer. -/
theorem CellProbeTree.eval_map {s : Nat} {W A B : Type} (f : A → B)
    (T : CellProbeTree s W A) (mem : Fin s → W) :
    (T.map f).eval mem = f (T.eval mem) := by
  induction T with
  | leaf ans => rfl
  | branch c next ih => exact ih (mem c)

/-- Post-composing leaves preserves the probe-depth bound. -/
theorem CellProbeTree.HasDepthLe.map {s : Nat} {W A B : Type} (f : A → B)
    {T : CellProbeTree s W A} {t : Nat} (h : T.HasDepthLe t) :
    (T.map f).HasDepthLe t := by
  induction h with
  | leaf ans t => exact .leaf (f ans) t
  | branch c next t _ ih => exact .branch c (fun v => (next v).map f) t ih

/-- The finite set of memory cell indices probed by `T` when executed on `mem`. -/
def CellProbeTree.probedCells {s : Nat} {W A : Type} :
    CellProbeTree s W A → (Fin s → W) → Finset (Fin s)
  | .leaf _, _ => ∅
  | .branch c next, mem => insert c ((next (mem c)).probedCells mem)

/-- A depth-`≤ t` cell-probe tree probes at most `t` distinct cells on every memory state. -/
theorem CellProbeTree.probedCells_card_le {s : Nat} {W A : Type}
    {T : CellProbeTree s W A} {t : Nat} (h : T.HasDepthLe t) (mem : Fin s → W) :
    (T.probedCells mem).card ≤ t := by
  induction h with
  | leaf _ _ => simp [probedCells]
  | branch c next t _ ih =>
      simp only [probedCells]
      calc (insert c ((next (mem c)).probedCells mem)).card
          ≤ ((next (mem c)).probedCells mem).card + 1 := Finset.card_insert_le _ _
        _ ≤ t + 1 := Nat.add_le_add_right (ih (mem c)) 1

/-- **Adaptivity Invariance (Probed Set):** If all cells probed by `T` on `mem₁` lie in `C`
and `mem₁` agrees with `mem₂` on `C`, then `T` probes the exact same cell set on `mem₂`. -/
theorem CellProbeTree.probedCells_eq_of_agrees_on_probed {s : Nat} {W A : Type}
    (T : CellProbeTree s W A) (mem₁ mem₂ : Fin s → W) (C : Finset (Fin s))
    (hsub : T.probedCells mem₁ ⊆ C) (hagree : ∀ i ∈ C, mem₁ i = mem₂ i) :
    T.probedCells mem₂ = T.probedCells mem₁ := by
  induction T with
  | leaf _ => rfl
  | branch c next ih =>
      simp only [probedCells] at hsub ⊢
      have hc : c ∈ C := hsub (Finset.mem_insert_self c _)
      have hval : mem₁ c = mem₂ c := hagree c hc
      have hsub' : (next (mem₁ c)).probedCells mem₁ ⊆ C :=
        Finset.Subset.trans (Finset.subset_insert c _) hsub
      rw [← hval, ih (mem₁ c) hsub']

/-- **Adaptivity Invariance (Answer):** If all cells probed by `T` on `mem₁` lie in `C` and
`mem₁` agrees with `mem₂` on `C`, then `T` returns the exact same answer on `mem₂`. -/
theorem CellProbeTree.eval_eq_of_agrees_on_probed {s : Nat} {W A : Type}
    (T : CellProbeTree s W A) (mem₁ mem₂ : Fin s → W) (C : Finset (Fin s))
    (hsub : T.probedCells mem₁ ⊆ C) (hagree : ∀ i ∈ C, mem₁ i = mem₂ i) :
    T.eval mem₂ = T.eval mem₁ := by
  induction T with
  | leaf _ => rfl
  | branch c next ih =>
      simp only [probedCells] at hsub
      have hc : c ∈ C := hsub (Finset.mem_insert_self c _)
      have hval : mem₁ c = mem₂ c := hagree c hc
      have hsub' : (next (mem₁ c)).probedCells mem₁ ⊆ C :=
        Finset.Subset.trans (Finset.subset_insert c _) hsub
      simp only [eval, ← hval]
      exact ih (mem₁ c) hsub'

/-- Partial simulation of a cell-probe tree `T` given only the contents of cells outside an
unfixed set `U`. Returns `some ans` iff execution avoids `U` completely and outputs `ans`,
and `none` if execution attempts to probe a cell inside `U`. -/
def CellProbeTree.evalPartial {s : Nat} {W A : Type}
    (U : Finset (Fin s)) (known : {i : Fin s // i ∉ U} → W) :
    CellProbeTree s W A → Option A
  | .leaf ans => some ans
  | .branch c next =>
      if h : c ∈ U then none
      else evalPartial U known (next (known ⟨c, h⟩))

/-- Restrict a full memory configuration `mem` to the complement of `U`. -/
def restrictOutside {s : Nat} {W : Type} (U : Finset (Fin s)) (mem : Fin s → W) :
    {i : Fin s // i ∉ U} → W :=
  fun i => mem i.1

/-- Exact characterization of `evalPartial`: partial simulation succeeds with `some ans` on
`restrictOutside U mem` if and only if `T`'s probed cells on `mem` are disjoint from `U`
and `T.eval mem = ans`. -/
theorem CellProbeTree.evalPartial_eq_some_iff {s : Nat} {W A : Type}
    (T : CellProbeTree s W A) (U : Finset (Fin s)) (mem : Fin s → W) (ans : A) :
    T.evalPartial U (restrictOutside U mem) = some ans ↔
      Disjoint (T.probedCells mem) U ∧ T.eval mem = ans := by
  induction T with
  | leaf a =>
      simp [evalPartial, probedCells, eval]
  | branch c next ih =>
      simp only [evalPartial, probedCells, eval, Finset.disjoint_insert_left]
      by_cases hc : c ∈ U
      · simp [hc]
      · simp only [hc, dite_false, not_false_eq_true, true_and]
        exact ih (mem c)

/-- Corollary: `evalPartial` returns `some (T.eval mem)` whenever `Disjoint (T.probedCells mem) U`. -/
theorem CellProbeTree.evalPartial_of_disjoint {s : Nat} {W A : Type}
    (T : CellProbeTree s W A) (U : Finset (Fin s)) (mem : Fin s → W)
    (hdisj : Disjoint (T.probedCells mem) U) :
    T.evalPartial U (restrictOutside U mem) = some (T.eval mem) :=
  (T.evalPartial_eq_some_iff U mem (T.eval mem)).2 ⟨hdisj, rfl⟩

/-- Corollary: `evalPartial` returns `none` whenever `¬ Disjoint (T.probedCells mem) U`. -/
theorem CellProbeTree.evalPartial_eq_none_of_not_disjoint {s : Nat} {W A : Type}
    (T : CellProbeTree s W A) (U : Finset (Fin s)) (mem : Fin s → W)
    (hnd : ¬ Disjoint (T.probedCells mem) U) :
    T.evalPartial U (restrictOutside U mem) = none := by
  cases h : T.evalPartial U (restrictOutside U mem) with
  | none => rfl
  | some a =>
      have ⟨hd, _⟩ := (T.evalPartial_eq_some_iff U mem a).1 h
      exact absurd hd hnd

/-- Relabel cell indices in a cell-probe tree along a map `f : Fin s₁ → Fin s₂`. -/
def CellProbeTree.relabel {s₁ s₂ : Nat} {W A : Type} (f : Fin s₁ → Fin s₂) :
    CellProbeTree s₁ W A → CellProbeTree s₂ W A
  | .leaf ans => .leaf ans
  | .branch c next => .branch (f c) (fun v => (next v).relabel f)

/-- Evaluating a relabeled tree pulls back the memory along `f`. -/
theorem CellProbeTree.eval_relabel {s₁ s₂ : Nat} {W A : Type} (f : Fin s₁ → Fin s₂)
    (T : CellProbeTree s₁ W A) (mem : Fin s₂ → W) :
    (T.relabel f).eval mem = T.eval (fun i => mem (f i)) := by
  induction T with
  | leaf _ => rfl
  | branch c next ih => exact ih (mem (f c))

/-- Relabeling cell indices preserves the depth bound. -/
theorem CellProbeTree.HasDepthLe.relabel {s₁ s₂ : Nat} {W A : Type} (f : Fin s₁ → Fin s₂)
    {T : CellProbeTree s₁ W A} {t : Nat} (h : T.HasDepthLe t) :
    (T.relabel f).HasDepthLe t := by
  induction h with
  | leaf ans t => exact .leaf ans t
  | branch c next t _ ih => exact .branch (f c) (fun v => (next v).relabel f) t ih

/-- The number of distinct output values reachable by a depth-`≤ t` tree over a finite
nonempty alphabet `W` is at most `|W|^t`. -/
theorem CellProbeTree.card_range_le_pow {s : Nat} {W A : Type}
    [Fintype W] [Nonempty W] [DecidableEq A] {T : CellProbeTree s W A} {t : Nat}
    (h : T.HasDepthLe t) :
    ∃ S : Finset A, S.card ≤ Fintype.card W ^ t ∧ ∀ mem : Fin s → W, T.eval mem ∈ S := by
  induction h with
  | leaf ans t =>
      refine ⟨{ans}, ?_, fun _ => Finset.mem_singleton_self ans⟩
      rw [Finset.card_singleton]
      exact Nat.one_le_pow t (Fintype.card W) Fintype.card_pos
  | branch c next t _ ih =>
      choose S hScard hSmem using ih
      refine ⟨Finset.univ.biUnion S, ?_, fun mem => ?_⟩
      · calc (Finset.univ.biUnion S).card
            ≤ ∑ v : W, (S v).card := Finset.card_biUnion_le
          _ ≤ ∑ _v : W, Fintype.card W ^ t := Finset.sum_le_sum (fun v _ => hScard v)
          _ = Fintype.card W * Fintype.card W ^ t := by
              rw [Finset.sum_const, Finset.card_univ, smul_eq_mul]
          _ = Fintype.card W ^ (t + 1) := by rw [pow_succ']
      · exact Finset.mem_biUnion.2 ⟨mem c, Finset.mem_univ _, hSmem (mem c) mem⟩

/-! ### Section 2: General (Non-Systematic) Static Cell-Probe Data Structures -/

/-- A general (possibly non-systematic) static cell-probe data structure storing an input
`x : D` in `s` cells of alphabet `W` and answering queries `q : Q` with answers in `A`
using at most `t` adaptive cell probes, without yet asserting correctness. -/
structure RawCellProbeDS (D Q A : Type) (s : Nat) (W : Type) (t : Nat) where
  -- Static encoding of an input `x : D` into `s` memory cells of alphabet `W`.
  encode : D → (Fin s → W)
  -- Adaptive cell-probe query algorithm for each query `q : Q`.
  query : Q → CellProbeTree s W A
  -- Every query makes at most `t` adaptive cell probes.
  depth_le : ∀ q : Q, (query q).HasDepthLe t

/-- A correct general (non-systematic) static cell-probe data structure solving `target`. -/
structure SuccinctDS (D Q A : Type) (s : Nat) (W : Type) (t : Nat)
    (target : D → Q → A) extends RawCellProbeDS D Q A s W t where
  -- Every query `q` returns `target x q` on the encoded memory `encode x`.
  correct : ∀ (x : D) (q : Q), (query q).eval (encode x) = target x q

/-- Bit-level redundancy bound: a table of `s` cells of alphabet `W` storing inputs from `D`
has at most `r` bits of redundancy if `|W|^s ≤ |D| · 2^r`. -/
def HasRedundancyBits (D : Type) (s : Nat) (W : Type) (r : Nat)
    [Fintype D] [Fintype W] : Prop :=
  Fintype.card W ^ s ≤ Fintype.card D * 2 ^ r

/-- A target function `target : D → Q → A` is *separating* if distinct inputs disagree on at
least one query. -/
def IsSeparating {D Q A : Type} (target : D → Q → A) : Prop :=
  ∀ x₁ x₂ : D, (∀ q : Q, target x₁ q = target x₂ q) → x₁ = x₂

/-- Any correct static cell-probe data structure for a separating target has an injective
encoding function. -/
theorem SuccinctDS.encode_injective {D Q A W : Type} {s t : Nat} {target : D → Q → A}
    (ds : SuccinctDS D Q A s W t target) (hsep : IsSeparating target) :
    Function.Injective ds.encode := by
  intro x₁ x₂ heq
  apply hsep
  intro q
  rw [← ds.correct x₁ q, ← ds.correct x₂ q, heq]

/-- Information-theoretic space lower bound: for any separating target, `|D| ≤ |W|^s`. -/
theorem SuccinctDS.card_le_mem_card {D Q A W : Type} [Fintype D] [Fintype W]
    {s t : Nat} {target : D → Q → A}
    (ds : SuccinctDS D Q A s W t target) (hsep : IsSeparating target) :
    Fintype.card D ≤ Fintype.card W ^ s := by
  have h := Fintype.card_le_of_injective ds.encode (ds.encode_injective hsep)
  simpa [Fintype.card_pi, Fintype.card_fin] using h

/-- **Zero-Redundancy Bijection Theorem:** When the memory table has zero redundancy
(`|W|^s = |D|`), the encoding map of any correct data structure for a separating target
is necessarily a bijection. -/
theorem SuccinctDS.zero_redundancy_bijective {D Q A W : Type} [Fintype D] [Fintype W]
    {s t : Nat} {target : D → Q → A}
    (ds : SuccinctDS D Q A s W t target) (hsep : IsSeparating target)
    (hzero : Fintype.card W ^ s = Fintype.card D) :
    Function.Bijective ds.encode := by
  have hcard : Fintype.card D = Fintype.card (Fin s → W) := by
    simp [Fintype.card_pi, Fintype.card_fin, hzero]
  exact (Fintype.bijective_iff_injective_and_card ds.encode).2
    ⟨ds.encode_injective hsep, hcard⟩

/-- A finite Monte Carlo randomized cell-probe data structure with `K` equally weighted
deterministic instances and worst-case per-`(x, q)` error rate at most `num / den`. -/
structure RandCellProbeDS (D Q A : Type) (s : Nat) (W : Type) (t K : Nat) where
  -- Nonempty coin space (`K ≥ 1`).
  k_pos : 0 < K
  -- Deterministic cell-probe data structure for each random seed `k : Fin K`.
  inst : Fin K → RawCellProbeDS D Q A s W t

/-- Worst-case error bound `num / den` on every input-query pair `(x, q)` for a finite
randomized cell-probe data structure. -/
def RandCellProbeDS.HasErrorLe {D Q A W : Type} [DecidableEq A] {s t K : Nat}
    (rds : RandCellProbeDS D Q A s W t K) (target : D → Q → A) (num den : Nat) : Prop :=
  ∀ (x : D) (q : Q),
    den * (Finset.univ.filter (fun k : Fin K =>
      ((rds.inst k).query q).eval ((rds.inst k).encode x) ≠ target x q)).card ≤ num * K

/-! ### Section 3: Systematic Cell-Probe Data Structures -/

/-- An adaptive cell-probe decision tree for a systematic data structure that stores `n`
raw input cells (alphabet `W`) and `s_aux` auxiliary cells (alphabet `W_aux`). -/
inductive SysCellProbeTree (n s_aux : Nat) (W W_aux A : Type) where
  | leaf (ans : A) : SysCellProbeTree n s_aux W W_aux A
  | probeRaw (i : Fin n) (next : W → SysCellProbeTree n s_aux W W_aux A) :
      SysCellProbeTree n s_aux W W_aux A
  | probeAux (j : Fin s_aux) (next : W_aux → SysCellProbeTree n s_aux W W_aux A) :
      SysCellProbeTree n s_aux W W_aux A

/-- Evaluate a systematic cell-probe tree on raw input `raw` and auxiliary table `auxMem`. -/
def SysCellProbeTree.eval {n s_aux : Nat} {W W_aux A : Type} :
    SysCellProbeTree n s_aux W W_aux A → (Fin n → W) → (Fin s_aux → W_aux) → A
  | .leaf ans, _, _ => ans
  | .probeRaw i next, raw, auxMem => (next (raw i)).eval raw auxMem
  | .probeAux j next, raw, auxMem => (next (auxMem j)).eval raw auxMem

/-- Probe-depth bound counting both raw and auxiliary cell probes. -/
inductive SysCellProbeTree.HasDepthLe {n s_aux : Nat} {W W_aux A : Type} :
    SysCellProbeTree n s_aux W W_aux A → Nat → Prop where
  | leaf (ans : A) (t : Nat) : HasDepthLe (.leaf ans) t
  | probeRaw (i : Fin n) (next : W → SysCellProbeTree n s_aux W W_aux A) (t : Nat)
      (hnext : ∀ v : W, HasDepthLe (next v) t) :
      HasDepthLe (.probeRaw i next) (t + 1)
  | probeAux (j : Fin s_aux) (next : W_aux → SysCellProbeTree n s_aux W W_aux A) (t : Nat)
      (hnext : ∀ v : W_aux, HasDepthLe (next v) t) :
      HasDepthLe (.probeAux j next) (t + 1)

/-- Partially evaluate all auxiliary probes in `T` against a fixed auxiliary table `auxMem`,
yielding a raw-only `CellProbeTree n W A`. -/
def SysCellProbeTree.specializeAux {n s_aux : Nat} {W W_aux A : Type}
    (auxMem : Fin s_aux → W_aux) :
    SysCellProbeTree n s_aux W W_aux A → CellProbeTree n W A
  | .leaf ans => .leaf ans
  | .probeRaw i next => .branch i (fun v => (next v).specializeAux auxMem)
  | .probeAux j next => (next (auxMem j)).specializeAux auxMem

/-- Specializing auxiliary probes preserves the exact query answer. -/
theorem SysCellProbeTree.eval_specializeAux {n s_aux : Nat} {W W_aux A : Type}
    (T : SysCellProbeTree n s_aux W W_aux A) (raw : Fin n → W) (auxMem : Fin s_aux → W_aux) :
    (T.specializeAux auxMem).eval raw = T.eval raw auxMem := by
  induction T with
  | leaf _ => rfl
  | probeRaw i next ih => exact ih (raw i)
  | probeAux j next ih => exact ih (auxMem j)

/-- Specializing auxiliary probes cannot increase the depth bound (each eliminated auxiliary
probe strictly reduces depth by 1). -/
theorem SysCellProbeTree.HasDepthLe.specializeAux {n s_aux : Nat} {W W_aux A : Type}
    (auxMem : Fin s_aux → W_aux) {T : SysCellProbeTree n s_aux W W_aux A} {t : Nat}
    (h : T.HasDepthLe t) :
    (T.specializeAux auxMem).HasDepthLe t := by
  induction h with
  | leaf ans t => exact .leaf ans t
  | probeRaw i next t _ ih => exact .branch i (fun v => (next v).specializeAux auxMem) t ih
  | probeAux j next t _ ih =>
      exact (ih (auxMem j)).mono (Nat.le_succ t)

/-- A full systematic cell-probe data structure storing the raw input `x : Fin n → W` verbatim
plus `s_aux` auxiliary cells of alphabet `W_aux`, where each query makes at most `t` adaptive
probes total across both raw and auxiliary cells. -/
structure FullSystematicDS (n s_aux : Nat) (W W_aux Q A : Type) (t : Nat)
    (target : (Fin n → W) → Q → A) where
  -- Auxiliary table computed from the raw input `x`.
  aux : (Fin n → W) → (Fin s_aux → W_aux)
  -- Adaptive systematic query tree for each query `q : Q`.
  query : Q → SysCellProbeTree n s_aux W W_aux A
  -- Every query makes at most `t` total cell probes.
  depth_le : ∀ q : Q, (query q).HasDepthLe t
  -- Every query returns `target x q` on `(x, aux x)`.
  correct : ∀ (x : Fin n → W) (q : Q), (query q).eval x (aux x) = target x q

/-- **Gál–Miltersen Systematic Model (Free-Auxiliary-Access Form):**
A systematic data structure storing the raw input `x : Fin n → W` verbatim together with an
auxiliary state `aux x : Aux`. Each query algorithm may inspect the entire auxiliary state
`a : Aux` for free and makes at most `t` adaptive probes to the `n` raw input cells.
Lower bounds proved for `SystematicDS` are strictly stronger than bounds for
`FullSystematicDS`. -/
structure SystematicDS (n : Nat) (W Q A Aux : Type) (t : Nat)
    (target : (Fin n → W) → Q → A) where
  -- Auxiliary redundancy table of type `Aux` (e.g. `Fin (2^r)` for `r` bits).
  aux : (Fin n → W) → Aux
  -- Raw-cell adaptive query tree parameterized by query `q` and auxiliary state `a`.
  query : Q → Aux → CellProbeTree n W A
  -- Every query makes at most `t` adaptive raw-cell probes.
  depth_le : ∀ (q : Q) (a : Aux), (query q a).HasDepthLe t
  -- Every query returns `target x q` when evaluated on raw input `x` with `aux x`.
  correct : ∀ (x : Fin n → W) (q : Q), (query q (aux x)).eval x = target x q

/-- Constructive reduction from `FullSystematicDS` (charging both raw and auxiliary probes)
to `SystematicDS` (charging only raw probes, with `Aux = Fin s_aux → W_aux`). -/
def FullSystematicDS.toSystematicDS {n s_aux : Nat} {W W_aux Q A : Type} {t : Nat}
    {target : (Fin n → W) → Q → A}
    (ds : FullSystematicDS n s_aux W W_aux Q A t target) :
    SystematicDS n W Q A (Fin s_aux → W_aux) t target where
  aux := ds.aux
  query q a := (ds.query q).specializeAux a
  depth_le q a := (ds.depth_le q).specializeAux a
  correct x q := by
    rw [SysCellProbeTree.eval_specializeAux]
    exact ds.correct x q

/-- Post-compose answers of a `SystematicDS` with a function `f : A → B`, preserving
auxiliary space and probe depth. -/
def SystematicDS.mapOutput {n : Nat} {W Q A B Aux : Type} {t : Nat}
    {target : (Fin n → W) → Q → A} (f : A → B)
    (ds : SystematicDS n W Q A Aux t target) :
    SystematicDS n W Q B Aux t (fun x q => f (target x q)) where
  aux := ds.aux
  query q a := (ds.query q a).map f
  depth_le q a := (ds.depth_le q a).map f
  correct x q := by
    rw [CellProbeTree.eval_map, ds.correct]

/-- Embed a `FullSystematicDS` with shared cell alphabet `W` into a general (non-systematic)
`SuccinctDS` over `n + s_aux` cells. -/
def SysCellProbeTree.toCellProbeTree {n s_aux : Nat} {W A : Type} :
    SysCellProbeTree n s_aux W W A → CellProbeTree (n + s_aux) W A
  | .leaf ans => .leaf ans
  | .probeRaw i next =>
      .branch ⟨i.1, Nat.lt_of_lt_of_le i.2 (Nat.le_add_right n s_aux)⟩
        (fun v => (next v).toCellProbeTree)
  | .probeAux j next =>
      .branch ⟨n + j.1, Nat.add_lt_add_left j.2 n⟩
        (fun v => (next v).toCellProbeTree)

/-- Concatenate raw memory `raw : Fin n → W` and auxiliary memory `auxMem : Fin s_aux → W`
into a single memory array of length `n + s_aux`. -/
def concatMem {n s_aux : Nat} {W : Type} (raw : Fin n → W) (auxMem : Fin s_aux → W) :
    Fin (n + s_aux) → W :=
  fun k =>
    if h : k.1 < n then raw ⟨k.1, h⟩
    else auxMem ⟨k.1 - n, by omega⟩

/-- Evaluating `toCellProbeTree` on `concatMem raw auxMem` equals `SysCellProbeTree.eval`. -/
theorem SysCellProbeTree.eval_toCellProbeTree {n s_aux : Nat} {W A : Type}
    (T : SysCellProbeTree n s_aux W W A) (raw : Fin n → W) (auxMem : Fin s_aux → W) :
    T.toCellProbeTree.eval (concatMem raw auxMem) = T.eval raw auxMem := by
  induction T with
  | leaf _ => rfl
  | probeRaw i next ih =>
      simp only [toCellProbeTree, CellProbeTree.eval, concatMem, i.2, dite_true]
      exact ih (raw i)
  | probeAux j next ih =>
      have hnot : ¬ (n + j.1 < n) := by omega
      have hsub : n + j.1 - n = j.1 := Nat.add_sub_cancel_left n j.1
      simp only [toCellProbeTree, CellProbeTree.eval, concatMem, hnot, dite_false]
      have hfin : (⟨n + j.1 - n, by omega⟩ : Fin s_aux) = j := Fin.ext hsub
      rw [hfin]
      exact ih (auxMem j)

/-- Embedding a systematic query tree into `CellProbeTree (n + s_aux)` preserves depth. -/
theorem SysCellProbeTree.HasDepthLe.toCellProbeTree {n s_aux : Nat} {W A : Type}
    {T : SysCellProbeTree n s_aux W W A} {t : Nat} (h : T.HasDepthLe t) :
    T.toCellProbeTree.HasDepthLe t := by
  induction h with
  | leaf ans t => exact .leaf ans t
  | probeRaw i next t _ ih =>
      exact .branch ⟨i.1, Nat.lt_of_lt_of_le i.2 (Nat.le_add_right n s_aux)⟩
        (fun v => (next v).toCellProbeTree) t ih
  | probeAux j next t _ ih =>
      exact .branch ⟨n + j.1, Nat.add_lt_add_left j.2 n⟩
        (fun v => (next v).toCellProbeTree) t ih

/-- Every `FullSystematicDS` with shared cell alphabet `W` embeds faithfully into a general
`SuccinctDS` with `n + s_aux` cells and the same probe budget `t`. -/
def FullSystematicDS.toSuccinctDS {n s_aux : Nat} {W Q A : Type} {t : Nat}
    {target : (Fin n → W) → Q → A}
    (ds : FullSystematicDS n s_aux W W Q A t target) :
    SuccinctDS (Fin n → W) Q A (n + s_aux) W t target where
  encode x := concatMem x (ds.aux x)
  query q := (ds.query q).toCellProbeTree
  depth_le q := (ds.depth_le q).toCellProbeTree
  correct x q := by
    rw [SysCellProbeTree.eval_toCellProbeTree]
    exact ds.correct x q

/-! ### Section 4: Error-Correcting Codes & Reed–Solomon Polynomial Evaluation -/

/-- A target `target : D → Q → A` has **agreement threshold `M`** if any two inputs whose
answers agree on at least `M` queries must be equal. -/
def HasAgreementThreshold {D Q A : Type} [Fintype Q] [DecidableEq A]
    (target : D → Q → A) (M : Nat) : Prop :=
  ∀ x₁ x₂ : D,
    M ≤ (Finset.univ.filter (fun q : Q => target x₁ q = target x₂ q)).card → x₁ = x₂

/-- A target `target : D → Q → A` has **minimum Hamming distance `D_min`** if any two distinct
inputs disagree on at least `D_min` queries. -/
def HasMinDistance {D Q A : Type} [Fintype Q] [DecidableEq A]
    (target : D → Q → A) (D_min : Nat) : Prop :=
  ∀ x₁ x₂ : D, x₁ ≠ x₂ →
    D_min ≤ (Finset.univ.filter (fun q : Q => target x₁ q ≠ target x₂ q)).card

/-- A code of blocklength `N = |Q|` and minimum Hamming distance `D_min` has agreement
threshold `N - D_min + 1`. -/
theorem hasAgreementThreshold_of_minDistance {D Q A : Type} [Fintype Q] [DecidableEq A]
    {target : D → Q → A} {D_min : Nat} (hD : HasMinDistance target D_min) :
    HasAgreementThreshold target (Fintype.card Q - D_min + 1) := by
  intro x₁ x₂ hagree
  by_contra hne
  have hdis := hD x₁ x₂ hne
  have hpart :
      (Finset.univ.filter (fun q : Q => target x₁ q = target x₂ q)).card +
      (Finset.univ.filter (fun q : Q => target x₁ q ≠ target x₂ q)).card = Fintype.card Q := by
    classical
    rw [← Finset.card_union_of_disjoint]
    · have hun :
          (Finset.univ.filter (fun q : Q => target x₁ q = target x₂ q)) ∪
          (Finset.univ.filter (fun q : Q => target x₁ q ≠ target x₂ q)) = Finset.univ := by
        ext q
        simp [em]
      rw [hun, Finset.card_univ]
    · rw [Finset.disjoint_left]
      intro q hq1 hq2
      exact (Finset.mem_filter.1 hq2).2 (Finset.mem_filter.1 hq1).2
  omega

/-- Any target with positive minimum distance `D_min ≥ 1` is separating. -/
theorem isSeparating_of_minDistance {D Q A : Type} [Fintype Q] [DecidableEq A]
    {target : D → Q → A} {D_min : Nat} (hD : HasMinDistance target D_min) (hpos : 1 ≤ D_min) :
    IsSeparating target := by
  intro x₁ x₂ hall
  by_contra hne
  have hdis := hD x₁ x₂ hne
  have hempty : (Finset.univ.filter (fun q : Q => target x₁ q ≠ target x₂ q)) = ∅ := by
    ext q
    simp [hall q]
  rw [hempty, Finset.card_empty] at hdis
  omega

/-- Any target with agreement threshold `M ≤ |Q|` is separating. -/
theorem isSeparating_of_agreementThreshold {D Q A : Type} [Fintype Q] [DecidableEq A]
    {target : D → Q → A} {M : Nat} (hM : HasAgreementThreshold target M)
    (hle : M ≤ Fintype.card Q) :
    IsSeparating target := by
  intro x₁ x₂ hall
  apply hM x₁ x₂
  have huniv : Finset.univ.filter (fun q : Q => target x₁ q = target x₂ q) = Finset.univ := by
    ext q
    simp [hall q]
  rw [huniv, Finset.card_univ]
  exact hle

/-- **Reed–Solomon / Polynomial Evaluation Target (`PolyEval(n, p)`):**
Given a degree-`< n` polynomial represented by its coefficient vector `a : Fin n → ZMod p`
and an evaluation point `x : ZMod p`, outputs `∑_{j < n} a_j · x^j`. -/
def polyEvalTarget (n p : Nat) (a : Fin n → ZMod p) (x : ZMod p) : ZMod p :=
  ∑ j : Fin n, a j * x ^ j.1

/-- Linearity of `polyEvalTarget` under coefficientwise subtraction. -/
theorem polyEvalTarget_sub {n p : Nat} (a b : Fin n → ZMod p) (x : ZMod p) :
    polyEvalTarget n p (fun j => a j - b j) x =
      polyEvalTarget n p a x - polyEvalTarget n p b x := by
  simp only [polyEvalTarget, sub_mul, Finset.sum_sub_distrib]

/-- Algebraic telescoping helper: `(x - r) * ∑_{i < j} x^i * r^{j - 1 - i} = x^j - r^j`. -/
private theorem sub_mul_geom_sum {R : Type} [CommRing R] (x r : R) (j : Nat) :
    (x - r) * (∑ i ∈ Finset.range j, x ^ i * r ^ (j - 1 - i)) = x ^ j - r ^ j := by
  induction j with
  | zero => simp
  | succ k ih =>
      rw [Finset.sum_range_succ]
      have hsub : ∀ i ∈ Finset.range k, k - i = (k - 1 - i) + 1 := by
        intro i hi
        have hik : i < k := Finset.mem_range.1 hi
        omega
      have hrew :
          ∑ i ∈ Finset.range k, x ^ i * r ^ (k - i) =
            r * ∑ i ∈ Finset.range k, x ^ i * r ^ (k - 1 - i) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i hi => ?_
        rw [hsub i hi, pow_succ]
        ring
      have h0 : k - k = 0 := Nat.sub_self k
      simp only [Nat.add_sub_cancel, h0, pow_zero, mul_one]
      rw [hrew, mul_add]
      have hmul : (x - r) * (r * ∑ i ∈ Finset.range k, x ^ i * r ^ (k - 1 - i)) =
          r * ((x - r) * ∑ i ∈ Finset.range k, x ^ i * r ^ (k - 1 - i)) := by ring
      rw [hmul, ih]
      ring

/-- Synthetic-division quotient coefficients of a degree-`< n + 1` polynomial by `(X - r)`. -/
private def polyDivQuot {n p : Nat} (a : Fin (n + 1) → ZMod p) (r : ZMod p) : Fin n → ZMod p :=
  fun i => ∑ j : Fin (n + 1), if i.1 < j.1 then a j * r ^ (j.1 - 1 - i.1) else 0

/-- Exact synthetic-division identity:
`(x - r) * polyEvalTarget n p (polyDivQuot a r) x = polyEvalTarget (n + 1) p a x - polyEvalTarget (n + 1) p a r`. -/
private theorem sub_mul_polyEval_divQuot {n p : Nat} (a : Fin (n + 1) → ZMod p) (r x : ZMod p) :
    (x - r) * polyEvalTarget n p (polyDivQuot a r) x =
      polyEvalTarget (n + 1) p a x - polyEvalTarget (n + 1) p a r := by
  unfold polyEvalTarget polyDivQuot
  have h1 :
      ∑ i : Fin n,
        (∑ j : Fin (n + 1), if i.1 < j.1 then a j * r ^ (j.1 - 1 - i.1) else 0) * x ^ i.1 =
      ∑ j : Fin (n + 1), a j * ∑ i ∈ Finset.range j.1, x ^ i * r ^ (j.1 - 1 - i) := by
    simp_rw [Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.mul_sum]
    have hfilt :
        ∑ i : Fin n, (if i.1 < j.1 then a j * r ^ (j.1 - 1 - i.1) else 0) * x ^ i.1 =
        ∑ i ∈ Finset.univ.filter (fun i : Fin n => i.1 < j.1),
          a j * (x ^ i.1 * r ^ (j.1 - 1 - i.1)) := by
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun i _ => ?_
      split_ifs <;> ring
    rw [hfilt]
    refine Finset.sum_bij (fun i _ => i.1) ?_ ?_ ?_ ?_
    · intro i hi
      exact Finset.mem_range.2 (Finset.mem_filter.1 hi).2
    · intro i₁ _ i₂ _ heq
      exact Fin.ext heq
    · intro m hm
      have hmj : m < j.1 := Finset.mem_range.1 hm
      have hmn : m < n := by omega
      exact ⟨⟨m, hmn⟩, Finset.mem_filter.2 ⟨Finset.mem_univ _, hmj⟩, rfl⟩
    · intro i _
      rfl
  rw [h1, Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  calc (x - r) * (a j * ∑ i ∈ Finset.range j.1, x ^ i * r ^ (j.1 - 1 - i))
      = a j * ((x - r) * ∑ i ∈ Finset.range j.1, x ^ i * r ^ (j.1 - 1 - i)) := by ring
    _ = a j * (x ^ j.1 - r ^ j.1) := by rw [sub_mul_geom_sum]
    _ = a j * x ^ j.1 - a j * r ^ j.1 := by ring

/-- Recurrence connecting consecutive synthetic-division quotient coefficients to `a`. -/
private theorem polyDivQuot_rec {n p : Nat} (a : Fin (n + 1) → ZMod p) (r : ZMod p)
    (i : Fin n) (hnext : i.1 + 1 < n) :
    polyDivQuot a r i - r * polyDivQuot a r ⟨i.1 + 1, hnext⟩ = a i.succ := by
  unfold polyDivQuot
  rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
  have hsingle :
      ∑ j : Fin (n + 1),
        ((if i.1 < j.1 then a j * r ^ (j.1 - 1 - i.1) else 0) -
         r * (if i.1 + 1 < j.1 then a j * r ^ (j.1 - 1 - (i.1 + 1)) else 0)) =
      ∑ j : Fin (n + 1), if j = i.succ then a i.succ else 0 := by
    refine Finset.sum_congr rfl fun j _ => ?_
    by_cases hjeq : j = i.succ
    · subst hjeq
      simp [Fin.val_succ]
    · by_cases hlt : i.1 < j.1
      · have hlt2 : i.1 + 1 < j.1 := by
          have hne : j.1 ≠ i.1 + 1 := fun h => hjeq (Fin.ext h)
          omega
        have hexp : j.1 - 1 - i.1 = (j.1 - 1 - (i.1 + 1)) + 1 := by omega
        simp only [hjeq, ite_false, hlt, hlt2, ite_true, hexp, pow_succ]
        ring
      · have hlt2 : ¬ (i.1 + 1 < j.1) := by omega
        simp [hjeq, hlt, hlt2]
  rw [hsingle]
  simp

/-- Top coefficient of `polyDivQuot` equals the leading coefficient `a ⟨n, _⟩`. -/
private theorem polyDivQuot_last {n p : Nat} (a : Fin (n + 1) → ZMod p) (r : ZMod p)
    (hn : 0 < n) :
    polyDivQuot a r ⟨n - 1, Nat.sub_lt hn Nat.zero_lt_one⟩ = a ⟨n, Nat.lt_succ_self n⟩ := by
  unfold polyDivQuot
  have hsingle :
      ∑ j : Fin (n + 1),
        (if n - 1 < j.1 then a j * r ^ (j.1 - 1 - (n - 1)) else 0) =
      ∑ j : Fin (n + 1), if j = ⟨n, Nat.lt_succ_self n⟩ then a ⟨n, Nat.lt_succ_self n⟩ else 0 := by
    refine Finset.sum_congr rfl fun j _ => ?_
    by_cases hj : j = ⟨n, Nat.lt_succ_self n⟩
    · subst hj
      have hlt : n - 1 < n := Nat.sub_lt hn Nat.zero_lt_one
      simp [hlt]
    · have hnot : ¬ (n - 1 < j.1) := by
        have hne : j.1 ≠ n := fun h => hj (Fin.ext h)
        omega
      simp [hj, hnot]
  rw [hsingle]
  simp

/-- If `polyDivQuot a r = 0` and `polyEvalTarget (n + 1) p a r = 0`, then `a = 0`. -/
private theorem eq_zero_of_polyDivQuot_zero {n p : Nat} (a : Fin (n + 1) → ZMod p) (r : ZMod p)
    (hquot : polyDivQuot a r = 0) (hroot : polyEvalTarget (n + 1) p a r = 0) :
    a = 0 := by
  have hsucc : ∀ i : Fin n, a i.succ = 0 := by
    intro i
    by_cases hnext : i.1 + 1 < n
    · have hrec := polyDivQuot_rec a r i hnext
      have h1 : polyDivQuot a r i = 0 := congrFun hquot i
      have h2 : polyDivQuot a r ⟨i.1 + 1, hnext⟩ = 0 := congrFun hquot ⟨i.1 + 1, hnext⟩
      rw [h1, h2] at hrec
      simpa using hrec.symm
    · have hn : 0 < n := Nat.lt_of_le_of_lt (Nat.zero_le _) i.2
      have hi1 : i.1 = n - 1 := by omega
      have hisucc : i.succ = ⟨n, Nat.lt_succ_self n⟩ := Fin.ext (by simp [Fin.val_succ, hi1]; omega)
      have hlast := polyDivQuot_last a r hn
      have h1 : polyDivQuot a r ⟨n - 1, Nat.sub_lt hn Nat.zero_lt_one⟩ = 0 :=
        congrFun hquot ⟨n - 1, Nat.sub_lt hn Nat.zero_lt_one⟩
      rw [h1] at hlast
      rw [hisucc]
      exact hlast.symm
  have h0 : a 0 = 0 := by
    unfold polyEvalTarget at hroot
    rw [Fin.sum_univ_succ] at hroot
    have htail : ∑ i : Fin n, a i.succ * r ^ i.succ.1 = 0 := by
      refine Finset.sum_eq_zero fun i _ => ?_
      rw [hsucc i, zero_mul]
    rw [htail, add_zero, Fin.val_zero, pow_zero, mul_one] at hroot
    exact hroot
  funext j
  refine Fin.cases h0 hsucc j

/-- **Root-Count Bound over `ZMod p`:** A degree-`< n` polynomial over a prime field `ZMod p`
that vanishes at `≥ n` distinct points is identically zero. -/
theorem polyEvalTarget_eq_zero_of_roots {n p : Nat} [Fact p.Prime]
    (a : Fin n → ZMod p) (S : Finset (ZMod p)) (hcard : n ≤ S.card)
    (hroots : ∀ x ∈ S, polyEvalTarget n p a x = 0) :
    a = 0 := by
  induction n generalizing S with
  | zero =>
      funext j
      exact Fin.elim0 j
  | succ m ih =>
      have hne : S.Nonempty := Finset.card_pos.1 (Nat.lt_of_lt_of_le (Nat.succ_pos m) hcard)
      obtain ⟨r, hr⟩ := hne
      have hroot_r : polyEvalTarget (m + 1) p a r = 0 := hroots r hr
      have hS' : m ≤ (S.erase r).card := by
        rw [Finset.card_erase_of_mem hr]
        omega
      have hq_zero : polyDivQuot a r = 0 := by
        apply ih (polyDivQuot a r) (S.erase r) hS'
        intro x hx
        have hxne : x ≠ r := (Finset.mem_erase.1 hx).1
        have hxS : x ∈ S := (Finset.mem_erase.1 hx).2
        have hmul := sub_mul_polyEval_divQuot a r x
        rw [hroots x hxS, hroot_r, sub_self] at hmul
        have hsub_ne : x - r ≠ 0 := sub_ne_zero.2 hxne
        exact (mul_eq_zero.1 hmul).resolve_left hsub_ne
      exact eq_zero_of_polyDivQuot_zero a r hq_zero hroot_r

/-- **Reed–Solomon Agreement Threshold:** Over a prime field `ZMod p`, any two degree-`< n`
polynomials agreeing on at least `n` points are identical. -/
theorem polyEval_agreement_threshold (n p : Nat) [Fact p.Prime] :
    HasAgreementThreshold (polyEvalTarget n p) n := by
  intro a b hcard
  have hdiff : (fun j => a j - b j) = 0 := by
    apply polyEvalTarget_eq_zero_of_roots (fun j => a j - b j)
      (Finset.univ.filter (fun x : ZMod p => polyEvalTarget n p a x = polyEvalTarget n p b x))
      hcard
    intro x hx
    rw [polyEvalTarget_sub, (Finset.mem_filter.1 hx).2, sub_self]
  funext j
  exact sub_eq_zero.1 (congrFun hdiff j)

/-- **Reed–Solomon Minimum Hamming Distance:** For prime `p ≥ n`, distinct degree-`< n`
polynomials disagree on at least `p - n + 1` points of `ZMod p`. -/
theorem polyEval_min_distance (n p : Nat) [Fact p.Prime] (hnp : n ≤ p) :
    HasMinDistance (polyEvalTarget n p) (p - n + 1) := by
  intro a b hne
  have hlt :
      (Finset.univ.filter (fun x : ZMod p => polyEvalTarget n p a x = polyEvalTarget n p b x)).card < n := by
    by_contra hge
    exact hne (polyEval_agreement_threshold n p a b (Nat.le_of_not_lt hge))
  have hpart :
      (Finset.univ.filter (fun x : ZMod p => polyEvalTarget n p a x = polyEvalTarget n p b x)).card +
      (Finset.univ.filter (fun x : ZMod p => polyEvalTarget n p a x ≠ polyEvalTarget n p b x)).card =
      Fintype.card (ZMod p) := by
    rw [← Finset.card_union_of_disjoint]
    · have hun :
          (Finset.univ.filter (fun x : ZMod p => polyEvalTarget n p a x = polyEvalTarget n p b x)) ∪
          (Finset.univ.filter (fun x : ZMod p => polyEvalTarget n p a x ≠ polyEvalTarget n p b x)) =
          Finset.univ := by
        ext x
        simp [em]
      rw [hun, Finset.card_univ]
    · rw [Finset.disjoint_left]
      intro x hx1 hx2
      exact (Finset.mem_filter.1 hx2).2 (Finset.mem_filter.1 hx1).2
  rw [ZMod.card p] at hpart
  omega

/-- Helper arithmetic bound: if `q ≥ 2^b`, `2^b` is monotone in `b`, and specifically
`2 ^ Nat.log 2 q ≤ q` for every `q ≥ 1`. -/
theorem two_pow_log2_le {q : Nat} (hq : 0 < q) : 2 ^ Nat.log 2 q ≤ q :=
  Nat.pow_log_le_self 2 (Nat.ne_of_gt hq)

/-- Helper arithmetic bound: `b * d ≤ r` follows from `(2 ^ b) ^ d ≤ 2 ^ r`. -/
theorem mul_le_of_pow_le_two_pow {b d r : Nat} (h : (2 ^ b) ^ d ≤ 2 ^ r) :
    b * d ≤ r := by
  rw [← Nat.pow_mul] at h
  exact (Nat.pow_le_pow_iff_right (by omega : 1 < 2)).1 h

/-- Helper arithmetic bound: from `q ^ d ≤ 2 ^ k` with `q ≥ 1`, infer `Nat.log 2 q * d ≤ k`. -/
theorem log2_mul_le_of_pow_le_two_pow {q d k : Nat} (hq : 0 < q) (h : q ^ d ≤ 2 ^ k) :
    Nat.log 2 q * d ≤ k := by
  apply mul_le_of_pow_le_two_pow
  exact le_trans (Nat.pow_le_pow_left (two_pow_log2_le hq) d) h

end PNP.GM07SuccinctCellProbeCore
