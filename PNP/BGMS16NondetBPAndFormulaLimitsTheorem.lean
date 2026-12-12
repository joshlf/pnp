/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.Nat.Log
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import PNP.BGMS16AbstractNeciporukMetaCore
import PNP.BGMS16ISAConstructionsAndBoundsCore
import PNP.Ajtai05BooleanBPCore
import PNP.FMP82FullBasisFormulaCore

/-!
# Nondeterministic, Parity, & Limited-Nondeterminism Nečiporuk Limits (BGMS '16 §§3, 6–8)

This module formalizes all lower bounds, optimality theorems, universal Nečiporuk barriers, and
mandatory paper repairs (`[BGMS16-E1]`, `[BGMS16-E2]`, `[BGMS16-E3]`, `[BGMS16-E6]`) of
Sections 3, 6, 7, and 8 of Paul Beame, Nathan Grosshans, Pierre McKenzie, and Luc Segoufin,
*"Nondeterminism and an abstract formulation of Nečiporuk's lower bound method"*,
*ACM Transactions on Computation Theory (TOCT)* **9**(1), Article 5 (2017,
`doi:10.1145/3013516`; preprint `arXiv:1608.01932v1`, `doi:10.48550/arXiv.1608.01932`):

1. **Sections 3 & 6 — `NBP` & Acyclic `⊕BP` (`[BGMS16-E1]`, `[BGMS16-E2]`, `[BGMS16-E3]`):**
   - Formalizes `semCountNBP` (`N_{sem}`) and `semCountPBP` (`⊕_{sem}`), three kernel-checked
     `decide` refutations (`bgms16_e1_pbp_refutation_A`, `_B`, `_C`) of BGMS '16's broken set-union
     start-collapse on `⊕BP`, the repaired exact block-reduction & Boolean/mod-2 transfer-matrix
     bound (`lemma3_1_weak_neciporuk_nbp_pbp` + `nbp_block_subfuncCount_le` +
     `pbp_block_subfuncCount_le`, yielding `r_{V_i}(f) ≤ 2^{2 s_i² + 3 s_i + 1} < 2^{2(s_i+1)²}`),
     zero-Stirling `Proposition 3.2`, `Proposition 3.3`, `Corollary 3.6`, `Theorem 3.7`,
     `Proposition 6.1`, `Proposition 6.2` (`Ω(n^{3/2} / log₂ n)` for `ED_n` and `ISA_n`),
     `[BGMS16-E3]`-repaired `Proposition 6.3` (with `m = 4` refutation via `bStep3`), and
     `[BGMS16-E2]`-repaired `Theorem 6.4` (`x₀ = 2^{16}`, plus `x = 8, 15` refutations of `2^8`).
2. **Section 7 — `δ-LNBP` & Deterministic `BP` (`[BGMS16-E6]`):**
   - Proves the exact deterministic `BoolBP` block subfunction bound
     `subfuncCount B.eval V ≤ (s_i + 2) * (s_i + 1) ^ (2 * s_i)` on live
     `Ajtai05BooleanBPCore.BoolBP`.
   - Defines `hLNBP`, `bLNBP`, `bBP`, and `gammaLNBP`, and proves `Proposition 7.1`,
     `Proposition 7.2` (with zero-calculus pure-rational `c = 1/32` `[BGMS16-E6]` repair),
     `Proposition 7.3`, and `Theorem 7.4` (`Θ(Γ_{LNBP}(n, Δ(n)))` and `Θ(n² / log₂² n)`).
3. **Section 8 — `δ-LNBF` & Full-Basis Binary Formulas `BF` (`[BGMS16-E6]`):**
   - Proves the sharp structural-induction `B2Form` subfunction bound
     `subfuncCount φ.eval V ≤ 4 ^ (2 * s_i - 1) ≤ 2 ^ (4 * s_i)` on live
     `FMP82FullBasisFormulaCore.B2Form`.
   - Defines `hLNBF`, `bLNBF`, and `bBF`, and proves `Proposition 8.1` (with outer-ceiling
     `[BGMS16-E6]` handling for `r < 2^{16}`), `Proposition 8.2`, `Proposition 8.3`, and
     `Theorem 8.4` (`Θ(max{n² / (2^{Δ(n)} log₂ n), n})` and `Θ(n² / log₂ n)`).
-/

set_option autoImplicit false

namespace PNP.BGMS16NondetBPAndFormulaLimitsTheorem

open scoped BigOperators
open PNP.BGMS16AbstractNeciporukMetaCore
open PNP.BGMS16ISAConstructionsAndBoundsCore
open PNP.Ajtai05BooleanBPCore (BoolBP stepFrom)
open PNP.FMP82FullBasisFormulaCore (B2Form)
open PNP.GR20NechiporukLowerBoundsAndModelsCore (restrictInput subfunc subfuncSet subfuncCount)
open PNP.KarchmerWigderson93NeciporukEDLowerBound (edBlock edBalancedFn elemDistinctFn)

/-! ## Section 1: Sections 3 & 6 — `NBP` & Acyclic `⊕BP` (`[BGMS16-E1]`, `[BGMS16-E2]`, `[BGMS16-E3]`) -/

open scoped Classical in
/-- Finite set of all `n`-ary Boolean functions with `NBP(f) ≤ s`. -/
noncomputable def semSetNBP (n s : Nat) : Finset (BoolFn n) :=
  Finset.univ.filter fun f => nbpMeasure.cost f ≤ s

/-- Semantic counting function `N_{sem}(n, s)` (BGMS '16 §3): number of distinct `n`-ary
Boolean functions computable by an `NBP` of size at most `s`. -/
noncomputable def semCountNBP (n s : Nat) : Nat := (semSetNBP n s).card

open scoped Classical in
/-- Finite set of all `n`-ary Boolean functions with acyclic `⊕BP(f) ≤ s`. -/
noncomputable def semSetPBP (n s : Nat) : Finset (BoolFn n) :=
  Finset.univ.filter fun f => pbpMeasure.cost f ≤ s

/-- Semantic counting function `⊕_{sem}(n, s)` (BGMS '16 §3): number of distinct `n`-ary
Boolean functions computable by an acyclic `⊕BP` of size at most `s`. -/
noncomputable def semCountPBP (n s : Nat) : Nat := (semSetPBP n s).card

/-- `semCountNBP n s` is non-decreasing in `s`. -/
theorem semCountNBP_mono_size {n s₁ s₂ : Nat} (h : s₁ ≤ s₂) :
    semCountNBP n s₁ ≤ semCountNBP n s₂ := by
  classical
  exact Finset.card_le_card fun f hf => by
    simp only [semSetNBP, Finset.mem_filter, Finset.mem_univ, true_and] at hf ⊢
    exact le_trans hf h

/-- `semCountPBP n s` is non-decreasing in `s`. -/
theorem semCountPBP_mono_size {n s₁ s₂ : Nat} (h : s₁ ≤ s₂) :
    semCountPBP n s₁ ≤ semCountPBP n s₂ := by
  classical
  exact Finset.card_le_card fun f hf => by
    simp only [semSetPBP, Finset.mem_filter, Finset.mem_univ, true_and] at hf ⊢
    exact le_trans hf h

private def liftVertexNBP {n n' : Nat} (hn : n ≤ n') (P : VertexNBP n) : VertexNBP n' where
  size := P.size
  start := P.start
  var := fun u => Fin.castLE hn (P.var u)
  arc := P.arc

private theorem liftVertexNBP_nbpReach {n n' : Nat} (hn : n ≤ n') (P : VertexNBP n)
    (x : Fin n' → Bool) (u v : BPState P.size) :
    (liftVertexNBP hn P).nbpReach x u v ↔ P.nbpReach (fun i => x (Fin.castLE hn i)) u v := by
  have hfun : (liftVertexNBP hn P).step x = P.step (fun i => x (Fin.castLE hn i)) := by
    funext w₁ w₂; cases w₁ <;> rfl
  unfold VertexNBP.nbpReach; rw [hfun]
  exact Iff.rfl

private theorem liftVertexNBP_pbpPathsNat {n n' : Nat} (hn : n ≤ n') (P : VertexNBP n)
    (x : Fin n' → Bool) (w : BPState P.size) :
    (liftVertexNBP hn P).pbpPathsNat x w = P.pbpPathsNat (fun i => x (Fin.castLE hn i)) w := by
  have haux : ∀ k (w : BPState P.size), (liftVertexNBP hn P).pbpPathsAux x k w =
      P.pbpPathsAux (fun i => x (Fin.castLE hn i)) k w := by
    intro k; induction k with
    | zero => intro _; rfl
    | succ k ih =>
      intro w; cases w with
      | sink _ => rfl
      | node u =>
        change (∑ v : BPState P.size, if P.arc (x (Fin.castLE hn (P.var u))) u v then
            (liftVertexNBP hn P).pbpPathsAux x k v else 0) =
          ∑ v : BPState P.size, if P.arc (x (Fin.castLE hn (P.var u))) u v then
            P.pbpPathsAux (fun i => x (Fin.castLE hn i)) k v else 0
        exact Finset.sum_congr rfl fun v _ => by rw [ih v]
  exact haux (P.size + 1) w

private theorem enlargeFn_injective {n₁ n₂ : Nat} (hn : n₁ ≤ n₂) :
    Function.Injective (fun f : BoolFn n₁ => enlargeFn f hn) := by
  intro f₁ f₂ h; funext a
  let x : Fin n₂ → Bool := fun i => if hlt : i.val < n₁ then a ⟨i.val, hlt⟩ else false
  have heq : (fun i : Fin n₁ => x (Fin.castLE hn i)) = a := by funext i; simp [x, i.isLt]
  simpa [enlargeFn, heq] using congrFun h x

/-- `semCountNBP n s` is non-decreasing in arity `n`. -/
theorem semCountNBP_mono_arity {n₁ n₂ s : Nat} (hn : n₁ ≤ n₂) :
    semCountNBP n₁ s ≤ semCountNBP n₂ s := by
  classical
  have hsub : (semSetNBP n₁ s).image (fun f => enlargeFn f hn) ⊆ semSetNBP n₂ s := by
    intro g hg; rcases Finset.mem_image.mp hg with ⟨f, hf, rfl⟩
    simp only [semSetNBP, Finset.mem_filter, Finset.mem_univ, true_and] at hf ⊢
    obtain ⟨P, hsz, hcomp⟩ := exists_min_nbp f
    exact le_trans (nbpMeasure_le (liftVertexNBP hn P) fun x =>
      (liftVertexNBP_nbpReach hn P x P.start (.sink true)).trans (hcomp _)) (le_trans hsz hf)
  calc semCountNBP n₁ s = ((semSetNBP n₁ s).image (fun f => enlargeFn f hn)).card :=
          (Finset.card_image_of_injective _ (enlargeFn_injective hn)).symm
    _ ≤ semCountNBP n₂ s := Finset.card_le_card hsub

/-- `semCountPBP n s` is non-decreasing in arity `n`. -/
theorem semCountPBP_mono_arity {n₁ n₂ s : Nat} (hn : n₁ ≤ n₂) :
    semCountPBP n₁ s ≤ semCountPBP n₂ s := by
  classical
  have hsub : (semSetPBP n₁ s).image (fun f => enlargeFn f hn) ⊆ semSetPBP n₂ s := by
    intro g hg; rcases Finset.mem_image.mp hg with ⟨f, hf, rfl⟩
    simp only [semSetPBP, Finset.mem_filter, Finset.mem_univ, true_and] at hf ⊢
    obtain ⟨P, hsz, hcomp⟩ := exists_min_pbp f
    have hcomp' : (liftVertexNBP hn P).ComputesPBP (enlargeFn f hn) := ⟨hcomp.1, fun x => by
      unfold VertexNBP.evalPBP
      change decide ((liftVertexNBP hn P).pbpPathsNat x P.start % 2 = 1) = _
      rw [liftVertexNBP_pbpPathsNat hn P x P.start]; exact hcomp.2 _⟩
    exact le_trans (pbpMeasure_le (liftVertexNBP hn P) hcomp') (le_trans hsz hf)
  calc semCountPBP n₁ s = ((semSetPBP n₁ s).image (fun f => enlargeFn f hn)).card :=
          (Finset.card_image_of_injective _ (enlargeFn_injective hn)).symm
    _ ≤ semCountPBP n₂ s := Finset.card_le_card hsub

/-! ### `[BGMS16-E1]` Formal `decide` Refutations of BGMS '16's Set-Union `⊕BP` Start-Collapse -/

/-- Counterexample A (`[BGMS16-E1]`): 3-vertex acyclic `⊕BP` on `2` variables (`x₀ ∈ V₁`, `x₁ ∉ V₁`)
where fixing `x₁ = true` makes nodes `1, 2` reachable from start `0` while arc `1 →¹ 2` already
exists. BGMS '16's set-union start-collapse merges duplicate `1 →¹ 2` arcs, changing `3 ≡ 1` paths
to `2 ≡ 0 (mod 2)` paths on `(x₀, x₁) = (true, true)`. -/
def bgms16E1ProgA : VertexNBP 2 where
  size := 3
  start := .node ⟨0, by decide⟩
  var := fun u => if u.val = 0 then ⟨1, by decide⟩ else ⟨0, by decide⟩
  arc := fun a u w =>
    match u.val, a, w with
    | 0, true, .node v => decide (v.val = 1 ∨ v.val = 2)
    | 1, true, .node v => decide (v.val = 2)
    | 1, true, .sink true => true
    | 2, true, .sink true => true
    | _, _, _ => false

/-- BGMS '16's literal set-union start-collapse of `bgms16E1ProgA` under `ρ(x₁) = true`
(picking `1` as new start and adding `0`/`1`-arcs `1 → 2` by set union). -/
def bgms16E1ProgA_brokenCollapse : VertexNBP 1 where
  size := 2
  start := .node ⟨0, by decide⟩
  var := fun _ => ⟨0, by decide⟩
  arc := fun a u w =>
    match u.val, a, w with
    | 0, false, .node v => decide (v.val = 1)
    | 0, true, .node v => decide (v.val = 1)
    | 0, true, .sink true => true
    | 1, true, .sink true => true
    | _, _, _ => false

/-- **`[BGMS16-E1]` Kernel-Checked `decide` Refutation A (Duplicate-Arc Parity Collapse):**
`bgms16E1ProgA` is acyclic and has `3` accepting paths (`evalPBP = true`) on `(true, true)`, while
BGMS '16's set-union start-collapse has `2` accepting paths (`evalPBP = false`). -/
theorem bgms16_e1_pbp_refutation_A :
    bgms16E1ProgA.IsAcyclic ∧
    bgms16E1ProgA_brokenCollapse.IsAcyclic ∧
    bgms16E1ProgA.pbpPathsNat (fun _ => true) bgms16E1ProgA.start = 3 ∧
    bgms16E1ProgA.evalPBP (fun _ => true) = true ∧
    bgms16E1ProgA_brokenCollapse.pbpPathsNat (fun _ => true) bgms16E1ProgA_brokenCollapse.start = 2 ∧
    bgms16E1ProgA_brokenCollapse.evalPBP (fun _ => true) = false ∧
    bgms16E1ProgA.evalPBP (fun _ => true) ≠ bgms16E1ProgA_brokenCollapse.evalPBP (fun _ => true) := by
  refine ⟨?_, ?_, by decide, by decide, by decide, by decide, by decide⟩
  · intro a u v h; fin_cases u <;> fin_cases v <;> cases a <;> simp [bgms16E1ProgA] at h ⊢
  · intro a u v h; fin_cases u <;> fin_cases v <;> cases a <;> simp [bgms16E1ProgA_brokenCollapse] at h ⊢

/-- Counterexample B (`[BGMS16-E1]`): 2-vertex acyclic `⊕BP` where `s →_ρ t₁` directly produces
the **non-constant** subfunction `¬x₀` under `ρ(x₁) = true`, refuting BGMS '16's claim that direct
start-to-sink paths only yield constant subfunctions. -/
def bgms16E1ProgB : VertexNBP 2 where
  size := 2
  start := .node ⟨0, by decide⟩
  var := fun u => if u.val = 0 then ⟨1, by decide⟩ else ⟨0, by decide⟩
  arc := fun a u w =>
    match u.val, a, w with
    | 0, true, .node v => decide (v.val = 1)
    | 0, true, .sink true => true
    | 1, true, .sink true => true
    | _, _, _ => false

/-- BGMS '16's literal start-collapse of `bgms16E1ProgB` under `ρ(x₁) = true` (drops `0 → t₁`). -/
def bgms16E1ProgB_brokenCollapse : VertexNBP 1 where
  size := 1
  start := .node ⟨0, by decide⟩
  var := fun _ => ⟨0, by decide⟩
  arc := fun a _ w => match a, w with | true, .sink true => true | _, _ => false

/-- **`[BGMS16-E1]` Kernel-Checked `decide` Refutation B (Direct `s →_ρ t₁` Non-Constant Subfunction):**
Under `ρ(x₁) = true`, `bgms16E1ProgB` computes `¬x₀` (non-constant), while dropping the direct
`s →_ρ t₁` path computes `x₀`. -/
theorem bgms16_e1_pbp_refutation_B :
    bgms16E1ProgB.IsAcyclic ∧
    bgms16E1ProgB.evalPBP (fun i => if i.val = 0 then false else true) = true ∧
    bgms16E1ProgB.evalPBP (fun i => if i.val = 0 then true else true) = false ∧
    bgms16E1ProgB_brokenCollapse.evalPBP (fun _ => false) = false ∧
    bgms16E1ProgB_brokenCollapse.evalPBP (fun _ => true) = true := by
  refine ⟨?_, by decide, by decide, by decide, by decide⟩
  intro a u v h; fin_cases u <;> fin_cases v <;> cases a <;> simp [bgms16E1ProgB] at h ⊢

/-- Counterexample C (`[BGMS16-E1]`): 3-vertex acyclic `⊕BP` where two outside-`V₁` paths from node
`0` (`x₀`) to `t₁` cancel modulo `2` under `ρ(x₁) = true`, whereas existential reachability adds a
spurious arc `0 →¹ t₁`. -/
def bgms16E1ProgC : VertexNBP 2 where
  size := 3
  start := .node ⟨0, by decide⟩
  var := fun u => if u.val = 0 then ⟨0, by decide⟩ else ⟨1, by decide⟩
  arc := fun a u w =>
    match u.val, a, w with
    | 0, true, .node v => decide (v.val = 1 ∨ v.val = 2)
    | 1, true, .sink true => true
    | 2, true, .sink true => true
    | _, _, _ => false

/-- BGMS '16's literal existential-reachability collapse of `bgms16E1ProgC` under `ρ(x₁) = true`. -/
def bgms16E1ProgC_brokenCollapse : VertexNBP 1 where
  size := 1
  start := .node ⟨0, by decide⟩
  var := fun _ => ⟨0, by decide⟩
  arc := fun a _ w => match a, w with | true, .sink true => true | _, _ => false

/-- **`[BGMS16-E1]` Kernel-Checked `decide` Refutation C (Mod-2 Canceling Outside Paths):**
Under `ρ(x₁) = true`, `bgms16E1ProgC` has `2 ≡ 0 (mod 2)` accepting paths on `x₀ = true`
(`evalPBP = false`), while existential reachability yields `1` path (`evalPBP = true`). -/
theorem bgms16_e1_pbp_refutation_C :
    bgms16E1ProgC.IsAcyclic ∧
    bgms16E1ProgC.pbpPathsNat (fun _ => true) bgms16E1ProgC.start = 2 ∧
    bgms16E1ProgC.evalPBP (fun _ => true) = false ∧
    bgms16E1ProgC_brokenCollapse.evalPBP (fun _ => true) = true := by
  refine ⟨?_, by decide, by decide, by decide⟩
  intro a u v h; fin_cases u <;> fin_cases v <;> cases a <;> simp [bgms16E1ProgC] at h ⊢

/-! ### Repaired `NBP` & Acyclic `⊕BP` Transfer-Matrix & Exact Block-Reduction Bounds -/

/-- Set of non-sink vertices of `P` whose queried variable lies in block `V`. -/
def nbpBlockVerts {n : Nat} (P : VertexNBP n) (V : Finset (Fin n)) : Finset (Fin P.size) :=
  Finset.univ.filter fun u => P.var u ∈ V

/-- Sum of block vertex counts across any partition `V` is at most `P.size`. -/
theorem sum_nbpBlockVerts_le {n p : Nat} (P : VertexNBP n) {V : Fin p → Finset (Fin n)}
    (hV : IsPartition V) :
    ∑ i : Fin p, (nbpBlockVerts P (V i)).card ≤ P.size := by
  have hdisj : ∀ i ∈ (Finset.univ : Finset (Fin p)), ∀ j ∈ (Finset.univ : Finset (Fin p)),
      i ≠ j → Disjoint (nbpBlockVerts P (V i)) (nbpBlockVerts P (V j)) := by
    intro i _ j _ hij; rw [Finset.disjoint_left]; intro u h1 h2
    exact Finset.disjoint_left.mp (hV.2.1 hij) (Finset.mem_filter.mp h1).2 (Finset.mem_filter.mp h2).2
  rw [← Finset.card_biUnion hdisj]
  calc (Finset.univ.biUnion fun i : Fin p => nbpBlockVerts P (V i)).card
      ≤ (Finset.univ : Finset (Fin P.size)).card := Finset.card_le_card (Finset.subset_univ _)
    _ = P.size := Finset.card_fin P.size

/-- Every variable `i` on which `f` depends must label at least one vertex of any `NBP` computing `f`. -/
theorem exists_var_of_dependsOn_nbp {n : Nat} {P : VertexNBP n} {f : BoolFn n}
    (hP : P.ComputesNBP f) {i : Fin n} (hdep : DependsOn f i) :
    ∃ u : Fin P.size, P.var u = i := by
  by_contra hnone; push Not at hnone
  rcases hdep with ⟨x, hne⟩
  let x' := Function.update x i (!x i)
  have hfun : P.step x = P.step x' := by
    funext w₁ w₂; cases w₁ with
    | sink _ => rfl
    | node u =>
      have hbit : x' (P.var u) = x (P.var u) := Function.update_of_ne (hnone u) _ x
      simp [VertexNBP.step, hbit]
  have hreach_eq : P.nbpReach x P.start (.sink true) ↔ P.nbpReach x' P.start (.sink true) := by
    unfold VertexNBP.nbpReach; rw [hfun]
  exact hne (Bool.eq_iff_iff.mpr ((hP x).symm.trans (hreach_eq.trans (hP x'))))

/-- Every variable `i` on which `f` depends must label at least one vertex of any acyclic `⊕BP`
computing `f`. -/
theorem exists_var_of_dependsOn_pbp {n : Nat} {P : VertexNBP n} {f : BoolFn n}
    (hP : P.ComputesPBP f) {i : Fin n} (hdep : DependsOn f i) :
    ∃ u : Fin P.size, P.var u = i := by
  by_contra hnone; push Not at hnone
  rcases hdep with ⟨x, hne⟩
  let x' := Function.update x i (!x i)
  have haux : ∀ k w, P.pbpPathsAux x k w = P.pbpPathsAux x' k w := by
    intro k; induction k with
    | zero => intro _; rfl
    | succ k ih =>
      intro w; cases w with
      | sink _ => rfl
      | node u =>
        have hbit : x' (P.var u) = x (P.var u) := Function.update_of_ne (hnone u) _ x
        simp only [VertexNBP.pbpPathsAux, hbit]
        exact Finset.sum_congr rfl fun v _ => by rw [ih v]
  have heval : P.evalPBP x = P.evalPBP x' := by
    unfold VertexNBP.evalPBP VertexNBP.pbpPathsNat; rw [haux (P.size + 1) P.start]
  rw [hP.2 x, hP.2 x'] at heval; exact hne heval

private def blockFrom {n : Nat} (V : Finset (Fin n)) (eV : Fin V.card ≃ V)
    (y' : Fin V.card → Bool) : Fin n → Bool :=
  fun i => if hi : i ∈ V then y' (eV.symm ⟨i, hi⟩) else false

private def blockTo {n : Nat} (V : Finset (Fin n)) (eV : Fin V.card ≃ V)
    (y : Fin n → Bool) : Fin V.card → Bool :=
  fun t => y (eV t).val

private theorem subfuncCount_le_card_of_blockSet {n : Nat} (f : BoolFn n) (V : Finset (Fin n))
    (eV : Fin V.card ≃ V) (S : Finset (BoolFn V.card))
    (hmem : ∀ ρ : Fin n → Bool, (fun y' => subfunc f V ρ (blockFrom V eV y')) ∈ S) :
    subfuncCount f V ≤ S.card := by
  classical
  let phi : ((Fin n → Bool) → Bool) → BoolFn V.card := fun g y' => g (blockFrom V eV y')
  have hinj : Set.InjOn phi (subfuncSet f V : Set ((Fin n → Bool) → Bool)) := by
    intro g₁ hg₁ g₂ hg₂ heq
    rcases Finset.mem_image.mp hg₁ with ⟨ρ₁, _, rfl⟩
    rcases Finset.mem_image.mp hg₂ with ⟨ρ₂, _, rfl⟩
    funext y
    have h1 := congrFun heq (blockTo V eV y)
    have harg : ∀ ρ, restrictInput V ρ (blockFrom V eV (blockTo V eV y)) = restrictInput V ρ y := by
      intro ρ; funext i; by_cases hi : i ∈ V
      · simp only [restrictInput, blockFrom, blockTo, hi, ↓reduceIte, ↓reduceDIte]
        have hv : (eV (eV.symm ⟨i, hi⟩)).val = i := congrArg Subtype.val (eV.apply_symm_apply ⟨i, hi⟩)
        rw [hv]
      · simp [restrictInput, hi]
    simpa [phi, subfunc, harg] using h1
  have hsub : (subfuncSet f V).image phi ⊆ S := by
    intro h hh; rcases Finset.mem_image.mp hh with ⟨g, hg, rfl⟩
    rcases Finset.mem_image.mp hg with ⟨ρ, _, rfl⟩; exact hmem ρ
  calc subfuncCount f V = ((subfuncSet f V).image phi).card := (Finset.card_image_of_injOn hinj).symm
    _ ≤ S.card := Finset.card_le_card hsub

/-- **Repaired `NBP` Block Reduction & Boolean Transfer-Matrix Bound (`nbp_block_subfuncCount_le`,
`[BGMS16-E1]`):** For any (possibly cyclic) `P : VertexNBP n` computing `f` under `NBP` semantics
and any block `V`, setting `s := (nbpBlockVerts P V).card`, we have both:
1. `subfuncCount f V ≤ semCountNBP V.card s` (repaired `Lemma 3.1`, zero vertex overhead); and
2. `subfuncCount f V ≤ 2 ^ (2 * s ^ 2 + 3 * s + 1)` (direct Boolean transfer-matrix count). -/
theorem nbp_block_subfuncCount_le {n : Nat} (P : VertexNBP n) (f : BoolFn n)
    (hP : P.ComputesNBP f) (V : Finset (Fin n)) :
    let s := (nbpBlockVerts P V).card
    subfuncCount f V ≤ semCountNBP V.card s ∧
    subfuncCount f V ≤ 2 ^ (2 * s ^ 2 + 3 * s + 1) := by
  classical
  intro s
  let U := nbpBlockVerts P V
  let eU : Fin s ≃ U := U.equivFin.symm
  let eV : Fin V.card ≃ V := V.equivFin.symm
  let uOf (j : Fin s) : Fin P.size := (eU j).val
  have huInV : ∀ j : Fin s, P.var (uOf j) ∈ V := fun j => (Finset.mem_filter.mp (eU j).2).2
  let outStep (ρ : Fin n → Bool) : BPState P.size → BPState P.size → Prop
    | .sink _, _ => False
    | .node u, w₂ => P.var u ∉ V ∧ P.arc (ρ (P.var u)) u w₂ = true
  let outReach (ρ : Fin n → Bool) := Relation.ReflTransGen (outStep ρ)
  let TMType := Bool × (Fin s → Bool) × (Bool → Fin s → Fin s → Bool) × (Bool → Fin s → Bool)
  let mkTM (ρ : Fin n → Bool) : TMType :=
    (decide (outReach ρ P.start (.sink true)),
     fun j => decide (outReach ρ P.start (.node (uOf j))),
     fun a j k => decide (∃ w, P.arc a (uOf j) w = true ∧ outReach ρ w (.node (uOf k))),
     fun a j => decide (∃ w, P.arc a (uOf j) w = true ∧ outReach ρ w (.sink true)))
  have hout_implies_nbp : ∀ (ρ y : Fin n → Bool) (w₁ w₂ : BPState P.size),
      outReach ρ w₁ w₂ → P.nbpReach (restrictInput V ρ y) w₁ w₂ := by
    intro ρ y w₁ w₂ h
    induction h using Relation.ReflTransGen.head_induction_on with
    | refl => exact Relation.ReflTransGen.refl
    | @head a b hstep _ ih =>
      cases a with
      | sink _ => exact False.elim hstep
      | node u =>
        refine Relation.ReflTransGen.head ?_ ih
        show P.arc (restrictInput V ρ y (P.var u)) u b = true
        simp [restrictInput, hstep.1, hstep.2]
  have hsplit : ∀ (ρ y : Fin n → Bool) (w : BPState P.size),
      P.nbpReach (restrictInput V ρ y) w (.sink true) →
      outReach ρ w (.sink true) ∨
        ∃ j : Fin s, outReach ρ w (.node (uOf j)) ∧
          P.nbpReach (restrictInput V ρ y) (.node (uOf j)) (.sink true) := by
    intro ρ y w h
    induction h using Relation.ReflTransGen.head_induction_on with
    | refl => exact Or.inl Relation.ReflTransGen.refl
    | @head a b hstep hrest ih =>
      cases a with
      | sink _ => exact False.elim hstep
      | node u =>
        by_cases huV : P.var u ∈ V
        · have huU : u ∈ U := Finset.mem_filter.mpr ⟨Finset.mem_univ u, huV⟩
          let j := eU.symm ⟨u, huU⟩
          have hj : uOf j = u := congrArg Subtype.val (eU.apply_symm_apply ⟨u, huU⟩)
          exact Or.inr ⟨j, hj ▸ Relation.ReflTransGen.refl, hj ▸ Relation.ReflTransGen.head hstep hrest⟩
        · have hstep' : outStep ρ (.node u) b := ⟨huV, by simpa [VertexNBP.step, restrictInput, huV] using hstep⟩
          rcases ih with hout | ⟨j, hbj, hjacc⟩
          · exact Or.inl (Relation.ReflTransGen.head hstep' hout)
          · exact Or.inr ⟨j, Relation.ReflTransGen.head hstep' hbj, hjacc⟩
  let buildProg (tm : TMType) : VertexNBP V.card :=
    if tm.1 = true then
      { size := 0, start := .sink true, var := Fin.elim0, arc := fun _ => Fin.elim0 }
    else if hex : ∃ j : Fin s, tm.2.1 j = true then
      let j₀ := Classical.choose hex
      { size := s, start := .node j₀, var := fun j => eV.symm ⟨P.var (uOf j), huInV j⟩
        arc := fun a j w => match w with
          | .sink false => false | .sink true => tm.2.2.2 a j
          | .node k => if j = j₀ then tm.2.2.1 a j₀ k || tm.2.1 k else tm.2.2.1 a j k }
    else
      { size := 0, start := .sink false, var := Fin.elim0, arc := fun _ => Fin.elim0 }
  have hbuild_sz : ∀ tm : TMType, (buildProg tm).size ≤ s := by
    intro tm; dsimp only [buildProg]
    by_cases h1 : tm.1 = true
    · simp [h1]
    · by_cases h2 : ∃ j : Fin s, tm.2.1 j = true
      · simp [h1, h2]
      · simp [h1, h2]
  have hbuild_comp : ∀ (ρ y : Fin n → Bool),
      (buildProg (mkTM ρ)).nbpReach (blockTo V eV y) (buildProg (mkTM ρ)).start (.sink true) ↔
        subfunc f V ρ y = true := by
    intro ρ y
    let x := restrictInput V ρ y; let y' := blockTo V eV y
    have hy'_var : ∀ j : Fin s, y' (eV.symm ⟨P.var (uOf j), huInV j⟩) = x (P.var (uOf j)) := by
      intro j; dsimp only [y', blockTo, x, restrictInput]; simp only [huInV j, ↓reduceIte]
      have hv : (eV (eV.symm ⟨P.var (uOf j), huInV j⟩)).val = P.var (uOf j) :=
        congrArg Subtype.val (eV.apply_symm_apply ⟨P.var (uOf j), huInV j⟩)
      rw [hv]
    rw [show (subfunc f V ρ y = true) ↔ P.nbpReach x P.start (.sink true) from (hP x).symm]
    let accepts (R : VertexNBP V.card) : Prop := R.nbpReach y' R.start (.sink true)
    change accepts (buildProg (mkTM ρ)) ↔ P.nbpReach x P.start (.sink true)
    dsimp only [buildProg]
    by_cases hc0 : (mkTM ρ).1 = true
    · simp only [hc0, ↓reduceIte]; dsimp only [accepts]
      exact ⟨fun _ => hout_implies_nbp ρ y _ _ (decide_eq_true_eq.mp hc0), fun _ => Relation.ReflTransGen.refl⟩
    · simp only [hc0]
      by_cases hex : ∃ j : Fin s, (mkTM ρ).2.1 j = true
      · simp only [hex, ↓reduceDIte]; dsimp only [accepts]
        let j₀ := Classical.choose hex
        have hj0 : (mkTM ρ).2.1 j₀ = true := Classical.choose_spec hex
        let Q : VertexNBP V.card :=
          { size := s, start := .node j₀, var := fun j => eV.symm ⟨P.var (uOf j), huInV j⟩
            arc := fun a j w => match w with
              | .sink false => false | .sink true => (mkTM ρ).2.2.2 a j
              | .node k => if j = j₀ then (mkTM ρ).2.2.1 a j₀ k || (mkTM ρ).2.1 k else (mkTM ρ).2.2.1 a j k }
        change Q.nbpReach y' (.node j₀) (.sink true) ↔ P.nbpReach x P.start (.sink true)
        have hstep_P_of_MB : ∀ (j : Fin s) (w : BPState s),
            (match w with
              | .sink false => False
              | .sink true => (mkTM ρ).2.2.2 (x (P.var (uOf j))) j = true
              | .node k => (mkTM ρ).2.2.1 (x (P.var (uOf j))) j k = true) →
            P.nbpReach x (.node (uOf j)) (match w with | .sink b => .sink b | .node k => .node (uOf k)) := by
          intro j w h; cases w with
          | sink b =>
            cases b
            · exact False.elim h
            · rcases decide_eq_true_eq.mp h with ⟨mid, hmid, hout⟩
              exact Relation.ReflTransGen.head hmid (hout_implies_nbp ρ y mid (.sink true) hout)
          | node k =>
            rcases decide_eq_true_eq.mp h with ⟨mid, hmid, hout⟩
            exact Relation.ReflTransGen.head hmid (hout_implies_nbp ρ y mid (.node (uOf k)) hout)
        have hP_to_Q : ∀ (w : BPState P.size), P.nbpReach x w (.sink true) →
            outReach ρ w (.sink true) ∨
              ∃ j : Fin s, outReach ρ w (.node (uOf j)) ∧ Q.nbpReach y' (.node j) (.sink true) := by
          intro w hr; induction hr using Relation.ReflTransGen.head_induction_on with
          | refl => exact Or.inl Relation.ReflTransGen.refl
          | @head a b hstep _ ih =>
            cases a with
            | sink _ => exact False.elim hstep
            | node u =>
              by_cases huV : P.var u ∈ V
              · have huU : u ∈ U := Finset.mem_filter.mpr ⟨Finset.mem_univ u, huV⟩
                let j := eU.symm ⟨u, huU⟩
                have hj : uOf j = u := congrArg Subtype.val (eU.apply_symm_apply ⟨u, huU⟩)
                have hstep' : P.arc (x (P.var (uOf j))) (uOf j) b = true := by simpa [VertexNBP.step, hj] using hstep
                refine Or.inr ⟨j, hj ▸ Relation.ReflTransGen.refl, ?_⟩
                rcases ih with hbout | ⟨k, hbk, hqk⟩
                · exact Relation.ReflTransGen.single (by
                    show Q.arc (y' (Q.var j)) j (.sink true) = true
                    dsimp only [Q]; rw [hy'_var j]; exact decide_eq_true ⟨b, hstep', hbout⟩)
                · have hM : (mkTM ρ).2.2.1 (x (P.var (uOf j))) j k = true := decide_eq_true ⟨b, hstep', hbk⟩
                  refine Relation.ReflTransGen.head ?_ hqk
                  show Q.arc (y' (Q.var j)) j (.node k) = true
                  dsimp only [Q]; rw [hy'_var j]
                  by_cases hjj : j = j₀
                  · rw [hjj] at hM; simp [hjj, hM]
                  · simp [hjj, hM]
              · have hstep' : outStep ρ (.node u) b :=
                  ⟨huV, by simpa [VertexNBP.step, x, restrictInput, huV] using hstep⟩
                rcases ih with hbout | ⟨k, hbk, hqk⟩
                · exact Or.inl (Relation.ReflTransGen.head hstep' hbout)
                · exact Or.inr ⟨k, Relation.ReflTransGen.head hstep' hbk, hqk⟩
        constructor
        · have hQ_to_P : ∀ w : BPState s, Q.nbpReach y' w (.sink true) →
              P.nbpReach x P.start (.sink true) ∨
                (match w with | .sink b => b = true | .node j => P.nbpReach x (.node (uOf j)) (.sink true)) := by
            intro w hr; induction hr using Relation.ReflTransGen.head_induction_on with
            | refl => exact Or.inr rfl
            | @head a b hstep _ ih =>
              cases a with
              | sink _ => exact False.elim hstep
              | node j =>
                rcases ih with hstart | hb
                · exact Or.inl hstart
                · have harc : Q.arc (x (P.var (uOf j))) j b = true := by
                    simpa [VertexNBP.step, Q, hy'_var j] using hstep
                  cases b with
                  | sink sb =>
                    cases sb
                    · simp [Q] at harc
                    · exact Or.inr (hstep_P_of_MB j (.sink true) harc)
                  | node k =>
                    dsimp only [Q] at harc
                    by_cases hjj : j = j₀
                    · subst hjj; simp only [↓reduceIte, Bool.or_eq_true] at harc
                      rcases harc with hM | hαk
                      · exact Or.inr (Relation.ReflTransGen.trans (hstep_P_of_MB j₀ (.node k) hM) hb)
                      · exact Or.inl (Relation.ReflTransGen.trans
                          (hout_implies_nbp ρ y _ _ (decide_eq_true_eq.mp hαk)) hb)
                    · simp only [hjj, ↓reduceIte] at harc
                      exact Or.inr (Relation.ReflTransGen.trans (hstep_P_of_MB j (.node k) harc) hb)
          intro hq
          rcases hQ_to_P (.node j₀) hq with hstart | hj0acc
          · exact hstart
          · exact Relation.ReflTransGen.trans (hout_implies_nbp ρ y _ _ (decide_eq_true_eq.mp hj0)) hj0acc
        · intro hPacc
          rcases hP_to_Q P.start hPacc with h0 | ⟨j, houtj, hqj⟩
          · exact False.elim (hc0 (decide_eq_true h0))
          · by_cases hjj : j = j₀
            · subst hjj; exact hqj
            · refine Relation.ReflTransGen.head ?_ hqj
              show Q.arc (y' (Q.var j₀)) j₀ (.node j) = true
              dsimp only [Q]; simp only [↓reduceIte, Bool.or_eq_true]
              exact Or.inr (decide_eq_true houtj)
      · simp only [hex, ↓reduceDIte]; dsimp only [accepts]
        refine ⟨fun hr => ?_, fun hPacc => ?_⟩
        · rcases Relation.ReflTransGen.cases_head hr with h | ⟨_, hstep, _⟩
          · cases h
          · exact False.elim hstep
        · rcases hsplit ρ y P.start hPacc with h0 | ⟨j, houtj, _⟩
          · exact False.elim (hc0 (decide_eq_true h0))
          · exact False.elim (hex ⟨j, decide_eq_true houtj⟩)
  have hpart1 : subfuncCount f V ≤ semCountNBP V.card s :=
    subfuncCount_le_card_of_blockSet f V eV (semSetNBP V.card s) fun ρ => by
      simp only [semSetNBP, Finset.mem_filter, Finset.mem_univ, true_and]
      have hcomp' : (buildProg (mkTM ρ)).ComputesNBP (fun y' => subfunc f V ρ (blockFrom V eV y')) := by
        intro y'
        have hto : blockTo V eV (blockFrom V eV y') = y' := by funext t; simp [blockTo, blockFrom, (eV t).2]
        simpa [hto] using hbuild_comp ρ (blockFrom V eV y')
      exact le_trans (nbpMeasure_le (buildProg (mkTM ρ)) hcomp') (hbuild_sz (mkTM ρ))
  have hpart2 : subfuncCount f V ≤ 2 ^ (2 * s ^ 2 + 3 * s + 1) := by
    let evalTM (tm : TMType) : (Fin n → Bool) → Bool := fun y =>
      decide ((buildProg tm).nbpReach (blockTo V eV y) (buildProg tm).start (.sink true))
    have hsub : subfuncSet f V ⊆ (Finset.univ : Finset TMType).image evalTM := by
      intro g hg; rcases Finset.mem_image.mp hg with ⟨ρ, _, rfl⟩
      exact Finset.mem_image.mpr ⟨mkTM ρ, Finset.mem_univ _, funext fun y =>
        Bool.eq_iff_iff.mpr (by rw [decide_eq_true_eq]; exact hbuild_comp ρ y)⟩
    calc subfuncCount f V ≤ ((Finset.univ : Finset TMType).image evalTM).card := Finset.card_le_card hsub
      _ ≤ (Finset.univ : Finset TMType).card := Finset.card_image_le
      _ = 2 ^ (2 * s ^ 2 + 3 * s + 1) := by
            rw [Finset.card_univ]; dsimp only [TMType]
            simp only [Fintype.card_prod, Fintype.card_pi, Fintype.card_bool, Fintype.card_fin,
              Finset.prod_const, Finset.card_univ]
            simp only [← pow_mul, ← pow_add, ← pow_succ']; congr 1; ring
  exact ⟨hpart1, hpart2⟩

private theorem zmod2_zero_or_one (z : ZMod 2) : z = 0 ∨ z = 1 := by
  fin_cases z
  · exact Or.inl rfl
  · exact Or.inr rfl

private def pbpOutSinkAux {n : Nat} (P : VertexNBP n) (V : Finset (Fin n)) (ρ : Fin n → Bool) :
    Nat → BPState P.size → ZMod 2
  | 0, _ => 0
  | _ + 1, .sink b => if b then 1 else 0
  | fuel + 1, .node u =>
      if P.var u ∈ V then 0
      else ∑ v : BPState P.size, if P.arc (ρ (P.var u)) u v then pbpOutSinkAux P V ρ fuel v else 0

private def pbpOutNodeAux {n : Nat} (P : VertexNBP n) (V : Finset (Fin n)) (target : Fin P.size)
    (ρ : Fin n → Bool) : Nat → BPState P.size → ZMod 2
  | 0, _ => 0
  | _ + 1, .sink _ => 0
  | fuel + 1, .node u =>
      if u = target then 1
      else if P.var u ∈ V then 0
      else ∑ v : BPState P.size, if P.arc (ρ (P.var u)) u v then pbpOutNodeAux P V target ρ fuel v else 0

private theorem pbpOut_fuel_eq {n : Nat} (P : VertexNBP n) (hA : P.IsAcyclic) (V : Finset (Fin n))
    (ρ : Fin n → Bool) :
    ∀ (d : Nat) (w : BPState P.size) (f₁ f₂ : Nat),
      (match w with | .sink _ => 1 ≤ f₁ ∧ 1 ≤ f₂ | .node u => P.size - u.val ≤ d ∧ d + 1 ≤ f₁ ∧ d + 1 ≤ f₂) →
      pbpOutSinkAux P V ρ f₁ w = pbpOutSinkAux P V ρ f₂ w ∧
      ∀ t : Fin P.size, pbpOutNodeAux P V t ρ f₁ w = pbpOutNodeAux P V t ρ f₂ w := by
  intro d; induction d with
  | zero =>
    intro w f₁ f₂ hf; cases w with
    | sink b =>
      obtain ⟨f₁', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : f₁ ≠ 0)
      obtain ⟨f₂', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : f₂ ≠ 0)
      exact ⟨rfl, fun _ => rfl⟩
    | node u => have := u.isLt; omega
  | succ d ih =>
    intro w f₁ f₂ hf; cases w with
    | sink b =>
      obtain ⟨f₁', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : f₁ ≠ 0)
      obtain ⟨f₂', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : f₂ ≠ 0)
      exact ⟨rfl, fun _ => rfl⟩
    | node u =>
      obtain ⟨f₁', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : f₁ ≠ 0)
      obtain ⟨f₂', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : f₂ ≠ 0)
      constructor
      · simp only [pbpOutSinkAux]; split_ifs with huV
        · rfl
        · exact Finset.sum_congr rfl fun v _ => by
            by_cases harc : P.arc (ρ (P.var u)) u v = true
            · simp only [harc, ↓reduceIte]; cases v with
              | sink sb => exact (ih (.sink sb) f₁' f₂' ⟨by omega, by omega⟩).1
              | node v' => have := hA _ u v' harc; exact (ih (.node v') f₁' f₂' ⟨by omega, by omega, by omega⟩).1
            · simp [harc]
      · intro t; simp only [pbpOutNodeAux]; split_ifs with hut huV
        · rfl
        · rfl
        · exact Finset.sum_congr rfl fun v _ => by
            by_cases harc : P.arc (ρ (P.var u)) u v = true
            · simp only [harc, ↓reduceIte]; cases v with
              | sink sb => exact (ih (.sink sb) f₁' f₂' ⟨by omega, by omega⟩).2 t
              | node v' => have := hA _ u v' harc; exact (ih (.node v') f₁' f₂' ⟨by omega, by omega, by omega⟩).2 t
            · simp [harc]

private theorem pbpOutNodeAux_sink {n : Nat} (P : VertexNBP n) (V : Finset (Fin n)) (t : Fin P.size)
    (ρ : Fin n → Bool) (f : Nat) (b : Bool) : pbpOutNodeAux P V t ρ f (.sink b) = 0 := by
  cases f <;> rfl

private theorem pbpOutNode_zero_of_gt {n : Nat} (P : VertexNBP n) (hA : P.IsAcyclic)
    (V : Finset (Fin n)) (t : Fin P.size) (ρ : Fin n → Bool) :
    ∀ (d : Nat) (u : Fin P.size), P.size - u.val ≤ d → t.val < u.val →
      pbpOutNodeAux P V t ρ (P.size + 1) (.node u) = 0 := by
  intro d; induction d with
  | zero => intro u _ _; have := u.isLt; omega
  | succ d ih =>
    intro u hd hgt; have hu := u.isLt
    have hne : u ≠ t := fun h => by subst h; omega
    simp only [pbpOutNodeAux, hne, ↓reduceIte]; split_ifs with huV
    · rfl
    · apply Finset.sum_eq_zero; intro v _
      by_cases harc : P.arc (ρ (P.var u)) u v = true
      · simp only [harc, ↓reduceIte]; cases v with
        | sink sb => exact pbpOutNodeAux_sink P V t ρ P.size sb
        | node v' =>
          have hlt := hA _ u v' harc
          rw [(pbpOut_fuel_eq P hA V ρ (P.size - v'.val) (.node v') P.size (P.size + 1)
            ⟨le_rfl, by omega, by omega⟩).2 t]
          exact ih v' (by omega) (by omega)
      · simp [harc]

private theorem nat_mod_two_eq_one_iff_zmod (m : Nat) : m % 2 = 1 ↔ (m : ZMod 2) = 1 := by
  constructor
  · intro h; rw [← Nat.mod_add_div m 2, h]; push_cast
    have h2 : (2 : ZMod 2) = 0 := by decide
    simp [h2]
  · intro h; by_contra hne
    have h0 : m % 2 = 0 := by omega
    have hz : (m : ZMod 2) = 0 := (ZMod.natCast_eq_zero_iff m 2).mpr (Nat.dvd_of_mod_eq_zero h0)
    rw [hz] at h; exact absurd h (by decide)

private theorem pbpPathsNat_zmod_node {n : Nat} (Q : VertexNBP n) (hQA : Q.IsAcyclic)
    (x : Fin n → Bool) (u : Fin Q.size) :
    (Q.pbpPathsNat x (.node u) : ZMod 2) =
      (∑ k : Fin Q.size, if Q.arc (x (Q.var u)) u (.node k) then (Q.pbpPathsNat x (.node k) : ZMod 2) else 0) +
      (if Q.arc (x (Q.var u)) u (.sink true) then (1 : ZMod 2) else 0) := by
  rw [Q.pbpPathsNat_node hQA x u, Nat.cast_sum, ← Equiv.sum_comp (bpStateEquiv Q.size).symm,
    Fintype.sum_sum_type, Fintype.sum_bool]
  have h1 : (∑ k : Fin Q.size, ((if Q.arc (x (Q.var u)) u ((bpStateEquiv Q.size).symm (.inl k)) then
      Q.pbpPathsNat x ((bpStateEquiv Q.size).symm (.inl k)) else 0 : Nat) : ZMod 2)) =
      ∑ k : Fin Q.size, if Q.arc (x (Q.var u)) u (.node k) then (Q.pbpPathsNat x (.node k) : ZMod 2) else 0 := by
    apply Finset.sum_congr rfl; intro k _
    change ((if Q.arc (x (Q.var u)) u (.node k) then Q.pbpPathsNat x (.node k) else 0 : Nat) : ZMod 2) = _
    by_cases h : Q.arc (x (Q.var u)) u (.node k) = true <;> simp [h]
  have hf : ((if Q.arc (x (Q.var u)) u ((bpStateEquiv Q.size).symm (.inr false)) then
      Q.pbpPathsNat x ((bpStateEquiv Q.size).symm (.inr false)) else 0 : Nat) : ZMod 2) = 0 := by
    change ((if Q.arc (x (Q.var u)) u (.sink false) then Q.pbpPathsNat x (.sink false) else 0 : Nat) : ZMod 2) = 0; simp
  have ht : ((if Q.arc (x (Q.var u)) u ((bpStateEquiv Q.size).symm (.inr true)) then
      Q.pbpPathsNat x ((bpStateEquiv Q.size).symm (.inr true)) else 0 : Nat) : ZMod 2) =
      if Q.arc (x (Q.var u)) u (.sink true) then (1 : ZMod 2) else 0 := by
    change ((if Q.arc (x (Q.var u)) u (.sink true) then Q.pbpPathsNat x (.sink true) else 0 : Nat) : ZMod 2) = _
    by_cases h : Q.arc (x (Q.var u)) u (.sink true) = true <;> simp [h]
  rw [h1, hf, ht, add_zero]

/-- **Repaired Acyclic `⊕BP` Block Reduction & Mod-2 Transfer-Matrix Bound
(`pbp_block_subfuncCount_le`, `[BGMS16-E1]`):**
For any acyclic `P : VertexNBP n` computing `f` under `⊕BP` semantics and any block `V`, setting
`s := (nbpBlockVerts P V).card`, we prove via minimal-active-index XOR superposition (`j₀ = min α⁻¹(1)`)
BOTH:
1. `subfuncCount f V ≤ semCountPBP V.card s` (repaired `Lemma 3.1`, zero vertex overhead, strictly
   acyclic); and
2. `subfuncCount f V ≤ 2 ^ (2 * s ^ 2 + 3 * s + 1)` (exact mod-2 transfer-matrix count). -/
theorem pbp_block_subfuncCount_le {n : Nat} (P : VertexNBP n) (f : BoolFn n)
    (hP : P.ComputesPBP f) (V : Finset (Fin n)) :
    let s := (nbpBlockVerts P V).card
    subfuncCount f V ≤ semCountPBP V.card s ∧
    subfuncCount f V ≤ 2 ^ (2 * s ^ 2 + 3 * s + 1) := by
  classical
  intro s
  have hA : P.IsAcyclic := hP.1
  let U := nbpBlockVerts P V
  let eU : Fin s ≃o U := U.orderIsoOfFin rfl
  let eV : Fin V.card ≃ V := V.equivFin.symm
  let uOf (j : Fin s) : Fin P.size := (eU j).val
  have huInV : ∀ j : Fin s, P.var (uOf j) ∈ V := fun j => (Finset.mem_filter.mp (eU j).2).2
  have heU_strict : ∀ j k : Fin s, j < k ↔ (uOf j).val < (uOf k).val := fun j k => eU.lt_iff_lt.symm
  let outSink (ρ : Fin n → Bool) (w : BPState P.size) : ZMod 2 := pbpOutSinkAux P V ρ (P.size + 1) w
  let outNode (ρ : Fin n → Bool) (k : Fin s) (w : BPState P.size) : ZMod 2 :=
    pbpOutNodeAux P V (uOf k) ρ (P.size + 1) w
  have hdecomp : ∀ (ρ y : Fin n → Bool) (d : Nat) (w : BPState P.size),
      (match w with | .sink _ => True | .node u => P.size - u.val ≤ d) →
      (P.pbpPathsNat (restrictInput V ρ y) w : ZMod 2) =
        outSink ρ w + ∑ k : Fin s, outNode ρ k w *
          (P.pbpPathsNat (restrictInput V ρ y) (.node (uOf k)) : ZMod 2) := by
    intro ρ y d; induction d with
    | zero =>
      intro w hw; cases w with
      | sink b => cases b <;> simp [outSink, pbpOutSinkAux, outNode, pbpOutNodeAux]
      | node u => have := u.isLt; omega
    | succ d ih =>
      intro w hw; cases w with
      | sink b => cases b <;> simp [outSink, pbpOutSinkAux, outNode, pbpOutNodeAux]
      | node u =>
        have hu := u.isLt
        by_cases huV : P.var u ∈ V
        · have huU : u ∈ U := Finset.mem_filter.mpr ⟨Finset.mem_univ u, huV⟩
          let k₀ := eU.symm ⟨u, huU⟩
          have hk0 : uOf k₀ = u := congrArg Subtype.val (eU.apply_symm_apply ⟨u, huU⟩)
          have hs0 : outSink ρ (.node u) = 0 := by simp [outSink, pbpOutSinkAux, huV]
          have hn_eq : ∀ k : Fin s, outNode ρ k (.node u) = if k = k₀ then 1 else 0 := by
            intro k; by_cases hkk : k = k₀
            · subst hkk; simp [outNode, pbpOutNodeAux, hk0]
            · have hne : u ≠ uOf k := fun h =>
                hkk (eU.injective (Subtype.ext (show (eU k).val = (eU k₀).val from h.symm.trans hk0.symm)))
              simp [outNode, pbpOutNodeAux, hne, huV, hkk]
          rw [hs0, zero_add]
          simp only [hn_eq, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, hk0]
        · have hstep_s : outSink ρ (.node u) =
              ∑ v : BPState P.size, if P.arc (ρ (P.var u)) u v then outSink ρ v else 0 := by
            simp only [outSink, pbpOutSinkAux, huV, ↓reduceIte]
            exact Finset.sum_congr rfl fun v _ => by
              by_cases harc : P.arc (ρ (P.var u)) u v = true
              · simp only [harc, ↓reduceIte]; cases v with
                | sink sb => exact (pbpOut_fuel_eq P hA V ρ 0 (.sink sb) P.size (P.size + 1) ⟨by omega, by omega⟩).1
                | node v' =>
                  have := hA _ u v' harc
                  exact (pbpOut_fuel_eq P hA V ρ (P.size - v'.val) (.node v') P.size (P.size + 1)
                    ⟨le_rfl, by omega, by omega⟩).1
              · simp [harc]
          have hstep_n : ∀ k : Fin s, outNode ρ k (.node u) =
              ∑ v : BPState P.size, if P.arc (ρ (P.var u)) u v then outNode ρ k v else 0 := by
            intro k; have hne : u ≠ uOf k := fun h => huV (h ▸ huInV k)
            simp only [outNode, pbpOutNodeAux, hne, huV, ↓reduceIte]
            exact Finset.sum_congr rfl fun v _ => by
              by_cases harc : P.arc (ρ (P.var u)) u v = true
              · simp only [harc, ↓reduceIte]; cases v with
                | sink sb =>
                  exact (pbpOut_fuel_eq P hA V ρ 0 (.sink sb) P.size (P.size + 1) ⟨by omega, by omega⟩).2 (uOf k)
                | node v' =>
                  have := hA _ u v' harc
                  exact (pbpOut_fuel_eq P hA V ρ (P.size - v'.val) (.node v') P.size (P.size + 1)
                    ⟨le_rfl, by omega, by omega⟩).2 (uOf k)
              · simp [harc]
          rw [P.pbpPathsNat_node hA _ u, Nat.cast_sum,
            show restrictInput V ρ y (P.var u) = ρ (P.var u) by simp [restrictInput, huV],
            hstep_s]
          simp only [hstep_n, Finset.sum_mul]; rw [Finset.sum_comm, ← Finset.sum_add_distrib]
          exact Finset.sum_congr rfl fun v _ => by
            by_cases harc : P.arc (ρ (P.var u)) u v = true
            · simp only [harc, ↓reduceIte]; cases v with
              | sink sb => exact ih (.sink sb) trivial
              | node v' => have := hA _ u v' harc; exact ih (.node v') (by omega)
            · simp [harc]
  let TMType := ZMod 2 × (Fin s → ZMod 2) × (Bool → Fin s → Fin s → ZMod 2) × (Bool → Fin s → ZMod 2)
  let mkTM (ρ : Fin n → Bool) : TMType :=
    (outSink ρ P.start, fun k => outNode ρ k P.start,
     fun a j k => ∑ v : BPState P.size, if P.arc a (uOf j) v then outNode ρ k v else 0,
     fun a j => ∑ v : BPState P.size, if P.arc a (uOf j) v then outSink ρ v else 0)
  have hM_upper : ∀ (ρ : Fin n → Bool) (a : Bool) (j k : Fin s), k ≤ j → (mkTM ρ).2.2.1 a j k = 0 := by
    intro ρ a j k hkj; dsimp only [mkTM]; apply Finset.sum_eq_zero; intro v _
    by_cases harc : P.arc a (uOf j) v = true
    · simp only [harc, ↓reduceIte]; cases v with
      | sink _ => simp [outNode, pbpOutNodeAux]
      | node v' =>
        have hlt := hA a (uOf j) v' harc
        have hle : (uOf k).val ≤ (uOf j).val := by
          rcases lt_or_eq_of_le hkj with hlt' | rfl; exact le_of_lt ((heU_strict k j).mp hlt'); exact le_rfl
        exact pbpOutNode_zero_of_gt P hA V (uOf k) ρ (P.size - v'.val) v' le_rfl (by omega)
    · simp [harc]
  let mkActiveProg (tm : TMType) (j₀ : Fin s) : VertexNBP V.card :=
    { size := s, start := .node j₀, var := fun j => eV.symm ⟨P.var (uOf j), huInV j⟩
      arc := fun a j w => match w with
        | .sink false => false
        | .sink true => if j = j₀ then decide (tm.2.2.2 a j₀ + tm.1 = 1) else decide (tm.2.2.2 a j = 1)
        | .node k => if j.val < k.val then
            if j = j₀ then decide (tm.2.2.1 a j₀ k + tm.2.1 k = 1) else decide (tm.2.2.1 a j k = 1)
          else false }
  let buildProg (tm : TMType) : VertexNBP V.card :=
    let active : Finset (Fin s) := Finset.univ.filter fun k => tm.2.1 k = 1
    if hne : active.Nonempty then mkActiveProg tm (active.min' hne)
    else { size := 0, start := .sink (decide (tm.1 = 1)), var := Fin.elim0, arc := fun _ => Fin.elim0 }
  have hmkA_acyc : ∀ (tm : TMType) (j₀ : Fin s), (mkActiveProg tm j₀).IsAcyclic := fun tm j₀ a u v h => by
    dsimp only [mkActiveProg] at h; by_cases hlt : u.val < v.val; exact hlt; simp [hlt] at h
  have hbuild_acyc : ∀ tm : TMType, (buildProg tm).size ≤ s ∧ (buildProg tm).IsAcyclic := by
    intro tm; dsimp only [buildProg]; split_ifs with hne
    · exact ⟨le_rfl, hmkA_acyc tm _⟩
    · exact ⟨Nat.zero_le s, fun _ u => Fin.elim0 u⟩
  have hbuild_eval : ∀ (ρ y : Fin n → Bool),
      (buildProg (mkTM ρ)).evalPBP (blockTo V eV y) = subfunc f V ρ y := by
    intro ρ y
    let x := restrictInput V ρ y; let y' := blockTo V eV y; let tm := mkTM ρ
    have hy'_var : ∀ j : Fin s, y' (eV.symm ⟨P.var (uOf j), huInV j⟩) = x (P.var (uOf j)) := by
      intro j; dsimp only [y', blockTo, x, restrictInput]; simp only [huInV j, ↓reduceIte]
      have hv : (eV (eV.symm ⟨P.var (uOf j), huInV j⟩)).val = P.var (uOf j) :=
        congrArg Subtype.val (eV.apply_symm_apply ⟨P.var (uOf j), huInV j⟩)
      rw [hv]
    let dpU (k : Fin s) : ZMod 2 := (P.pbpPathsNat x (.node (uOf k)) : ZMod 2)
    have hdpU_rec : ∀ j : Fin s,
        dpU j = tm.2.2.2 (x (P.var (uOf j))) j + ∑ k : Fin s, tm.2.2.1 (x (P.var (uOf j))) j k * dpU k := by
      intro j; dsimp only [dpU]; rw [P.pbpPathsNat_node hA x (uOf j), Nat.cast_sum]
      dsimp only [tm, mkTM]; simp only [Finset.sum_mul]; rw [Finset.sum_comm, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun v _ => by
        by_cases harc : P.arc (x (P.var (uOf j))) (uOf j) v = true
        · simp only [harc, ↓reduceIte]
          exact hdecomp ρ y P.size v (by cases v with | sink _ => trivial | node u => omega)
        · simp [harc]
    have hstart_eq : (P.pbpPathsNat x P.start : ZMod 2) = tm.1 + ∑ k : Fin s, tm.2.1 k * dpU k :=
      hdecomp ρ y P.size P.start (by cases P.start with | sink _ => trivial | node u => omega)
    have hzmod_mul : ∀ (z w : ZMod 2), (if decide (z = 1) = true then w else 0) = z * w := fun z w => by
      rcases zmod2_zero_or_one z with rfl | rfl <;> simp
    have hzmod_bool : ∀ z : ZMod 2, (if decide (z = 1) = true then (1 : ZMod 2) else 0) = z := fun z => by
      simpa using hzmod_mul z 1
    have hzmod_eq0 : ∀ z : ZMod 2, z ≠ 1 → z = 0 := fun z hz => (zmod2_zero_or_one z).resolve_right hz
    let pbpMod2 (R : VertexNBP V.card) : ZMod 2 := (R.pbpPathsNat y' R.start : ZMod 2)
    have hfin_eq : pbpMod2 (buildProg tm) = (P.pbpPathsNat x P.start : ZMod 2) := by
      dsimp only [buildProg]
      split_ifs with hne
      · dsimp only [pbpMod2]
        let active : Finset (Fin s) := Finset.univ.filter fun k => tm.2.1 k = 1
        let j₀ := active.min' hne
        have hj0_α : tm.2.1 j₀ = 1 := (Finset.mem_filter.mp (Finset.min'_mem active hne)).2
        have hα_lt : ∀ k : Fin s, k < j₀ → tm.2.1 k = 0 := fun k hlt =>
          hzmod_eq0 _ fun h1 => not_le_of_gt hlt
            (Finset.min'_le active k (Finset.mem_filter.mpr ⟨Finset.mem_univ k, h1⟩))
        let Q := mkActiveProg tm j₀; have hQA := hmkA_acyc tm j₀
        have hgt_eq : ∀ (d : Nat) (j : Fin s), s - j.val ≤ d → j₀ < j →
            (Q.pbpPathsNat y' (.node j) : ZMod 2) = dpU j := by
          intro d; induction d with
          | zero => intro j _ _; have := j.isLt; omega
          | succ d ih =>
            intro j hd hgt; have hne_j : j ≠ j₀ := ne_of_gt hgt
            rw [pbpPathsNat_zmod_node Q hQA y' j, hdpU_rec j]
            have hsink_eq : (if Q.arc (y' (Q.var j)) j (.sink true) then (1 : ZMod 2) else 0) =
                tm.2.2.2 (x (P.var (uOf j))) j := by
              dsimp only [Q, mkActiveProg]; rw [hy'_var j]; simp only [hne_j, ↓reduceIte]; exact hzmod_bool _
            have hnode_eq : (∑ k : Fin s, if Q.arc (y' (Q.var j)) j (.node k) then
                (Q.pbpPathsNat y' (.node k) : ZMod 2) else 0) =
                ∑ k : Fin s, tm.2.2.1 (x (P.var (uOf j))) j k * dpU k := by
              apply Finset.sum_congr rfl; intro k _
              by_cases hjk : j.val < k.val
              · rw [ih k (by omega) (lt_trans hgt hjk)]
                dsimp only [Q, mkActiveProg]; rw [hy'_var j]
                simp only [hjk, hne_j, ↓reduceIte]; exact hzmod_mul _ _
              · dsimp only [Q, mkActiveProg]; rw [hy'_var j]
                simp only [hjk, Bool.false_eq_true, ↓reduceIte]; rw [hM_upper ρ _ j k (by omega), zero_mul]
            rw [hsink_eq, hnode_eq, add_comm]
        change (Q.pbpPathsNat y' (.node j₀) : ZMod 2) = _
        rw [pbpPathsNat_zmod_node Q hQA y' j₀, hstart_eq]
        have hsink0 : (if Q.arc (y' (Q.var j₀)) j₀ (.sink true) then (1 : ZMod 2) else 0) =
            tm.2.2.2 (x (P.var (uOf j₀))) j₀ + tm.1 := by
          dsimp only [Q, mkActiveProg]; rw [hy'_var j₀]; simp only [↓reduceIte]; exact hzmod_bool _
        have hnode0 : (∑ k : Fin s, if Q.arc (y' (Q.var j₀)) j₀ (.node k) then
            (Q.pbpPathsNat y' (.node k) : ZMod 2) else 0) =
            (∑ k : Fin s, tm.2.2.1 (x (P.var (uOf j₀))) j₀ k * dpU k) +
            (∑ k : Fin s, if j₀.val < k.val then tm.2.1 k * dpU k else 0) := by
          rw [← Finset.sum_add_distrib]; apply Finset.sum_congr rfl; intro k _
          by_cases hjk : j₀.val < k.val
          · rw [hgt_eq (s - k.val) k le_rfl hjk]
            dsimp only [Q, mkActiveProg]; rw [hy'_var j₀]
            simp only [hjk, ↓reduceIte, ← add_mul]; exact hzmod_mul _ _
          · dsimp only [Q, mkActiveProg]; rw [hy'_var j₀]
            simp only [hjk, Bool.false_eq_true, ↓reduceIte, add_zero]; rw [hM_upper ρ _ j₀ k (by omega), zero_mul]
        have hα_split : (∑ k : Fin s, tm.2.1 k * dpU k) =
            dpU j₀ + ∑ k : Fin s, if j₀.val < k.val then tm.2.1 k * dpU k else 0 := by
          rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j₀), hj0_α, one_mul]; congr 1
          rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j₀)]; simp only [lt_irrefl, ↓reduceIte, zero_add]
          apply Finset.sum_congr rfl; intro k hk
          have hne_k : k ≠ j₀ := (Finset.mem_erase.mp hk).1
          by_cases hgt : j₀.val < k.val
          · simp [hgt]
          · simp [hgt, hα_lt k (lt_of_le_of_ne (by omega) hne_k)]
        rw [hsink0, hnode0, hα_split, hdpU_rec j₀]; ring
      · dsimp only [pbpMod2]; rw [VertexNBP.pbpPathsNat_sink]
        have hα0 : ∀ k : Fin s, tm.2.1 k = 0 := fun k =>
          hzmod_eq0 _ fun h1 => hne ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_univ k, h1⟩⟩
        rw [hstart_eq, Finset.sum_eq_zero fun k _ => by simp [hα0 k], add_zero]
        by_cases hc : tm.1 = 1
        · simp [hc]
        · simp [hzmod_eq0 _ hc]
    rw [show subfunc f V ρ y = P.evalPBP x from (hP.2 x).symm]
    unfold VertexNBP.evalPBP
    dsimp only [pbpMod2, y', tm] at hfin_eq
    exact Bool.eq_iff_iff.mpr (by
      simp only [decide_eq_true_eq, nat_mod_two_eq_one_iff_zmod]; rw [hfin_eq])
  have hpart1 : subfuncCount f V ≤ semCountPBP V.card s :=
    subfuncCount_le_card_of_blockSet f V eV (semSetPBP V.card s) fun ρ => by
      simp only [semSetPBP, Finset.mem_filter, Finset.mem_univ, true_and]
      have hcomp' : (buildProg (mkTM ρ)).ComputesPBP (fun y' => subfunc f V ρ (blockFrom V eV y')) := by
        refine ⟨(hbuild_acyc (mkTM ρ)).2, fun y' => ?_⟩
        have hto : blockTo V eV (blockFrom V eV y') = y' := by funext t; simp [blockTo, blockFrom, (eV t).2]
        simpa [hto] using hbuild_eval ρ (blockFrom V eV y')
      exact le_trans (pbpMeasure_le (buildProg (mkTM ρ)) hcomp') (hbuild_acyc (mkTM ρ)).1
  have hpart2 : subfuncCount f V ≤ 2 ^ (2 * s ^ 2 + 3 * s + 1) := by
    let evalTM (tm : TMType) : (Fin n → Bool) → Bool := fun y => (buildProg tm).evalPBP (blockTo V eV y)
    have hsub : subfuncSet f V ⊆ (Finset.univ : Finset TMType).image evalTM := by
      intro g hg; rcases Finset.mem_image.mp hg with ⟨ρ, _, rfl⟩
      exact Finset.mem_image.mpr ⟨mkTM ρ, Finset.mem_univ _, funext fun y => hbuild_eval ρ y⟩
    calc subfuncCount f V ≤ ((Finset.univ : Finset TMType).image evalTM).card := Finset.card_le_card hsub
      _ ≤ (Finset.univ : Finset TMType).card := Finset.card_image_le
      _ = 2 ^ (2 * s ^ 2 + 3 * s + 1) := by
            rw [Finset.card_univ]; dsimp only [TMType]
            simp only [Fintype.card_prod, Fintype.card_pi, ZMod.card, Fintype.card_bool,
              Fintype.card_fin, Finset.prod_const, Finset.card_univ]
            simp only [← pow_mul, ← pow_add, ← pow_succ']; congr 1; ring
  exact ⟨hpart1, hpart2⟩

/-- **Repaired Lemma 3.1 (`lemma3_1_weak_neciporuk_nbp_pbp`, `[BGMS16-E1]`):**
For any `f : BoolFn n` depending on all its inputs and any partition `V₁, …, V_p` of `Fin n`:
`NBP(f) ≥ ∑ i, max |V_i| (sInf {s | semCountNBP |V_i| s ≥ r_{V_i}(f)})` and
`⊕BP(f) ≥ ∑ i, max |V_i| (sInf {s | semCountPBP |V_i| s ≥ r_{V_i}(f)})`. -/
theorem lemma3_1_weak_neciporuk_nbp_pbp {n p : Nat} (f : BoolFn n)
    (hdep : ∀ v : Fin n, DependsOn f v) (V : Fin p → Finset (Fin n)) (hV : IsPartition V) :
    (∑ i : Fin p, max (V i).card (sInf {s : Nat | subfuncCount f (V i) ≤ semCountNBP (V i).card s})) ≤
      nbpMeasure.cost f ∧
    (∑ i : Fin p, max (V i).card (sInf {s : Nat | subfuncCount f (V i) ≤ semCountPBP (V i).card s})) ≤
      pbpMeasure.cost f := by
  have hcard_le : ∀ (P : VertexNBP n) (hcov : ∀ v : Fin n, ∃ u : Fin P.size, P.var u = v) (i : Fin p),
      (V i).card ≤ (nbpBlockVerts P (V i)).card := fun P hcov i =>
    le_trans (Finset.card_le_card fun v hv => by
      obtain ⟨u, hu⟩ := hcov v
      exact Finset.mem_image.mpr ⟨u, Finset.mem_filter.mpr ⟨Finset.mem_univ u, hu.symm ▸ hv⟩, hu⟩) Finset.card_image_le
  constructor
  · obtain ⟨P, hPsz, hPcomp⟩ := exists_min_nbp f
    exact le_trans (Finset.sum_le_sum fun i _ => max_le
      (hcard_le P (fun v => exists_var_of_dependsOn_nbp hPcomp (hdep v)) i)
      (Nat.sInf_le (nbp_block_subfuncCount_le P f hPcomp (V i)).1)) (le_trans (sum_nbpBlockVerts_le P hV) hPsz)
  · obtain ⟨P, hPsz, hPcomp⟩ := exists_min_pbp f
    exact le_trans (Finset.sum_le_sum fun i _ => max_le
      (hcard_le P (fun v => exists_var_of_dependsOn_pbp hPcomp (hdep v)) i)
      (Nat.sInf_le (pbp_block_subfuncCount_le P f hPcomp (V i)).1)) (le_trans (sum_nbpBlockVerts_le P hV) hPsz)

/-! ### Zero-Stirling `Proposition 3.2`, `Proposition 3.3`, `Corollary 3.6`, & `Theorem 3.7` -/

private theorem strictMono_fin_eq_of_image_eq {s m : Nat} {f₁ f₂ : Fin s → Fin m}
    (h₁ : StrictMono f₁) (h₂ : StrictMono f₂)
    (h : Finset.univ.image f₁ = Finset.univ.image f₂) : f₁ = f₂ := by
  have hall : ∀ k : Nat, (hk : k < s) → f₁ ⟨k, hk⟩ = f₂ ⟨k, hk⟩ := by
    intro k; induction k using Nat.strongRecOn with
    | ind k ih =>
      intro hk
      have hle : ∀ (g₁ g₂ : Fin s → Fin m), StrictMono g₁ → StrictMono g₂ →
          Finset.univ.image g₁ = Finset.univ.image g₂ →
          (∀ j : Nat, (hj : j < k) → g₁ ⟨j, lt_trans hj hk⟩ = g₂ ⟨j, lt_trans hj hk⟩) →
          g₁ ⟨k, hk⟩ ≤ g₂ ⟨k, hk⟩ := by
        intro g₁ g₂ hg₁ hg₂ himg hprev
        by_contra hgt; push Not at hgt
        have hmem : g₂ ⟨k, hk⟩ ∈ Finset.univ.image g₁ :=
          himg ▸ Finset.mem_image.mpr ⟨⟨k, hk⟩, Finset.mem_univ _, rfl⟩
        rcases Finset.mem_image.mp hmem with ⟨j, _, hj⟩
        have hjk : j.val < k := by
          by_contra hge
          exact not_le_of_gt (hj.symm ▸ hgt) (hg₁.monotone (Fin.mk_le_mk.mpr (by omega)))
        exact ne_of_lt (hg₂ (Fin.mk_lt_mk.mpr hjk)) ((hprev j.val hjk).symm.trans hj)
      exact le_antisymm (hle f₁ f₂ h₁ h₂ h fun j hj => ih j hj (lt_trans hj hk))
        (hle f₂ f₁ h₂ h₁ h.symm fun j hj => (ih j hj (lt_trans hj hk)).symm)
  funext i; exact hall i.val i.isLt

/-- **Zero-Stirling Proposition 3.2 (`prop3_2_shannon_nbp_pbp_sem_ub`, `[BGMS16-E1]`):**
For all `n ≤ s`, `N_{sem}(n, s) < 2 ^ (2 * (s + 1) ^ 2)` and `⊕_{sem}(n, s) < 2 ^ (2 * (s + 1) ^ 2)`,
proved purely combinatorially without Stirling's approximation. -/
theorem prop3_2_shannon_nbp_pbp_sem_ub {n s : Nat} (hns : n ≤ s) :
    semCountNBP n s < 2 ^ (2 * (s + 1) ^ 2) ∧ semCountPBP n s < 2 ^ (2 * (s + 1) ^ 2) := by
  classical
  by_cases hn0 : n = 0
  · subst hn0
    have hcard0 : Fintype.card (BoolFn 0) = 2 := by simp [BoolFn, Fintype.card_pi]
    have h2lt : 2 < 2 ^ (2 * (s + 1) ^ 2) := by
      have : 2 ^ 2 ≤ 2 ^ (2 * (s + 1) ^ 2) := Nat.pow_le_pow_right (by decide) (by nlinarith)
      omega
    have hN : semCountNBP 0 s ≤ 2 := by
      have h := Finset.card_le_univ (semSetNBP 0 s); rwa [hcard0] at h
    have hP : semCountPBP 0 s ≤ 2 := by
      have h := Finset.card_le_univ (semSetPBP 0 s); rwa [hcard0] at h
    exact ⟨lt_of_le_of_lt hN h2lt, lt_of_le_of_lt hP h2lt⟩
  · have hn1 : 1 ≤ n := by omega
    have hs1 : 1 ≤ s := by omega
    have hs2_le : s + 2 ≤ 2 ^ (s + 1) := by
      suffices ∀ k : Nat, k + 2 ≤ 2 ^ (k + 1) from this s
      intro k; induction k with
      | zero => decide
      | succ m ih => rw [pow_succ']; have := Nat.one_le_two_pow (n := m + 1); omega
    have hcard_bp : Fintype.card (BPState s) = s + 2 := by
      rw [Fintype.card_congr (bpStateEquiv s), Fintype.card_sum, Fintype.card_fin, Fintype.card_bool]
    constructor
    · -- NBP: pad to size `s`, sort vertices so `var` is monotone, strip self-loops & `.sink false`.
      let ArcT := Bool → (u : Fin s) → {w : BPState s // w ≠ .node u ∧ w ≠ .sink false} → Bool
      let EncT := BPState s × {v : Fin s → Fin n // Monotone v} × ArcT
      let decProg (e : EncT) : VertexNBP n :=
        { size := s, start := e.1, var := e.2.1.val
          arc := fun a u w =>
            if h : w ≠ .node u ∧ w ≠ .sink false then e.2.2 a u ⟨w, h⟩ else false }
      let evalEnc (e : EncT) : BoolFn n :=
        fun x => decide ((decProg e).nbpReach x (decProg e).start (.sink true))
      have hsub : semSetNBP n s ⊆ (Finset.univ : Finset EncT).image evalEnc := by
        intro f hf
        simp only [semSetNBP, Finset.mem_filter, Finset.mem_univ, true_and] at hf
        obtain ⟨P, hPsz, hPcomp⟩ := exists_min_nbp f
        have hk : P.size ≤ s := le_trans hPsz hf
        let liftS : BPState P.size → BPState s
          | .node u => .node (Fin.castLE hk u) | .sink b => .sink b
        let P1 : VertexNBP n :=
          { size := s, start := liftS P.start
            var := fun u => if h : u.val < P.size then P.var ⟨u.val, h⟩ else ⟨0, hn1⟩
            arc := fun a u w =>
              if hu : u.val < P.size then match w with
                | .sink b => P.arc a ⟨u.val, hu⟩ (.sink b)
                | .node v => if hv : v.val < P.size then P.arc a ⟨u.val, hu⟩ (.node ⟨v.val, hv⟩) else false
              else false }
        let perm : Equiv.Perm (Fin s) := Tuple.sort P1.var
        let invS : BPState s → BPState s | .node u => .node (perm.symm u) | .sink b => .sink b
        let fwdS : BPState s → BPState s | .node u => .node (perm u) | .sink b => .sink b
        let enc : EncT := (invS P1.start, ⟨P1.var ∘ perm, Tuple.monotone_sort P1.var⟩,
          fun a u w => P1.arc a (perm u) (fwdS w.val))
        refine Finset.mem_image.mpr ⟨enc, Finset.mem_univ _, funext fun x => Bool.eq_iff_iff.mpr ?_⟩
        dsimp only [evalEnc]; rw [decide_eq_true_eq, ← hPcomp x]
        have hP_P1 : ∀ w : BPState P.size, P.nbpReach x w (.sink true) ↔ P1.nbpReach x (liftS w) (.sink true) := by
          intro w; constructor
          · intro hr; induction hr using Relation.ReflTransGen.head_induction_on with
            | refl => exact Relation.ReflTransGen.refl
            | @head a b hst _ ih =>
              cases a with
              | sink _ => exact False.elim hst
              | node u =>
                refine Relation.ReflTransGen.head ?_ ih
                show P1.arc (x (P1.var (Fin.castLE hk u))) (Fin.castLE hk u) (liftS b) = true
                have harc : P.arc (x (P.var u)) u b = true := hst
                cases b with
                | sink sb => simpa [P1, liftS, u.isLt] using harc
                | node v => simpa [P1, liftS, u.isLt, v.isLt] using harc
          · intro hr
            have hgen : ∀ w' : BPState s, P1.nbpReach x w' (.sink true) →
                ∀ w : BPState P.size, w' = liftS w → P.nbpReach x w (.sink true) := by
              intro w' hr'; induction hr' using Relation.ReflTransGen.head_induction_on with
              | refl => intro w hw; cases w with
                | node _ => cases hw | sink b => cases hw; exact Relation.ReflTransGen.refl
              | @head a b hst _ ih =>
                intro w hw; subst hw; cases w with
                | sink _ => exact False.elim hst
                | node u =>
                  have harc : P1.arc (x (P1.var (Fin.castLE hk u))) (Fin.castLE hk u) b = true := hst
                  cases b with
                  | sink sb =>
                    have h1 : P.arc (x (P.var u)) u (.sink sb) = true := by simpa [P1, liftS, u.isLt] using harc
                    exact Relation.ReflTransGen.head h1 (ih (.sink sb) rfl)
                  | node v =>
                    dsimp only [P1, liftS] at harc; simp only [Fin.val_castLE, u.isLt, ↓reduceDIte] at harc
                    split_ifs at harc with hv
                    exact Relation.ReflTransGen.head harc (ih (.node ⟨v.val, hv⟩) rfl)
            exact hgen (liftS w) hr w rfl
        have hP1_dec : ∀ w : BPState s,
            (decProg enc).nbpReach x (invS w) (.sink true) ↔ P1.nbpReach x w (.sink true) := by
          intro w; constructor
          · intro hr
            have hgen : ∀ a : BPState s, (decProg enc).nbpReach x a (.sink true) →
                P1.nbpReach x (fwdS a) (.sink true) := by
              intro a hr'; induction hr' using Relation.ReflTransGen.head_induction_on with
              | refl => exact Relation.ReflTransGen.refl
              | @head a' b' hst _ ih =>
                cases a' with
                | sink _ => exact False.elim hst
                | node u =>
                  have harc : (decProg enc).arc (x ((decProg enc).var u)) u b' = true := hst
                  dsimp only [decProg, enc] at harc; split_ifs at harc with hne
                  exact Relation.ReflTransGen.head harc ih
            have hinv : fwdS (invS w) = w := by cases w <;> simp [fwdS, invS]
            rw [← hinv]; exact hgen (invS w) hr
          · intro hr; induction hr using Relation.ReflTransGen.head_induction_on with
            | refl => exact Relation.ReflTransGen.refl
            | @head a b hst hrest ih =>
              cases a with
              | sink _ => exact False.elim hst
              | node u =>
                by_cases hba : b = .node u
                · subst hba; exact ih
                · by_cases hbf : b = .sink false
                  · subst hbf
                    rcases Relation.ReflTransGen.cases_head hrest with h | ⟨_, hs, _⟩
                    · cases h
                    · exact False.elim hs
                  · have hne1 : invS b ≠ .node (perm.symm u) := fun h => hba (by
                      cases b with | sink _ => cases h | node v => simp [invS] at h; rw [h])
                    have hne2 : invS b ≠ .sink false := fun h => hbf (by
                      cases b with | node _ => cases h | sink sb => simpa [invS] using h)
                    refine Relation.ReflTransGen.head ?_ ih
                    show (decProg enc).arc (x ((decProg enc).var (perm.symm u))) (perm.symm u) (invS b) = true
                    dsimp only [decProg, enc]; rw [dite_eq_left_of_eq_true (eq_true ⟨hne1, hne2⟩)]
                    have hfi : fwdS (invS b) = b := by cases b <;> simp [fwdS, invS]
                    simpa [VertexNBP.step, Function.comp_apply, Equiv.apply_symm_apply, hfi] using hst
        exact (hP1_dec P1.start).trans (hP_P1 P.start).symm
      have hcard_mono : Fintype.card {v : Fin s → Fin n // Monotone v} ≤ 2 ^ (2 * s - 1) := by
        let shift (v : {v : Fin s → Fin n // Monotone v}) (i : Fin s) : Fin (s + n - 1) :=
          ⟨(v.val i).val + i.val, by have := (v.val i).isLt; have := i.isLt; omega⟩
        have hstrict : ∀ v, StrictMono (shift v) := fun v j₁ j₂ hlt => by
          have hm : (v.val j₁).val ≤ (v.val j₂).val := v.property (le_of_lt hlt)
          change (v.val j₁).val + j₁.val < (v.val j₂).val + j₂.val; omega
        let toSet (v : {v : Fin s → Fin n // Monotone v}) : Finset (Fin (s + n - 1)) :=
          Finset.univ.image (shift v)
        have hinj : Function.Injective toSet := fun v₁ v₂ h => Subtype.ext (funext fun i => by
          have hi := congrArg Fin.val (congrFun (strictMono_fin_eq_of_image_eq (hstrict v₁) (hstrict v₂) h) i)
          dsimp only [shift] at hi; exact Fin.ext (by omega))
        calc Fintype.card {v : Fin s → Fin n // Monotone v}
            ≤ Fintype.card (Finset (Fin (s + n - 1))) := Fintype.card_le_of_injective toSet hinj
          _ = 2 ^ (s + n - 1) := by rw [Fintype.card_finset, Fintype.card_fin]
          _ ≤ 2 ^ (2 * s - 1) := Nat.pow_le_pow_right (by decide) (by omega)
      have hcard_arc : Fintype.card ArcT = 2 ^ (2 * s ^ 2) := by
        dsimp only [ArcT]
        have hsub_c : ∀ u : Fin s, Fintype.card {w : BPState s // w ≠ .node u ∧ w ≠ .sink false} = s := by
          intro u
          have hne : (.sink false : BPState s) ≠ .node u := fun h => by cases h
          have hS : (Finset.univ.filter fun w : BPState s => w ≠ .node u ∧ w ≠ .sink false) =
              (Finset.univ.erase (.node u)).erase (.sink false) := by ext w; simp [and_comm]
          rw [Fintype.card_subtype, hS,
            Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hne, Finset.mem_univ _⟩),
            Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, hcard_bp]
          omega
        simp only [Fintype.card_pi, Fintype.card_bool, hsub_c, Finset.prod_const, Finset.card_univ,
          Fintype.card_fin]
        rw [← pow_mul, ← pow_mul]; congr 1; ring
      have htot : Fintype.card EncT ≤ 2 ^ (2 * s ^ 2 + 3 * s) := by
        dsimp only [EncT]
        rw [Fintype.card_prod, Fintype.card_prod, hcard_bp, hcard_arc]
        calc (s + 2) * (Fintype.card {v : Fin s → Fin n // Monotone v} * 2 ^ (2 * s ^ 2))
            ≤ 2 ^ (s + 1) * (2 ^ (2 * s - 1) * 2 ^ (2 * s ^ 2)) :=
              Nat.mul_le_mul hs2_le (Nat.mul_le_mul_right _ hcard_mono)
          _ = 2 ^ (2 * s ^ 2 + 3 * s) := by rw [← pow_add, ← pow_add]; congr 1; omega
      calc semCountNBP n s ≤ ((Finset.univ : Finset EncT).image evalEnc).card := Finset.card_le_card hsub
        _ ≤ Fintype.card EncT := by simpa using (Finset.card_image_le (f := evalEnc) (s := Finset.univ))
        _ ≤ 2 ^ (2 * s ^ 2 + 3 * s) := htot
        _ < 2 ^ (2 * (s + 1) ^ 2) := Nat.pow_lt_pow_right (by decide) (by nlinarith)
    · -- Acyclic `⊕BP`: pad to size `s`, strictly forward arcs + accept sink only.
      let AcycTarget (u : Fin s) :=
        {w : BPState s // match w with | .node v => u.val < v.val | .sink b => b = true}
      let ArcT := Bool → (u : Fin s) → AcycTarget u → Bool
      let EncT := BPState s × (Fin s → Fin n) × ArcT
      let decProg (e : EncT) : VertexNBP n :=
        { size := s, start := e.1, var := e.2.1
          arc := fun a u w =>
            if h : match w with | .node v => u.val < v.val | .sink b => b = true then
              e.2.2 a u ⟨w, h⟩ else false }
      let evalEnc (e : EncT) : BoolFn n := (decProg e).evalPBP
      have hsub : semSetPBP n s ⊆ (Finset.univ : Finset EncT).image evalEnc := by
        intro f hf
        simp only [semSetPBP, Finset.mem_filter, Finset.mem_univ, true_and] at hf
        obtain ⟨P, hPsz, hPcomp⟩ := exists_min_pbp f
        have hk : P.size ≤ s := le_trans hPsz hf
        let liftS : BPState P.size → BPState s
          | .node u => .node (Fin.castLE hk u) | .sink b => .sink b
        let enc : EncT := (liftS P.start,
          fun u => if h : u.val < P.size then P.var ⟨u.val, h⟩ else ⟨0, hn1⟩,
          fun a u w => if hu : u.val < P.size then match w.val with
            | .sink b => P.arc a ⟨u.val, hu⟩ (.sink b)
            | .node v => if hv : v.val < P.size then P.arc a ⟨u.val, hu⟩ (.node ⟨v.val, hv⟩) else false
          else false)
        refine Finset.mem_image.mpr ⟨enc, Finset.mem_univ _, funext fun x => ?_⟩
        rw [← hPcomp.2 x]
        let Q := decProg enc
        have hQA : Q.IsAcyclic := fun a u v h => by dsimp only [Q, decProg] at h; split_ifs at h with hlt; exact hlt
        have hpaths : ∀ (d : Nat) (w : BPState P.size),
            (match w with | .sink _ => True | .node u => P.size - u.val ≤ d) →
            Q.pbpPathsNat x (liftS w) = P.pbpPathsNat x w := by
          intro d; induction d with
          | zero => intro w hw; cases w with | sink _ => rfl | node u => have := u.isLt; omega
          | succ d ih =>
            intro w hw; cases w with
            | sink _ => rfl
            | node u =>
              rw [Q.pbpPathsNat_node hQA x (Fin.castLE hk u), P.pbpPathsNat_node hPcomp.1 x u]
              have hvar : Q.var (Fin.castLE hk u) = P.var u := by simp [Q, decProg, enc, u.isLt]
              rw [hvar, ← Equiv.sum_comp (bpStateEquiv s).symm, ← Equiv.sum_comp (bpStateEquiv P.size).symm,
                Fintype.sum_sum_type, Fintype.sum_sum_type, Fintype.sum_bool, Fintype.sum_bool]
              have hsf1 : (if Q.arc (x (P.var u)) (Fin.castLE hk u) (.sink false) then
                  Q.pbpPathsNat x (.sink false) else 0) = 0 := by simp
              have hsf2 : (if P.arc (x (P.var u)) u (.sink false) then P.pbpPathsNat x (.sink false) else 0) = 0 := by
                simp
              have hst : (if Q.arc (x (P.var u)) (Fin.castLE hk u) (.sink true) then
                  Q.pbpPathsNat x (.sink true) else 0) =
                  if P.arc (x (P.var u)) u (.sink true) then P.pbpPathsNat x (.sink true) else 0 := by
                simp [Q, decProg, enc, u.isLt]
              change (∑ v : Fin s, if Q.arc (x (P.var u)) (Fin.castLE hk u) (.node v) then
                  Q.pbpPathsNat x (.node v) else 0) +
                ((if Q.arc (x (P.var u)) (Fin.castLE hk u) (.sink true) then Q.pbpPathsNat x (.sink true) else 0) +
                 (if Q.arc (x (P.var u)) (Fin.castLE hk u) (.sink false) then Q.pbpPathsNat x (.sink false) else 0)) =
                (∑ v : Fin P.size, if P.arc (x (P.var u)) u (.node v) then P.pbpPathsNat x (.node v) else 0) +
                ((if P.arc (x (P.var u)) u (.sink true) then P.pbpPathsNat x (.sink true) else 0) +
                 (if P.arc (x (P.var u)) u (.sink false) then P.pbpPathsNat x (.sink false) else 0))
              rw [hsf1, hsf2, hst, add_zero]; congr 1
              let emb : Fin P.size ↪ Fin s := Fin.castLEEmb hk
              rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.map emb)) (fun v _ hv => by
                have hvge : ¬ (v.val < P.size) := fun hlt =>
                  hv (Finset.mem_map.mpr ⟨⟨v.val, hlt⟩, Finset.mem_univ _, Fin.ext rfl⟩)
                simp [Q, decProg, enc, u.isLt, hvge]), Finset.sum_map]
              apply Finset.sum_congr rfl; intro v _
              change (if Q.arc (x (P.var u)) (Fin.castLE hk u) (.node (Fin.castLE hk v)) then
                  Q.pbpPathsNat x (.node (Fin.castLE hk v)) else 0) = _
              by_cases harc : P.arc (x (P.var u)) u (.node v) = true
              · have hlt := hPcomp.1 (x (P.var u)) u v harc
                have hQ : Q.arc (x (P.var u)) (Fin.castLE hk u) (.node (Fin.castLE hk v)) = true := by
                  simp [Q, decProg, enc, hlt, u.isLt, v.isLt, harc]
                simp only [harc, hQ, ↓reduceIte]; exact ih (.node v) (by omega)
              · have hQ : Q.arc (x (P.var u)) (Fin.castLE hk u) (.node (Fin.castLE hk v)) = false := by
                  dsimp only [Q, decProg, enc]; split_ifs <;> simp [harc]
                simp [harc, hQ]
        dsimp only [evalEnc, VertexNBP.evalPBP]
        change decide (Q.pbpPathsNat x (liftS P.start) % 2 = 1) = decide (P.pbpPathsNat x P.start % 2 = 1)
        rw [hpaths P.size P.start (by cases P.start with | sink _ => trivial | node u => omega)]
      have hcard_targ : ∀ u : Fin s, Fintype.card (AcycTarget u) = s - u.val := by
        intro u
        let e : Fin (s - u.val) ≃ AcycTarget u :=
          { toFun := fun i => if h : i.val = 0 then ⟨.sink true, rfl⟩
              else ⟨.node ⟨u.val + i.val, by have := i.isLt; omega⟩, by dsimp; omega⟩
            invFun := fun ⟨w, hw⟩ => match w, hw with
              | .sink true, _ => ⟨0, by have := u.isLt; omega⟩
              | .node v, hlt => ⟨v.val - u.val, by have := v.isLt; omega⟩
            left_inv := fun i => by
              by_cases h : i.val = 0
              · simp [h]; exact Fin.ext h.symm
              · simp [h]
            right_inv := fun ⟨w, hw⟩ => by
              cases w with
              | sink b => cases b; cases hw; simp
              | node v =>
                have hne : v.val - u.val ≠ 0 := by dsimp at hw; omega
                exact Subtype.ext (by
                  simp only [hne, ↓reduceDIte]; congr 1
                  exact Fin.ext (Nat.add_sub_of_le (le_of_lt hw))) }
        rw [← Fintype.card_congr e, Fintype.card_fin]
      have hsum_sub : 2 * ∑ u : Fin s, (s - u.val) = s ^ 2 + s := by
        let rev : Fin s ≃ Fin s :=
          ⟨fun u => ⟨s - 1 - u.val, by omega⟩, fun u => ⟨s - 1 - u.val, by omega⟩,
           fun u => Fin.ext (by dsimp; omega), fun u => Fin.ext (by dsimp; omega)⟩
        have h1 : ∑ u : Fin s, (s - u.val) + ∑ u : Fin s, (s - (rev u).val) = ∑ _u : Fin s, (s + 1) := by
          rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun u _ => by dsimp [rev]; omega
        rw [Equiv.sum_comp rev (fun u : Fin s => s - u.val)] at h1
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] at h1
        have : s * (s + 1) = s ^ 2 + s := by ring
        omega
      have hcard_arc : Fintype.card ArcT = 2 ^ (s ^ 2 + s) := by
        dsimp only [ArcT]
        simp only [Fintype.card_pi, Fintype.card_bool, hcard_targ, Finset.prod_const, Finset.card_univ,
          Finset.prod_pow_eq_pow_sum]
        rw [← pow_mul, mul_comm _ 2, hsum_sub]
      have hns_lt : n ^ s < 2 ^ (s ^ 2) := by
        have h2 : s ^ s < (2 ^ s) ^ s := Nat.pow_lt_pow_left Nat.lt_two_pow_self (by omega)
        rw [← pow_mul, ← sq] at h2
        exact lt_of_le_of_lt (Nat.pow_le_pow_left hns s) h2
      have htot : Fintype.card EncT < 2 ^ (2 * s ^ 2 + 2 * s + 1) := by
        dsimp only [EncT]
        rw [Fintype.card_prod, Fintype.card_prod, hcard_bp, Fintype.card_fun, Fintype.card_fin,
          Fintype.card_fin, hcard_arc]
        have h1 : (s + 2) * (n ^ s * 2 ^ (s ^ 2 + s)) < 2 ^ (s + 1) * (2 ^ (s ^ 2) * 2 ^ (s ^ 2 + s)) :=
          lt_of_le_of_lt (Nat.mul_le_mul_right _ hs2_le)
            (Nat.mul_lt_mul_of_pos_left (Nat.mul_lt_mul_of_pos_right hns_lt (by positivity)) (by positivity))
        have hexp : 2 ^ (s + 1) * (2 ^ (s ^ 2) * 2 ^ (s ^ 2 + s)) = 2 ^ (2 * s ^ 2 + 2 * s + 1) := by
          rw [← pow_add, ← pow_add]; congr 1; ring
        rwa [hexp] at h1
      calc semCountPBP n s ≤ ((Finset.univ : Finset EncT).image evalEnc).card := Finset.card_le_card hsub
        _ ≤ Fintype.card EncT := by simpa using (Finset.card_image_le (f := evalEnc) (s := Finset.univ))
        _ < 2 ^ (2 * s ^ 2 + 2 * s + 1) := htot
        _ ≤ 2 ^ (2 * (s + 1) ^ 2) := Nat.pow_le_pow_right (by decide) (by nlinarith)

/-- Raw BGMS '16 `NBP`/`⊕BP` Nečiporuk function `m ↦ ⌈√(½ log₂ m) - 1⌉₊` for `m ≥ 4` (`0` else). -/
noncomputable def bNBPRaw (m : Nat) : Nat :=
  if 4 ≤ m then Nat.ceil (Real.sqrt (Real.logb 2 (m : ℝ) / 2) - 1) else 0

/-- **`[BGMS16-E3]` Repaired `NBP`/`⊕BP` Nečiporuk Function:**
`bNBP(m) = max 1 ⌈√(½ log₂ m) - 1⌉₊` for `m ≥ 4` (`0` else), fixing `bNBPRaw(4) = 0`. -/
noncomputable def bNBP (m : Nat) : Nat :=
  if 4 ≤ m then max 1 (Nat.ceil (Real.sqrt (Real.logb 2 (m : ℝ) / 2) - 1)) else 0

/-- Step function `bStep3(m) = [3 ≤ m]`, witnessing `[BGMS16-E3]` refutation at `m = 4`. -/
def bStep3 (m : Nat) : Nat := if 3 ≤ m then 1 else 0

/-- `bStep3` belongs to `N^{NBP} ∩ N^{⊕BP}`. -/
theorem bStep3_isNeciporukFn_nbp_pbp :
    IsNeciporukFn nbpMeasure bStep3 ∧ IsNeciporukFn pbpMeasure bStep3 := by
  have hmono : MonotoneOn bStep3 {m : Nat | 1 ≤ m} := fun a _ b _ hab => by
    unfold bStep3; split_ifs <;> omega
  refine ⟨⟨hmono, fun f V hV => ?_⟩, ⟨hmono, fun f V hV => ?_⟩⟩
  · obtain ⟨P, hPsz, hPcomp⟩ := exists_min_nbp f
    have hblk : ∀ i, bStep3 (subfuncCount f (V i)) ≤ (nbpBlockVerts P (V i)).card := by
      intro i; unfold bStep3; split_ifs with h3
      · obtain ⟨v, hv, hdep⟩ := exists_dependsOn_of_subfuncCount_ge_three h3
        obtain ⟨u, hu⟩ := exists_var_of_dependsOn_nbp hPcomp hdep
        exact Finset.card_pos.mpr ⟨u, Finset.mem_filter.mpr ⟨Finset.mem_univ u, hu.symm ▸ hv⟩⟩
      · exact Nat.zero_le _
    exact le_trans (Finset.sum_le_sum fun i _ => hblk i) (le_trans (sum_nbpBlockVerts_le P hV) hPsz)
  · obtain ⟨P, hPsz, hPcomp⟩ := exists_min_pbp f
    have hblk : ∀ i, bStep3 (subfuncCount f (V i)) ≤ (nbpBlockVerts P (V i)).card := by
      intro i; unfold bStep3; split_ifs with h3
      · obtain ⟨v, hv, hdep⟩ := exists_dependsOn_of_subfuncCount_ge_three h3
        obtain ⟨u, hu⟩ := exists_var_of_dependsOn_pbp hPcomp hdep
        exact Finset.card_pos.mpr ⟨u, Finset.mem_filter.mpr ⟨Finset.mem_univ u, hu.symm ▸ hv⟩⟩
      · exact Nat.zero_le _
    exact le_trans (Finset.sum_le_sum fun i _ => hblk i) (le_trans (sum_nbpBlockVerts_le P hV) hPsz)

/-- **`[BGMS16-E3]` Refutation of `bNBPRaw` at `m = 4`:** `bNBPRaw 4 = 0` while `bStep3 4 = 1`
and `bStep3 ∈ N^{NBP} ∩ N^{⊕BP}`, so no constant `c : ℝ` satisfies `bStep3 4 ≤ c * bNBPRaw 4`. -/
theorem bgms16_e3_bNBPRaw_refutation_at_4 :
    bNBPRaw 4 = 0 ∧ bStep3 4 = 1 ∧ (∀ c : ℝ, ¬ ((bStep3 4 : ℝ) ≤ c * (bNBPRaw 4 : ℝ))) := by
  have hraw : bNBPRaw 4 = 0 := by
    unfold bNBPRaw
    simp only [le_refl, ↓reduceIte, Nat.cast_ofNat]
    have hlog4 : Real.logb 2 4 = 2 := by
      have : (4 : ℝ) = (2 : ℝ) ^ (2 : Nat) := by norm_num
      rw [this, logb_two_pow_nat]; norm_num
    rw [hlog4]; norm_num
  refine ⟨hraw, rfl, fun c hc => ?_⟩
  rw [hraw] at hc; norm_num [bStep3] at hc

/-- **Proposition 3.3 (`prop3_3_simple_neciporuk_fn_nbp_pbp`):**
`bNBPRaw` (and `bNBP`) is a simple Nečiporuk bounding function for `NBP` and acyclic `⊕BP`:
for any `f : BoolFn n` depending on all inputs and any partition `V`,
`bNBPRaw(r_{V_i}(f)) ≤ max |V_i| (sInf {s | semCount |V_i| s ≥ r_{V_i}(f)})`. -/
theorem prop3_3_simple_neciporuk_fn_nbp_pbp {n p : Nat} (f : BoolFn n)
    (V : Fin p → Finset (Fin n)) (i : Fin p) :
    bNBPRaw (subfuncCount f (V i)) ≤
      max (V i).card (sInf {s : Nat | subfuncCount f (V i) ≤ semCountNBP (V i).card s}) ∧
    bNBPRaw (subfuncCount f (V i)) ≤
      max (V i).card (sInf {s : Nat | subfuncCount f (V i) ≤ semCountPBP (V i).card s}) := by
  have haux : ∀ (sem : Nat → Nat → Nat),
      (∀ k s, k ≤ s → sem k s < 2 ^ (2 * (s + 1) ^ 2)) →
      (∀ k s₁ s₂, s₁ ≤ s₂ → sem k s₁ ≤ sem k s₂) →
      (∃ s, subfuncCount f (V i) ≤ sem (V i).card s) →
      bNBPRaw (subfuncCount f (V i)) ≤
        max (V i).card (sInf {s : Nat | subfuncCount f (V i) ≤ sem (V i).card s}) := by
    intro sem hsem_ub hsem_mono hne
    let s₀ := max (V i).card (sInf {s : Nat | subfuncCount f (V i) ≤ sem (V i).card s})
    unfold bNBPRaw
    split_ifs with hr4
    · have hmem : subfuncCount f (V i) ≤ sem (V i).card
          (sInf {s : Nat | subfuncCount f (V i) ≤ sem (V i).card s}) := Nat.sInf_mem hne
      have hr_lt : subfuncCount f (V i) < 2 ^ (2 * (s₀ + 1) ^ 2) :=
        lt_of_le_of_lt (le_trans hmem (hsem_mono _ _ _ (le_max_right _ _))) (hsem_ub _ _ (le_max_left _ _))
      have hr_ltR : ((subfuncCount f (V i) : Nat) : ℝ) < (2 : ℝ) ^ (2 * (s₀ + 1) ^ 2) := by
        exact_mod_cast hr_lt
      have hlog : Real.logb 2 ((subfuncCount f (V i) : Nat) : ℝ) < (2 * (s₀ + 1) ^ 2 : Nat) := by
        calc Real.logb 2 ((subfuncCount f (V i) : Nat) : ℝ)
            < Real.logb 2 ((2 : ℝ) ^ (2 * (s₀ + 1) ^ 2)) :=
              Real.logb_lt_logb (by norm_num) (by exact_mod_cast (by omega : 0 < subfuncCount f (V i))) hr_ltR
          _ = ((2 * (s₀ + 1) ^ 2 : Nat) : ℝ) := logb_two_pow_nat _
      have hsqrt_lt : Real.sqrt (Real.logb 2 ((subfuncCount f (V i) : Nat) : ℝ) / 2) < (s₀ : ℝ) + 1 := by
        have hsq : Real.logb 2 ((subfuncCount f (V i) : Nat) : ℝ) / 2 < ((s₀ : ℝ) + 1) ^ 2 := by
          push_cast at hlog; linarith
        have h1 : (Real.sqrt (Real.logb 2 ((subfuncCount f (V i) : Nat) : ℝ) / 2)) ^ 2 < ((s₀ : ℝ) + 1) ^ 2 := by
          have hnn : 0 ≤ Real.logb 2 ((subfuncCount f (V i) : Nat) : ℝ) / 2 := by
            have : (1 : ℝ) ≤ (subfuncCount f (V i) : ℝ) := by exact_mod_cast (by omega : 1 ≤ subfuncCount f (V i))
            have := Real.logb_nonneg (by norm_num : (1 : ℝ) < 2) this; linarith
          rwa [Real.sq_sqrt hnn]
        nlinarith [Real.sqrt_nonneg (Real.logb 2 ((subfuncCount f (V i) : Nat) : ℝ) / 2)]
      exact Nat.ceil_le.mpr (by linarith)
    · exact Nat.zero_le _
  have hneN : ∃ s, subfuncCount f (V i) ≤ semCountNBP (V i).card s := by
    obtain ⟨P, _, hP⟩ := exists_min_nbp f
    exact ⟨(nbpBlockVerts P (V i)).card, (nbp_block_subfuncCount_le P f hP (V i)).1⟩
  have hneP : ∃ s, subfuncCount f (V i) ≤ semCountPBP (V i).card s := by
    obtain ⟨P, _, hP⟩ := exists_min_pbp f
    exact ⟨(nbpBlockVerts P (V i)).card, (pbp_block_subfuncCount_le P f hP (V i)).1⟩
  exact ⟨haux semCountNBP (fun _ _ h => (prop3_2_shannon_nbp_pbp_sem_ub h).1)
      (fun _ _ _ h => semCountNBP_mono_size h) hneN,
    haux semCountPBP (fun _ _ h => (prop3_2_shannon_nbp_pbp_sem_ub h).2)
      (fun _ _ _ h => semCountPBP_mono_size h) hneP⟩

/-- **Corollary 3.6 (`cor3_6_semCount_lb`):**
For all `n, s : Nat` with `3 ≤ s` and `2 * Nat.log 2 (s / 3) ≤ n`, both
`semCountNBP n s > 2 ^ (s ^ 2 / 36)` and `semCountPBP n s > 2 ^ (s ^ 2 / 36)` (and in fact over `ℝ`,
`(2 : ℝ) ^ ((s : ℝ) ^ 2 / 36) < (semCountNBP n s : ℝ)` and `< (semCountPBP n s : ℝ)`). -/
theorem cor3_6_semCount_lb {n s : Nat} (hs : 3 ≤ s) (hn : 2 * Nat.log 2 (s / 3) ≤ n) :
    (2 : ℝ) ^ ((s : ℝ) ^ 2 / 36) < (semCountNBP n s : ℝ) ∧
    (2 : ℝ) ^ ((s : ℝ) ^ 2 / 36) < (semCountPBP n s : ℝ) := by
  let k := Nat.log 2 (s / 3)
  let n₀ := 2 * k
  have hn₀_le : n₀ ≤ n := hn
  have hpow_le : 2 ^ k ≤ s / 3 := Nat.pow_log_le_self 2 (by omega)
  have hlt_pow : s / 3 < 2 ^ (k + 1) := Nat.lt_pow_succ_log_self (by decide) (s / 3)
  have h3_le : 3 * 2 ^ ((n₀ + 1) / 2) ≤ s := by
    have hhalf : (n₀ + 1) / 2 = k := by omega
    rw [hhalf]; omega
  have hs_lt : s < 6 * 2 ^ k := by
    have h2 : 2 ^ (k + 1) = 2 * 2 ^ k := by rw [pow_succ']
    omega
  have hallN : semCountNBP n₀ s = 2 ^ (2 ^ n₀) := by
    classical
    have hEq : semSetNBP n₀ s = Finset.univ := by
      ext f; simp only [semSetNBP, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
      exact le_trans (lemma3_5_shannon_nbp_pbp_ub n₀ f).1 h3_le
    rw [semCountNBP, hEq, Finset.card_univ]
    simp [BoolFn, Fintype.card_pi]
  have hallP : semCountPBP n₀ s = 2 ^ (2 ^ n₀) := by
    classical
    have hEq : semSetPBP n₀ s = Finset.univ := by
      ext f; simp only [semSetPBP, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
      exact le_trans (lemma3_5_shannon_nbp_pbp_ub n₀ f).2 h3_le
    rw [semCountPBP, hEq, Finset.card_univ]
    simp [BoolFn, Fintype.card_pi]
  have hexp_lt : ((s : ℝ) ^ 2 / 36) < ((2 ^ n₀ : Nat) : ℝ) := by
    have h1 : s ^ 2 < 36 * 2 ^ n₀ := by
      have h2n0 : 2 ^ n₀ = (2 ^ k) ^ 2 := by dsimp [n₀]; rw [mul_comm, pow_mul]
      rw [h2n0]
      nlinarith
    have h1R : (s : ℝ) ^ 2 < 36 * ((2 ^ n₀ : Nat) : ℝ) := by exact_mod_cast h1
    linarith
  have hpow_strict : (2 : ℝ) ^ ((s : ℝ) ^ 2 / 36) < ((2 ^ (2 ^ n₀) : Nat) : ℝ) := by
    calc (2 : ℝ) ^ ((s : ℝ) ^ 2 / 36)
        < (2 : ℝ) ^ (((2 ^ n₀ : Nat) : ℝ)) := Real.rpow_lt_rpow_of_exponent_lt (by norm_num) hexp_lt
      _ = ((2 ^ (2 ^ n₀) : Nat) : ℝ) := by rw [Real.rpow_natCast]; push_cast; rfl
  have hmonoN : (2 ^ (2 ^ n₀) : Nat) ≤ semCountNBP n s := by rw [← hallN]; exact semCountNBP_mono_arity hn₀_le
  have hmonoP : (2 ^ (2 ^ n₀) : Nat) ≤ semCountPBP n s := by rw [← hallP]; exact semCountPBP_mono_arity hn₀_le
  exact ⟨lt_of_lt_of_le hpow_strict (by exact_mod_cast hmonoN),
    lt_of_lt_of_le hpow_strict (by exact_mod_cast hmonoP)⟩

/-- **Theorem 3.7 (`thm3_7_simple_neciporuk_nbp_pbp_ub`):**
For every `n ≥ 4`, every `f : BoolFn n`, and every partition `V₁, …, V_p` of `Fin n`, the
simple Nečiporuk lower bound for `NBP` and for acyclic `⊕BP` is at most
`74 * n * √n / log₂ n` (`= 74 * n^{3/2} / log₂ n`). -/
theorem thm3_7_simple_neciporuk_nbp_pbp_ub {n p : Nat} (hn : 4 ≤ n) (f : BoolFn n)
    (V : Fin p → Finset (Fin n)) (hV : IsPartition V) :
    ((∑ i : Fin p, max (V i).card (sInf {s : Nat | subfuncCount f (V i) ≤ semCountNBP (V i).card s}) : Nat) : ℝ) ≤
      74 * ((n : ℝ) * Real.sqrt (n : ℝ) / Real.logb 2 (n : ℝ)) ∧
    ((∑ i : Fin p, max (V i).card (sInf {s : Nat | subfuncCount f (V i) ≤ semCountPBP (V i).card s}) : Nat) : ℝ) ≤
      74 * ((n : ℝ) * Real.sqrt (n : ℝ) / Real.logb 2 (n : ℝ)) := by
  classical
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hlogn_ge2 : (2 : ℝ) ≤ Real.logb 2 (n : ℝ) := logb_ge_of_pow_le (k := 2) (by norm_num; exact_mod_cast hn)
  have hlogn_pos : (0 : ℝ) < Real.logb 2 (n : ℝ) := by linarith
  have hlogn_le_2sqrt : Real.logb 2 (n : ℝ) ≤ 2 * Real.sqrt (n : ℝ) := by
    let u := Real.logb 2 (n : ℝ)
    have hsq : Real.sqrt (n : ℝ) = (2 : ℝ) ^ (u / 2) := by
      conv_lhs => rw [← Real.rpow_logb (by norm_num : (0 : ℝ) < 2) (by norm_num) hn_pos]
      rw [Real.sqrt_eq_rpow, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]; congr 1; dsimp [u]; ring
    rw [hsq, two_rpow_eq_exp,
      show (u / 2) * Real.log 2 = Real.log 2 + ((u - 2) / 2) * Real.log 2 by ring,
      Real.exp_add, Real.exp_log (by norm_num : (0 : ℝ) < 2)]
    have hlog2 : (1 / 2 : ℝ) ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
    have := Real.add_one_le_exp (((u - 2) / 2) * Real.log 2)
    change u ≤ _; nlinarith
  have hnq_le : (n : ℝ) ^ (1 / 4 : ℝ) ≤ 3 * (Real.sqrt (n : ℝ) / Real.logb 2 (n : ℝ)) := by
    rw [mul_div_assoc', le_div_iff₀ hlogn_pos]
    have hq := logb_le_three_rpow_quarter (x := (n : ℝ)) (by exact_mod_cast (by omega : 1 ≤ n))
    have hmul : (n : ℝ) ^ (1 / 4 : ℝ) * (n : ℝ) ^ (1 / 4 : ℝ) = Real.sqrt (n : ℝ) := by
      rw [← Real.rpow_add hn_pos, Real.sqrt_eq_rpow]; norm_num
    nlinarith [Real.rpow_nonneg (le_of_lt hn_pos) (1 / 4 : ℝ)]
  have hgen : ∀ (sem : Nat → Nat → Nat),
      (∀ k, 1 ≤ sem k 0) →
      (∀ k, sem k (3 * 2 ^ ((k + 1) / 2)) = 2 ^ (2 ^ k)) →
      (∀ k s, 3 ≤ s → 2 * Nat.log 2 (s / 3) ≤ k → (2 : ℝ) ^ ((s : ℝ) ^ 2 / 36) < (sem k s : ℝ)) →
      ((∑ i : Fin p, max (V i).card (sInf {s : Nat | subfuncCount f (V i) ≤ sem (V i).card s}) : Nat) : ℝ) ≤
        74 * ((n : ℝ) * Real.sqrt (n : ℝ) / Real.logb 2 (n : ℝ)) := by
    intro sem hsem0 hshannon hcor36
    let sOf (i : Fin p) : Nat := max (V i).card (sInf {s : Nat | subfuncCount f (V i) ≤ sem (V i).card s})
    have hblk_le : ∀ i : Fin p, (sOf i : ℝ) ≤
        max ((V i).card : ℝ) (12 * min ((2 : ℝ) ^ (((V i).card : ℝ) / 2)) (Real.sqrt (n : ℝ))) := by
      intro i
      let v := (V i).card; let r := subfuncCount f (V i)
      have hr1 : 1 ≤ r := subfuncCount_pos f (V i)
      have hr_cap := lemma2_1_subfuncCount_le f (V i)
      have hr_pow2v : r ≤ 2 ^ (2 ^ v) := le_trans hr_cap (min_le_left _ _)
      have hr_pown : r ≤ 2 ^ n :=
        le_trans (le_trans hr_cap (min_le_right _ _)) (Nat.pow_le_pow_right (by decide) (Nat.sub_le n v))
      have hsqrt_min : Real.sqrt (Real.logb 2 (r : ℝ)) ≤
          min ((2 : ℝ) ^ ((v : ℝ) / 2)) (Real.sqrt (n : ℝ)) := by
        apply le_min
        · have h1 : Real.logb 2 (r : ℝ) ≤ (2 : ℝ) ^ v := by
            simpa [Nat.cast_pow] using logb_le_of_le_pow (k := 2 ^ v)
              (by exact_mod_cast hr1) (by exact_mod_cast hr_pow2v)
          have h2 : Real.sqrt ((2 : ℝ) ^ v) = (2 : ℝ) ^ ((v : ℝ) / 2) := by
            rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]; ring_nf
          exact h2 ▸ Real.sqrt_le_sqrt h1
        · exact Real.sqrt_le_sqrt (logb_le_of_le_pow (k := n) (by exact_mod_cast hr1) (by exact_mod_cast hr_pown))
      dsimp only [sOf]; push_cast
      refine max_le (le_max_left _ _) ?_
      by_cases hr2 : r < 2
      · have hs0 : sInf {s : Nat | r ≤ sem v s} ≤ 0 := Nat.sInf_le ((by omega : r = 1).symm ▸ hsem0 v)
        exact le_trans (by exact_mod_cast (le_trans hs0 (Nat.zero_le v))) (le_max_left _ _)
      · have hlogr1 : (1 : ℝ) ≤ Real.logb 2 (r : ℝ) :=
          logb_ge_of_rpow_le (k := 1) (by norm_num; exact_mod_cast (by omega : 2 ≤ r))
        have hsqrtr1 : (1 : ℝ) ≤ Real.sqrt (Real.logb 2 (r : ℝ)) := by
          rw [Real.le_sqrt (by norm_num) (by linarith)]; linarith
        refine le_trans ?_ (le_trans (mul_le_mul_of_nonneg_left hsqrt_min (by norm_num)) (le_max_right _ _))
        by_cases hcase : (v : ℝ) < Real.logb 2 (Real.logb 2 (r : ℝ)) + 3
        · have hs_le : sInf {s : Nat | r ≤ sem v s} ≤ 3 * 2 ^ ((v + 1) / 2) :=
            Nat.sInf_le (show r ≤ sem v (3 * 2 ^ ((v + 1) / 2)) by rw [hshannon]; exact hr_pow2v)
          have hs_leR : ((sInf {s : Nat | r ≤ sem v s} : Nat) : ℝ) ≤ 3 * (2 : ℝ) ^ (((v + 1) / 2 : Nat) : ℝ) := by
            simpa [Real.rpow_natCast] using (show ((sInf {s : Nat | r ≤ sem v s} : Nat) : ℝ) ≤
              ((3 * 2 ^ ((v + 1) / 2) : Nat) : ℝ) by exact_mod_cast hs_le)
          have hexp : (((v + 1) / 2 : Nat) : ℝ) ≤ (Real.logb 2 (Real.logb 2 (r : ℝ))) / 2 + 2 := by
            have : 2 * (((v + 1) / 2 : Nat) : ℝ) ≤ (v : ℝ) + 1 := by exact_mod_cast Nat.mul_div_le (v + 1) 2
            linarith
          have hpow_le : (2 : ℝ) ^ (((v + 1) / 2 : Nat) : ℝ) ≤ 4 * Real.sqrt (Real.logb 2 (r : ℝ)) := by
            calc (2 : ℝ) ^ (((v + 1) / 2 : Nat) : ℝ)
                ≤ (2 : ℝ) ^ ((Real.logb 2 (Real.logb 2 (r : ℝ))) / 2 + 2) :=
                    Real.rpow_le_rpow_of_exponent_le (by norm_num) hexp
              _ = 4 * Real.sqrt (Real.logb 2 (r : ℝ)) := by
                    rw [Real.rpow_add (by norm_num), Real.sqrt_eq_rpow, div_eq_mul_inv,
                      Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2),
                      Real.rpow_logb (by norm_num) (by norm_num) (by linarith)]
                    norm_num; ring
          linarith
        · push Not at hcase
          let s0 := Nat.ceil (6 * Real.sqrt (Real.logb 2 (r : ℝ)))
          have hs0_ge6 : 6 ≤ s0 := by
            exact_mod_cast le_trans (by linarith : (6 : ℝ) ≤ 6 * Real.sqrt (Real.logb 2 (r : ℝ)))
              (Nat.le_ceil _)
          have hs0_le7 : (s0 : ℝ) ≤ 7 * Real.sqrt (Real.logb 2 (r : ℝ)) := by
            linarith [Nat.ceil_lt_add_one (by positivity : (0 : ℝ) ≤ 6 * Real.sqrt (Real.logb 2 (r : ℝ)))]
          have hlog_s0 : (2 * Nat.log 2 (s0 / 3) : ℝ) ≤ (v : ℝ) := by
            have hnat_log : (Nat.log 2 (s0 / 3) : ℝ) ≤ Real.logb 2 ((s0 / 3 : Nat) : ℝ) :=
              logb_ge_of_pow_le (by exact_mod_cast Nat.pow_log_le_self 2 (by omega))
            have hdiv_le : ((s0 / 3 : Nat) : ℝ) ≤ (7 / 3 : ℝ) * Real.sqrt (Real.logb 2 (r : ℝ)) := by
              have : 3 * ((s0 / 3 : Nat) : ℝ) ≤ (s0 : ℝ) := by exact_mod_cast Nat.mul_div_le s0 3
              linarith
            have hlog_div : Real.logb 2 ((s0 / 3 : Nat) : ℝ) ≤
                Real.logb 2 ((7 / 3 : ℝ) * Real.sqrt (Real.logb 2 (r : ℝ))) :=
              Real.logb_le_logb_of_le (by norm_num) (by exact_mod_cast (by omega : 0 < s0 / 3)) hdiv_le
            have h2log : 2 * Real.logb 2 ((7 / 3 : ℝ) * Real.sqrt (Real.logb 2 (r : ℝ))) ≤
                Real.logb 2 (Real.logb 2 (r : ℝ)) + 3 := by
              have hsq_eq : ((7 / 3 : ℝ) * Real.sqrt (Real.logb 2 (r : ℝ))) ^ (2 : Nat) =
                  (49 / 9 : ℝ) * Real.logb 2 (r : ℝ) := by rw [mul_pow, Real.sq_sqrt (by linarith)]; norm_num
              rw [show 2 * Real.logb 2 ((7 / 3 : ℝ) * Real.sqrt (Real.logb 2 (r : ℝ))) =
                Real.logb 2 (((7 / 3 : ℝ) * Real.sqrt (Real.logb 2 (r : ℝ))) ^ (2 : Nat)) by
                  rw [Real.logb_pow]; norm_num,
                hsq_eq]
              calc Real.logb 2 ((49 / 9 : ℝ) * Real.logb 2 (r : ℝ))
                  ≤ Real.logb 2 (8 * Real.logb 2 (r : ℝ)) :=
                      Real.logb_le_logb_of_le (by norm_num) (by positivity) (by linarith)
                _ = Real.logb 2 (Real.logb 2 (r : ℝ)) + 3 := by
                      rw [Real.logb_mul (by norm_num) (by linarith), logb_two_eight]; ring
            linarith
          have hsem_gt : (r : ℝ) < (sem v s0 : ℝ) := by
            have hsq : Real.logb 2 (r : ℝ) ≤ (s0 : ℝ) ^ 2 / 36 := by
              have h1 := pow_le_pow_left₀ (by positivity) (Nat.le_ceil (6 * Real.sqrt (Real.logb 2 (r : ℝ)))) 2
              rw [mul_pow, Real.sq_sqrt (by linarith)] at h1; linarith
            calc (r : ℝ) = (2 : ℝ) ^ (Real.logb 2 (r : ℝ)) :=
                  (Real.rpow_logb (by norm_num) (by norm_num) (by exact_mod_cast hr1)).symm
              _ ≤ (2 : ℝ) ^ ((s0 : ℝ) ^ 2 / 36) := Real.rpow_le_rpow_of_exponent_le (by norm_num) hsq
              _ < (sem v s0 : ℝ) := hcor36 v s0 (by omega) (by exact_mod_cast hlog_s0)
          have hs_le : sInf {s : Nat | r ≤ sem v s} ≤ s0 :=
            Nat.sInf_le (show r ≤ sem v s0 by exact_mod_cast le_of_lt hsem_gt)
          have hs_leR : ((sInf {s : Nat | r ≤ sem v s} : Nat) : ℝ) ≤ (s0 : ℝ) := by exact_mod_cast hs_le
          linarith
    -- Direct 3-set split on `Fin p`: linear (`S_lin`), small blocks (`S_small`), large blocks (`S_big`).
    let S_lin := Finset.univ.filter fun i : Fin p => (sOf i : ℝ) ≤ ((V i).card : ℝ)
    let S_small := Finset.univ.filter fun i : Fin p =>
      ¬ ((sOf i : ℝ) ≤ ((V i).card : ℝ)) ∧ ((V i).card : ℝ) ≤ Real.logb 2 (n : ℝ) / 2
    let S_big := Finset.univ.filter fun i : Fin p =>
      ¬ ((sOf i : ℝ) ≤ ((V i).card : ℝ)) ∧ ¬ (((V i).card : ℝ) ≤ Real.logb 2 (n : ℝ) / 2)
    have hsum_V : ∑ i : Fin p, (V i).card = n := sum_card_of_isPartition hV
    have hpart_s : ∑ i : Fin p, (sOf i : ℝ) =
        (∑ i ∈ S_lin, (sOf i : ℝ)) + (∑ i ∈ S_small, (sOf i : ℝ)) + (∑ i ∈ S_big, (sOf i : ℝ)) := by
      have hd12 : Disjoint S_lin S_small := by rw [Finset.disjoint_filter]; intro _ _ h1 h2; exact h2.1 h1
      have hd123 : Disjoint (S_lin ∪ S_small) S_big := by
        rw [Finset.disjoint_left]; intro i h12 h3
        have h3' := (Finset.mem_filter.mp h3).2
        rcases Finset.mem_union.mp h12 with h1 | h2
        · exact h3'.1 (Finset.mem_filter.mp h1).2
        · exact h3'.2 (Finset.mem_filter.mp h2).2.2
      have huniv : S_lin ∪ S_small ∪ S_big = Finset.univ := by
        ext i; simp only [Finset.mem_union, S_lin, S_small, S_big, Finset.mem_filter,
          Finset.mem_univ, true_and, iff_true]
        by_cases h1 : (sOf i : ℝ) ≤ ((V i).card : ℝ)
        · left; left; exact h1
        · by_cases h2 : ((V i).card : ℝ) ≤ Real.logb 2 (n : ℝ) / 2
          · left; right; exact ⟨h1, h2⟩
          · right; exact ⟨h1, h2⟩
      rw [← huniv, Finset.sum_union hd123, Finset.sum_union hd12]
    have hnonlin : ∀ i : Fin p, ¬ ((sOf i : ℝ) ≤ ((V i).card : ℝ)) →
        (sOf i : ℝ) ≤ 12 * (2 : ℝ) ^ (((V i).card : ℝ) / 2) ∧ (sOf i : ℝ) ≤ 12 * Real.sqrt (n : ℝ) := by
      intro i hgt
      have h1 := hblk_le i
      have h2 : (sOf i : ℝ) ≤ 12 * min ((2 : ℝ) ^ (((V i).card : ℝ) / 2)) (Real.sqrt (n : ℝ)) := by
        rcases le_max_iff.mp h1 with hle | hge
        · exact absurd hle hgt
        · exact hge
      exact ⟨le_trans h2 (mul_le_mul_of_nonneg_left (min_le_left _ _) (by norm_num)),
        le_trans h2 (mul_le_mul_of_nonneg_left (min_le_right _ _) (by norm_num))⟩
    have hsum_lin : ∑ i ∈ S_lin, (sOf i : ℝ) ≤ 2 * ((n : ℝ) * Real.sqrt (n : ℝ) / Real.logb 2 (n : ℝ)) := by
      have h1 : ∑ i ∈ S_lin, (sOf i : ℝ) ≤ (n : ℝ) := calc
        ∑ i ∈ S_lin, (sOf i : ℝ) ≤ ∑ i ∈ S_lin, ((V i).card : ℝ) :=
            Finset.sum_le_sum fun i hi => (Finset.mem_filter.mp hi).2
        _ ≤ ∑ i : Fin p, ((V i).card : ℝ) :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun _ _ _ => Nat.cast_nonneg _
        _ = (n : ℝ) := by rw [← Nat.cast_sum, hsum_V]
      have h2 : (n : ℝ) ≤ 2 * ((n : ℝ) * Real.sqrt (n : ℝ) / Real.logb 2 (n : ℝ)) := by
        rw [mul_div_assoc', le_div_iff₀ hlogn_pos]; nlinarith
      linarith
    have hsum_small : ∑ i ∈ S_small, (sOf i : ℝ) ≤ 36 * ((n : ℝ) * Real.sqrt (n : ℝ) / Real.logb 2 (n : ℝ)) := by
      have hcard_le : S_small.card ≤ n := calc
        S_small.card = ∑ _i ∈ S_small, 1 := by simp
        _ ≤ ∑ i ∈ S_small, (V i).card := Finset.sum_le_sum fun i _ => Finset.card_pos.mpr (hV.1 i)
        _ ≤ ∑ i : Fin p, (V i).card := Finset.sum_le_sum_of_subset (Finset.subset_univ _)
        _ = n := hsum_V
      have hterm : ∀ i ∈ S_small, (sOf i : ℝ) ≤ 12 * (n : ℝ) ^ (1 / 4 : ℝ) := fun i hi => by
        have hmem := (Finset.mem_filter.mp hi).2
        have h1 := (hnonlin i hmem.1).1
        have h2 : (2 : ℝ) ^ (((V i).card : ℝ) / 2) ≤ (n : ℝ) ^ (1 / 4 : ℝ) := by
          calc (2 : ℝ) ^ (((V i).card : ℝ) / 2)
              ≤ (2 : ℝ) ^ (Real.logb 2 (n : ℝ) / 4) :=
                Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith [hmem.2])
            _ = (n : ℝ) ^ (1 / 4 : ℝ) := by
                  rw [div_eq_mul_inv, Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2),
                    Real.rpow_logb (by norm_num) (by norm_num) hn_pos]; norm_num
        linarith
      calc ∑ i ∈ S_small, (sOf i : ℝ)
          ≤ ∑ _i ∈ S_small, (12 * (n : ℝ) ^ (1 / 4 : ℝ)) := Finset.sum_le_sum hterm
        _ = (S_small.card : ℝ) * (12 * (n : ℝ) ^ (1 / 4 : ℝ)) := by simp
        _ ≤ (n : ℝ) * (12 * (3 * (Real.sqrt (n : ℝ) / Real.logb 2 (n : ℝ)))) :=
            mul_le_mul (by exact_mod_cast hcard_le) (mul_le_mul_of_nonneg_left hnq_le (by norm_num))
              (by positivity) (le_of_lt hn_pos)
        _ = 36 * ((n : ℝ) * Real.sqrt (n : ℝ) / Real.logb 2 (n : ℝ)) := by ring
    have hsum_big : ∑ i ∈ S_big, (sOf i : ℝ) ≤ 24 * ((n : ℝ) * Real.sqrt (n : ℝ) / Real.logb 2 (n : ℝ)) := by
      have hcard_big : (S_big.card : ℝ) ≤ 2 * (n : ℝ) / Real.logb 2 (n : ℝ) := by
        have h1 : (S_big.card : ℝ) * (Real.logb 2 (n : ℝ) / 2) ≤ (n : ℝ) := calc
          (S_big.card : ℝ) * (Real.logb 2 (n : ℝ) / 2) = ∑ _i ∈ S_big, (Real.logb 2 (n : ℝ) / 2) := by simp
          _ ≤ ∑ i ∈ S_big, ((V i).card : ℝ) := Finset.sum_le_sum fun i hi => by
              linarith [(Finset.mem_filter.mp hi).2.2]
          _ ≤ (n : ℝ) := by
              rw [← Nat.cast_sum]
              exact_mod_cast (hsum_V ▸ Finset.sum_le_sum_of_subset
                (f := fun i => (V i).card) (Finset.subset_univ S_big))
        rw [le_div_iff₀ hlogn_pos]; linarith
      calc ∑ i ∈ S_big, (sOf i : ℝ)
          ≤ ∑ _i ∈ S_big, (12 * Real.sqrt (n : ℝ)) :=
              Finset.sum_le_sum fun i hi => (hnonlin i (Finset.mem_filter.mp hi).2.1).2
        _ = (S_big.card : ℝ) * (12 * Real.sqrt (n : ℝ)) := by simp
        _ ≤ (2 * (n : ℝ) / Real.logb 2 (n : ℝ)) * (12 * Real.sqrt (n : ℝ)) :=
            mul_le_mul_of_nonneg_right hcard_big (by positivity)
        _ = 24 * ((n : ℝ) * Real.sqrt (n : ℝ) / Real.logb 2 (n : ℝ)) := by ring
    rw [Nat.cast_sum]; change ∑ i : Fin p, (sOf i : ℝ) ≤ _
    rw [hpart_s]
    have hnn : (0 : ℝ) ≤ (n : ℝ) * Real.sqrt (n : ℝ) / Real.logb 2 (n : ℝ) := by positivity
    linarith
  have hsem0N : ∀ k, 1 ≤ semCountNBP k 0 := fun k => by
    let P0 : VertexNBP k := { size := 0, start := .sink false, var := Fin.elim0, arc := fun _ => Fin.elim0 }
    have hc : P0.ComputesNBP (fun _ => false) := fun _ =>
      ⟨fun hr => by rcases Relation.ReflTransGen.cases_head hr with h | ⟨_, hs, _⟩; cases h; exact False.elim hs,
       fun h => by cases h⟩
    exact Finset.card_pos.mpr ⟨fun _ => false, Finset.mem_filter.mpr
      ⟨Finset.mem_univ _, Nat.le_zero.mp (nbpMeasure_le P0 hc) ▸ le_rfl⟩⟩
  have hsem0P : ∀ k, 1 ≤ semCountPBP k 0 := fun k => by
    let P0 : VertexNBP k := { size := 0, start := .sink false, var := Fin.elim0, arc := fun _ => Fin.elim0 }
    have hc : P0.ComputesPBP (fun _ => false) := ⟨fun _ u => Fin.elim0 u, fun _ => rfl⟩
    exact Finset.card_pos.mpr ⟨fun _ => false, Finset.mem_filter.mpr
      ⟨Finset.mem_univ _, Nat.le_zero.mp (pbpMeasure_le P0 hc) ▸ le_rfl⟩⟩
  have hshN : ∀ k, semCountNBP k (3 * 2 ^ ((k + 1) / 2)) = 2 ^ (2 ^ k) := fun k => by
    have hEq : semSetNBP k (3 * 2 ^ ((k + 1) / 2)) = Finset.univ := by
      ext g; simp only [semSetNBP, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
      exact (lemma3_5_shannon_nbp_pbp_ub k g).1
    rw [semCountNBP, hEq, Finset.card_univ]; simp [BoolFn, Fintype.card_pi]
  have hshP : ∀ k, semCountPBP k (3 * 2 ^ ((k + 1) / 2)) = 2 ^ (2 ^ k) := fun k => by
    have hEq : semSetPBP k (3 * 2 ^ ((k + 1) / 2)) = Finset.univ := by
      ext g; simp only [semSetPBP, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
      exact (lemma3_5_shannon_nbp_pbp_ub k g).2
    rw [semCountPBP, hEq, Finset.card_univ]; simp [BoolFn, Fintype.card_pi]
  exact ⟨hgen semCountNBP hsem0N hshN (fun _ _ hs hk => (cor3_6_semCount_lb hs hk).1),
    hgen semCountPBP hsem0P hshP (fun _ _ hs hk => (cor3_6_semCount_lb hs hk).2)⟩

/-- **Proposition 6.1 (`prop6_1_bNBP_isNeciporukFn`, `[BGMS16-E1]`, `[BGMS16-E3]`):**
Both the repaired `bNBP` and raw `bNBPRaw` belong to `N^{NBP} ∩ N^{⊕BP}`, proved directly from the
repaired Boolean / mod-2 transfer-matrix bound `r_{V_i}(f) ≤ 2^{2 s_i² + 3 s_i + 1} < 2^{2 (s_i + 1)²}`. -/
theorem prop6_1_bNBP_isNeciporukFn :
    (IsNeciporukFn nbpMeasure bNBP ∧ IsNeciporukFn pbpMeasure bNBP) ∧
    (IsNeciporukFn nbpMeasure bNBPRaw ∧ IsNeciporukFn pbpMeasure bNBPRaw) := by
  have hceil_mono : MonotoneOn (fun m : Nat => Nat.ceil (Real.sqrt (Real.logb 2 (m : ℝ) / 2) - 1))
      {m : Nat | 1 ≤ m} := by
    intro a ha b _ hab
    have ha1 : 1 ≤ a := ha
    apply Nat.ceil_mono
    have hlog : Real.logb 2 (a : ℝ) ≤ Real.logb 2 (b : ℝ) :=
      Real.logb_le_logb_of_le (by norm_num) (by exact_mod_cast (by omega : 0 < a)) (by exact_mod_cast hab)
    linarith [Real.sqrt_le_sqrt (by linarith : Real.logb 2 (a : ℝ) / 2 ≤ Real.logb 2 (b : ℝ) / 2)]
  have hmono_bNBP : MonotoneOn bNBP {m : Nat | 1 ≤ m} := by
    intro a ha b hb hab; unfold bNBP
    split_ifs with h1 h2
    · exact max_le_max_left 1 (hceil_mono ha hb hab)
    · omega
    · exact Nat.zero_le _
    · exact le_rfl
  have hmono_raw : MonotoneOn bNBPRaw {m : Nat | 1 ≤ m} := by
    intro a ha b hb hab; unfold bNBPRaw
    split_ifs with h1 h2
    · exact hceil_mono ha hb hab
    · omega
    · exact Nat.zero_le _
    · exact le_rfl
  have hstep : ∀ {r s : Nat}, r ≤ 2 ^ (2 * s ^ 2 + 3 * s + 1) → (4 ≤ r → 1 ≤ s) → bNBP r ≤ s := by
    intro r s htm hs1
    unfold bNBP; split_ifs with hr4
    · apply max_le (hs1 hr4)
      have hlt_exp : 2 * s ^ 2 + 3 * s + 1 < 2 * (s + 1) ^ 2 := by nlinarith
      have hr_lt : r < 2 ^ (2 * (s + 1) ^ 2) := lt_of_le_of_lt htm (Nat.pow_lt_pow_right (by decide) hlt_exp)
      have hr_ltR : (r : ℝ) < (2 : ℝ) ^ (2 * (s + 1) ^ 2) := by exact_mod_cast hr_lt
      have hlog : Real.logb 2 (r : ℝ) < (2 * (s + 1) ^ 2 : Nat) := by
        calc Real.logb 2 (r : ℝ) < Real.logb 2 ((2 : ℝ) ^ (2 * (s + 1) ^ 2)) :=
              Real.logb_lt_logb (by norm_num) (by exact_mod_cast (by omega : 0 < r)) hr_ltR
          _ = ((2 * (s + 1) ^ 2 : Nat) : ℝ) := logb_two_pow_nat _
      have hsq : Real.logb 2 (r : ℝ) / 2 < ((s : ℝ) + 1) ^ 2 := by push_cast at hlog; linarith
      have hnn : 0 ≤ Real.logb 2 (r : ℝ) / 2 := by
        have := Real.logb_nonneg (by norm_num : (1 : ℝ) < 2) (by exact_mod_cast (by omega : 1 ≤ r) : (1 : ℝ) ≤ r)
        linarith
      have hsqrt_lt : Real.sqrt (Real.logb 2 (r : ℝ) / 2) < (s : ℝ) + 1 := by
        have h1 : (Real.sqrt (Real.logb 2 (r : ℝ) / 2)) ^ 2 < ((s : ℝ) + 1) ^ 2 := by rwa [Real.sq_sqrt hnn]
        nlinarith [Real.sqrt_nonneg (Real.logb 2 (r : ℝ) / 2)]
      exact Nat.ceil_le.mpr (by linarith)
    · exact Nat.zero_le _
  have hraw_le : ∀ m, bNBPRaw m ≤ bNBP m := fun m => by unfold bNBPRaw bNBP; split_ifs <;> simp
  have hN : IsNeciporukFn nbpMeasure bNBP := ⟨hmono_bNBP, fun f V hV => by
    obtain ⟨P, hPsz, hPcomp⟩ := exists_min_nbp f
    have hblk : ∀ i, bNBP (subfuncCount f (V i)) ≤ (nbpBlockVerts P (V i)).card := fun i =>
      hstep (nbp_block_subfuncCount_le P f hPcomp (V i)).2 fun hr4 => by
        obtain ⟨v, hv, hdep⟩ := exists_dependsOn_of_subfuncCount_ge_three (by omega : 3 ≤ subfuncCount f (V i))
        obtain ⟨u, hu⟩ := exists_var_of_dependsOn_nbp hPcomp hdep
        exact Finset.card_pos.mpr ⟨u, Finset.mem_filter.mpr ⟨Finset.mem_univ u, hu.symm ▸ hv⟩⟩
    exact le_trans (Finset.sum_le_sum fun i _ => hblk i) (le_trans (sum_nbpBlockVerts_le P hV) hPsz)⟩
  have hP : IsNeciporukFn pbpMeasure bNBP := ⟨hmono_bNBP, fun f V hV => by
    obtain ⟨P, hPsz, hPcomp⟩ := exists_min_pbp f
    have hblk : ∀ i, bNBP (subfuncCount f (V i)) ≤ (nbpBlockVerts P (V i)).card := fun i =>
      hstep (pbp_block_subfuncCount_le P f hPcomp (V i)).2 fun hr4 => by
        obtain ⟨v, hv, hdep⟩ := exists_dependsOn_of_subfuncCount_ge_three (by omega : 3 ≤ subfuncCount f (V i))
        obtain ⟨u, hu⟩ := exists_var_of_dependsOn_pbp hPcomp hdep
        exact Finset.card_pos.mpr ⟨u, Finset.mem_filter.mpr ⟨Finset.mem_univ u, hu.symm ▸ hv⟩⟩
    exact le_trans (Finset.sum_le_sum fun i _ => hblk i) (le_trans (sum_nbpBlockVerts_le P hV) hPsz)⟩
  exact ⟨⟨hN, hP⟩,
    ⟨⟨hmono_raw, fun f V hV => le_trans (Finset.sum_le_sum fun i _ => hraw_le _) (hN.2 f V hV)⟩,
     ⟨hmono_raw, fun f V hV => le_trans (Finset.sum_le_sum fun i _ => hraw_le _) (hP.2 f V hV)⟩⟩⟩

/-- **Proposition 6.2 (`prop6_2_ed_isa_nbp_pbp_lb`):**
Explicit `Ω(n^{3/2} / log₂ n)` Nečiporuk lower bounds for both Element Distinctness `ED_n`
(`k ≥ 3`, `n = 2 * k * 2^k`) and Indirect Storage Access `ISA_n` (`n ≥ 64`) under both
`NBP` and acyclic `⊕BP`. -/
theorem prop6_2_ed_isa_nbp_pbp_lb :
    (∀ (k : Nat), 3 ≤ k →
      let n := 2 ^ k * (2 * k)
      (1 / 16 : ℝ) * ((n : ℝ) * Real.sqrt (n : ℝ) / Real.logb 2 (n : ℝ)) ≤
        (neciporukLB nbpMeasure (edBalancedFn k) : ℝ) ∧
      (1 / 16 : ℝ) * ((n : ℝ) * Real.sqrt (n : ℝ) / Real.logb 2 (n : ℝ)) ≤
        (neciporukLB pbpMeasure (edBalancedFn k) : ℝ)) ∧
    (∀ (n : Nat), 64 ≤ n →
      (1 / 1024 : ℝ) * ((n : ℝ) * Real.sqrt (n : ℝ) / Real.logb 2 (n : ℝ)) ≤
        (neciporukLB nbpMeasure (isaFamily n) : ℝ) ∧
      (1 / 1024 : ℝ) * ((n : ℝ) * Real.sqrt (n : ℝ) / Real.logb 2 (n : ℝ)) ≤
        (neciporukLB pbpMeasure (isaFamily n) : ℝ)) := by
  have hbNBP_ge : ∀ m : Nat, 4 ≤ m → Real.sqrt (Real.logb 2 (m : ℝ) / 2) - 1 ≤ (bNBP m : ℝ) := fun m hm => by
    unfold bNBP; simp only [hm, ↓reduceIte]; exact le_trans (Nat.le_ceil _) (by exact_mod_cast le_max_right 1 _)
  constructor
  · intro k hk n
    let N := 2 ^ k
    have hN8 : 8 ≤ N := by change 2 ^ 3 ≤ 2 ^ k; exact Nat.pow_le_pow_right (by decide) hk
    let V : Fin N → Finset (Fin n) := fun j => edBlock N (2 * k) j
    have hV : IsPartition V := by
      refine ⟨fun j => Finset.card_pos.mp (by rw [(lemma2_4_ed_subfuncCount_exact k (by omega) j).1]; omega),
        fun j₁ j₂ hne => Finset.disjoint_left.mpr fun x hx₁ hx₂ => ?_, ?_⟩
      · rcases Finset.mem_image.mp hx₁ with ⟨t₁, _, rfl⟩; rcases Finset.mem_image.mp hx₂ with ⟨t₂, _, heq⟩
        have h1 : (j₁.val * (2 * k) + t₁.val) / (2 * k) = j₁.val := by
          rw [Nat.mul_comm, Nat.mul_add_div (by omega), Nat.div_eq_of_lt t₁.isLt, Nat.add_zero]
        have h2 : (j₂.val * (2 * k) + t₂.val) / (2 * k) = j₂.val := by
          rw [Nat.mul_comm, Nat.mul_add_div (by omega), Nat.div_eq_of_lt t₂.isLt, Nat.add_zero]
        exact hne (Fin.ext (by
          rw [← h1, ← h2]; exact congrArg (· / (2 * k)) (congrArg Fin.val heq.symm)))
      · ext x; simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, iff_true]
        refine ⟨⟨x.val / (2 * k), (Nat.div_lt_iff_lt_mul (by omega)).mpr x.isLt⟩,
          Finset.mem_image.mpr ⟨⟨x.val % (2 * k), Nat.mod_lt _ (by omega)⟩, Finset.mem_univ _, Fin.ext ?_⟩⟩
        change (x.val / (2 * k)) * (2 * k) + x.val % (2 * k) = x.val
        rw [Nat.mul_comm]; exact Nat.div_add_mod x.val (2 * k)
    have hsum_lb : (1 / 16 : ℝ) * ((n : ℝ) * Real.sqrt (n : ℝ) / Real.logb 2 (n : ℝ)) ≤
        ((∑ j : Fin N, bNBP (subfuncCount (edBalancedFn k) (V j)) : Nat) : ℝ) := by
      have hterm : ∀ j : Fin N, Real.sqrt ((N - 1 : Nat) * k / 2 : ℝ) - 1 ≤
          (bNBP (subfuncCount (edBalancedFn k) (V j)) : ℝ) := fun j => by
        have hpow : 2 ^ (k * (N - 1)) ≤ subfuncCount (edBalancedFn k) (V j) := by
          simpa [N, ← pow_mul] using (lemma2_4_ed_subfuncCount_exact k (by omega) j).2.2
        have hge4 : 4 ≤ subfuncCount (edBalancedFn k) (V j) := by
          have hkN : 2 ≤ k * (N - 1) := by
            have h7 : 7 ≤ N - 1 := by omega
            nlinarith
          have := Nat.pow_le_pow_right (by decide : 1 ≤ 2) hkN; omega
        have hlog : ((N - 1 : Nat) : ℝ) * (k : ℝ) ≤ Real.logb 2 ((subfuncCount (edBalancedFn k) (V j) : Nat) : ℝ) := by
          have := logb_ge_of_pow_le (k := k * (N - 1))
            (x := ((subfuncCount (edBalancedFn k) (V j) : Nat) : ℝ)) (by exact_mod_cast hpow)
          push_cast at this; linarith
        exact le_trans (by linarith [Real.sqrt_le_sqrt (by linarith : ((N - 1 : Nat) * k / 2 : ℝ) ≤
          Real.logb 2 ((subfuncCount (edBalancedFn k) (V j) : Nat) : ℝ) / 2)]) (hbNBP_ge _ hge4)
      have hn_eq : (n : ℝ) = 2 * (k : ℝ) * (N : ℝ) := by dsimp [n, N]; push_cast; ring
      have hk_ge3 : (3 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
      have hN_ge8 : (8 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN8
      have h2k_le_n : 2 ^ k ≤ n := by change N ≤ N * (2 * k); exact Nat.le_mul_of_pos_right N (by omega)
      have hlogn_ge : (k : ℝ) ≤ Real.logb 2 (n : ℝ) := logb_ge_of_pow_le (k := k) (by exact_mod_cast h2k_le_n)
      have hlogn_pos : (0 : ℝ) < Real.logb 2 (n : ℝ) := by linarith
      have harg_ge : (n : ℝ) / 8 ≤ ((N - 1 : Nat) : ℝ) * (k : ℝ) / 2 := by
        rw [Nat.cast_sub (by omega : 1 ≤ N), Nat.cast_one, hn_eq]; nlinarith
      have h1_le_half : (2 : ℝ) ≤ Real.sqrt ((n : ℝ) / 8) := by
        rw [Real.le_sqrt (by norm_num) (by positivity), hn_eq]; nlinarith
      have hdiff_ge : Real.sqrt (n : ℝ) / 8 ≤ Real.sqrt (((N - 1 : Nat) : ℝ) * (k : ℝ) / 2) - 1 := by
        have h8 : Real.sqrt (n : ℝ) / 4 ≤ Real.sqrt ((n : ℝ) / 8) := by
          have hsq2 : (Real.sqrt (n : ℝ) / 4) ^ 2 ≤ (Real.sqrt ((n : ℝ) / 8)) ^ 2 := by
            rw [div_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]; norm_num; linarith
          nlinarith [Real.sqrt_nonneg (n : ℝ), Real.sqrt_nonneg ((n : ℝ) / 8)]
        linarith [Real.sqrt_le_sqrt harg_ge]
      have hN_ge_nlog : (n : ℝ) / (2 * Real.logb 2 (n : ℝ)) ≤ (N : ℝ) := by
        rw [div_le_iff₀ (by linarith)]
        calc (n : ℝ) = 2 * (k : ℝ) * (N : ℝ) := hn_eq
          _ ≤ (N : ℝ) * (2 * Real.logb 2 (n : ℝ)) := by nlinarith
      rw [Nat.cast_sum]
      calc (1 / 16 : ℝ) * ((n : ℝ) * Real.sqrt (n : ℝ) / Real.logb 2 (n : ℝ))
          = ((n : ℝ) / (2 * Real.logb 2 (n : ℝ))) * (Real.sqrt (n : ℝ) / 8) := by ring
        _ ≤ (N : ℝ) * (Real.sqrt (((N - 1 : Nat) : ℝ) * (k : ℝ) / 2) - 1) :=
            mul_le_mul hN_ge_nlog hdiff_ge (by positivity) (by positivity)
        _ = ∑ _j : Fin N, (Real.sqrt (((N - 1 : Nat) : ℝ) * (k : ℝ) / 2) - 1) := by
            simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        _ ≤ ∑ j : Fin N, (bNBP (subfuncCount (edBalancedFn k) (V j)) : ℝ) := Finset.sum_le_sum fun j _ => hterm j
    exact ⟨le_trans hsum_lb (by exact_mod_cast sum_le_neciporukLB prop6_1_bNBP_isNeciporukFn.1.1 hV),
      le_trans hsum_lb (by exact_mod_cast sum_le_neciporukLB prop6_1_bNBP_isNeciporukFn.1.2 hV)⟩
  · intro n hn64
    obtain ⟨p, q, V, _, _, h16q, _, hreal_q, hreal_p, hne, hpw, hcov, hsf⟩ :=
      lemma2_6_isaFamily_partition (by omega : 5 ≤ n)
    have hV : IsPartition V := ⟨hne, hpw, hcov⟩
    have h2q4 : 4 ≤ 2 ^ q := by have := Nat.pow_le_pow_right (by decide : 1 ≤ 2) (by omega : 2 ≤ q); omega
    have hsum_lb : (1 / 1024 : ℝ) * ((n : ℝ) * Real.sqrt (n : ℝ) / Real.logb 2 (n : ℝ)) ≤
        ((∑ i : Fin (p + 1), bNBP (subfuncCount (isaFamily n) (V i)) : Nat) : ℝ) := by
      have hq_ge : Real.sqrt (n : ℝ) / 32 ≤ Real.sqrt ((q : ℝ) / 2) - 1 := by
        have hn64R : (64 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn64
        have hsq8 : (8 : ℝ) ≤ Real.sqrt (n : ℝ) := by
          rw [Real.le_sqrt (by norm_num) (by linarith)]; linarith
        have hsq_le : (1 + Real.sqrt (n : ℝ) / 32) ^ 2 ≤ (n : ℝ) / 32 := by
          have hsqn : Real.sqrt (n : ℝ) ^ 2 = (n : ℝ) := Real.sq_sqrt (by linarith)
          nlinarith
        have h1 : 1 + Real.sqrt (n : ℝ) / 32 ≤ Real.sqrt ((n : ℝ) / 32) := by
          rw [Real.le_sqrt (by positivity) (by positivity)]; exact hsq_le
        linarith [Real.sqrt_le_sqrt (by linarith : (n : ℝ) / 32 ≤ (q : ℝ) / 2)]
      rw [Fin.sum_univ_castSucc, Nat.cast_add, Nat.cast_sum]
      calc (1 / 1024 : ℝ) * ((n : ℝ) * Real.sqrt (n : ℝ) / Real.logb 2 (n : ℝ))
          = ((n : ℝ) / (32 * Real.logb 2 (n : ℝ))) * (Real.sqrt (n : ℝ) / 32) := by ring
        _ ≤ (p : ℝ) * (Real.sqrt ((q : ℝ) / 2) - 1) := mul_le_mul hreal_p hq_ge (by positivity) (Nat.cast_nonneg p)
        _ = ∑ _i : Fin p, (Real.sqrt ((q : ℝ) / 2) - 1) := by
            simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        _ ≤ ∑ i : Fin p, (bNBP (subfuncCount (isaFamily n) (V (Fin.castSucc i))) : ℝ) := Finset.sum_le_sum fun i _ => by
            rw [hsf i]; have h1 := hbNBP_ge (2 ^ q) h2q4
            have hlog : Real.logb 2 ((2 ^ q : Nat) : ℝ) = (q : ℝ) := by push_cast; exact logb_two_pow_nat q
            rwa [hlog] at h1
        _ ≤ _ := le_add_of_nonneg_right (Nat.cast_nonneg _)
    exact ⟨le_trans hsum_lb (by exact_mod_cast sum_le_neciporukLB prop6_1_bNBP_isNeciporukFn.1.1 hV),
      le_trans hsum_lb (by exact_mod_cast sum_le_neciporukLB prop6_1_bNBP_isNeciporukFn.1.2 hV)⟩

/-- **Repaired Proposition 6.3 (`prop6_3_nbp_pbp_neciporuk_fn_optimal`, `[BGMS16-E3]`):**
For every `b ∈ N^{NBP} ∪ N^{⊕BP}`:
1. `(b m : ℝ) ≤ 8 * √2 * √(log₂ m)` for all `m ≥ 4`;
2. `(b m : ℝ) ≤ 32 * (bNBP m : ℝ)` for all `m ≥ 4` (repaired for `m = 4`);
3. `(b m : ℝ) ≤ 32 * (bNBPRaw m : ℝ)` for all `m ≥ 5` (recovering raw `bNBPRaw` above the `m = 4`
   defect witnessed by `bgms16_e3_bNBPRaw_refutation_at_4`). -/
theorem prop6_3_nbp_pbp_neciporuk_fn_optimal {b : Nat → Nat}
    (hb : IsNeciporukFn nbpMeasure b ∨ IsNeciporukFn pbpMeasure b) :
    (∀ m : Nat, 4 ≤ m → (b m : ℝ) ≤ 8 * Real.sqrt 2 * Real.sqrt (Real.logb 2 (m : ℝ))) ∧
    (∀ m : Nat, 4 ≤ m → (b m : ℝ) ≤ 32 * (bNBP m : ℝ)) ∧
    (∀ m : Nat, 5 ≤ m → (b m : ℝ) ≤ 32 * (bNBPRaw m : ℝ)) := by
  let g (x : ℝ) : ℝ := 4 * (2 : ℝ) ^ ((3 / 2 : ℝ) * x)
  have hg_mono : MonotoneOn g (Set.Ici (1 : ℝ)) := fun x _ y _ hxy =>
    mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)) (by norm_num)
  have hg_dbl : ∀ k : Nat, 1 ≤ k → g ((k + 1 : Nat) : ℝ) ≤ (2 * Real.sqrt 2) * g (k : ℝ) := fun k _ => by
    dsimp only [g]
    have h1 : (2 : ℝ) ^ ((3 / 2 : ℝ) * ((k + 1 : Nat) : ℝ)) =
        (2 : ℝ) ^ ((3 / 2 : ℝ) * (k : ℝ)) * (2 * Real.sqrt 2) := by
      rw [show (3 / 2 : ℝ) * ((k + 1 : Nat) : ℝ) = (3 / 2 : ℝ) * (k : ℝ) + (1 + 1 / 2) by push_cast; ring,
        Real.rpow_add (by norm_num), Real.rpow_add (by norm_num), Real.rpow_one, ← Real.sqrt_eq_rpow]
    rw [h1]; linarith
  have hpart1 : ∀ m : Nat, 4 ≤ m → (b m : ℝ) ≤ 8 * Real.sqrt 2 * Real.sqrt (Real.logb 2 (m : ℝ)) := by
    intro m hm
    have hg_isa : ∀ (M : ComplexityMeasure), (M = nbpMeasure ∨ M = pbpMeasure) →
        ∀ k : Nat, 1 ≤ k → (M.cost (isaFn k k) : ℝ) ≤ g (k : ℝ) := fun M hM k hk => by
      have hle : (M.cost (isaFn k k) : ℝ) ≤ 3 * (2 : ℝ) ^ ((k : ℝ) + (k : ℝ) / 2) + (2 : ℝ) ^ k := by
        rcases hM with rfl | rfl; exact (thm5_1_isa_nbp_pbp k k hk hk).1; exact (thm5_1_isa_nbp_pbp k k hk hk).2.1
      have h2k : (2 : ℝ) ^ k ≤ (2 : ℝ) ^ ((3 / 2 : ℝ) * (k : ℝ)) :=
        Real.rpow_natCast 2 k ▸ Real.rpow_le_rpow_of_exponent_le (by norm_num)
          (by linarith [Nat.cast_nonneg (α := ℝ) k])
      rw [show (k : ℝ) + (k : ℝ) / 2 = (3 / 2 : ℝ) * (k : ℝ) by ring] at hle; dsimp only [g]; linarith
    have h41 : (b m : ℝ) ≤ (2 * Real.sqrt 2) * g (Real.logb 2 (Real.logb 2 (m : ℝ))) / Real.logb 2 (m : ℝ) := by
      rcases hb with hN | hP
      · exact lemma4_1_neciporuk_fn_ub nbpMeasure g (2 * Real.sqrt 2) (by positivity)
          hg_mono (hg_isa nbpMeasure (Or.inl rfl)) hg_dbl hN hm
      · exact lemma4_1_neciporuk_fn_ub pbpMeasure g (2 * Real.sqrt 2) (by positivity)
          hg_mono (hg_isa pbpMeasure (Or.inr rfl)) hg_dbl hP hm
    have hlogm_pos : (0 : ℝ) < Real.logb 2 (m : ℝ) := by
      linarith [logb_ge_of_rpow_le (k := 2) (by norm_num; exact_mod_cast hm : (2 : ℝ) ^ (2 : ℝ) ≤ (m : ℝ))]
    have hsimp : (2 * Real.sqrt 2) * g (Real.logb 2 (Real.logb 2 (m : ℝ))) / Real.logb 2 (m : ℝ) =
        8 * Real.sqrt 2 * Real.sqrt (Real.logb 2 (m : ℝ)) := by
      dsimp only [g]
      rw [mul_comm (3 / 2 : ℝ), Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2),
        Real.rpow_logb (by norm_num) (by norm_num) hlogm_pos,
        show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num, Real.rpow_add hlogm_pos, Real.rpow_one, ← Real.sqrt_eq_rpow]
      field_simp [ne_of_gt hlogm_pos]; ring
    rwa [hsimp] at h41
  have hpart2 : ∀ m : Nat, 4 ≤ m → (b m : ℝ) ≤ 32 * (bNBP m : ℝ) := by
    intro m hm
    have h1 := hpart1 m hm
    have hlogm_nn : 0 ≤ Real.logb 2 (m : ℝ) := Real.logb_nonneg (by norm_num) (by exact_mod_cast (by omega : 1 ≤ m))
    have hdiv : Real.sqrt (Real.logb 2 (m : ℝ) / 2) = Real.sqrt (Real.logb 2 (m : ℝ)) / Real.sqrt 2 :=
      Real.sqrt_div hlogm_nn 2
    have hsq2 : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
    by_cases hsm : Real.sqrt (Real.logb 2 (m : ℝ) / 2) ≤ 2
    · rw [hdiv, div_le_iff₀ (by positivity)] at hsm
      have h1_le : (1 : ℝ) ≤ (bNBP m : ℝ) := by unfold bNBP; simp only [hm, ↓reduceIte]; exact_mod_cast le_max_left 1 _
      nlinarith [Real.sqrt_nonneg 2]
    · push Not at hsm
      have hceil : Real.sqrt (Real.logb 2 (m : ℝ) / 2) - 1 ≤ (bNBP m : ℝ) := by
        unfold bNBP; simp only [hm, ↓reduceIte]; exact le_trans (Nat.le_ceil _) (by exact_mod_cast le_max_right 1 _)
      have h32 : 8 * Real.sqrt 2 * Real.sqrt (Real.logb 2 (m : ℝ)) =
          32 * (Real.sqrt (Real.logb 2 (m : ℝ)) / (2 * Real.sqrt 2)) := by
        field_simp [ne_of_gt (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 2))]
        rw [Real.sq_sqrt (by norm_num)]; ring
      have : Real.sqrt (Real.logb 2 (m : ℝ) / 2) / 2 = Real.sqrt (Real.logb 2 (m : ℝ)) / (2 * Real.sqrt 2) := by
        rw [hdiv, div_div, mul_comm]
      nlinarith
  have hpart3 : ∀ m : Nat, 5 ≤ m → (b m : ℝ) ≤ 32 * (bNBPRaw m : ℝ) := fun m hm5 => by
    have hlog5 : (2 : ℝ) < Real.logb 2 (m : ℝ) := by
      calc (2 : ℝ) = Real.logb 2 ((2 : ℝ) ^ (2 : ℝ)) := (logb_two_rpow 2).symm
        _ < Real.logb 2 (m : ℝ) := Real.logb_lt_logb (by norm_num) (by positivity)
            (by norm_num; exact_mod_cast (by omega : 4 < m))
    have hgt1 : (1 : ℝ) < Real.sqrt (Real.logb 2 (m : ℝ) / 2) := by rw [Real.lt_sqrt (by norm_num)]; linarith
    have hceil1 : 1 ≤ Nat.ceil (Real.sqrt (Real.logb 2 (m : ℝ) / 2) - 1) :=
      Nat.one_le_iff_ne_zero.mpr fun h0 => by linarith [Nat.ceil_eq_zero.mp h0]
    have heq : bNBP m = bNBPRaw m := by
      unfold bNBP bNBPRaw; simp only [show 4 ≤ m by omega, ↓reduceIte, max_eq_right hceil1]
    exact heq ▸ hpart2 m (by omega)
  exact ⟨hpart1, hpart2, hpart3⟩

/-- **Repaired Theorem 6.4 (`thm6_4_nbp_pbp_neciporuk_barrier`, `[BGMS16-E2]`):**
Using the repaired threshold `x₀ = 2^{16}` (`log₂ x₀ = 16`, justified by `logb_le_sqrt_of_ge16`
and `bgms16_e2_thm6_4_x0_refutations`), for **every** `n ≥ 16` and **every** `f : BoolFn n`:
`N^{NBP}(f), N^{⊕BP}(f) ≤ 64 * √2 * (n * √n / log₂ n)`. -/
theorem thm6_4_nbp_pbp_neciporuk_barrier {n : Nat} (hn : 16 ≤ n) (f : BoolFn n) :
    (neciporukLB nbpMeasure f : ℝ) ≤ 64 * Real.sqrt 2 * ((n : ℝ) * Real.sqrt (n : ℝ) / Real.logb 2 (n : ℝ)) ∧
    (neciporukLB pbpMeasure f : ℝ) ≤ 64 * Real.sqrt 2 * ((n : ℝ) * Real.sqrt (n : ℝ) / Real.logb 2 (n : ℝ)) := by
  let h (x : ℝ) : ℝ := Real.sqrt (Real.logb 2 x)
  let x₀ : ℝ := (2 : ℝ) ^ (16 : Nat)
  have hlog_x0 : Real.logb 2 x₀ = 16 := by dsimp [x₀]; rw [logb_two_pow_nat]; norm_num
  have hh_mono : MonotoneOn h (Set.Ici x₀) := fun a ha b _ hab =>
    Real.sqrt_le_sqrt (Real.logb_le_logb_of_le (by norm_num) (lt_of_lt_of_le (by norm_num [x₀]) ha) hab)
  have hh_log : ∀ x : ℝ, Real.logb 2 x₀ ≤ x → Real.logb 2 x ≤ h ((2 : ℝ) ^ x) := fun x hx => by
    rw [hlog_x0] at hx; dsimp only [h]; rw [logb_two_rpow]; exact logb_le_sqrt_of_ge16 hx
  have hh_super : ∀ v v' : Nat, 1 ≤ v → 1 ≤ v' →
      x₀ ≤ (2 : ℝ) ^ (2 ^ v) → x₀ ≤ (2 : ℝ) ^ (2 ^ v') →
      h ((2 : ℝ) ^ (2 ^ v)) + h ((2 : ℝ) ^ (2 ^ v')) ≤ h ((2 : ℝ) ^ (2 ^ (v + v'))) := by
    intro v v' _ _ hv hv'
    have h2ge : ∀ w : Nat, x₀ ≤ (2 : ℝ) ^ (2 ^ w) → (2 : ℝ) ≤ (2 : ℝ) ^ ((w : ℝ) / 2) := fun w hw => by
      have hw' : (2 ^ 16 : Nat) ≤ 2 ^ (2 ^ w) := by dsimp only [x₀] at hw; exact_mod_cast hw
      have h16 : 16 ≤ 2 ^ w := (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp hw'
      have hw4 : 4 ≤ w := by by_contra hlt; have := Nat.pow_le_pow_right (by decide : 1 ≤ 2) (by omega : w ≤ 3); omega
      have h1 : (1 : ℝ) ≤ (w : ℝ) / 2 := by
        have hwR : (4 : ℝ) ≤ (w : ℝ) := by exact_mod_cast hw4
        linarith
      simpa using Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) h1
    have heval : ∀ w : Nat, h ((2 : ℝ) ^ (2 ^ w)) = (2 : ℝ) ^ ((w : ℝ) / 2) := fun w => by
      dsimp only [h]; rw [logb_two_pow_nat, Real.sqrt_eq_rpow, Nat.cast_pow, Nat.cast_ofNat, ← Real.rpow_natCast,
        ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]; ring_nf
    rw [heval v, heval v', heval (v + v')]
    have hprod : (2 : ℝ) ^ ((v : ℝ) / 2) * (2 : ℝ) ^ ((v' : ℝ) / 2) = (2 : ℝ) ^ (((v + v' : Nat) : ℝ) / 2) := by
      rw [← Real.rpow_add (by norm_num)]; congr 1; push_cast; ring
    nlinarith [h2ge v hv, h2ge v' hv']
  have hfl : h ((Nat.floor x₀ : Nat) : ℝ) = 4 := by
    have hfeq : Nat.floor x₀ = 2 ^ 16 := by dsimp [x₀]; exact_mod_cast Nat.floor_natCast (2 ^ 16)
    rw [hfeq]; dsimp only [h]; rw [Nat.cast_pow, Nat.cast_ofNat, logb_two_pow_nat]; norm_num
  have h2n : h ((2 : ℝ) ^ n) = Real.sqrt (n : ℝ) := by dsimp only [h]; rw [logb_two_pow_nat]
  have hboth : ∀ (M : ComplexityMeasure), (∀ b, IsNeciporukFn M b → ∀ m, 4 ≤ m → (b m : ℝ) ≤ 8 * Real.sqrt 2 * h m) →
      (neciporukLB M f : ℝ) ≤ 64 * Real.sqrt 2 * ((n : ℝ) * Real.sqrt (n : ℝ) / Real.logb 2 (n : ℝ)) := fun M hopt => by
    have h42 := lemma4_2_neciporuk_lb_meta_barrier M h x₀ (8 * Real.sqrt 2) (by norm_num [x₀]) (by positivity)
      (fun _ _ => Real.sqrt_nonneg _) hh_mono hh_log hh_super hopt (by rw [hlog_x0]; exact_mod_cast hn) f
    rw [hfl, h2n] at h42
    have hrew : 8 * Real.sqrt 2 * (4 + 4) * ((n : ℝ) / Real.logb 2 (n : ℝ)) * Real.sqrt (n : ℝ) =
        64 * Real.sqrt 2 * ((n : ℝ) * Real.sqrt (n : ℝ) / Real.logb 2 (n : ℝ)) := by ring
    linarith
  exact ⟨hboth nbpMeasure fun b hb m hm => (prop6_3_nbp_pbp_neciporuk_fn_optimal (Or.inl hb)).1 m hm,
    hboth pbpMeasure fun b hb m hm => (prop6_3_nbp_pbp_neciporuk_fn_optimal (Or.inr hb)).1 m hm⟩

/-! ## Section 2: Section 7 — `δ-LNBP` & Deterministic `BP` (`[BGMS16-E6]`) -/

/-- Set of non-sink vertices of a deterministic `BoolBP m` querying a variable in block `V`. -/
def bpBlockVerts {m : Nat} (B : BoolBP m) (V : Finset (Fin m)) : Finset (Fin B.size) :=
  Finset.univ.filter fun u => B.isSink u = false ∧ B.var u ∈ V

/-- Sum of `bpBlockVerts` cardinalities across disjoint blocks is at most `nonSinkCount B`. -/
theorem sum_bpBlockVerts_le {m p : Nat} (B : BoolBP m) {V : Fin p → Finset (Fin m)}
    (hdisj : Pairwise fun i j => Disjoint (V i) (V j)) :
    ∑ i : Fin p, (bpBlockVerts B (V i)).card ≤ nonSinkCount B := by
  have hpw : ∀ i ∈ (Finset.univ : Finset (Fin p)), ∀ j ∈ (Finset.univ : Finset (Fin p)),
      i ≠ j → Disjoint (bpBlockVerts B (V i)) (bpBlockVerts B (V j)) := by
    intro i _ j _ hij; rw [Finset.disjoint_left]; intro u h1 h2
    exact Finset.disjoint_left.mp (hdisj hij) (Finset.mem_filter.mp h1).2.2 (Finset.mem_filter.mp h2).2.2
  rw [← Finset.card_biUnion hpw]
  apply Finset.card_le_card; intro u hu
  rcases Finset.mem_biUnion.mp hu with ⟨i, _, hi⟩
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ u, (Finset.mem_filter.mp hi).2.1⟩

private theorem stepFrom_add {m S : Nat} (isSink : Fin S → Bool) (var : Fin S → Fin m)
    (next : Fin S → Bool → Fin S) (x : Fin m → Bool) (st : Fin S) (a b : Nat) :
    stepFrom isSink var next x st (a + b) =
      stepFrom isSink var next x (stepFrom isSink var next x st a) b := by
  induction b with
  | zero => rfl
  | succ b ih => rw [Nat.add_succ, stepFrom, ih]; rfl

private theorem stepFrom_sink_eq {m S : Nat} (isSink : Fin S → Bool) (var : Fin S → Fin m)
    (next : Fin S → Bool → Fin S) (x : Fin m → Bool) {st : Fin S}
    (hs : isSink st = true) (t : Nat) :
    stepFrom isSink var next x st t = st := by
  induction t with
  | zero => rfl
  | succ t ih => simp [stepFrom, ih, hs]

private theorem stepFrom_one {m S : Nat} (isSink : Fin S → Bool) (var : Fin S → Fin m)
    (next : Fin S → Bool → Fin S) (x : Fin m → Bool) (st : Fin S) :
    stepFrom isSink var next x st 1 = if isSink st then st else next st (x (var st)) := rfl

private theorem stepFrom_cycle_no_sink {m S : Nat} (isSink : Fin S → Bool) (var : Fin S → Fin m)
    (next : Fin S → Bool → Fin S) (x : Fin m → Bool) {w : Fin S} {p : Nat}
    (hp : 0 < p) (hns : isSink w = false)
    (hcyc : stepFrom isSink var next x w p = w) :
    ∀ t : Nat, isSink (stepFrom isSink var next x w t) = false := by
  have hmod : ∀ q r : Nat, stepFrom isSink var next x w (q * p + r) = stepFrom isSink var next x w r := by
    intro q; induction q with
    | zero => intro r; simp
    | succ q ih =>
      intro r
      have heq : (q + 1) * p + r = p + (q * p + r) := by ring
      rw [heq, stepFrom_add, hcyc, ih]
  intro t
  have hrem : stepFrom isSink var next x w t = stepFrom isSink var next x w (t % p) := by
    conv_lhs => rw [← Nat.div_add_mod t p, Nat.mul_comm]
    exact hmod (t / p) (t % p)
  rw [hrem]
  by_contra hsink
  have hst : isSink (stepFrom isSink var next x w (t % p)) = true := by
    cases h : isSink (stepFrom isSink var next x w (t % p)) <;> simp_all
  have hlt : t % p < p := Nat.mod_lt t hp
  have hp_eq : p = t % p + (p - t % p) := by omega
  have hreach : stepFrom isSink var next x w p = stepFrom isSink var next x w (t % p) := by
    conv_lhs => rw [hp_eq]
    rw [stepFrom_add, stepFrom_sink_eq isSink var next x hst]
  rw [hcyc] at hreach
  rw [hreach, hst] at hns
  exact Bool.noConfusion hns

/-- Every variable `i` on which `f` depends must label at least one non-sink vertex of any
deterministic `BoolBP (n + δ)` computing `f` as a `δ-LNBP`. -/
theorem exists_var_of_dependsOn_lnbp {n δ : Nat} {B : BoolBP (n + δ)} {f : BoolFn n}
    (hB : ComputesLNBP B f) {i : Fin n} (hdep : DependsOn f i) :
    ∃ u : Fin B.size, B.isSink u = false ∧ B.var u = Fin.castAdd δ i := by
  by_contra hnone; push Not at hnone
  rcases hdep with ⟨x, hne⟩
  let x' := Function.update x i (!x i)
  have hstep_eq : ∀ (b : Fin δ → Bool) (t : Nat) (st : Fin B.size),
      stepFrom B.isSink B.var B.next (appendVec x b) st t =
      stepFrom B.isSink B.var B.next (appendVec x' b) st t := by
    intro b t; induction t with
    | zero => intro _; rfl
    | succ t ih =>
      intro st; simp only [stepFrom, ih st]
      let cur := stepFrom B.isSink B.var B.next (appendVec x' b) st t
      cases hsk : B.isSink cur
      · simp only [Bool.false_eq_true, ↓reduceIte]
        have hne_v : B.var cur ≠ Fin.castAdd δ i := hnone cur hsk
        have hbit : appendVec x b (B.var cur) = appendVec x' b (B.var cur) := by
          unfold appendVec
          split_ifs with hlt
          · have hne_i : (⟨(B.var cur).val, hlt⟩ : Fin n) ≠ i := fun h =>
              hne_v (Fin.ext (show (B.var cur).val = i.val from congrArg Fin.val h))
            simp [x', Function.update_of_ne hne_i]
          · rfl
        rw [hbit]
      · simp
  have heq : existentialProj B.eval x = existentialProj B.eval x' := by
    unfold existentialProj
    congr 1; apply propext
    have hBeq : ∀ b, B.eval (appendVec x b) = B.eval (appendVec x' b) := fun b => by
      unfold BoolBP.eval BoolBP.stateAt; rw [hstep_eq b B.length B.start]
    simp [hBeq]
  rw [hB x, hB x'] at heq
  exact hne heq

private def bpOutTrace {m : Nat} (B : BoolBP m) (V : Finset (Fin m)) (ρ : Fin m → Bool) :
    Nat → Fin B.size → Fin B.size
  | 0, st => st
  | k + 1, st =>
      if B.isSink st || decide (B.var st ∈ V) then st
      else bpOutTrace B V ρ k (B.next st (ρ (B.var st)))

private def bpRedStep {m s : Nat} (B : BoolBP m) (uOf : Fin s → Fin B.size)
    (nextR : (j : Fin s) → Bool → {w : Fin s ⊕ Bool // w ≠ .inl j})
    (y : Fin m → Bool) : Nat → Fin s ⊕ Bool → Bool
  | _, .inr b => b
  | 0, .inl _ => false
  | k + 1, .inl j => bpRedStep B uOf nextR y k (nextR j (y (B.var (uOf j)))).val

/-- **Exact Deterministic `BoolBP` Block Subfunction Bound (`boolBP_subfuncCount_le`, BGMS '16 §7):**
For any live `B : Ajtai05BooleanBPCore.BoolBP m` and any variable block `V ⊆ Fin m`, letting
`s := (bpBlockVerts B V).card`, `subfuncCount B.eval V ≤ (s + 2) * (s + 1) ^ (2 * s)`. -/
theorem boolBP_subfuncCount_le {m : Nat} (B : BoolBP m) (V : Finset (Fin m)) :
    let s := (bpBlockVerts B V).card
    subfuncCount B.eval V ≤ (s + 2) * (s + 1) ^ (2 * s) := by
  classical
  intro s
  let U := bpBlockVerts B V
  let eU : Fin s ≃ U := U.equivFin.symm
  let uOf (j : Fin s) : Fin B.size := (eU j).val
  let stop (ρ : Fin m → Bool) (st : Fin B.size) : Fin B.size := bpOutTrace B V ρ B.length st
  let classify (ρ : Fin m → Bool) (st : Fin B.size) : Fin s ⊕ Bool :=
    let w := stop ρ st
    if B.isSink w = true then .inr (B.out w)
    else if hw : w ∈ U then .inl (eU.symm ⟨w, hw⟩)
    else .inr false
  let RedBP := (Fin s ⊕ Bool) × ((j : Fin s) → Bool → {w : Fin s ⊕ Bool // w ≠ .inl j})
  let mkRed (ρ : Fin m → Bool) : RedBP :=
    (classify ρ B.start, fun j a =>
      let r := classify ρ (B.next (uOf j) a)
      if h : r = .inl j then ⟨.inr false, by intro hc; cases hc⟩ else ⟨r, h⟩)
  let redEval (R : RedBP) (y : Fin m → Bool) : Bool := bpRedStep B uOf R.2 y B.length R.1
  have hout_match : ∀ (ρ y : Fin m → Bool) (t k : Nat) (st : Fin B.size),
      t ≤ k → B.isSink (stepFrom B.isSink B.var B.next (restrictInput V ρ y) st t) = true →
      ∃ d ≤ t, bpOutTrace B V ρ k st = stepFrom B.isSink B.var B.next (restrictInput V ρ y) st d ∧
        (B.isSink (bpOutTrace B V ρ k st) = true ∨ bpOutTrace B V ρ k st ∈ U) := by
    intro ρ y t; induction t with
    | zero =>
      intro k st _ hsk
      have hstS : B.isSink st = true := hsk
      have hot : bpOutTrace B V ρ k st = st := by cases k with | zero => rfl | succ k' => simp [bpOutTrace, hstS]
      exact ⟨0, le_rfl, hot, Or.inl (by rwa [hot])⟩
    | succ t ih =>
      intro k st htk hsk
      obtain ⟨k', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
      by_cases hstS : B.isSink st = true
      · exact ⟨0, Nat.zero_le _, by simp [bpOutTrace, hstS, stepFrom], Or.inl (by simp [bpOutTrace, hstS])⟩
      · have hstF : B.isSink st = false := by cases h : B.isSink st <;> simp_all
        by_cases hstV : B.var st ∈ V
        · have hstU : st ∈ U := Finset.mem_filter.mpr ⟨Finset.mem_univ st, hstF, hstV⟩
          exact ⟨0, Nat.zero_le _, by simp [bpOutTrace, hstV, stepFrom],
            Or.inr (by simpa [bpOutTrace, hstV] using hstU)⟩
        · have hstep1 : stepFrom B.isSink B.var B.next (restrictInput V ρ y) st (t + 1) =
              stepFrom B.isSink B.var B.next (restrictInput V ρ y) (B.next st (ρ (B.var st))) t := by
            rw [show t + 1 = 1 + t by omega, stepFrom_add, stepFrom_one]; simp [hstF, restrictInput, hstV]
          rw [hstep1] at hsk
          obtain ⟨d, hd, htr, hstop⟩ := ih k' (B.next st (ρ (B.var st))) (by omega) hsk
          have hot : bpOutTrace B V ρ (k' + 1) st = bpOutTrace B V ρ k' (B.next st (ρ (B.var st))) := by
            simp [bpOutTrace, hstF, hstV]
          refine ⟨d + 1, by omega, ?_, by rwa [hot]⟩
          rw [hot, htr, show d + 1 = 1 + d by omega, stepFrom_add, stepFrom_one]; simp [hstF, restrictInput, hstV]
  have hsim : ∀ (ρ y : Fin m → Bool) (t : Nat), t ≤ B.length →
      ∀ (st : Fin B.size), B.isSink (stepFrom B.isSink B.var B.next (restrictInput V ρ y) st t) = true →
      bpRedStep B uOf (mkRed ρ).2 y t (classify ρ st) =
        B.out (stepFrom B.isSink B.var B.next (restrictInput V ρ y) st t) := by
    intro ρ y t; induction t using Nat.strongRecOn with
    | ind t ih =>
      intro htle st hsk
      let x := restrictInput V ρ y
      obtain ⟨d, hd, htr, hstop⟩ := hout_match ρ y t B.length st htle hsk
      let w := stop ρ st
      have ht_split : stepFrom B.isSink B.var B.next x st t = stepFrom B.isSink B.var B.next x w (t - d) := by
        conv_lhs => rw [show t = d + (t - d) by omega, stepFrom_add]
        dsimp only [w, stop]; rw [htr]
      by_cases hwS : B.isSink w = true
      · have hcls : classify ρ st = .inr (B.out w) := by simp [classify, w, hwS]
        rw [hcls, ht_split, stepFrom_sink_eq B.isSink B.var B.next x hwS (t - d)]
        cases t <;> rfl
      · have hwU : w ∈ U := hstop.resolve_left hwS
        have hwF : B.isSink w = false := (Finset.mem_filter.mp hwU).2.1
        have hwV : B.var w ∈ V := (Finset.mem_filter.mp hwU).2.2
        let j : Fin s := eU.symm ⟨w, hwU⟩
        have hjw : uOf j = w := congrArg Subtype.val (eU.apply_symm_apply ⟨w, hwU⟩)
        have hcls : classify ρ st = .inl j := by simp [classify, w, hwS, hwU, j]
        have htd_pos : 1 ≤ t - d := by
          by_contra h0; rw [ht_split, show t - d = 0 by omega] at hsk; simp [stepFrom, hwF] at hsk
        obtain ⟨t', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : t ≠ 0)
        let st' := B.next w (x (B.var w))
        have hstep_w : stepFrom B.isSink B.var B.next x w (t' + 1 - d) =
            stepFrom B.isSink B.var B.next x st' (t' - d) := by
          rw [show t' + 1 - d = 1 + (t' - d) by omega, stepFrom_add, stepFrom_one]; simp [hwF, st']
        have hsk' : B.isSink (stepFrom B.isSink B.var B.next x st' (t' - d)) = true := by
          rwa [ht_split, hstep_w] at hsk
        have hsk'_t' : B.isSink (stepFrom B.isSink B.var B.next x st' t') = true := by
          rw [show t' = (t' - d) + d by omega, stepFrom_add, stepFrom_sink_eq B.isSink B.var B.next x hsk']
          exact hsk'
        have hnot_self : classify ρ st' ≠ .inl j := by
          intro hself
          obtain ⟨d', _, htr', _⟩ := hout_match ρ y (t' - d) B.length st' (by omega) hsk'
          have hw'_eq : stop ρ st' = w := by
            dsimp only [classify] at hself
            by_cases h1 : B.isSink (stop ρ st') = true
            · simp only [h1, ↓reduceIte] at hself; cases hself
            · by_cases h2 : stop ρ st' ∈ U
              · simp [h1, h2] at hself
                simpa [hjw, uOf] using congrArg uOf hself
              · simp [h1, h2] at hself
          have hcyc : stepFrom B.isSink B.var B.next x w (1 + d') = w := by
            rw [stepFrom_add, stepFrom_one]; simp only [hwF, Bool.false_eq_true, ↓reduceIte]
            exact htr'.symm.trans hw'_eq
          have hno := stepFrom_cycle_no_sink B.isSink B.var B.next x (by omega : 0 < 1 + d') hwF hcyc (t' + 1 - d)
          rw [ht_split, hno] at hsk; exact Bool.noConfusion hsk
        rw [hcls]; simp only [bpRedStep]
        have hvar_eq : y (B.var (uOf j)) = x (B.var w) := by rw [hjw]; simp [x, restrictInput, hwV]
        have hnext_val : ((mkRed ρ).2 j (y (B.var (uOf j)))).val = classify ρ st' := by
          dsimp only [mkRed]; rw [hvar_eq, hjw]; simp only [st', hnot_self, ↓reduceDIte]
        rw [hnext_val, ih t' (by omega) (by omega) st' hsk'_t', ht_split, hstep_w]
        conv_lhs => rw [show t' = (t' - d) + d by omega, stepFrom_add, stepFrom_sink_eq B.isSink B.var B.next x hsk']
  have hsub : subfuncSet B.eval V ⊆ (Finset.univ : Finset RedBP).image redEval := by
    intro g hg; rcases Finset.mem_image.mp hg with ⟨ρ, _, rfl⟩
    exact Finset.mem_image.mpr ⟨mkRed ρ, Finset.mem_univ _, funext fun y =>
      hsim ρ y B.length le_rfl B.start (B.halts (restrictInput V ρ y))⟩
  have hcard_red : Fintype.card RedBP = (s + 2) * (s + 1) ^ (2 * s) := by
    dsimp only [RedBP]
    have hcard_sub : ∀ j : Fin s, Fintype.card {w : Fin s ⊕ Bool // w ≠ .inl j} = s + 1 := fun j => by
      have hEq : (Finset.univ.filter fun w : Fin s ⊕ Bool => w ≠ .inl j) = Finset.univ.erase (.inl j) := by
        ext w; simp
      rw [Fintype.card_subtype, hEq, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ,
        Fintype.card_sum, Fintype.card_fin, Fintype.card_bool]; omega
    rw [Fintype.card_prod, Fintype.card_sum, Fintype.card_fin, Fintype.card_bool, Fintype.card_pi]
    simp only [Fintype.card_pi, hcard_sub, Finset.prod_const, Finset.card_univ, Fintype.card_bool,
      Fintype.card_fin, ← pow_mul, mul_comm 2 s]
  calc subfuncCount B.eval V ≤ ((Finset.univ : Finset RedBP).image redEval).card := Finset.card_le_card hsub
    _ ≤ Fintype.card RedBP := by simpa using (Finset.card_image_le (f := redEval) (s := Finset.univ))
    _ = (s + 2) * (s + 1) ^ (2 * s) := hcard_red

/-- Auxiliary real majorant `h_{LNBP_δ}(x)` (BGMS '16 §7). -/
noncomputable def hLNBP (δ : Nat) (x : ℝ) : ℝ :=
  if (2 : ℝ) ^ (2 ^ (δ + 1)) ≤ x then
    max (Real.logb 2 x / ((2 : ℝ) ^ δ * (Real.logb 2 (Real.logb 2 x) - (δ : ℝ))))
      (Real.logb 2 (Real.logb 2 x))
  else Real.logb 2 (Real.logb 2 x)

/-- Canonical `δ-LNBP` Nečiporuk bounding function `b_{LNBP_δ}(m)` (BGMS '16 §7). -/
noncomputable def bLNBP (δ m : Nat) : Nat :=
  if 4 ≤ m then Nat.ceil ((1 / 6 : ℝ) * hLNBP δ (m : ℝ)) else 0

/-- Canonical deterministic `BP` Nečiporuk bounding function `b_{BP}(m)` (BGMS '16 §7). -/
noncomputable def bBP (m : Nat) : Nat :=
  if 4 ≤ m then Nat.ceil ((1 / 6 : ℝ) * (Real.logb 2 (m : ℝ) / Real.logb 2 (Real.logb 2 (m : ℝ)))) else 0

/-- Asymptotic `δ-LNBP` lower-bound profile `Γ_{LNBP}(x, δ)` (BGMS '16 §7). -/
noncomputable def gammaLNBP (x : ℝ) (δ : Nat) : ℝ :=
  if (2 : ℝ) ^ (δ + 1) ≤ x then
    max (x ^ 2 / ((2 : ℝ) ^ δ * (Real.logb 2 x - (δ : ℝ)) * Real.logb 2 x)) x
  else x

private theorem logb_div_pow_eq {d : Nat} {z : ℝ} (hz : 0 < Real.logb 2 z) :
    Real.logb 2 z / ((2 : ℝ) ^ d * (Real.logb 2 (Real.logb 2 z) - (d : ℝ))) =
      (2 : ℝ) ^ (Real.logb 2 (Real.logb 2 z) - (d : ℝ)) / (Real.logb 2 (Real.logb 2 z) - (d : ℝ)) := by
  rw [Real.rpow_sub (by norm_num : (0 : ℝ) < 2), Real.rpow_logb (by norm_num) (by norm_num) hz,
    Real.rpow_natCast, div_div]

private theorem logb_logb_ge_of_double_pow {d : Nat} {z : ℝ} (hz : (2 : ℝ) ^ (2 ^ (d + 1)) ≤ z) :
    (d : ℝ) + 1 ≤ Real.logb 2 (Real.logb 2 z) := by
  have h1 : (2 : ℝ) ^ (d + 1) ≤ Real.logb 2 z := by
    simpa [Nat.cast_pow] using logb_ge_of_pow_le (k := 2 ^ (d + 1)) hz
  simpa [Nat.cast_add, Nat.cast_one] using logb_ge_of_pow_le (k := d + 1) h1

/-- `hLNBP δ` is non-decreasing on `[16, ∞)` for every `δ : Nat` (zero calculus). -/
theorem hLNBP_mono_ge16 (δ : Nat) : MonotoneOn (hLNBP δ) (Set.Ici (16 : ℝ)) := by
  intro x hx y hy hxy
  have hlogx_ge4 : (4 : ℝ) ≤ Real.logb 2 x := logb_ge_of_rpow_le (k := 4) (by norm_num; exact hx)
  have hlog_xy : Real.logb 2 x ≤ Real.logb 2 y :=
    Real.logb_le_logb_of_le (by norm_num) (by linarith [Set.mem_Ici.mp hx]) hxy
  have hllx_ge2 : (2 : ℝ) ≤ Real.logb 2 (Real.logb 2 x) := logb_ge_of_rpow_le (k := 2) (by norm_num; exact hlogx_ge4)
  have hll_xy : Real.logb 2 (Real.logb 2 x) ≤ Real.logb 2 (Real.logb 2 y) :=
    Real.logb_le_logb_of_le (by norm_num) (by linarith) hlog_xy
  unfold hLNBP
  by_cases hx_thr : (2 : ℝ) ^ (2 ^ (δ + 1)) ≤ x
  · have hy_thr : (2 : ℝ) ^ (2 ^ (δ + 1)) ≤ y := le_trans hx_thr hxy
    simp only [hx_thr, hy_thr, ↓reduceIte]
    refine max_le ?_ (le_trans hll_xy (le_max_right _ _))
    rw [logb_div_pow_eq (by linarith), logb_div_pow_eq (by linarith)]
    have htx_ge1 : (1 : ℝ) ≤ Real.logb 2 (Real.logb 2 x) - (δ : ℝ) := by
      linarith [logb_logb_ge_of_double_pow hx_thr]
    by_cases htx2 : Real.logb 2 (Real.logb 2 x) - (δ : ℝ) ≤ 2
    · exact le_trans (two_pow_div_le_two_of_mem_Icc htx_ge1 htx2)
        (le_trans hllx_ge2 (le_trans hll_xy (le_max_right _ _)))
    · push Not at htx2
      exact le_trans (two_pow_div_mono_of_ge_two (le_of_lt htx2) (by linarith)) (le_max_left _ _)
  · simp only [hx_thr, ↓reduceIte]; split_ifs
    · exact le_trans hll_xy (le_max_right _ _)
    · exact hll_xy

/-- **Proposition 7.1 (`prop7_1_bLNBP_bBP_isNeciporukFn`):**
For every `δ : Nat`, `bLNBP δ ∈ N^{LNBP_δ}`, and `bBP ∈ N^{BP}`. -/
theorem prop7_1_bLNBP_bBP_isNeciporukFn (δ : Nat) :
    IsNeciporukFn (lnbpMeasure δ) (bLNBP δ) ∧ IsNeciporukFn bpMeasure bBP := by
  have hbLNBP_eq1_on_4_16 : ∀ (d m : Nat), 4 ≤ m → m ≤ 16 → bLNBP d m = 1 := by
    intro d m hm4 hm16; unfold bLNBP; simp only [hm4, ↓reduceIte]
    obtain ⟨hlog_ge, _, hll_ge, hll_le⟩ := logb_bounds_on_4_16 hm4 hm16
    have hh_pos : (0 : ℝ) < hLNBP d (m : ℝ) := by
      unfold hLNBP; split_ifs; exact lt_of_lt_of_le (by linarith) (le_max_right _ _); linarith
    have hh_le2 : hLNBP d (m : ℝ) ≤ 2 := by
      unfold hLNBP; split_ifs with hthr
      · refine max_le ?_ hll_le
        rw [logb_div_pow_eq (by linarith)]
        exact two_pow_div_le_two_of_mem_Icc (by linarith [logb_logb_ge_of_double_pow hthr])
          (by linarith [Nat.cast_nonneg (α := ℝ) d])
      · exact hll_le
    exact le_antisymm (Nat.ceil_le.mpr (by linarith))
      (Nat.one_le_iff_ne_zero.mpr fun h0 => by linarith [Nat.ceil_eq_zero.mp h0])
  have hmono_bLNBP : ∀ d : Nat, MonotoneOn (bLNBP d) {m : Nat | 1 ≤ m} := by
    intro d a _ b _ hab
    by_cases ha4 : a < 4
    · simp [bLNBP, show ¬ (4 ≤ a) by omega]
    · by_cases hb16 : b ≤ 16
      · rw [hbLNBP_eq1_on_4_16 d a (by omega) (by omega), hbLNBP_eq1_on_4_16 d b (by omega) hb16]
      · have hge16 : ∀ x y : Nat, 16 ≤ x → x ≤ y → bLNBP d x ≤ bLNBP d y := fun x y hx hxy => by
          unfold bLNBP; simp only [show 4 ≤ x by omega, show 4 ≤ y by omega, ↓reduceIte]
          exact Nat.ceil_mono (mul_le_mul_of_nonneg_left
            (hLNBP_mono_ge16 d (Set.mem_Ici.mpr (by exact_mod_cast hx))
              (Set.mem_Ici.mpr (by exact_mod_cast (le_trans hx hxy))) (by exact_mod_cast hxy))
            (by norm_num))
        by_cases ha16 : a ≤ 16
        · rw [hbLNBP_eq1_on_4_16 d a (by omega) ha16, ← hbLNBP_eq1_on_4_16 d 16 (by decide) le_rfl]
          exact hge16 16 b le_rfl (by omega)
        · exact hge16 a b (by omega) hab
  have his_lnbp : ∀ d : Nat, IsNeciporukFn (lnbpMeasure d) (bLNBP d) := by
    intro d; refine ⟨hmono_bLNBP d, fun {n p} f V hV => ?_⟩
    by_cases hn0 : n = 0
    · subst hn0
      have hp0 : p = 0 := by cases p with | zero => rfl | succ _ => rcases hV.1 0 with ⟨x, _⟩; exact Fin.elim0 x
      subst hp0; simp
    · obtain ⟨B, hBsz, hBcomp⟩ := exists_min_lnbp (by omega : 0 < n + d) f
      let W : Fin p → Finset (Fin (n + d)) := fun i => (V i).map (Fin.castAddEmb d)
      have hWdisj : Pairwise fun i j => Disjoint (W i) (W j) := fun i j hij => by
        show Disjoint (W i) (W j); rw [Finset.disjoint_left]; intro u h1 h2
        rcases Finset.mem_map.mp h1 with ⟨v₁, hv₁, rfl⟩; rcases Finset.mem_map.mp h2 with ⟨v₂, hv₂, heq⟩
        exact Finset.disjoint_left.mp (hV.2.1 hij) hv₁ ((Fin.castAddEmb d).injective heq.symm ▸ hv₂)
      have hblk : ∀ i : Fin p, bLNBP d (subfuncCount f (V i)) ≤ (bpBlockVerts B (W i)).card := by
        intro i; classical
        let r := subfuncCount f (V i); let s := (bpBlockVerts B (W i)).card
        let Vdep := (V i).filter (BGMS16AbstractNeciporukMetaCore.DependsOn f)
        have hVdep_le : Vdep.card ≤ s := by
          have hsub : Vdep.map (Fin.castAddEmb d) ⊆ (bpBlockVerts B (W i)).image B.var := by
            intro w hw; rcases Finset.mem_map.mp hw with ⟨v, hv, rfl⟩
            rcases Finset.mem_filter.mp hv with ⟨hvV, hdep⟩
            obtain ⟨u, hns, hvar⟩ := exists_var_of_dependsOn_lnbp hBcomp hdep
            exact Finset.mem_image.mpr ⟨u, Finset.mem_filter.mpr
              ⟨Finset.mem_univ u, hns, hvar.symm ▸ Finset.mem_map.mpr ⟨v, hvV, rfl⟩⟩, hvar⟩
          calc Vdep.card = (Vdep.map (Fin.castAddEmb d)).card := (Finset.card_map _).symm
            _ ≤ ((bpBlockVerts B (W i)).image B.var).card := Finset.card_le_card hsub
            _ ≤ s := Finset.card_image_le
        have hr_le_22s : r ≤ 2 ^ (2 ^ s) := by
          have h1 := prop2_2_subfuncCount_sdiff_indep f (V := V i) Finset.sdiff_subset fun v hv hd =>
            (Finset.mem_sdiff.mp hv).2 (Finset.mem_filter.mpr ⟨(Finset.mem_sdiff.mp hv).1, hd⟩)
          have h2 : V i \ (V i \ Vdep) = Vdep := by ext v; simp [Vdep]
          rw [h2] at h1
          calc r = subfuncCount f Vdep := h1
            _ ≤ 2 ^ (2 ^ Vdep.card) := le_trans (lemma2_1_subfuncCount_le f Vdep) (min_le_left _ _)
            _ ≤ 2 ^ (2 ^ s) := Nat.pow_le_pow_right (by decide) (Nat.pow_le_pow_right (by decide) hVdep_le)
        unfold bLNBP; split_ifs with hr4
        · have hs1 : 1 ≤ s := by by_contra h0; rw [show s = 0 by omega] at hr_le_22s; norm_num at hr_le_22s; omega
          have hlogr_ge2 : (2 : ℝ) ≤ Real.logb 2 (r : ℝ) :=
            logb_ge_of_rpow_le (k := 2) (by norm_num; exact_mod_cast hr4)
          have hll_le_s : Real.logb 2 (Real.logb 2 (r : ℝ)) ≤ (s : ℝ) := by
            have h1 : Real.logb 2 (r : ℝ) ≤ (2 : ℝ) ^ s := by
              simpa [Nat.cast_pow] using logb_le_of_le_pow (k := 2 ^ s) (by exact_mod_cast (by omega : 0 < r))
                (by exact_mod_cast hr_le_22s)
            exact logb_le_of_le_pow (k := s) (by linarith) h1
          have hB_le : (1 / 6 : ℝ) * Real.logb 2 (Real.logb 2 (r : ℝ)) ≤ (s : ℝ) := by
            have : (0 : ℝ) ≤ (s : ℝ) := Nat.cast_nonneg s; linarith
          apply Nat.ceil_le.mpr; unfold hLNBP; split_ifs with hthr
          · rw [mul_max_of_nonneg _ _ (by norm_num)]; refine max_le ?_ hB_le
            let rg := subfuncCount B.eval (W i)
            have h27 : r ≤ rg ^ (2 ^ d) := by
              have hfeq : existentialProj B.eval = f := funext hBcomp
              simpa [r, rg, W, hfeq] using (lemma2_7_proof_checker_subfuncCount B.eval (V i)).2
            have hbp_ub : rg ≤ (s + 2) * (s + 1) ^ (2 * s) := boolBP_subfuncCount_le B (W i)
            let y₀ : ℝ := Real.logb 2 (r : ℝ) / (2 : ℝ) ^ d
            have hy0_ge2 : (2 : ℝ) ≤ y₀ := by
              dsimp only [y₀]; rw [le_div_iff₀ (by positivity)]
              have h1 : (2 : ℝ) ^ (d + 1) ≤ Real.logb 2 (r : ℝ) := by
                simpa [Nat.cast_pow] using logb_ge_of_pow_le (k := 2 ^ (d + 1)) hthr
              rw [pow_succ'] at h1; linarith
            have hlogy0 : Real.logb 2 y₀ = Real.logb 2 (Real.logb 2 (r : ℝ)) - (d : ℝ) := by
              dsimp only [y₀]; rw [Real.logb_div (by linarith) (by positivity), logb_two_pow_nat]
            rw [show Real.logb 2 (r : ℝ) / ((2 : ℝ) ^ d * (Real.logb 2 (Real.logb 2 (r : ℝ)) - (d : ℝ))) =
              y₀ / Real.logb 2 y₀ by rw [hlogy0]; dsimp only [y₀]; rw [div_div]]
            by_cases hy0_4 : y₀ ≤ 4
            · have hly1 : (1 : ℝ) ≤ Real.logb 2 y₀ := logb_ge_of_rpow_le (k := 1) (by norm_num; exact hy0_ge2)
              have hly2 : Real.logb 2 y₀ ≤ 2 := logb_le_of_le_rpow (k := 2) (by linarith) (by norm_num; exact hy0_4)
              have hle2 : y₀ / Real.logb 2 y₀ ≤ 2 := by
                have h1 := two_pow_div_le_two_of_mem_Icc hly1 hly2
                rwa [Real.rpow_logb (by norm_num) (by norm_num) (by linarith)] at h1
              have : (1 : ℝ) ≤ (s : ℝ) := by exact_mod_cast hs1
              linarith
            · push Not at hy0_4
              have hrg_pos : 0 < rg := subfuncCount_pos B.eval (W i)
              have hlogrg_ge : y₀ ≤ Real.logb 2 (rg : ℝ) := by
                dsimp only [y₀]; rw [div_le_iff₀ (by positivity)]
                calc Real.logb 2 (r : ℝ) ≤ Real.logb 2 ((rg : ℝ) ^ (2 ^ d)) :=
                      Real.logb_le_logb_of_le (by norm_num) (by exact_mod_cast (by omega : 0 < r))
                        (by exact_mod_cast h27)
                  _ = Real.logb 2 (rg : ℝ) * (2 : ℝ) ^ d := by rw [Real.logb_pow]; push_cast; ring
              have hrg16 : 16 ≤ rg := by
                have h1 : (16 : ℝ) < (rg : ℝ) := by
                  calc (16 : ℝ) = (2 : ℝ) ^ (4 : ℝ) := by norm_num
                    _ < (2 : ℝ) ^ (Real.logb 2 (rg : ℝ)) := Real.rpow_lt_rpow_of_exponent_lt (by norm_num) (by linarith)
                    _ = (rg : ℝ) := Real.rpow_logb (by norm_num) (by norm_num) (by exact_mod_cast hrg_pos)
                exact_mod_cast le_of_lt h1
              have hs2 : 2 ≤ s := by by_contra hlt; rw [show s = 1 by omega] at hbp_ub; norm_num at hbp_ub; omega
              have hpow_nat : rg ≤ s ^ (6 * s) := by
                have h3 : (s + 2) * (s + 1) ^ (2 * s) ≤ s ^ 2 * (s ^ 2) ^ (2 * s) :=
                  Nat.mul_le_mul (by nlinarith) (Nat.pow_le_pow_left (by nlinarith) _)
                rw [← pow_mul, ← pow_add, show 2 + 2 * (2 * s) = 4 * s + 2 by ring] at h3
                exact le_trans hbp_ub (le_trans h3 (Nat.pow_le_pow_right (by omega) (by omega)))
              have hlogrg_le : Real.logb 2 (rg : ℝ) ≤ 6 * (s : ℝ) * Real.logb 2 (s : ℝ) := by
                calc Real.logb 2 (rg : ℝ) ≤ Real.logb 2 ((s : ℝ) ^ (6 * s)) :=
                      Real.logb_le_logb_of_le (by norm_num) (by exact_mod_cast hrg_pos) (by exact_mod_cast hpow_nat)
                  _ = 6 * (s : ℝ) * Real.logb 2 (s : ℝ) := by rw [Real.logb_pow]; push_cast; ring
              have hllrg_ge2 : (2 : ℝ) ≤ Real.logb 2 (Real.logb 2 (rg : ℝ)) :=
                logb_ge_of_rpow_le (k := 2) (by norm_num; linarith)
              have hs_ge_rg : Real.logb 2 (rg : ℝ) / Real.logb 2 (Real.logb 2 (rg : ℝ)) ≤ 6 * (s : ℝ) := by
                by_contra hlt; push Not at hlt
                have hs_lt : (s : ℝ) < Real.logb 2 (rg : ℝ) :=
                  lt_of_lt_of_le (by linarith) (div_le_self (by linarith) (by linarith))
                have hs_posR : (0 : ℝ) < (s : ℝ) := by exact_mod_cast (by omega : 0 < s)
                have hlogs_lt := Real.logb_lt_logb (b := 2) (by norm_num) hs_posR hs_lt
                have hlogs_nn : 0 ≤ Real.logb 2 (s : ℝ) :=
                  Real.logb_nonneg (by norm_num) (by exact_mod_cast (by omega : 1 ≤ s))
                have hmul : 6 * (s : ℝ) * Real.logb 2 (s : ℝ) <
                    (Real.logb 2 (rg : ℝ) / Real.logb 2 (Real.logb 2 (rg : ℝ))) *
                      Real.logb 2 (Real.logb 2 (rg : ℝ)) := by
                  nlinarith
                rw [div_mul_cancel₀ _ (by linarith)] at hmul; linarith
              have hmono_y : y₀ / Real.logb 2 y₀ ≤ Real.logb 2 (rg : ℝ) / Real.logb 2 (Real.logb 2 (rg : ℝ)) := by
                have hly0_ge2 : (2 : ℝ) ≤ Real.logb 2 y₀ := logb_ge_of_rpow_le (k := 2) (by norm_num; linarith)
                have h1 := two_pow_div_mono_of_ge_two hly0_ge2
                  (Real.logb_le_logb_of_le (by norm_num) (by linarith) hlogrg_ge)
                rwa [Real.rpow_logb (by norm_num) (by norm_num) (by linarith),
                  Real.rpow_logb (by norm_num) (by norm_num) (by linarith)] at h1
              linarith
          · exact hB_le
        · exact Nat.zero_le _
      exact le_trans (Finset.sum_le_sum fun i _ => hblk i) (le_trans (sum_bpBlockVerts_le B hWdisj) hBsz)
  have hbBP_eq1_on_4_16 : ∀ m : Nat, 4 ≤ m → m ≤ 16 → bBP m = 1 := by
    intro m hm4 hm16; unfold bBP; simp only [hm4, ↓reduceIte]
    obtain ⟨hlog_ge, _, hll_ge, hll_le⟩ := logb_bounds_on_4_16 hm4 hm16
    have hle2 : Real.logb 2 (m : ℝ) / Real.logb 2 (Real.logb 2 (m : ℝ)) ≤ 2 := by
      have h1 := two_pow_div_le_two_of_mem_Icc hll_ge hll_le
      rwa [Real.rpow_logb (by norm_num) (by norm_num) (by linarith)] at h1
    have hpos : (0 : ℝ) < Real.logb 2 (m : ℝ) / Real.logb 2 (Real.logb 2 (m : ℝ)) := by positivity
    exact le_antisymm (Nat.ceil_le.mpr (by linarith))
      (Nat.one_le_iff_ne_zero.mpr fun h0 => by linarith [Nat.ceil_eq_zero.mp h0])
  have hmono_bBP : MonotoneOn bBP {m : Nat | 1 ≤ m} := by
    intro a _ b _ hab
    by_cases ha4 : a < 4
    · simp [bBP, show ¬ (4 ≤ a) by omega]
    · by_cases hb16 : b ≤ 16
      · rw [hbBP_eq1_on_4_16 a (by omega) (by omega), hbBP_eq1_on_4_16 b (by omega) hb16]
      · have hge16 : ∀ x y : Nat, 16 ≤ x → x ≤ y → bBP x ≤ bBP y := fun x y hx hxy => by
          unfold bBP; simp only [show 4 ≤ x by omega, show 4 ≤ y by omega, ↓reduceIte]
          apply Nat.ceil_mono; apply mul_le_mul_of_nonneg_left _ (by norm_num)
          have hlogx : (4 : ℝ) ≤ Real.logb 2 (x : ℝ) := logb_ge_of_rpow_le (k := 4) (by norm_num; exact_mod_cast hx)
          have hlogxy : Real.logb 2 (x : ℝ) ≤ Real.logb 2 (y : ℝ) :=
            Real.logb_le_logb_of_le (by norm_num) (by exact_mod_cast (by omega : 0 < x)) (by exact_mod_cast hxy)
          have hllx : (2 : ℝ) ≤ Real.logb 2 (Real.logb 2 (x : ℝ)) :=
            logb_ge_of_rpow_le (k := 2) (by norm_num; exact hlogx)
          have h1 := two_pow_div_mono_of_ge_two hllx (Real.logb_le_logb_of_le (by norm_num) (by linarith) hlogxy)
          rwa [Real.rpow_logb (by norm_num) (by norm_num) (by linarith),
            Real.rpow_logb (by norm_num) (by norm_num) (by linarith)] at h1
        by_cases ha16 : a ≤ 16
        · rw [hbBP_eq1_on_4_16 a (by omega) ha16, ← hbBP_eq1_on_4_16 16 (by decide) le_rfl]
          exact hge16 16 b le_rfl (by omega)
        · exact hge16 a b (by omega) hab
  have hbBP_le_0 : ∀ m : Nat, bBP m ≤ bLNBP 0 m := fun m => by
    unfold bBP bLNBP; split_ifs with hm4
    · apply Nat.ceil_mono; apply mul_le_mul_of_nonneg_left _ (by norm_num)
      unfold hLNBP
      have hthr : (2 : ℝ) ^ (2 ^ (0 + 1)) ≤ (m : ℝ) := by norm_num; exact_mod_cast hm4
      simp only [hthr, ↓reduceIte, pow_zero, one_mul, Nat.cast_zero, sub_zero]; exact le_max_left _ _
    · exact le_rfl
  refine ⟨his_lnbp δ, hmono_bBP, fun f V hV => ?_⟩
  rw [← lnbpMeasure_zero_eq_bpMeasure]
  exact le_trans (Finset.sum_le_sum fun i _ => hbBP_le_0 _) ((his_lnbp 0).2 f V hV)

/-- **Repaired Proposition 7.2 (`prop7_2_isa_lnbp_bp_lb`, `[BGMS16-E6]`):**
Using the zero-calculus pure-rational `c = 1 / 32` repair on `[2^{α+1}, 2^{α+5}]`, for every
`n ≥ 32` and every nondeterminism schedule `Δ : Nat → Nat`:
1. `(1 / 98304 : ℝ) * gammaLNBP (n : ℝ) (Δ n) ≤ neciporukLB (lnbpMeasure (Δ n)) (isaFamily n)`;
2. `(1 / 98304 : ℝ) * ((n : ℝ) ^ 2 / (Real.logb 2 (n : ℝ)) ^ 2) ≤ neciporukLB bpMeasure (isaFamily n)`. -/
theorem prop7_2_isa_lnbp_bp_lb (Δ : Nat → Nat) {n : Nat} (hn : 32 ≤ n) :
    (1 / 98304 : ℝ) * gammaLNBP (n : ℝ) (Δ n) ≤
      (neciporukLB (lnbpMeasure (Δ n)) (isaFamily n) : ℝ) ∧
    (1 / 98304 : ℝ) * ((n : ℝ) ^ 2 / (Real.logb 2 (n : ℝ)) ^ 2) ≤
      (neciporukLB bpMeasure (isaFamily n) : ℝ) := by
  have hn32R : (32 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hlogn_ge5 : (5 : ℝ) ≤ Real.logb 2 (n : ℝ) := logb_ge_of_rpow_le (k := 5) (by norm_num; exact hn)
  have hlogn_pos : (0 : ℝ) < Real.logb 2 (n : ℝ) := by linarith
  have hlog16 : Real.logb 2 (n : ℝ) / 16 ≤ Real.logb 2 ((n : ℝ) / 16) := by
    rw [Real.logb_div (by linarith) (by norm_num), logb_two_sixteen]; linarith
  have hlnbp_any : ∀ δ : Nat,
      (1 / 98304 : ℝ) * gammaLNBP (n : ℝ) δ ≤ (neciporukLB (lnbpMeasure δ) (isaFamily n) : ℝ) := by
    intro δ
    obtain ⟨p, q, V, _, hq1, h16q, _, hreal_q, hreal_p, hne, hpw, hcov, hsf⟩ :=
      lemma2_6_isaFamily_partition (by omega : 5 ≤ n)
    have hV : IsPartition V := ⟨hne, hpw, hcov⟩
    have h2q4 : 4 ≤ 2 ^ q := by have := Nat.pow_le_pow_right (by decide : 1 ≤ 2) (by omega : 2 ≤ q); omega
    have hsum_ge : (p : ℝ) * ((1 / 6 : ℝ) * hLNBP δ ((2 ^ q : Nat) : ℝ)) ≤
        (neciporukLB (lnbpMeasure δ) (isaFamily n) : ℝ) := by
      have hlb := sum_le_neciporukLB (f := isaFamily n) (prop7_1_bLNBP_bBP_isNeciporukFn δ).1 hV
      have hlbR : ((∑ i : Fin (p + 1), bLNBP δ (subfuncCount (isaFamily n) (V i)) : Nat) : ℝ) ≤
          (neciporukLB (lnbpMeasure δ) (isaFamily n) : ℝ) := by exact_mod_cast hlb
      refine le_trans ?_ hlbR
      rw [Fin.sum_univ_castSucc, Nat.cast_add, Nat.cast_sum]
      calc (p : ℝ) * ((1 / 6 : ℝ) * hLNBP δ ((2 ^ q : Nat) : ℝ))
          = ∑ _i : Fin p, ((1 / 6 : ℝ) * hLNBP δ ((2 ^ q : Nat) : ℝ)) := by simp [Finset.sum_const, nsmul_eq_mul]
        _ ≤ ∑ i : Fin p, (bLNBP δ (subfuncCount (isaFamily n) (V (Fin.castSucc i))) : ℝ) :=
            Finset.sum_le_sum fun i _ => by rw [hsf i]; unfold bLNBP; simp only [h2q4, ↓reduceIte]; exact Nat.le_ceil _
        _ ≤ _ := le_add_of_nonneg_right (Nat.cast_nonneg _)
    have hlog2q : Real.logb 2 ((2 ^ q : Nat) : ℝ) = (q : ℝ) := by push_cast; exact logb_two_pow_nat q
    have hlogq_ge16 : Real.logb 2 (n : ℝ) / 16 ≤ Real.logb 2 (q : ℝ) :=
      le_trans hlog16 (Real.logb_le_logb_of_le (by norm_num) (by linarith) hreal_q)
    have hbody : (1 / 512 : ℝ) * (gammaLNBP (n : ℝ) δ * Real.logb 2 (n : ℝ) / (n : ℝ)) ≤
        hLNBP δ ((2 ^ q : Nat) : ℝ) := by
      have hge_logq : Real.logb 2 (q : ℝ) ≤ hLNBP δ ((2 ^ q : Nat) : ℝ) := by
        unfold hLNBP; rw [hlog2q]; split_ifs; exact le_max_right _ _; exact le_rfl
      unfold gammaLNBP
      by_cases hthr1 : (2 : ℝ) ^ (δ + 1) ≤ (n : ℝ)
      · simp only [hthr1, ↓reduceIte]
        have hfac : (1 / 512 : ℝ) * (max ((n : ℝ) ^ 2 / ((2 : ℝ) ^ δ * (Real.logb 2 (n : ℝ) - (δ : ℝ)) *
            Real.logb 2 (n : ℝ))) (n : ℝ) * Real.logb 2 (n : ℝ) / (n : ℝ)) =
            max ((1 / 512 : ℝ) * ((n : ℝ) / ((2 : ℝ) ^ δ * (Real.logb 2 (n : ℝ) - (δ : ℝ)))))
              ((1 / 512 : ℝ) * Real.logb 2 (n : ℝ)) := by
          have hn_ne : (n : ℝ) ≠ 0 := by linarith
          have hln_ne : Real.logb 2 (n : ℝ) ≠ 0 := ne_of_gt hlogn_pos
          rw [mul_div_assoc, ← mul_assoc, mul_comm (1 / 512 : ℝ), mul_assoc,
            max_mul_of_nonneg _ _ (by positivity)]
          congr 1 <;> field_simp [hn_ne, hln_ne]
        rw [hfac]; refine max_le ?_ (by linarith)
        by_cases hthr5 : (2 : ℝ) ^ (δ + 5) ≤ (n : ℝ)
        · have hq_ge : (2 : ℝ) ^ (δ + 1) ≤ (q : ℝ) := by
            have : (2 : ℝ) ^ (δ + 5) = 16 * (2 : ℝ) ^ (δ + 1) := by
              rw [show δ + 5 = (δ + 1) + 4 by omega, pow_add]; norm_num; ring
            linarith
          have h2q_ge : (2 : ℝ) ^ (2 ^ (δ + 1)) ≤ ((2 ^ q : Nat) : ℝ) := by
            exact_mod_cast Nat.pow_le_pow_right (by decide : 1 ≤ 2) (by exact_mod_cast hq_ge : 2 ^ (δ + 1) ≤ q)
          have hbig : (q : ℝ) / ((2 : ℝ) ^ δ * (Real.logb 2 (q : ℝ) - (δ : ℝ))) ≤ hLNBP δ ((2 ^ q : Nat) : ℝ) := by
            unfold hLNBP; simp only [h2q_ge, ↓reduceIte, hlog2q]; exact le_max_left _ _
          have hlogn_sub : (5 : ℝ) ≤ Real.logb 2 (n : ℝ) - (δ : ℝ) := by
            have := logb_ge_of_pow_le (k := δ + 5) hthr5; push_cast at this; linarith
          have hlogq_sub1 : (1 : ℝ) ≤ Real.logb 2 (q : ℝ) - (δ : ℝ) := by
            have := logb_ge_of_pow_le (k := δ + 1) hq_ge; push_cast at this; linarith
          have hfrac_le : (1 / 16 : ℝ) * ((n : ℝ) / ((2 : ℝ) ^ δ * (Real.logb 2 (n : ℝ) - (δ : ℝ)))) ≤
              (q : ℝ) / ((2 : ℝ) ^ δ * (Real.logb 2 (q : ℝ) - (δ : ℝ))) := by
            by_cases hqn : (q : ℝ) ≤ (n : ℝ)
            · have hq_posR : (0 : ℝ) < (q : ℝ) := by exact_mod_cast (by omega : 0 < q)
              have hlogq_le := Real.logb_le_logb_of_le (b := 2) (by norm_num) hq_posR hqn
              have hden_le : (2 : ℝ) ^ δ * (Real.logb 2 (q : ℝ) - (δ : ℝ)) ≤
                  (2 : ℝ) ^ δ * (Real.logb 2 (n : ℝ) - (δ : ℝ)) := by nlinarith [pow_pos (by norm_num : (0 : ℝ) < 2) δ]
              calc (1 / 16 : ℝ) * ((n : ℝ) / ((2 : ℝ) ^ δ * (Real.logb 2 (n : ℝ) - (δ : ℝ))))
                  = ((n : ℝ) / 16) / ((2 : ℝ) ^ δ * (Real.logb 2 (n : ℝ) - (δ : ℝ))) := by ring
                _ ≤ (q : ℝ) / ((2 : ℝ) ^ δ * (Real.logb 2 (n : ℝ) - (δ : ℝ))) :=
                    div_le_div_of_nonneg_right hreal_q (by positivity)
                _ ≤ (q : ℝ) / ((2 : ℝ) ^ δ * (Real.logb 2 (q : ℝ) - (δ : ℝ))) :=
                    div_le_div_of_nonneg_left (Nat.cast_nonneg q) (by positivity) hden_le
            · push Not at hqn
              have hq_posR : (0 : ℝ) < (q : ℝ) := by exact_mod_cast (by omega : 0 < q)
              have hlogn_le := Real.logb_le_logb_of_le (b := 2) (by norm_num) (by linarith) (le_of_lt hqn)
              have hmono := two_pow_div_mono_of_ge_two (by linarith : (2 : ℝ) ≤ Real.logb 2 (n : ℝ) - (δ : ℝ))
                (by linarith : Real.logb 2 (n : ℝ) - (δ : ℝ) ≤ Real.logb 2 (q : ℝ) - (δ : ℝ))
              rw [Real.rpow_sub (by norm_num), Real.rpow_sub (by norm_num),
                Real.rpow_logb (by norm_num) (by norm_num) (by linarith),
                Real.rpow_logb (by norm_num) (by norm_num) hq_posR,
                Real.rpow_natCast, div_div, div_div] at hmono
              have hnn : (0 : ℝ) ≤ (n : ℝ) / ((2 : ℝ) ^ δ * (Real.logb 2 (n : ℝ) - (δ : ℝ))) := by positivity
              linarith
          have hnn : (0 : ℝ) ≤ (n : ℝ) / ((2 : ℝ) ^ δ * (Real.logb 2 (n : ℝ) - (δ : ℝ))) := by positivity
          linarith
        · -- `[BGMS16-E6]` pure-rational `c = 1/32` repair on `[2^{δ+1}, 2^{δ+5}]`!
          push Not at hthr5
          have hdiff_ge1 : (1 : ℝ) ≤ Real.logb 2 (n : ℝ) - (δ : ℝ) := by
            have := logb_ge_of_pow_le (k := δ + 1) hthr1; push_cast at this; linarith
          have hn_le32 : (n : ℝ) ≤ 32 * (2 : ℝ) ^ δ := by
            have : (2 : ℝ) ^ (δ + 5) = 32 * (2 : ℝ) ^ δ := by rw [pow_add]; norm_num; ring
            linarith
          have h1 : (n : ℝ) / ((2 : ℝ) ^ δ * (Real.logb 2 (n : ℝ) - (δ : ℝ))) ≤ 32 := by
            rw [div_le_iff₀ (by positivity)]
            have : (2 : ℝ) ^ δ ≤ (2 : ℝ) ^ δ * (Real.logb 2 (n : ℝ) - (δ : ℝ)) := by
              nlinarith [pow_pos (by norm_num : (0 : ℝ) < 2) δ]
            nlinarith
          linarith
      · simp only [hthr1, ↓reduceIte]
        rw [show (n : ℝ) * Real.logb 2 (n : ℝ) / (n : ℝ) = Real.logb 2 (n : ℝ) by
          field_simp [show (n : ℝ) ≠ 0 by linarith]]
        linarith
    have hprod : (1 / 98304 : ℝ) * gammaLNBP (n : ℝ) δ ≤ (p : ℝ) * ((1 / 6 : ℝ) * hLNBP δ ((2 ^ q : Nat) : ℝ)) := by
      have hgam_nn : 0 ≤ gammaLNBP (n : ℝ) δ := by
        unfold gammaLNBP; split_ifs; exact le_trans (Nat.cast_nonneg n) (le_max_right _ _); exact Nat.cast_nonneg n
      have h1 : ((n : ℝ) / (32 * Real.logb 2 (n : ℝ))) *
          ((1 / 6 : ℝ) * ((1 / 512 : ℝ) * (gammaLNBP (n : ℝ) δ * Real.logb 2 (n : ℝ) / (n : ℝ)))) =
          (1 / 98304 : ℝ) * gammaLNBP (n : ℝ) δ := by
        field_simp [show (n : ℝ) ≠ 0 by linarith, ne_of_gt hlogn_pos]; ring
      rw [← h1]
      exact mul_le_mul hreal_p (mul_le_mul_of_nonneg_left hbody (by norm_num)) (by positivity) (Nat.cast_nonneg p)
    exact le_trans hprod hsum_ge
  refine ⟨hlnbp_any (Δ n), ?_⟩
  rw [neciporukLB_eq_of_cost_eq (fun f => (lnbpMeasure_zero_eq_bpMeasure f).symm)]
  refine le_trans ?_ (hlnbp_any 0)
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  unfold gammaLNBP
  have h2 : (2 : ℝ) ^ (0 + 1) ≤ (n : ℝ) := by norm_num; linarith
  simp only [h2, ↓reduceIte, pow_zero, one_mul, Nat.cast_zero, sub_zero, ← sq]
  exact le_max_left _ _

/-- **Proposition 7.3 (`prop7_3_lnbp_bp_neciporuk_fn_optimal`):**
For every `δ : Nat` and every `b ∈ N^{LNBP_δ}`, `(b m : ℝ) ≤ 52 * hLNBP δ m ≤ 312 * bLNBP δ m`
for all `m ≥ 4`. In particular, every `b ∈ N^{BP}` satisfies `(b m : ℝ) ≤ 1560 * bBP m` for `m ≥ 4`. -/
theorem prop7_3_lnbp_bp_neciporuk_fn_optimal (δ : Nat) :
    (∀ {b : Nat → Nat}, IsNeciporukFn (lnbpMeasure δ) b → ∀ m : Nat, 4 ≤ m →
      (b m : ℝ) ≤ 52 * hLNBP δ (m : ℝ) ∧ (b m : ℝ) ≤ 312 * (bLNBP δ m : ℝ)) ∧
    (∀ {b : Nat → Nat}, IsNeciporukFn bpMeasure b → ∀ m : Nat, 4 ≤ m →
      (b m : ℝ) ≤ 1560 * (bBP m : ℝ)) := by
  have hlnbp_part : ∀ (d : Nat) {b : Nat → Nat}, IsNeciporukFn (lnbpMeasure d) b → ∀ m : Nat, 4 ≤ m →
      (b m : ℝ) ≤ 52 * hLNBP d (m : ℝ) ∧ (b m : ℝ) ≤ 312 * (bLNBP d m : ℝ) := by
    intro d b hb m hm4
    let g (x : ℝ) : ℝ :=
      13 * (2 : ℝ) ^ x * if (d : ℝ) + 1 ≤ x then max ((2 : ℝ) ^ (x - (d : ℝ)) / (x - (d : ℝ))) x else x
    have hg_mono : MonotoneOn g (Set.Ici (1 : ℝ)) := fun x hx y _ hxy => by
      dsimp only [g]
      have hprod_mono : (2 : ℝ) ^ x * x ≤ (2 : ℝ) ^ y * y :=
        mul_le_mul (Real.rpow_le_rpow_of_exponent_le (by norm_num) hxy) hxy
          (by linarith [Set.mem_Ici.mp hx]) (by positivity)
      have hbr : ∀ u v : ℝ, (d : ℝ) + 1 ≤ u → u ≤ v →
          (2 : ℝ) ^ u * ((2 : ℝ) ^ (u - (d : ℝ)) / (u - (d : ℝ))) ≤
          (2 : ℝ) ^ v * ((2 : ℝ) ^ (v - (d : ℝ)) / (v - (d : ℝ))) := fun u v hu huv => by
        have heq : ∀ z : ℝ, (2 : ℝ) ^ z * ((2 : ℝ) ^ (z - (d : ℝ)) / (z - (d : ℝ))) =
            (2 : ℝ) ^ (d : ℝ) * ((2 : ℝ) ^ (2 * (z - (d : ℝ))) / (z - (d : ℝ))) := fun z => by
          rw [mul_div_assoc', mul_div_assoc', ← Real.rpow_add (by norm_num),
            ← Real.rpow_add (by norm_num)]; congr 2; ring
        rw [heq u, heq v]
        exact mul_le_mul_of_nonneg_left (two_pow_two_mul_div_mono (by linarith) (by linarith)) (by positivity)
      by_cases hxd : (d : ℝ) + 1 ≤ x
      · simp only [hxd, le_trans hxd hxy, ↓reduceIte, mul_assoc]
        apply mul_le_mul_of_nonneg_left _ (by norm_num)
        rw [mul_max_of_nonneg _ _ (by positivity), mul_max_of_nonneg _ _ (by positivity)]
        exact max_le (le_trans (hbr x y hxd hxy) (le_max_left _ _)) (le_trans hprod_mono (le_max_right _ _))
      · simp only [hxd, ↓reduceIte, mul_assoc]; apply mul_le_mul_of_nonneg_left _ (by norm_num)
        split_ifs
        · rw [mul_max_of_nonneg _ _ (by positivity)]; exact le_trans hprod_mono (le_max_right _ _)
        · exact hprod_mono
    have hg_isa : ∀ k : Nat, 1 ≤ k → ((lnbpMeasure d).cost (isaFn k k) : ℝ) ≤ g (k : ℝ) := fun k hk => by
      have h51 := thm5_1_isa_lnbp d k k hk hk; dsimp only [g]
      by_cases hle : k ≤ d
      · have hnot : ¬ ((d : ℝ) + 1 ≤ (k : ℝ)) := by
          have hk_le : (k : ℝ) ≤ (d : ℝ) := by exact_mod_cast hle
          linarith
        simp only [hnot, ↓reduceIte, Real.rpow_natCast]
        have hcast : (((lnbpMeasure d).cost (isaFn k k) : Nat) : ℝ) ≤
            (2 : ℝ) ^ k * (3 * (k : ℝ) + 1) + 2 * (2 : ℝ) ^ k := by
          exact_mod_cast h51.1 hle
        have : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
        nlinarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 2) k]
      · have hd1 : (d : ℝ) + 1 ≤ (k : ℝ) := by exact_mod_cast (by omega : d + 1 ≤ k)
        simp only [hd1, ↓reduceIte, Real.rpow_natCast]
        have hreal := h51.2 (by omega)
        have hsub : ((k - d : Nat) : ℝ) = (k : ℝ) - (d : ℝ) := Nat.cast_sub (by omega)
        have hpow_sub : (2 : ℝ) ^ (k - d) = (2 : ℝ) ^ ((k : ℝ) - (d : ℝ)) := by rw [← hsub, Real.rpow_natCast]
        have hpow_2k : (2 : ℝ) ^ (2 * k - d) = (2 : ℝ) ^ k * (2 : ℝ) ^ (k - d) := by rw [← pow_add]; congr 1; omega
        rw [hpow_2k, hsub, hpow_sub, mul_div_assoc] at hreal
        have hmax := le_max_left ((2 : ℝ) ^ ((k : ℝ) - (d : ℝ)) / ((k : ℝ) - (d : ℝ))) (k : ℝ)
        nlinarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 2) k]
    have hg_dbl : ∀ k : Nat, 1 ≤ k → g ((k + 1 : Nat) : ℝ) ≤ 4 * g (k : ℝ) := fun k hk => by
      dsimp only [g]
      have h2k1 : (2 : ℝ) ^ ((k + 1 : Nat) : ℝ) = 2 * (2 : ℝ) ^ (k : ℝ) := by
        rw [Real.rpow_natCast, Real.rpow_natCast, pow_succ']
      rw [h2k1]
      have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
      have hlin : ((k + 1 : Nat) : ℝ) ≤ 2 * (k : ℝ) := by push_cast; linarith
      have hpos : (0 : ℝ) ≤ 13 * (2 : ℝ) ^ (k : ℝ) := by positivity
      by_cases hk1d : (d : ℝ) + 1 ≤ ((k + 1 : Nat) : ℝ)
      · simp only [hk1d, ↓reduceIte]
        by_cases hkd : (d : ℝ) + 1 ≤ (k : ℝ)
        · simp only [hkd, ↓reduceIte]
          have hfr : (2 : ℝ) ^ (((k + 1 : Nat) : ℝ) - (d : ℝ)) / (((k + 1 : Nat) : ℝ) - (d : ℝ)) ≤
              2 * ((2 : ℝ) ^ ((k : ℝ) - (d : ℝ)) / ((k : ℝ) - (d : ℝ))) := by
            rw [show ((k + 1 : Nat) : ℝ) - (d : ℝ) = ((k : ℝ) - (d : ℝ)) + 1 by push_cast; ring,
              Real.rpow_add (by norm_num), Real.rpow_one, mul_comm _ (2 : ℝ), mul_div_assoc]
            exact mul_le_mul_of_nonneg_left
              (div_le_div_of_nonneg_left (by positivity) (by linarith) (by linarith)) (by norm_num)
          have hm : max ((2 : ℝ) ^ (((k + 1 : Nat) : ℝ) - (d : ℝ)) / (((k + 1 : Nat) : ℝ) - (d : ℝ)))
              ((k + 1 : Nat) : ℝ) ≤
              2 * max ((2 : ℝ) ^ ((k : ℝ) - (d : ℝ)) / ((k : ℝ) - (d : ℝ))) (k : ℝ) := by
            rw [mul_max_of_nonneg _ _ (by norm_num)]
            exact max_le (le_trans hfr (le_max_left _ _)) (le_trans hlin (le_max_right _ _))
          nlinarith
        · simp only [hkd, ↓reduceIte]
          have hkeqd : k = d := by
            have h1 : d + 1 ≤ k + 1 := by exact_mod_cast hk1d
            have h2 : ¬ (d + 1 ≤ k) := fun h => hkd (by exact_mod_cast h)
            omega
          subst hkeqd
          rw [show ((k + 1 : Nat) : ℝ) - (k : ℝ) = 1 by push_cast; ring, Real.rpow_one, div_one]
          have hm : max (2 : ℝ) ((k + 1 : Nat) : ℝ) ≤ 2 * (k : ℝ) := max_le (by linarith) hlin
          nlinarith
      · have hnotk : ¬ ((d : ℝ) + 1 ≤ (k : ℝ)) := by push_cast at hk1d; linarith
        simp only [hk1d, hnotk, ↓reduceIte]; nlinarith
    have h41 := lemma4_1_neciporuk_fn_ub (lnbpMeasure d) g 4 (by norm_num) hg_mono hg_isa hg_dbl hb hm4
    have hlogm_pos : (0 : ℝ) < Real.logb 2 (m : ℝ) := by
      linarith [logb_ge_of_rpow_le (k := 2) (by norm_num; exact_mod_cast hm4 : (2 : ℝ) ^ (2 : ℝ) ≤ (m : ℝ))]
    have hsimp : 4 * g (Real.logb 2 (Real.logb 2 (m : ℝ))) / Real.logb 2 (m : ℝ) = 52 * hLNBP d (m : ℝ) := by
      dsimp only [g, hLNBP]; rw [Real.rpow_logb (by norm_num) (by norm_num) hlogm_pos]
      have hiff : ((d : ℝ) + 1 ≤ Real.logb 2 (Real.logb 2 (m : ℝ))) ↔ (2 : ℝ) ^ (2 ^ (d + 1)) ≤ (m : ℝ) :=
        ⟨fun h => by
          have h1 : (2 : ℝ) ^ (d + 1) ≤ Real.logb 2 (m : ℝ) := by
            calc (2 : ℝ) ^ (d + 1) = (2 : ℝ) ^ ((d : ℝ) + 1) := by rw [← Real.rpow_natCast]; push_cast; rfl
              _ ≤ (2 : ℝ) ^ (Real.logb 2 (Real.logb 2 (m : ℝ))) := Real.rpow_le_rpow_of_exponent_le (by norm_num) h
              _ = Real.logb 2 (m : ℝ) := Real.rpow_logb (by norm_num) (by norm_num) hlogm_pos
          calc (2 : ℝ) ^ (2 ^ (d + 1)) = (2 : ℝ) ^ ((2 : ℝ) ^ (d + 1)) := by rw [← Real.rpow_natCast]; push_cast; rfl
            _ ≤ (2 : ℝ) ^ (Real.logb 2 (m : ℝ)) := Real.rpow_le_rpow_of_exponent_le (by norm_num) h1
            _ = (m : ℝ) := Real.rpow_logb (by norm_num) (by norm_num) (by exact_mod_cast (by omega : 0 < m)),
         logb_logb_ge_of_double_pow⟩
      by_cases hcond : (2 : ℝ) ^ (2 ^ (d + 1)) ≤ (m : ℝ)
      · simp only [hcond, hiff.mpr hcond, ↓reduceIte, ← logb_div_pow_eq hlogm_pos]
        field_simp [ne_of_gt hlogm_pos]; ring
      · simp only [hcond, show ¬ ((d : ℝ) + 1 ≤ Real.logb 2 (Real.logb 2 (m : ℝ))) from fun h => hcond (hiff.mp h),
          ↓reduceIte]; field_simp [ne_of_gt hlogm_pos]; ring
    rw [hsimp] at h41
    have hb_ge : (1 / 6 : ℝ) * hLNBP d (m : ℝ) ≤ (bLNBP d m : ℝ) := by
      unfold bLNBP; simp only [hm4, ↓reduceIte]; exact Nat.le_ceil _
    exact ⟨h41, by linarith⟩
  refine ⟨fun hb m hm4 => hlnbp_part δ hb m hm4, fun {b} hb m hm4 => ?_⟩
  have hb0 : IsNeciporukFn (lnbpMeasure 0) b :=
    ⟨hb.1, fun f V hV => by rw [lnbpMeasure_zero_eq_bpMeasure]; exact hb.2 f V hV⟩
  have h52 := (hlnbp_part 0 hb0 m hm4).1
  have hlogm_ge2 : (2 : ℝ) ≤ Real.logb 2 (m : ℝ) := logb_ge_of_rpow_le (k := 2) (by norm_num; exact_mod_cast hm4)
  have hll_ge1 : (1 : ℝ) ≤ Real.logb 2 (Real.logb 2 (m : ℝ)) :=
    logb_ge_of_rpow_le (k := 1) (by norm_num; exact hlogm_ge2)
  have hll_le_5 : Real.logb 2 (Real.logb 2 (m : ℝ)) ≤
      5 * (Real.logb 2 (m : ℝ) / Real.logb 2 (Real.logb 2 (m : ℝ))) := by
    have hsq := sq_le_five_two_rpow (y := Real.logb 2 (Real.logb 2 (m : ℝ))) (by linarith)
    rw [Real.rpow_logb (by norm_num) (by norm_num) (by linarith)] at hsq
    rw [mul_div_assoc', le_div_iff₀ (by linarith)]; nlinarith
  have hh0_le : hLNBP 0 (m : ℝ) ≤ 5 * (Real.logb 2 (m : ℝ) / Real.logb 2 (Real.logb 2 (m : ℝ))) := by
    unfold hLNBP
    simp only [show (2 : ℝ) ^ (2 ^ (0 + 1)) ≤ (m : ℝ) by norm_num; exact_mod_cast hm4, ↓reduceIte,
      pow_zero, one_mul, Nat.cast_zero, sub_zero]
    exact max_le
      (by linarith [show (0 : ℝ) ≤ Real.logb 2 (m : ℝ) / Real.logb 2 (Real.logb 2 (m : ℝ)) by positivity]) hll_le_5
  have hbBP_ge : (1 / 6 : ℝ) * (Real.logb 2 (m : ℝ) / Real.logb 2 (Real.logb 2 (m : ℝ))) ≤ (bBP m : ℝ) := by
    unfold bBP; simp only [hm4, ↓reduceIte]; exact Nat.le_ceil _
  linarith

/-- **Theorem 7.4 (`thm7_4_lnbp_bp_neciporuk_barrier`):**
Universal Nečiporuk upper barrier for `δ-LNBP` and deterministic `BP`: for every `δ : Nat`,
every `n ≥ 8`, and every `f : BoolFn n`:
1. `(neciporukLB (lnbpMeasure δ) f : ℝ) ≤ 364 * gammaLNBP (n : ℝ) δ`;
2. `(neciporukLB bpMeasure f : ℝ) ≤ 728 * ((n : ℝ) ^ 2 / (Real.logb 2 (n : ℝ)) ^ 2)`. -/
theorem thm7_4_lnbp_bp_neciporuk_barrier (δ : Nat) {n : Nat} (hn : 8 ≤ n) (f : BoolFn n) :
    (neciporukLB (lnbpMeasure δ) f : ℝ) ≤ 364 * gammaLNBP (n : ℝ) δ ∧
    (neciporukLB bpMeasure f : ℝ) ≤ 728 * ((n : ℝ) ^ 2 / (Real.logb 2 (n : ℝ)) ^ 2) := by
  have hlogn_pos : (0 : ℝ) < Real.logb 2 (n : ℝ) := by
    linarith [logb_ge_of_rpow_le (k := 3) (by norm_num; exact_mod_cast hn : (2 : ℝ) ^ (3 : ℝ) ≤ (n : ℝ))]
  have hlnbp_any : ∀ d : Nat, (neciporukLB (lnbpMeasure d) f : ℝ) ≤ 364 * gammaLNBP (n : ℝ) d := by
    intro d; let h := hLNBP d; let x₀ : ℝ := (2 : ℝ) ^ (8 : Nat)
    have hlog_x0 : Real.logb 2 x₀ = 8 := by dsimp [x₀]; rw [logb_two_pow_nat]; norm_num
    have hh_nonneg : ∀ x : ℝ, 4 ≤ x → 0 ≤ h x := fun x hx => by
      have hlog : (2 : ℝ) ≤ Real.logb 2 x := logb_ge_of_rpow_le (k := 2) (by norm_num; exact hx)
      have hll : (1 : ℝ) ≤ Real.logb 2 (Real.logb 2 x) := logb_ge_of_rpow_le (k := 1) (by norm_num; exact hlog)
      dsimp only [h, hLNBP]; split_ifs; exact le_trans (by linarith) (le_max_right _ _); linarith
    have hh_log : ∀ x : ℝ, Real.logb 2 x₀ ≤ x → Real.logb 2 x ≤ h ((2 : ℝ) ^ x) := fun x _ => by
      dsimp only [h, hLNBP]; rw [logb_two_rpow]; split_ifs; exact le_max_right _ _; exact le_rfl
    have hcase2_nat : ∀ η v' : Nat, 2 ≤ η → 3 ≤ v' → 2 ^ η * (η + v') + η * v' * (η + v') ≤ η * 2 ^ (η + v') := by
      intro η v' hη hv'
      have hlin : 4 + 4 * v' + v' ^ 2 ≤ 4 * 2 ^ v' := by
        induction v' with
        | zero => omega
        | succ m ih =>
          by_cases hm3 : 3 ≤ m
          · have hih := ih hm3; rw [pow_succ' 2 m]; nlinarith
          · rw [show m = 2 by omega]; decide
      have h2t : ∀ t : Nat, 2 ≤ t → 2 * t ≤ 2 ^ t := fun t ht => by
        induction t with
        | zero => omega
        | succ m ih =>
          by_cases hm2 : 2 ≤ m
          · have hih := ih hm2; rw [pow_succ']; omega
          · rw [show m = 1 by omega]; decide
      have hη_pow : 4 * η ≤ 2 * 2 ^ η ∧ 4 ≤ 2 ^ η :=
        ⟨by have := h2t η hη; omega, Nat.pow_le_pow_right (by decide : 1 ≤ 2) hη⟩
      have hpow : 4 * (2 ^ η * (η + v') + η * v' * (η + v')) ≤ 4 * (η * 2 ^ (η + v')) := by
        rw [pow_add]
        have h1 : 4 * (2 ^ η * (η + v')) ≤ η * 2 ^ η * (4 + 2 * v') := by
          have := Nat.mul_le_mul_right (2 ^ η * v') hη; linarith
        have h2a : 4 * η * v' * η ≤ η * 2 ^ η * (2 * v') := by
          have := Nat.mul_le_mul_right (η * v') hη_pow.1; linarith
        have h2b : 4 * η * v' * v' ≤ η * 2 ^ η * v' ^ 2 := by
          have := Nat.mul_le_mul_right (η * v' ^ 2) hη_pow.2; linarith
        nlinarith [mul_le_mul_of_nonneg_left hlin (Nat.zero_le (η * 2 ^ η))]
      omega
    have hh_super : ∀ v v' : Nat, 1 ≤ v → 1 ≤ v' →
        x₀ ≤ (2 : ℝ) ^ (2 ^ v) → x₀ ≤ (2 : ℝ) ^ (2 ^ v') →
        h ((2 : ℝ) ^ (2 ^ v)) + h ((2 : ℝ) ^ (2 ^ v')) ≤ h ((2 : ℝ) ^ (2 ^ (v + v'))) := by
      intro v v' _ _ hv hv'
      have hge3 : ∀ w : Nat, x₀ ≤ (2 : ℝ) ^ (2 ^ w) → 3 ≤ w := fun w hw => by
        have hw' : (2 ^ 8 : Nat) ≤ 2 ^ (2 ^ w) := by dsimp only [x₀] at hw; exact_mod_cast hw
        have h8 : 8 ≤ 2 ^ w := (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp hw'
        by_contra hlt; have := Nat.pow_le_pow_right (by decide : 1 ≤ 2) (by omega : w ≤ 2); omega
      have hv3 := hge3 v hv; have hv'3 := hge3 v' hv'
      have heval : ∀ w : Nat, h ((2 : ℝ) ^ (2 ^ w)) =
          if d + 1 ≤ w then max ((2 : ℝ) ^ (w - d) / ((w - d : Nat) : ℝ)) (w : ℝ) else (w : ℝ) := fun w => by
        dsimp only [h, hLNBP]
        rw [show Real.logb 2 ((2 : ℝ) ^ (2 ^ w)) = (2 : ℝ) ^ w by
          rw [logb_two_pow_nat]; push_cast; rfl, logb_two_pow_nat]
        have hiff : ((2 : ℝ) ^ (2 ^ (d + 1)) ≤ (2 : ℝ) ^ (2 ^ w)) ↔ d + 1 ≤ w :=
          ⟨fun hle => (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp
              ((Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp (by exact_mod_cast hle)),
           fun hle => by
             exact_mod_cast Nat.pow_le_pow_right (by decide : 1 ≤ 2)
               (Nat.pow_le_pow_right (by decide : 1 ≤ 2) hle)⟩
        by_cases hdw : d + 1 ≤ w
        · simp only [hdw, hiff.mpr hdw, ↓reduceIte, ← Nat.cast_sub (by omega : d ≤ w)]
          rw [show (2 : ℝ) ^ w = (2 : ℝ) ^ d * (2 : ℝ) ^ (w - d) by rw [← pow_add]; congr 1; omega,
            mul_div_mul_left _ _ (by positivity)]
        · simp only [hdw, show ¬ ((2 : ℝ) ^ (2 ^ (d + 1)) ≤ (2 : ℝ) ^ (2 ^ w)) from
            fun hc => hdw (hiff.mp hc), ↓reduceIte]
      have hη2_of : ∀ w : Nat, 3 ≤ w → d + 1 ≤ w → (w : ℝ) < (2 : ℝ) ^ (w - d) / ((w - d : Nat) : ℝ) → 2 ≤ w - d :=
        fun w hw _ hgt => by
          by_contra hlt
          have h1 : (2 : ℝ) ^ (w - d) / ((w - d : Nat) : ℝ) = 2 := by rw [show w - d = 1 by omega]; norm_num
          have hwR : (3 : ℝ) ≤ (w : ℝ) := by exact_mod_cast hw
          linarith
      have hmix : ∀ w₁ w₂ : Nat, 3 ≤ w₁ → 3 ≤ w₂ → d + 1 ≤ w₁ →
          (w₁ : ℝ) < (2 : ℝ) ^ (w₁ - d) / ((w₁ - d : Nat) : ℝ) →
          (2 : ℝ) ^ (w₁ - d) / ((w₁ - d : Nat) : ℝ) + (w₂ : ℝ) ≤
            (2 : ℝ) ^ (w₁ + w₂ - d) / ((w₁ + w₂ - d : Nat) : ℝ) := fun w₁ w₂ hw1 hw2 hdw1 hgt => by
        let η := w₁ - d; have hη2 := hη2_of w₁ hw1 hdw1 hgt
        rw [show w₁ + w₂ - d = η + w₂ by omega, le_div_iff₀ (by exact_mod_cast (by omega : 0 < η + w₂))]; push_cast
        have hc2R : (2 : ℝ) ^ η * ((η : ℝ) + (w₂ : ℝ)) + (η : ℝ) * (w₂ : ℝ) * ((η : ℝ) + (w₂ : ℝ)) ≤
            (η : ℝ) * (2 : ℝ) ^ (η + w₂) := by exact_mod_cast hcase2_nat η w₂ hη2 hw2
        have hη_pos : (0 : ℝ) < (η : ℝ) := by exact_mod_cast (by omega : 0 < η)
        have hmul : ((2 : ℝ) ^ η / (η : ℝ) + (w₂ : ℝ)) * ((η : ℝ) + (w₂ : ℝ)) * (η : ℝ) =
            (2 : ℝ) ^ η * ((η : ℝ) + (w₂ : ℝ)) + (η : ℝ) * (w₂ : ℝ) * ((η : ℝ) + (w₂ : ℝ)) := by
          field_simp [ne_of_gt hη_pos]
        nlinarith
      have hlin_of : ∀ w : Nat, ¬ (d + 1 ≤ w ∧ (w : ℝ) < (2 : ℝ) ^ (w - d) / ((w - d : Nat) : ℝ)) →
          (if d + 1 ≤ w then max ((2 : ℝ) ^ (w - d) / ((w - d : Nat) : ℝ)) (w : ℝ) else (w : ℝ)) = (w : ℝ) :=
        fun w hnot => by split_ifs with h1; exact max_eq_right (le_of_not_gt fun hgt => hnot ⟨h1, hgt⟩); rfl
      rw [heval v, heval v', heval (v + v')]
      by_cases hv_big : d + 1 ≤ v ∧ (v : ℝ) < (2 : ℝ) ^ (v - d) / ((v - d : Nat) : ℝ)
      · by_cases hv'_big : d + 1 ≤ v' ∧ (v' : ℝ) < (2 : ℝ) ^ (v' - d) / ((v' - d : Nat) : ℝ)
        · simp only [hv_big.1, hv'_big.1, show d + 1 ≤ v + v' by omega, ↓reduceIte,
            max_eq_left (le_of_lt hv_big.2), max_eq_left (le_of_lt hv'_big.2)]
          refine le_trans ?_ (le_max_left _ _)
          let η := v - d; let η' := v' - d
          have hη2 := hη2_of v hv3 hv_big.1 hv_big.2; have hη'2 := hη2_of v' hv'3 hv'_big.1 hv'_big.2
          have hx2 : (2 : ℝ) ≤ (2 : ℝ) ^ η / (η : ℝ) := by
            have hvR : (3 : ℝ) ≤ (v : ℝ) := by exact_mod_cast hv3
            linarith [hv_big.2]
          have hy2 : (2 : ℝ) ≤ (2 : ℝ) ^ η' / (η' : ℝ) := by
            have hv'R : (3 : ℝ) ≤ (v' : ℝ) := by exact_mod_cast hv'3
            linarith [hv'_big.2]
          have hstep2 : ((2 : ℝ) ^ η / (η : ℝ)) * ((2 : ℝ) ^ η' / (η' : ℝ)) ≤
              (2 : ℝ) ^ (η + η') / ((η + η' : Nat) : ℝ) := by
            rw [div_mul_div_comm, ← pow_add]
            exact div_le_div_of_nonneg_left (by positivity) (by exact_mod_cast (by omega : 0 < η + η'))
              (by exact_mod_cast (by nlinarith : η + η' ≤ η * η'))
          have hstep3 : (2 : ℝ) ^ (η + η') / ((η + η' : Nat) : ℝ) ≤
              (2 : ℝ) ^ (v + v' - d) / ((v + v' - d : Nat) : ℝ) := by
            have h := two_pow_div_mono_of_ge_two (a := ((η + η' : Nat) : ℝ)) (b := ((v + v' - d : Nat) : ℝ))
              (by exact_mod_cast (by omega : 2 ≤ η + η'))
              (by exact_mod_cast (by omega : η + η' ≤ v + v' - d))
            rwa [Real.rpow_natCast, Real.rpow_natCast] at h
          exact le_trans (by nlinarith) (le_trans hstep2 hstep3)
        · rw [hlin_of v' hv'_big]
          simp only [hv_big.1, show d + 1 ≤ v + v' by omega, ↓reduceIte, max_eq_left (le_of_lt hv_big.2)]
          exact le_trans (hmix v v' hv3 hv'3 hv_big.1 hv_big.2) (le_max_left _ _)
      · rw [hlin_of v hv_big]
        by_cases hv'_big : d + 1 ≤ v' ∧ (v' : ℝ) < (2 : ℝ) ^ (v' - d) / ((v' - d : Nat) : ℝ)
        · simp only [hv'_big.1, show d + 1 ≤ v + v' by omega, ↓reduceIte, max_eq_left (le_of_lt hv'_big.2)]
          have h1 := hmix v' v hv'3 hv3 hv'_big.1 hv'_big.2; rw [Nat.add_comm v' v] at h1
          exact le_trans (by linarith) (le_max_left _ _)
        · rw [hlin_of v' hv'_big, show (v : ℝ) + (v' : ℝ) = ((v + v' : Nat) : ℝ) by push_cast; rfl]
          split_ifs; exact le_max_right _ _; exact le_rfl
    have hfl_le : h ((Nat.floor x₀ : Nat) : ℝ) ≤ 3 := by
      have hfeq : Nat.floor x₀ = 2 ^ 8 := by dsimp [x₀]; exact_mod_cast Nat.floor_natCast (2 ^ 8)
      rw [hfeq]; dsimp only [h, hLNBP]
      rw [show Real.logb 2 (((2 ^ 8 : Nat) : ℝ)) = 8 by rw [Nat.cast_pow, Nat.cast_ofNat, logb_two_pow_nat]; norm_num,
        logb_two_eight]
      split_ifs with hthr
      · refine max_le ?_ le_rfl
        have hd2 : d ≤ 2 := by
          by_contra hgt
          have h2 : 2 ^ 16 ≤ 2 ^ (2 ^ (d + 1)) :=
            Nat.pow_le_pow_right (by decide : 1 ≤ 2) (Nat.pow_le_pow_right (by decide : 1 ≤ 2) (by omega : 4 ≤ d + 1))
          have hthrN : 2 ^ (2 ^ (d + 1)) ≤ 2 ^ 8 := by exact_mod_cast hthr
          have h3 : 2 ^ 16 ≤ 2 ^ 8 := le_trans h2 hthrN
          norm_num at h3
        interval_cases d <;> norm_num
      · exact le_rfl
    have h2n_eq : ((n : ℝ) / Real.logb 2 (n : ℝ)) * h ((2 : ℝ) ^ n) = gammaLNBP (n : ℝ) d := by
      dsimp only [h, hLNBP, gammaLNBP]; rw [logb_two_pow_nat]
      have hiff : ((2 : ℝ) ^ (2 ^ (d + 1)) ≤ (2 : ℝ) ^ n) ↔ (2 : ℝ) ^ (d + 1) ≤ (n : ℝ) :=
        ⟨fun hle => by exact_mod_cast (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp (by exact_mod_cast hle),
         fun hle => by
           exact_mod_cast Nat.pow_le_pow_right (by decide : 1 ≤ 2) (by exact_mod_cast hle : 2 ^ (d + 1) ≤ n)⟩
      by_cases hc : (2 : ℝ) ^ (d + 1) ≤ (n : ℝ)
      · simp only [hc, hiff.mpr hc, ↓reduceIte]
        rw [mul_max_of_nonneg _ _ (by positivity)]
        congr 1
        · field_simp [ne_of_gt hlogn_pos]
        · field_simp [ne_of_gt hlogn_pos]
      · simp only [hc, show ¬ ((2 : ℝ) ^ (2 ^ (d + 1)) ≤ (2 : ℝ) ^ n) from fun h1 => hc (hiff.mp h1), ↓reduceIte]
        field_simp [ne_of_gt hlogn_pos]
    have h42 := lemma4_2_neciporuk_lb_meta_barrier (lnbpMeasure d) h x₀ 52 le_rfl (by norm_num)
      hh_nonneg ((hLNBP_mono_ge16 d).mono fun x hx => le_trans (by norm_num [x₀] : (16 : ℝ) ≤ x₀) hx) hh_log hh_super
      (fun b hb m hm => (prop7_3_lnbp_bp_neciporuk_fn_optimal d).1 hb m hm |>.1) (by rw [hlog_x0]; exact_mod_cast hn) f
    have hgam_nn : 0 ≤ gammaLNBP (n : ℝ) d := by
      unfold gammaLNBP; split_ifs; exact le_trans (Nat.cast_nonneg n) (le_max_right _ _); exact Nat.cast_nonneg n
    calc (neciporukLB (lnbpMeasure d) f : ℝ)
        ≤ 52 * (4 + h ((Nat.floor x₀ : Nat) : ℝ)) * gammaLNBP (n : ℝ) d := by rw [← h2n_eq]; linarith
      _ ≤ 364 * gammaLNBP (n : ℝ) d := by nlinarith
  refine ⟨hlnbp_any δ, ?_⟩
  rw [neciporukLB_eq_of_cost_eq (fun g => (lnbpMeasure_zero_eq_bpMeasure g).symm)]
  have hgam0 : gammaLNBP (n : ℝ) 0 ≤ 2 * ((n : ℝ) ^ 2 / (Real.logb 2 (n : ℝ)) ^ 2) := by
    unfold gammaLNBP
    simp only [show (2 : ℝ) ^ (0 + 1) ≤ (n : ℝ) by norm_num; exact_mod_cast (by omega : 2 ≤ n), ↓reduceIte,
      pow_zero, one_mul, Nat.cast_zero, sub_zero, ← sq]
    refine max_le (by linarith [show (0 : ℝ) ≤ (n : ℝ) ^ 2 / (Real.logb 2 (n : ℝ)) ^ 2 by positivity]) ?_
    rw [mul_div_assoc', le_div_iff₀ (by positivity)]
    have hsq_le : (Real.logb 2 (n : ℝ)) ^ 2 ≤ 2 * (n : ℝ) := by
      by_cases hn16 : 16 ≤ n
      · have h2 := pow_le_pow_left₀ (le_of_lt hlogn_pos)
          (logb_le_sqrt_of_ge16 (x := (n : ℝ)) (by exact_mod_cast hn16)) 2
        rw [Real.sq_sqrt (Nat.cast_nonneg n)] at h2; linarith
      · have hlog4 := logb_le_of_le_rpow (k := 4) (x := (n : ℝ)) (by exact_mod_cast (by omega : 0 < n))
          (by norm_num; exact_mod_cast (by omega : n ≤ 16))
        have hn8R : (8 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
        nlinarith
    nlinarith [Nat.cast_nonneg (α := ℝ) n]
  linarith [hlnbp_any 0]

/-! ## Section 3: Section 8 — `δ-LNBF` & Full-Basis Binary Formulas `BF` (`[BGMS16-E6]`) -/

/-- Number of variable leaves of a `B2Form m` labeled by variables in block `V`. -/
def b2BlockLeaves {m : Nat} (V : Finset (Fin m)) : B2Form m → Nat
  | .const _ => 0
  | .var i => if i ∈ V then 1 else 0
  | .gate _ l r => b2BlockLeaves V l + b2BlockLeaves V r

/-- Sum of `b2BlockLeaves` across disjoint blocks is at most `φ.leafSize`. -/
theorem sum_b2BlockLeaves_le {m p : Nat} {V : Fin p → Finset (Fin m)}
    (hdisj : Pairwise fun i j => Disjoint (V i) (V j)) (φ : B2Form m) :
    ∑ i : Fin p, b2BlockLeaves (V i) φ ≤ φ.leafSize := by
  induction φ with
  | const _ => simp [b2BlockLeaves, B2Form.leafSize]
  | var x =>
    simp only [b2BlockLeaves, B2Form.leafSize]
    by_cases hex : ∃ i : Fin p, x ∈ V i
    · rcases hex with ⟨i₀, hi₀⟩
      rw [Finset.sum_eq_single i₀]
      · simp [hi₀]
      · intro j _ hne; simp [Finset.disjoint_left.mp (hdisj hne.symm) hi₀]
      · intro h; exact absurd (Finset.mem_univ i₀) h
    · push Not at hex; simp [hex]
  | gate _ l r ihl ihr =>
    simp only [b2BlockLeaves, B2Form.leafSize, Finset.sum_add_distrib]
    exact Nat.add_le_add ihl ihr

/-- Every variable `i` on which `f` depends must appear as a leaf of any `B2Form (n + δ)`
computing `f` as a `δ-LNBF`. -/
theorem exists_leaf_of_dependsOn_lnbf {n δ : Nat} {φ : B2Form (n + δ)} {f : BoolFn n}
    (hφ : ComputesLNBF φ f) {i : Fin n} (hdep : DependsOn f i) :
    1 ≤ b2BlockLeaves {Fin.castAdd δ i} φ := by
  by_contra h0; have hz : b2BlockLeaves {Fin.castAdd δ i} φ = 0 := by omega
  rcases hdep with ⟨x, hne⟩
  let x' := Function.update x i (!x i)
  have heval_eq : ∀ (ψ : B2Form (n + δ)), b2BlockLeaves {Fin.castAdd δ i} ψ = 0 →
      ∀ b : Fin δ → Bool, ψ.eval (appendVec x b) = ψ.eval (appendVec x' b) := by
    intro ψ; induction ψ with
    | const _ => intro _ _; rfl
    | var j =>
      intro hj b; simp only [b2BlockLeaves, Finset.mem_singleton] at hj
      have hne_j : j ≠ Fin.castAdd δ i := by intro h; simp [h] at hj
      simp only [B2Form.eval, appendVec]
      split_ifs with hlt
      · have hne_i : (⟨j.val, hlt⟩ : Fin n) ≠ i := fun h =>
          hne_j (Fin.ext (show j.val = i.val from congrArg Fin.val h))
        simp [x', Function.update_of_ne hne_i]
      · rfl
    | gate op l r ihl ihr =>
      intro hlr b; simp only [b2BlockLeaves] at hlr
      simp only [B2Form.eval, ihl (by omega) b, ihr (by omega) b]
  have heq : existentialProj φ.eval x = existentialProj φ.eval x' := by
    unfold existentialProj; congr 1; apply propext; simp [heval_eq φ hz]
  rw [hφ x, hφ x'] at heq; exact hne heq

/-- Unary Boolean operator `Bool → Bool` encoded as `(f false, f true) : Bool × Bool`. -/
private def evalUnary (u : Bool × Bool) (b : Bool) : Bool := if b then u.2 else u.1

/-- **Sharp Structural-Induction `B2Form` Subfunction Bound (`b2Form_subfuncCount_le`, BGMS '16 §8):**
For every `φ : FMP82FullBasisFormulaCore.B2Form m` and every block `V ⊆ Fin m`:
1. if `b2BlockLeaves V φ = 0`, `subfuncCount φ.eval V ≤ 2`;
2. if `1 ≤ b2BlockLeaves V φ`,
   `subfuncCount φ.eval V ≤ 4 ^ (2 * b2BlockLeaves V φ - 1) ≤ 2 ^ (4 * b2BlockLeaves V φ)`. -/
theorem b2Form_subfuncCount_le {m : Nat} (V : Finset (Fin m)) (φ : B2Form m) :
    (b2BlockLeaves V φ = 0 → subfuncCount φ.eval V ≤ 2) ∧
    (1 ≤ b2BlockLeaves V φ →
      subfuncCount φ.eval V ≤ 4 ^ (2 * b2BlockLeaves V φ - 1) ∧
      subfuncCount φ.eval V ≤ 2 ^ (4 * b2BlockLeaves V φ)) := by
  classical
  -- Unary-wrapper structural induction invariant!
  have hind : ∀ ψ : B2Form m,
      (b2BlockLeaves V ψ = 0 → ∀ ρ : Fin m → Bool, ∃ c : Bool, subfunc ψ.eval V ρ = fun _ => c) ∧
      (1 ≤ b2BlockLeaves V ψ →
        ∃ F : Finset ((Fin m → Bool) → Bool), F.card ≤ 4 ^ (2 * b2BlockLeaves V ψ - 2) ∧
          ∀ ρ : Fin m → Bool, ∃ u : Bool × Bool, ∃ h ∈ F, subfunc ψ.eval V ρ = fun y => evalUnary u (h y)) := by
    intro ψ; induction ψ with
    | const c =>
      refine ⟨fun _ _ => ⟨c, rfl⟩, fun h => by simp [b2BlockLeaves] at h⟩
    | var i =>
      constructor
      · intro h0 ρ
        have hi : i ∉ V := by simp [b2BlockLeaves] at h0; exact h0
        exact ⟨ρ i, funext fun y => by simp [subfunc, restrictInput, B2Form.eval, hi]⟩
      · intro h1
        have hi : i ∈ V := by by_contra hni; simp [b2BlockLeaves, hni] at h1
        refine ⟨{fun y => y i}, by simp [b2BlockLeaves, hi],
          fun ρ => ⟨(false, true), fun y => y i, Finset.mem_singleton_self _, ?_⟩⟩
        funext y; simp [subfunc, restrictInput, B2Form.eval, hi, evalUnary]
    | gate op l r ihl ihr =>
      let sl := b2BlockLeaves V l; let sr := b2BlockLeaves V r
      constructor
      · intro h0 ρ
        simp only [b2BlockLeaves] at h0
        obtain ⟨cl, hcl⟩ := ihl.1 (by omega) ρ
        obtain ⟨cr, hcr⟩ := ihr.1 (by omega) ρ
        refine ⟨op cl cr, funext fun y => ?_⟩
        have hl := congrFun hcl y; have hr := congrFun hcr y
        simpa [subfunc, B2Form.eval] using congrArg₂ op hl hr
      · intro h1
        simp only [b2BlockLeaves] at h1 ⊢
        by_cases hsl : sl = 0
        · have hsr1 : 1 ≤ sr := by omega
          obtain ⟨Fr, hFrcard, hFr⟩ := ihr.2 hsr1
          refine ⟨Fr, by simpa [sl, hsl] using hFrcard, fun ρ => ?_⟩
          obtain ⟨cl, hcl⟩ := ihl.1 hsl ρ
          obtain ⟨ur, hr, hhr_mem, hhr⟩ := hFr ρ
          refine ⟨(op cl (evalUnary ur false), op cl (evalUnary ur true)), hr, hhr_mem, funext fun y => ?_⟩
          have hl := congrFun hcl y; have hrv := congrFun hhr y
          simp only [subfunc, B2Form.eval] at hl hrv ⊢
          rw [hl, hrv]; cases hr y <;> rfl
        · by_cases hsr : sr = 0
          · have hsl1 : 1 ≤ sl := by omega
            obtain ⟨Fl, hFlcard, hFl⟩ := ihl.2 hsl1
            refine ⟨Fl, by simpa [sr, hsr] using hFlcard, fun ρ => ?_⟩
            obtain ⟨cr, hcr⟩ := ihr.1 hsr ρ
            obtain ⟨ul, hl, hhl_mem, hhl⟩ := hFl ρ
            refine ⟨(op (evalUnary ul false) cr, op (evalUnary ul true) cr), hl, hhl_mem, funext fun y => ?_⟩
            have hlv := congrFun hhl y; have hr := congrFun hcr y
            simp only [subfunc, B2Form.eval] at hlv hr ⊢
            rw [hlv, hr]; cases hl y <;> rfl
          · have hsl1 : 1 ≤ sl := by omega
            have hsr1 : 1 ≤ sr := by omega
            obtain ⟨Fl, hFlcard, hFl⟩ := ihl.2 hsl1
            obtain ⟨Fr, hFrcard, hFr⟩ := ihr.2 hsr1
            let U : Finset (Bool × Bool) := Finset.univ
            let comb (p : ((Fin m → Bool) → Bool) × ((Fin m → Bool) → Bool) × (Bool × Bool) × (Bool × Bool)) :
                (Fin m → Bool) → Bool :=
              fun y => op (evalUnary p.2.2.1 (p.1 y)) (evalUnary p.2.2.2 (p.2.1 y))
            let F := (Fl ×ˢ (Fr ×ˢ (U ×ˢ U))).image comb
            refine ⟨F, ?_, fun ρ => ?_⟩
            · have hUcard : U.card = 4 := by simp [U]
              calc F.card ≤ (Fl ×ˢ (Fr ×ˢ (U ×ˢ U))).card := Finset.card_image_le
                _ = Fl.card * (Fr.card * (4 * 4)) := by simp [Finset.card_product, hUcard]
                _ ≤ 4 ^ (2 * sl - 2) * (4 ^ (2 * sr - 2) * 4 ^ 2) :=
                    Nat.mul_le_mul hFlcard (Nat.mul_le_mul hFrcard (by decide))
                _ = 4 ^ (2 * (sl + sr) - 2) := by
                    rw [← pow_add, ← pow_add]; congr 1; omega
            · obtain ⟨ul, hl, hhl_mem, hhl⟩ := hFl ρ
              obtain ⟨ur, hr, hhr_mem, hhr⟩ := hFr ρ
              refine ⟨(false, true), comb (hl, hr, ul, ur),
                Finset.mem_image.mpr ⟨(hl, hr, ul, ur),
                  Finset.mem_product.mpr ⟨hhl_mem, Finset.mem_product.mpr ⟨hhr_mem,
                    Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_univ _⟩⟩⟩, rfl⟩, ?_⟩
              funext y
              have hlv := congrFun hhl y; have hrv := congrFun hhr y
              simp only [subfunc, B2Form.eval] at hlv hrv ⊢
              rw [hlv, hrv]; simp [comb, evalUnary]
  constructor
  · intro h0
    have hsub : subfuncSet φ.eval V ⊆ (Finset.univ : Finset Bool).image (fun c _ => c) := by
      intro g hg; rcases Finset.mem_image.mp hg with ⟨ρ, _, rfl⟩
      obtain ⟨c, hc⟩ := (hind φ).1 h0 ρ
      exact Finset.mem_image.mpr ⟨c, Finset.mem_univ c, hc.symm⟩
    calc subfuncCount φ.eval V ≤ ((Finset.univ : Finset Bool).image (fun c (_ : Fin m → Bool) => c)).card :=
            Finset.card_le_card hsub
      _ ≤ 2 := le_trans Finset.card_image_le (by simp)
  · intro h1
    obtain ⟨F, hFcard, hF⟩ := (hind φ).2 h1
    let U : Finset (Bool × Bool) := Finset.univ
    let wrap (p : (Bool × Bool) × ((Fin m → Bool) → Bool)) : (Fin m → Bool) → Bool :=
      fun y => evalUnary p.1 (p.2 y)
    have hsub : subfuncSet φ.eval V ⊆ (U ×ˢ F).image wrap := by
      intro g hg; rcases Finset.mem_image.mp hg with ⟨ρ, _, rfl⟩
      obtain ⟨u, h, hh, heq⟩ := hF ρ
      exact Finset.mem_image.mpr ⟨(u, h), Finset.mem_product.mpr ⟨Finset.mem_univ u, hh⟩, heq.symm⟩
    have h4 : subfuncCount φ.eval V ≤ 4 ^ (2 * b2BlockLeaves V φ - 1) := by
      calc subfuncCount φ.eval V ≤ ((U ×ˢ F).image wrap).card := Finset.card_le_card hsub
        _ ≤ (U ×ˢ F).card := Finset.card_image_le
        _ = 4 * F.card := by simp [U, Finset.card_product]
        _ ≤ 4 * 4 ^ (2 * b2BlockLeaves V φ - 2) := Nat.mul_le_mul_left 4 hFcard
        _ = 4 ^ (2 * b2BlockLeaves V φ - 1) := by
            rw [← pow_succ']; congr 1; omega
    have h2 : 4 ^ (2 * b2BlockLeaves V φ - 1) ≤ 2 ^ (4 * b2BlockLeaves V φ) := by
      calc 4 ^ (2 * b2BlockLeaves V φ - 1)
          = (2 ^ 2) ^ (2 * b2BlockLeaves V φ - 1) := by norm_num
        _ = 2 ^ (2 * (2 * b2BlockLeaves V φ - 1)) := (pow_mul 2 2 _).symm
        _ ≤ 2 ^ (4 * b2BlockLeaves V φ) := Nat.pow_le_pow_right (by decide) (by omega)
    exact ⟨h4, le_trans h4 h2⟩

/-- Auxiliary real majorant `h_{LNBF_δ}(x) = max (log₂ x / 2^δ) (log₂ log₂ x)` (BGMS '16 §8). -/
noncomputable def hLNBF (δ : Nat) (x : ℝ) : ℝ :=
  max (Real.logb 2 x / (2 : ℝ) ^ δ) (Real.logb 2 (Real.logb 2 x))

/-- Canonical `δ-LNBF` Nečiporuk bounding function `b_{LNBF_δ}(m)` (BGMS '16 §8). -/
noncomputable def bLNBF (δ m : Nat) : Nat :=
  if 4 ≤ m then Nat.ceil ((1 / 4 : ℝ) * hLNBF δ (m : ℝ)) else 0

/-- Canonical full-basis `BF` Nečiporuk bounding function `b_{BF}(m) = b_{LNBF_0}(m)` (BGMS '16 §8). -/
noncomputable def bBF (m : Nat) : Nat := bLNBF 0 m

/-- **Repaired Proposition 8.1 (`prop8_1_bLNBF_bBF_isNeciporukFn`, `[BGMS16-E6]`):**
For every `δ : Nat`, `bLNBF δ ∈ N^{LNBF_δ}`, and in particular `bBF ∈ N^{BF}`, including the
outer-ceiling case `4 ≤ r ≤ 2^{2^{δ+1}}` (`[BGMS16-E6]` for `r < 2^{16}`). -/
theorem prop8_1_bLNBF_bBF_isNeciporukFn (δ : Nat) :
    IsNeciporukFn (lnbfMeasure δ) (bLNBF δ) ∧ IsNeciporukFn bfMeasure bBF := by
  have his_lnbf : ∀ d : Nat, IsNeciporukFn (lnbfMeasure d) (bLNBF d) := by
    intro d
    have hmono : MonotoneOn (bLNBF d) {m : Nat | 1 ≤ m} := fun a _ b _ hab => by
      unfold bLNBF; split_ifs with h1 h2
      · apply Nat.ceil_mono; apply mul_le_mul_of_nonneg_left _ (by norm_num); unfold hLNBF
        have hlog : Real.logb 2 (a : ℝ) ≤ Real.logb 2 (b : ℝ) :=
          Real.logb_le_logb_of_le (by norm_num) (by exact_mod_cast (by omega : 0 < a)) (by exact_mod_cast hab)
        have hloga : (2 : ℝ) ≤ Real.logb 2 (a : ℝ) := logb_ge_of_rpow_le (k := 2) (by norm_num; exact_mod_cast h1)
        exact max_le_max (div_le_div_of_nonneg_right hlog (by positivity))
          (Real.logb_le_logb_of_le (by norm_num) (by linarith) hlog)
      · omega
      · exact Nat.zero_le _
      · exact le_rfl
    refine ⟨hmono, fun {n p} f V hV => ?_⟩
    obtain ⟨φ, hφsz, hφcomp⟩ := exists_min_lnbf (δ := d) f
    let W : Fin p → Finset (Fin (n + d)) := fun i => (V i).map (Fin.castAddEmb d)
    have hWdisj : Pairwise fun i j => Disjoint (W i) (W j) := fun i j hij => by
      show Disjoint (W i) (W j); rw [Finset.disjoint_left]; intro u h1 h2
      rcases Finset.mem_map.mp h1 with ⟨v₁, hv₁, rfl⟩; rcases Finset.mem_map.mp h2 with ⟨v₂, hv₂, heq⟩
      exact Finset.disjoint_left.mp (hV.2.1 hij) hv₁ ((Fin.castAddEmb d).injective heq.symm ▸ hv₂)
    have hblk : ∀ i : Fin p, bLNBF d (subfuncCount f (V i)) ≤ b2BlockLeaves (W i) φ := by
      intro i; classical
      let r := subfuncCount f (V i); let s := b2BlockLeaves (W i) φ
      let Vdep := (V i).filter (BGMS16AbstractNeciporukMetaCore.DependsOn f)
      have hVdep_le : Vdep.card ≤ s := by
        have hsub_gen : ∀ (ψ : B2Form (n + d)),
            ∑ v ∈ Vdep, b2BlockLeaves {Fin.castAdd d v} ψ ≤ b2BlockLeaves (W i) ψ := fun ψ => by
          induction ψ with
          | const _ => simp [b2BlockLeaves]
          | var x =>
            simp only [b2BlockLeaves, Finset.mem_singleton]
            by_cases hex : ∃ v ∈ Vdep, x = Fin.castAdd d v
            · rcases hex with ⟨v₀, hv₀, rfl⟩
              have hmemW : Fin.castAdd d v₀ ∈ W i := Finset.mem_map.mpr ⟨v₀, (Finset.mem_filter.mp hv₀).1, rfl⟩
              rw [Finset.sum_eq_single v₀ (fun v' _ hne => by simp [Fin.castAdd_inj, hne.symm]) (fun h => absurd hv₀ h)]
              simp [hmemW]
            · push Not at hex; rw [Finset.sum_eq_zero fun v hv => by simp [hex v hv]]; exact Nat.zero_le _
          | gate _ _ _ ihl ihr => simp only [b2BlockLeaves, Finset.sum_add_distrib]; exact Nat.add_le_add ihl ihr
        calc Vdep.card = ∑ _v ∈ Vdep, 1 := by simp
          _ ≤ ∑ v ∈ Vdep, b2BlockLeaves {Fin.castAdd d v} φ :=
              Finset.sum_le_sum fun v hv => exists_leaf_of_dependsOn_lnbf hφcomp (Finset.mem_filter.mp hv).2
          _ ≤ s := hsub_gen φ
      have hr_le_22s : r ≤ 2 ^ (2 ^ s) := by
        have h1 := prop2_2_subfuncCount_sdiff_indep f (V := V i) Finset.sdiff_subset fun v hv hd =>
          (Finset.mem_sdiff.mp hv).2 (Finset.mem_filter.mpr ⟨(Finset.mem_sdiff.mp hv).1, hd⟩)
        have h2 : V i \ (V i \ Vdep) = Vdep := by ext v; simp [Vdep]
        rw [h2] at h1
        calc r = subfuncCount f Vdep := h1
          _ ≤ 2 ^ (2 ^ Vdep.card) := le_trans (lemma2_1_subfuncCount_le f Vdep) (min_le_left _ _)
          _ ≤ 2 ^ (2 ^ s) := Nat.pow_le_pow_right (by decide) (Nat.pow_le_pow_right (by decide) hVdep_le)
      unfold bLNBF; split_ifs with hr4
      · have hs1 : 1 ≤ s := by by_contra h0; rw [show s = 0 by omega] at hr_le_22s; norm_num at hr_le_22s; omega
        have hlogr_ge2 : (2 : ℝ) ≤ Real.logb 2 (r : ℝ) := logb_ge_of_rpow_le (k := 2) (by norm_num; exact_mod_cast hr4)
        have hll_le_s : Real.logb 2 (Real.logb 2 (r : ℝ)) ≤ (s : ℝ) := by
          have h1 : Real.logb 2 (r : ℝ) ≤ (2 : ℝ) ^ s := by
            simpa [Nat.cast_pow] using logb_le_of_le_pow (k := 2 ^ s) (by exact_mod_cast (by omega : 0 < r))
              (by exact_mod_cast hr_le_22s)
          exact logb_le_of_le_pow (k := s) (by linarith) h1
        apply Nat.ceil_le.mpr; unfold hLNBF; rw [mul_max_of_nonneg _ _ (by norm_num)]
        refine max_le ?_ (by linarith [Nat.cast_nonneg (α := ℝ) s])
        have h27 : r ≤ (subfuncCount φ.eval (W i)) ^ (2 ^ d) := by
          have hfeq : existentialProj φ.eval = f := funext hφcomp
          simpa [r, W, hfeq] using (lemma2_7_proof_checker_subfuncCount φ.eval (V i)).2
        have hr_le : r ≤ 2 ^ (4 * s * 2 ^ d) := calc
          r ≤ (subfuncCount φ.eval (W i)) ^ (2 ^ d) := h27
          _ ≤ (2 ^ (4 * s)) ^ (2 ^ d) := Nat.pow_le_pow_left ((b2Form_subfuncCount_le (W i) φ).2 hs1).2 _
          _ = 2 ^ (4 * s * 2 ^ d) := (pow_mul 2 (4 * s) (2 ^ d)).symm
        have hlog_le : Real.logb 2 (r : ℝ) ≤ 4 * (s : ℝ) * (2 : ℝ) ^ d := by
          have := logb_le_of_le_pow (k := 4 * s * 2 ^ d) (x := (r : ℝ)) (by exact_mod_cast (by omega : 0 < r))
            (by exact_mod_cast hr_le)
          push_cast at this; linarith
        have hdiv : Real.logb 2 (r : ℝ) / (2 : ℝ) ^ d ≤ 4 * (s : ℝ) := by rw [div_le_iff₀ (by positivity)]; linarith
        linarith
      · exact Nat.zero_le _
    exact le_trans (Finset.sum_le_sum fun i _ => hblk i) (le_trans (sum_b2BlockLeaves_le hWdisj φ) hφsz)
  refine ⟨his_lnbf δ, (his_lnbf 0).1, fun f V hV => ?_⟩
  rw [← lnbfMeasure_zero_eq_bfMeasure]; exact (his_lnbf 0).2 f V hV

/-- **Proposition 8.2 (`prop8_2_isa_lnbf_bf_lb`):**
For every `n ≥ 32` and every nondeterminism schedule `Δ : Nat → Nat`:
1. `(1 / 2048 : ℝ) * max ((n : ℝ) ^ 2 / ((2 : ℝ) ^ (Δ n) * Real.logb 2 (n : ℝ))) (n : ℝ) ≤
    neciporukLB (lnbfMeasure (Δ n)) (isaFamily n)`;
2. `(1 / 2048 : ℝ) * ((n : ℝ) ^ 2 / Real.logb 2 (n : ℝ)) ≤ neciporukLB bfMeasure (isaFamily n)`. -/
theorem prop8_2_isa_lnbf_bf_lb (Δ : Nat → Nat) {n : Nat} (hn : 32 ≤ n) :
    (1 / 2048 : ℝ) * max ((n : ℝ) ^ 2 / ((2 : ℝ) ^ (Δ n) * Real.logb 2 (n : ℝ))) (n : ℝ) ≤
      (neciporukLB (lnbfMeasure (Δ n)) (isaFamily n) : ℝ) ∧
    (1 / 2048 : ℝ) * ((n : ℝ) ^ 2 / Real.logb 2 (n : ℝ)) ≤
      (neciporukLB bfMeasure (isaFamily n) : ℝ) := by
  have hn32R : (32 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hlogn_ge5 : (5 : ℝ) ≤ Real.logb 2 (n : ℝ) := logb_ge_of_rpow_le (k := 5) (by norm_num; exact hn)
  have hlogn_pos : (0 : ℝ) < Real.logb 2 (n : ℝ) := by linarith
  have hlog16 : Real.logb 2 (n : ℝ) / 16 ≤ Real.logb 2 ((n : ℝ) / 16) := by
    rw [Real.logb_div (by linarith) (by norm_num), logb_two_sixteen]; linarith
  have hlnbf_any : ∀ d : Nat,
      (1 / 2048 : ℝ) * max ((n : ℝ) ^ 2 / ((2 : ℝ) ^ d * Real.logb 2 (n : ℝ))) (n : ℝ) ≤
        (neciporukLB (lnbfMeasure d) (isaFamily n) : ℝ) := by
    intro d
    obtain ⟨p, q, V, _, _, h16q, _, hreal_q, hreal_p, hne, hpw, hcov, hsf⟩ :=
      lemma2_6_isaFamily_partition (by omega : 5 ≤ n)
    have hV : IsPartition V := ⟨hne, hpw, hcov⟩
    have h2q4 : 4 ≤ 2 ^ q := by have := Nat.pow_le_pow_right (by decide : 1 ≤ 2) (by omega : 2 ≤ q); omega
    have hsum_ge : (p : ℝ) * ((1 / 4 : ℝ) * hLNBF d ((2 ^ q : Nat) : ℝ)) ≤
        (neciporukLB (lnbfMeasure d) (isaFamily n) : ℝ) := by
      have hlb := sum_le_neciporukLB (f := isaFamily n) (prop8_1_bLNBF_bBF_isNeciporukFn d).1 hV
      have hlbR : ((∑ i : Fin (p + 1), bLNBF d (subfuncCount (isaFamily n) (V i)) : Nat) : ℝ) ≤
          (neciporukLB (lnbfMeasure d) (isaFamily n) : ℝ) := by exact_mod_cast hlb
      refine le_trans ?_ hlbR
      rw [Fin.sum_univ_castSucc, Nat.cast_add, Nat.cast_sum]
      calc (p : ℝ) * ((1 / 4 : ℝ) * hLNBF d ((2 ^ q : Nat) : ℝ))
          = ∑ _i : Fin p, ((1 / 4 : ℝ) * hLNBF d ((2 ^ q : Nat) : ℝ)) := by simp [Finset.sum_const, nsmul_eq_mul]
        _ ≤ ∑ i : Fin p, (bLNBF d (subfuncCount (isaFamily n) (V (Fin.castSucc i))) : ℝ) :=
            Finset.sum_le_sum fun i _ => by rw [hsf i]; unfold bLNBF; simp only [h2q4, ↓reduceIte]; exact Nat.le_ceil _
        _ ≤ _ := le_add_of_nonneg_right (Nat.cast_nonneg _)
    have hh_ge : (1 / 16 : ℝ) * max ((n : ℝ) / (2 : ℝ) ^ d) (Real.logb 2 (n : ℝ)) ≤ hLNBF d ((2 ^ q : Nat) : ℝ) := by
      unfold hLNBF; rw [show Real.logb 2 ((2 ^ q : Nat) : ℝ) = (q : ℝ) by push_cast; exact logb_two_pow_nat q,
        mul_max_of_nonneg _ _ (by norm_num)]
      refine max_le_max ?_ (le_trans (by linarith) (Real.logb_le_logb_of_le (by norm_num) (by linarith) hreal_q))
      rw [show (1 / 16 : ℝ) * ((n : ℝ) / (2 : ℝ) ^ d) = ((n : ℝ) / 16) / (2 : ℝ) ^ d by ring]
      exact div_le_div_of_nonneg_right hreal_q (by positivity)
    have hEq : ((n : ℝ) / (32 * Real.logb 2 (n : ℝ))) *
        ((1 / 4 : ℝ) * ((1 / 16 : ℝ) * max ((n : ℝ) / (2 : ℝ) ^ d) (Real.logb 2 (n : ℝ)))) =
        (1 / 2048 : ℝ) * max ((n : ℝ) ^ 2 / ((2 : ℝ) ^ d * Real.logb 2 (n : ℝ))) (n : ℝ) := by
      rw [← mul_assoc, ← mul_assoc, show ((n : ℝ) / (32 * Real.logb 2 (n : ℝ))) * (1 / 4 : ℝ) * (1 / 16 : ℝ) =
        (1 / 2048 : ℝ) * ((n : ℝ) / Real.logb 2 (n : ℝ)) by ring, mul_assoc, mul_max_of_nonneg _ _ (by positivity)]
      congr 1; congr 1
      · field_simp [ne_of_gt hlogn_pos]
      · field_simp [ne_of_gt hlogn_pos]
    exact le_trans (hEq ▸ mul_le_mul hreal_p
        (mul_le_mul_of_nonneg_left hh_ge (by norm_num)) (by positivity) (Nat.cast_nonneg p))
      hsum_ge
  refine ⟨hlnbf_any (Δ n), ?_⟩
  rw [neciporukLB_eq_of_cost_eq (fun f => (lnbfMeasure_zero_eq_bfMeasure f).symm)]
  exact le_trans (mul_le_mul_of_nonneg_left (by simp only [pow_zero, one_mul]; exact le_max_left _ _) (by norm_num))
    (hlnbf_any 0)

/-- **Proposition 8.3 (`prop8_3_lnbf_bf_neciporuk_fn_optimal`):**
For every `δ : Nat` and every `b ∈ N^{LNBF_δ}`, `(b m : ℝ) ≤ 60 * hLNBF δ m ≤ 240 * bLNBF δ m`
for all `m ≥ 4`. In particular, every `b ∈ N^{BF}` satisfies `(b m : ℝ) ≤ 240 * bBF m` for `m ≥ 4`. -/
theorem prop8_3_lnbf_bf_neciporuk_fn_optimal (δ : Nat) :
    (∀ {b : Nat → Nat}, IsNeciporukFn (lnbfMeasure δ) b → ∀ m : Nat, 4 ≤ m →
      (b m : ℝ) ≤ 60 * hLNBF δ (m : ℝ) ∧ (b m : ℝ) ≤ 240 * (bLNBF δ m : ℝ)) ∧
    (∀ {b : Nat → Nat}, IsNeciporukFn bfMeasure b → ∀ m : Nat, 4 ≤ m →
      (b m : ℝ) ≤ 240 * (bBF m : ℝ)) := by
  have hlnbf_part : ∀ (d : Nat) {b : Nat → Nat}, IsNeciporukFn (lnbfMeasure d) b → ∀ m : Nat, 4 ≤ m →
      (b m : ℝ) ≤ 60 * hLNBF d (m : ℝ) ∧ (b m : ℝ) ≤ 240 * (bLNBF d m : ℝ) := by
    intro d b hb m hm4
    let g (x : ℝ) : ℝ := 15 * (2 : ℝ) ^ x * max ((2 : ℝ) ^ (x - (d : ℝ))) x
    have hg_mono : MonotoneOn g (Set.Ici (1 : ℝ)) := fun x hx y _ hxy =>
      mul_le_mul (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le (by norm_num) hxy) (by norm_num))
        (max_le_max (Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)) hxy)
        (le_trans (by linarith [Set.mem_Ici.mp hx]) (le_max_right _ _)) (by positivity)
    have hg_isa : ∀ k : Nat, 1 ≤ k → ((lnbfMeasure d).cost (isaFn k k) : ℝ) ≤ g (k : ℝ) := fun k hk => by
      have hcast : (((lnbfMeasure d).cost (isaFn k k) : Nat) : ℝ) ≤
          12 * (2 : ℝ) ^ k * max ((2 : ℝ) ^ (k - d)) (k : ℝ) + 3 * (2 : ℝ) ^ k := by
        simpa [Nat.cast_max] using (show ((lnbfMeasure d).cost (isaFn k k) : ℝ) ≤
          ((12 * 2 ^ k * max (2 ^ (k - d)) k + 3 * 2 ^ k : Nat) : ℝ) by exact_mod_cast thm5_1_isa_lnbf d k k hk hk)
      have hpow_le : (2 : ℝ) ^ (k - d) ≤ max ((2 : ℝ) ^ ((k : ℝ) - (d : ℝ))) (k : ℝ) := by
        by_cases hdk : d ≤ k
        · rw [← Real.rpow_natCast, Nat.cast_sub hdk]; exact le_max_left _ _
        · rw [show k - d = 0 by omega, pow_zero]; exact le_trans (by exact_mod_cast hk) (le_max_right _ _)
      have hmax_le : max ((2 : ℝ) ^ (k - d)) (k : ℝ) ≤ max ((2 : ℝ) ^ ((k : ℝ) - (d : ℝ))) (k : ℝ) :=
        max_le hpow_le (le_max_right _ _)
      have h1_le : (1 : ℝ) ≤ max ((2 : ℝ) ^ ((k : ℝ) - (d : ℝ))) (k : ℝ) :=
        le_trans (by exact_mod_cast hk) (le_max_right _ _)
      dsimp only [g]; rw [Real.rpow_natCast]; nlinarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 2) k]
    have hg_dbl : ∀ k : Nat, 1 ≤ k → g ((k + 1 : Nat) : ℝ) ≤ 4 * g (k : ℝ) := fun k hk => by
      dsimp only [g]
      have h2k1 : (2 : ℝ) ^ ((k + 1 : Nat) : ℝ) = 2 * (2 : ℝ) ^ (k : ℝ) := by
        rw [Real.rpow_natCast, Real.rpow_natCast, pow_succ']
      have h2sub : (2 : ℝ) ^ (((k + 1 : Nat) : ℝ) - (d : ℝ)) = 2 * (2 : ℝ) ^ ((k : ℝ) - (d : ℝ)) := by
        rw [show ((k + 1 : Nat) : ℝ) - (d : ℝ) = ((k : ℝ) - (d : ℝ)) + 1 by push_cast; ring,
          Real.rpow_add (by norm_num), Real.rpow_one]; ring
      have hlin : ((k + 1 : Nat) : ℝ) ≤ 2 * (k : ℝ) := by
        have hkR : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
        push_cast; linarith
      have hm : max ((2 : ℝ) ^ (((k + 1 : Nat) : ℝ) - (d : ℝ))) ((k + 1 : Nat) : ℝ) ≤
          2 * max ((2 : ℝ) ^ ((k : ℝ) - (d : ℝ))) (k : ℝ) := by
        rw [h2sub, mul_max_of_nonneg _ _ (by norm_num)]
        exact max_le (le_max_left _ _) (le_trans hlin (le_max_right _ _))
      rw [h2k1]; nlinarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 2) k, Real.rpow_natCast (2 : ℝ) k]
    have h41 := lemma4_1_neciporuk_fn_ub (lnbfMeasure d) g 4 (by norm_num) hg_mono hg_isa hg_dbl hb hm4
    have hlogm_pos : (0 : ℝ) < Real.logb 2 (m : ℝ) := by
      linarith [logb_ge_of_rpow_le (k := 2) (by norm_num; exact_mod_cast hm4 : (2 : ℝ) ^ (2 : ℝ) ≤ (m : ℝ))]
    have hsimp : 4 * g (Real.logb 2 (Real.logb 2 (m : ℝ))) / Real.logb 2 (m : ℝ) = 60 * hLNBF d (m : ℝ) := by
      dsimp only [g, hLNBF]
      rw [Real.rpow_logb (by norm_num) (by norm_num) hlogm_pos, Real.rpow_sub (by norm_num),
        Real.rpow_logb (by norm_num) (by norm_num) hlogm_pos, Real.rpow_natCast]
      field_simp [ne_of_gt hlogm_pos]; ring
    rw [hsimp] at h41
    have hb_ge : (1 / 4 : ℝ) * hLNBF d (m : ℝ) ≤ (bLNBF d m : ℝ) := by
      unfold bLNBF; simp only [hm4, ↓reduceIte]; exact Nat.le_ceil _
    exact ⟨h41, by linarith⟩
  exact ⟨fun hb m hm4 => hlnbf_part δ hb m hm4, fun {b} hb m hm4 =>
    (hlnbf_part 0 ⟨hb.1, fun f V hV => by rw [lnbfMeasure_zero_eq_bfMeasure]; exact hb.2 f V hV⟩ m hm4).2⟩

/-- **Theorem 8.4 (`thm8_4_lnbf_bf_neciporuk_barrier`):**
Universal Nečiporuk upper barrier for `δ-LNBF` and full-basis binary formulas `BF`: for every
`δ : Nat`, every `n ≥ 8`, and every `f : BoolFn n`:
1. `(neciporukLB (lnbfMeasure δ) f : ℝ) ≤ 720 * max ((n : ℝ) ^ 2 / ((2 : ℝ) ^ δ * Real.logb 2 (n : ℝ))) (n : ℝ)`;
2. `(neciporukLB bfMeasure f : ℝ) ≤ 720 * ((n : ℝ) ^ 2 / Real.logb 2 (n : ℝ))`. -/
theorem thm8_4_lnbf_bf_neciporuk_barrier (δ : Nat) {n : Nat} (hn : 8 ≤ n) (f : BoolFn n) :
    (neciporukLB (lnbfMeasure δ) f : ℝ) ≤
      720 * max ((n : ℝ) ^ 2 / ((2 : ℝ) ^ δ * Real.logb 2 (n : ℝ))) (n : ℝ) ∧
    (neciporukLB bfMeasure f : ℝ) ≤ 720 * ((n : ℝ) ^ 2 / Real.logb 2 (n : ℝ)) := by
  have hlogn_pos : (0 : ℝ) < Real.logb 2 (n : ℝ) := by
    linarith [logb_ge_of_rpow_le (k := 3) (by norm_num; exact_mod_cast hn : (2 : ℝ) ^ (3 : ℝ) ≤ (n : ℝ))]
  have hlnbf_any : ∀ d : Nat,
      (neciporukLB (lnbfMeasure d) f : ℝ) ≤
        720 * max ((n : ℝ) ^ 2 / ((2 : ℝ) ^ d * Real.logb 2 (n : ℝ))) (n : ℝ) := by
    intro d; let h := hLNBF d; let x₀ : ℝ := (2 : ℝ) ^ (8 : Nat)
    have hlog_x0 : Real.logb 2 x₀ = 8 := by dsimp [x₀]; rw [logb_two_pow_nat]; norm_num
    have hh_nonneg : ∀ x : ℝ, 4 ≤ x → 0 ≤ h x := fun x hx => by
      have : (2 : ℝ) ≤ Real.logb 2 x := logb_ge_of_rpow_le (k := 2) (by norm_num; exact hx)
      exact le_trans (by positivity) (le_max_left _ _)
    have hh_mono : MonotoneOn h (Set.Ici x₀) := fun a ha b _ hab => by
      dsimp only [h, hLNBF]
      have hloga : (8 : ℝ) ≤ Real.logb 2 a := hlog_x0 ▸ Real.logb_le_logb_of_le (by norm_num) (by positivity) ha
      have hlog := Real.logb_le_logb_of_le (b := 2) (by norm_num) (lt_of_lt_of_le (by norm_num [x₀]) ha) hab
      exact max_le_max (div_le_div_of_nonneg_right hlog (by positivity))
        (Real.logb_le_logb_of_le (by norm_num) (by linarith) hlog)
    have hh_log : ∀ x : ℝ, Real.logb 2 x₀ ≤ x → Real.logb 2 x ≤ h ((2 : ℝ) ^ x) := fun x _ => by
      dsimp only [h, hLNBF]; rw [logb_two_rpow]; exact le_max_right _ _
    have hh_super : ∀ v v' : Nat, 1 ≤ v → 1 ≤ v' →
        x₀ ≤ (2 : ℝ) ^ (2 ^ v) → x₀ ≤ (2 : ℝ) ^ (2 ^ v') →
        h ((2 : ℝ) ^ (2 ^ v)) + h ((2 : ℝ) ^ (2 ^ v')) ≤ h ((2 : ℝ) ^ (2 ^ (v + v'))) := by
      intro v v' _ _ hv hv'
      have hge3 : ∀ w : Nat, x₀ ≤ (2 : ℝ) ^ (2 ^ w) → 3 ≤ w := fun w hw => by
        have hw' : (2 ^ 8 : Nat) ≤ 2 ^ (2 ^ w) := by dsimp only [x₀] at hw; exact_mod_cast hw
        have h8 : 8 ≤ 2 ^ w := (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp hw'
        by_contra hlt; have := Nat.pow_le_pow_right (by decide : 1 ≤ 2) (by omega : w ≤ 2); omega
      have heval : ∀ w : Nat, h ((2 : ℝ) ^ (2 ^ w)) = max ((2 : ℝ) ^ w / (2 : ℝ) ^ d) (w : ℝ) := fun w => by
        dsimp only [h, hLNBF]
        rw [show Real.logb 2 ((2 : ℝ) ^ (2 ^ w)) = (2 : ℝ) ^ w by
          rw [logb_two_pow_nat]; push_cast; rfl, logb_two_pow_nat]
      have hle_pow : ∀ w : Nat, max ((2 : ℝ) ^ w / (2 : ℝ) ^ d) (w : ℝ) ≤ (2 : ℝ) ^ w := fun w =>
        max_le (div_le_self (by positivity) (by exact_mod_cast Nat.one_le_two_pow))
          (by exact_mod_cast le_of_lt (Nat.lt_two_pow_self (n := w)))
      have hside : ∀ a b : Nat, 3 ≤ a → 3 ≤ b → (a : ℝ) < (2 : ℝ) ^ a / (2 : ℝ) ^ d →
          max ((2 : ℝ) ^ a / (2 : ℝ) ^ d) (a : ℝ) + max ((2 : ℝ) ^ b / (2 : ℝ) ^ d) (b : ℝ) ≤
            max ((2 : ℝ) ^ (a + b) / (2 : ℝ) ^ d) ((a + b : Nat) : ℝ) := fun a b ha hb hlt => by
        rw [max_eq_left (le_of_lt hlt)]
        have ha2 : (2 : ℝ) ≤ (2 : ℝ) ^ a / (2 : ℝ) ^ d := by
          have haR : (3 : ℝ) ≤ (a : ℝ) := by exact_mod_cast ha
          linarith
        have hb2 : (2 : ℝ) ≤ (2 : ℝ) ^ b := by
          have : 2 ^ 1 ≤ 2 ^ b := Nat.pow_le_pow_right (by decide) (by omega); exact_mod_cast this
        have hprod : ((2 : ℝ) ^ a / (2 : ℝ) ^ d) * (2 : ℝ) ^ b = (2 : ℝ) ^ (a + b) / (2 : ℝ) ^ d := by
          rw [div_mul_eq_mul_div, ← pow_add]
        calc (2 : ℝ) ^ a / (2 : ℝ) ^ d + max ((2 : ℝ) ^ b / (2 : ℝ) ^ d) (b : ℝ)
            ≤ (2 : ℝ) ^ a / (2 : ℝ) ^ d + (2 : ℝ) ^ b := add_le_add le_rfl (hle_pow b)
          _ ≤ ((2 : ℝ) ^ a / (2 : ℝ) ^ d) * (2 : ℝ) ^ b := by nlinarith
          _ = (2 : ℝ) ^ (a + b) / (2 : ℝ) ^ d := hprod
          _ ≤ max ((2 : ℝ) ^ (a + b) / (2 : ℝ) ^ d) ((a + b : Nat) : ℝ) := le_max_left _ _
      rw [heval v, heval v', heval (v + v')]
      by_cases h1 : (v : ℝ) < (2 : ℝ) ^ v / (2 : ℝ) ^ d
      · exact hside v v' (hge3 v hv) (hge3 v' hv') h1
      · by_cases h2 : (v' : ℝ) < (2 : ℝ) ^ v' / (2 : ℝ) ^ d
        · have hs := hside v' v (hge3 v' hv') (hge3 v hv) h2; rw [Nat.add_comm v' v] at hs; linarith
        · rw [max_eq_right (le_of_not_gt h1), max_eq_right (le_of_not_gt h2),
            show (v : ℝ) + (v' : ℝ) = ((v + v' : Nat) : ℝ) by push_cast; rfl]
          exact le_max_right _ _
    have hfl_le : h ((Nat.floor x₀ : Nat) : ℝ) ≤ 8 := by
      have hfeq : Nat.floor x₀ = 2 ^ 8 := by dsimp [x₀]; exact_mod_cast Nat.floor_natCast (2 ^ 8)
      rw [hfeq]; dsimp only [h, hLNBF]
      rw [show Real.logb 2 (((2 ^ 8 : Nat) : ℝ)) = 8 by rw [Nat.cast_pow, Nat.cast_ofNat, logb_two_pow_nat]; norm_num,
        logb_two_eight]
      exact max_le (div_le_self (by norm_num) (by exact_mod_cast Nat.one_le_two_pow)) (by norm_num)
    have h2n_eq : ((n : ℝ) / Real.logb 2 (n : ℝ)) * h ((2 : ℝ) ^ n) =
        max ((n : ℝ) ^ 2 / ((2 : ℝ) ^ d * Real.logb 2 (n : ℝ))) (n : ℝ) := by
      dsimp only [h, hLNBF]; rw [logb_two_pow_nat, mul_max_of_nonneg _ _ (by positivity)]
      congr 1
      · field_simp [ne_of_gt hlogn_pos]
      · field_simp [ne_of_gt hlogn_pos]
    have h42 := lemma4_2_neciporuk_lb_meta_barrier (lnbfMeasure d) h x₀ 60 le_rfl (by norm_num)
      hh_nonneg hh_mono hh_log hh_super
      (fun b hb m hm => (prop8_3_lnbf_bf_neciporuk_fn_optimal d).1 hb m hm |>.1) (by rw [hlog_x0]; exact_mod_cast hn) f
    have hmax_nn : 0 ≤ max ((n : ℝ) ^ 2 / ((2 : ℝ) ^ d * Real.logb 2 (n : ℝ))) (n : ℝ) :=
      le_trans (Nat.cast_nonneg n) (le_max_right _ _)
    calc (neciporukLB (lnbfMeasure d) f : ℝ)
        ≤ 60 * (4 + h ((Nat.floor x₀ : Nat) : ℝ)) *
            max ((n : ℝ) ^ 2 / ((2 : ℝ) ^ d * Real.logb 2 (n : ℝ))) (n : ℝ) := by
            rw [← h2n_eq]; linarith
      _ ≤ 720 * max ((n : ℝ) ^ 2 / ((2 : ℝ) ^ d * Real.logb 2 (n : ℝ))) (n : ℝ) :=
          mul_le_mul_of_nonneg_right (by linarith) hmax_nn
  refine ⟨hlnbf_any δ, ?_⟩
  rw [neciporukLB_eq_of_cost_eq (fun g => (lnbfMeasure_zero_eq_bfMeasure g).symm)]
  have hmax0 : max ((n : ℝ) ^ 2 / ((2 : ℝ) ^ (0 : Nat) * Real.logb 2 (n : ℝ))) (n : ℝ) =
      (n : ℝ) ^ 2 / Real.logb 2 (n : ℝ) := by
    simp only [pow_zero, one_mul]; apply max_eq_left; rw [le_div_iff₀ hlogn_pos]
    have hlogn_le_n := logb_le_of_le_pow (k := n) (x := (n : ℝ)) (by exact_mod_cast (by omega : 0 < n))
      (by exact_mod_cast le_of_lt (Nat.lt_two_pow_self (n := n)))
    nlinarith [Nat.cast_nonneg (α := ℝ) n]
  exact hmax0 ▸ hlnbf_any 0

end PNP.BGMS16NondetBPAndFormulaLimitsTheorem
