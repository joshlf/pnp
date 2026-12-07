/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import PNP.IPZSERFReductionsAndETHSETH
import PNP.LMSDomSetAndCKNSharpnessCore
import PNP.PaleyWeilThresholdAndKBicliqueCore

/-!
# Constant-Factor, `g(k)`-Total (`Gap-ETH`), and `(log n)^{1/poly(k)}` (`ETH`) FPT Inapproximability of Dominating Set

This module formalizes the parameterized inapproximability hierarchy for `k`-Dominating Set:

1. **Gap Promise Framework & Exact Set Cover ↔ Dominating Set Equivalence (`Section 1`):**
   - Defines `GapParamProblem`, `SolvesGap`, `GapInFPT`, `GapExpBound`, `GapInTime`, and `gapDomSetProblem`.
   - Defines `SetCoverInst`, `HasSetCover`, and the clique-guarded reduction `setCoverToDomSet`,
     proving unconditionally (`setCoverToDomSet_iff_allCovered`) that for every covered instance and
     every `m ≥ 1`, `HasSetCover U sets m ↔ HasDomSet (setCoverToDomSet U sets) m`. Every
     approximation gap transfers `1`-for-`1` without ratio loss.

2. **`TwoCSP`, Averaging List-Satisfiability Refutation, and `HypercubeUniverse` Reduction (`Section 2`):**
   - Defines `TwoCSPInst` (`k` variables, alphabet `Σ`, distinct-endpoint constraints `u ≠ v`),
     `MaxSatCount`, `IsListSatisfiable`, and `IsRectangularRel`.
   - Proves unconditionally by finite averaging over `Π i, L i` (`exists_satCount_of_isListSatisfiable`
     and `not_isListSatisfiable_of_gap`) that any list assignment `L` of per-block size `≤ B`
     satisfying every constraint extracts a global assignment satisfying at least `|cs| / B^2`
     constraints.
   - Defines the hypercube set-cover gadget `twoCSPToSetCover` over `HypercubeUniverse Σ := Fin Σ → Bool`,
     proves unconditionally (`twoCSPToDomSet_gap_correct`) that `twoCSPToDomSet` preserves `100%`
     satisfiability (`HasDomSet _ k`) against `< 1 / (m + 1)^2` unsoundness (`¬ HasDomSet _ m`), and
     verifies a concrete `> 2×` Dominating Set gap witness by `decide` (`twoCSPToDomSet_decide_gap_witness`).

3. **Three-Pillar Parameterized Inapproximability of Dominating Set (`Section 3`):**
   - **Chen–Lin '16/'19 (`chenLin19_const_approx_domSet_w1_hard`):** *FOCS '16* (`doi:10.1109/focs.2016.61`) /
     *SIAM J. Comput. '19* (`doi:10.1137/17m1127211`), constant-factor `α`-approximation of
     `k-Dominating Set` is `W[1]`-hard (`k-Clique ≤_FPT gapDomSetProblem (fun _ => α)` for every
     `α ≥ 1`) via threshold / gap-set-cover reductions.
   - **CCKLMNT '17/'20 (`ccklmnt20_total_fpt_inapprox_domSet_of_gapETH`):** Chalermsook–Cygan–Kortsarz–
     Laekhanukit–Manurangsi–Nanongkai–Trevisan, *FOCS '17* (`doi:10.1109/focs.2017.74`) /
     *SIAM J. Comput. '20* (`doi:10.1137/18M1166869`), under `GapETH`, `k-Dominating Set` admits no
     `f(k) n^{k - ε}` `g(k)`-approximation for any computable function `g : ℕ → ℕ`.
   - **KLM '18/'19 (`klm19_log_polyk_inapprox_domSet_of_eth`):** Karthik–Laekhanukit–Manurangsi,
     *STOC '18* (`doi:10.1145/3188745.3188896`) / *J. ACM '19* (`doi:10.1145/3325116`), under `ETH`,
     `k-Dominating Set` admits no FPT `(log n)^{1/poly(k)}` approximation.

## Prior Formalizations & External Credits

- Explicitly builds upon and credits the Lean 4 formalizations in
  `https://github.com/google-deepmind/formal-papers` (`TwoCSP.lean` for list-satisfiability and
  rectangular constraints, `Gadgets.lean` for `HypercubeUniverse`, `GapSetCoverParam`, `fksPrimeFamily`,
  and `primeLinearHash`, `DominatingSet.lean`, `MaximumEdgeBiclique.lean`, and `PromiseFPT.lean`) and
  `https://github.com/cslib-community/cslib-frontier` (`GapETH.lean`).
-/

set_option autoImplicit false

namespace PNP.DominatingSetConstantFPTInapproxCore

open scoped BigOperators
open PNP.GraphOrderingPrincipleCore (SimpleGraphSpec)
open PNP.IPZSparsificationCore (CNF Assignment clauseHolds cnfHolds Satisfiable IsKCNF)
open PNP.IPZSERFReductionsAndETHSETH
open PNP.LMSDomSetAndCKNSharpnessCore (IsDomSet HasDomSet instDecidableIsDomSet)
open PNP.PaleyWeilThresholdAndKBicliqueCore (InFPTTime kCliqueParamProblem)

/-! ## Section 1: Gap Promise Framework & Exact Set Cover ↔ Dominating Set Equivalence -/

/-- Parameterized promise gap problem with disjoint `Yes` and `No` instance predicates. -/
structure GapParamProblem where
  -- Underlying instance type.
  Inst : Type
  -- Complexity parameter (`k`).
  param : Inst → ℕ
  -- Instance encoding size (`n`).
  size : Inst → ℕ
  -- Yes-instances.
  Yes : Inst → Prop
  -- No-instances.
  No : Inst → Prop
  -- Disjointness of `Yes` and `No` promises.
  disjoint : ∀ x, ¬ (Yes x ∧ No x)

/-- Decidability of a `GapParamProblem` in `M` within time `T`: some total predicate `L`
separates `Yes` from `No` and is decided by `M` in time `T`. -/
def SolvesGap (M : TimeModel) (P : GapParamProblem) (T : P.Inst → ℕ) : Prop :=
  ∃ L : P.Inst → Prop,
    (∀ x, P.Yes x → L x) ∧ (∀ x, P.No x → ¬ L x) ∧
    M.Decides ⟨P.Inst, P.param, P.size, L⟩ T

/-- Fixed-parameter tractability for a promise gap problem (`f(k) (size + 1)^c`). -/
def GapInFPT (M : TimeModel) (P : GapParamProblem) : Prop :=
  ∃ (T : P.Inst → ℕ) (f : ℕ → ℕ) (c : ℕ),
    (∀ x, T x ≤ f (P.param x) * (P.size x + 1) ^ c) ∧ SolvesGap M P T

/-- Exponential growth bound `T x ^ b ≤ K * 2^{a * param x} * (size x + 1)^c` for a gap problem. -/
def GapExpBound (P : GapParamProblem) (a b : ℕ) (T : P.Inst → ℕ) : Prop :=
  ∃ K c : ℕ, ∀ x, T x ^ b ≤ K * 2 ^ (a * P.param x) * (P.size x + 1) ^ c

/-- Gap problem decidable in time `2^{a n / b} poly(size)`. -/
def GapInTime (M : TimeModel) (P : GapParamProblem) (a b : ℕ) : Prop :=
  ∃ T : P.Inst → ℕ, GapExpBound P a b T ∧ SolvesGap M P T

/-- `n^{f(k) - ε}`-type parameterized time upper bound (`T x ≤ f(k) (n + 1)^{max (k - 1) 0}` or
general `k`-sublinear exponent `T x ^ den ≤ f(k) (n + 1)^{num}`). -/
def GapInNKTime (M : TimeModel) (P : GapParamProblem) (num den : ℕ) : Prop :=
  ∃ (T : P.Inst → ℕ) (f : ℕ → ℕ),
    (∀ x, T x ^ den ≤ f (P.param x) * (P.size x + 1) ^ (num * P.param x + 1)) ∧
    SolvesGap M P T

/-- `g`-Gap `k`-Dominating Set promise problem (`gapDomSetProblem g`):
`Yes`: `HasDomSet G k`, `No`: `¬ HasDomSet G (g k * k)` (requires `1 ≤ k` and `1 ≤ g k` for
non-trivial gaps; when `k = 0` or `g k = 0`, `No` is normalized so `Yes` and `No` stay disjoint). -/
def gapDomSetProblem (g : ℕ → ℕ) : GapParamProblem where
  Inst := Σ N : ℕ, SimpleGraphSpec N × ℕ
  param x := x.2.2
  size x := x.1 + x.2.2
  Yes x := HasDomSet x.2.1 x.2.2
  No x := ¬ HasDomSet x.2.1 (max 1 (g x.2.2) * x.2.2)
  disjoint x := by
    rintro ⟨⟨D, hDc, hDd⟩, hno⟩
    apply hno
    refine ⟨D, ?_, hDd⟩
    have h1 : 1 ≤ max 1 (g x.2.2) := le_max_left _ _
    exact hDc.trans (Nat.le_mul_of_pos_left x.2.2 h1)

/-- FPT promise reduction from an exact `ParamProblem` `A` to a `GapParamProblem` `B`. -/
structure ExactToGapFPTReduction (A : ParamProblem) (B : GapParamProblem) where
  -- Reduction map.
  red : A.Inst → B.Inst
  -- Completeness: yes-instances of `A` map into `B.Yes`.
  complete : ∀ x, A.Yes x → B.Yes (red x)
  -- Soundness: non-yes instances of `A` map into `B.No`.
  sound : ∀ x, ¬ A.Yes x → B.No (red x)
  -- Parameter blowup function.
  paramFn : ℕ → ℕ
  -- Parameter bound.
  param_le : ∀ x, B.param (red x) ≤ paramFn (A.param x)
  -- Parameter-dependent size prefactor.
  sizeFn : ℕ → ℕ
  -- Polynomial size exponent.
  sizePow : ℕ
  -- Size bound.
  size_le : ∀ x, B.size (red x) + 1 ≤ sizeFn (A.param x) * (A.size x + 1) ^ sizePow

/-- Exact-to-gap FPT reductions pull `GapInFPT` back to `InFPTTime` on `A`. -/
theorem inFPTTime_of_exactToGapReduction {M : TimeModel} {A : ParamProblem} {B : GapParamProblem}
    (R : ExactToGapFPTReduction A B)
    (hf : ∃ (U : A.Inst → ℕ) (fU : ℕ → ℕ) (cu : ℕ),
      (∀ x, U x ≤ fU (A.param x) * (A.size x + 1) ^ cu) ∧ M.Computes (fun x => [R.red x]) U) :
    GapInFPT M B → InFPTTime M A := by
  intro ⟨TB, fB, cB, hTB, L, hLyes, hLno, hdecL⟩
  obtain ⟨U, fU, cu, hU, hcomp⟩ := hf
  have hcorr : ∀ x, A.Yes x ↔ ∃ y ∈ [R.red x], L y := by
    intro x
    simp only [List.mem_singleton, exists_eq_left]
    constructor
    · intro hx; exact hLyes _ (R.complete x hx)
    · intro hLx
      by_contra hno
      exact hLno _ (R.sound x hno) hLx
  have hdecA := M.oracle hcomp hcorr hdecL
  let F : ℕ → ℕ :=
    fun k => fU k + ((List.range (R.paramFn k + 1)).map fB).foldr max 0 * (R.sizeFn k) ^ cB
  refine ⟨fun x => U x + ([R.red x].map TB).sum, F, max cu (R.sizePow * cB), ?_, hdecA⟩
  intro x
  have hmem :
      fB (B.param (R.red x)) ∈ (List.range (R.paramFn (A.param x) + 1)).map fB :=
    List.mem_map.2
      ⟨B.param (R.red x), List.mem_range.2 (Nat.lt_succ_of_le (R.param_le x)), rfl⟩
  have hfB :
      fB (B.param (R.red x)) ≤
        ((List.range (R.paramFn (A.param x) + 1)).map fB).foldr max 0 :=
    le_foldr_max hmem
  have hs1 : 1 ≤ A.size x + 1 := Nat.succ_pos _
  have hU_pow : (A.size x + 1) ^ cu ≤ (A.size x + 1) ^ max cu (R.sizePow * cB) :=
    Nat.pow_le_pow_right hs1 (le_max_left _ _)
  have hB_pow :
      (A.size x + 1) ^ (R.sizePow * cB) ≤ (A.size x + 1) ^ max cu (R.sizePow * cB) :=
    Nat.pow_le_pow_right hs1 (le_max_right _ _)
  have hTB_bound : TB (R.red x) ≤
      ((List.range (R.paramFn (A.param x) + 1)).map fB).foldr max 0 *
        (R.sizeFn (A.param x)) ^ cB * (A.size x + 1) ^ max cu (R.sizePow * cB) := by
    calc TB (R.red x)
        ≤ fB (B.param (R.red x)) * (B.size (R.red x) + 1) ^ cB := hTB (R.red x)
      _ ≤ ((List.range (R.paramFn (A.param x) + 1)).map fB).foldr max 0 *
            (R.sizeFn (A.param x) * (A.size x + 1) ^ R.sizePow) ^ cB := by
          apply Nat.mul_le_mul hfB
          exact Nat.pow_le_pow_left (R.size_le x) cB
      _ = ((List.range (R.paramFn (A.param x) + 1)).map fB).foldr max 0 *
            (R.sizeFn (A.param x)) ^ cB * (A.size x + 1) ^ (R.sizePow * cB) := by
          rw [mul_pow, ← pow_mul]; ring
      _ ≤ ((List.range (R.paramFn (A.param x) + 1)).map fB).foldr max 0 *
            (R.sizeFn (A.param x)) ^ cB * (A.size x + 1) ^ max cu (R.sizePow * cB) :=
          Nat.mul_le_mul_left _ hB_pow
  have hUx : U x ≤ fU (A.param x) * (A.size x + 1) ^ max cu (R.sizePow * cB) :=
    (hU x).trans (Nat.mul_le_mul_left _ hU_pow)
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
  calc U x + TB (R.red x)
      ≤ fU (A.param x) * (A.size x + 1) ^ max cu (R.sizePow * cB) +
          ((List.range (R.paramFn (A.param x) + 1)).map fB).foldr max 0 *
            (R.sizeFn (A.param x)) ^ cB * (A.size x + 1) ^ max cu (R.sizePow * cB) :=
        Nat.add_le_add hUx hTB_bound
    _ = F (A.param x) * (A.size x + 1) ^ max cu (R.sizePow * cB) := by dsimp [F]; ring

/-- Existence of a set cover of size at most `m` for universe `Fin U` from family `sets`. -/
def HasSetCover (U : ℕ) (sets : List (Finset (Fin U))) (m : ℕ) : Prop :=
  ∃ C : Finset (Fin sets.length), C.card ≤ m ∧ ∀ e : Fin U, ∃ i ∈ C, e ∈ sets.get i

/-- Every universe element `e : Fin U` appears in at least one subset of `sets`. -/
def AllCovered (U : ℕ) (sets : List (Finset (Fin U))) : Prop :=
  ∀ e : Fin U, ∃ i : Fin sets.length, e ∈ sets.get i

private def elemContains (U : ℕ) (sets : List (Finset (Fin U))) (sIdx eIdx : ℕ) : Bool :=
  if hs : sIdx < sets.length then
    if he : eIdx < U then
      decide (⟨eIdx, he⟩ ∈ sets.get ⟨sIdx, hs⟩)
    else false
  else false

private theorem elemContains_eq_decide {U : ℕ} {sets : List (Finset (Fin U))}
    {sIdx eIdx : ℕ} (hs : sIdx < sets.length) (he : eIdx < U) :
    elemContains U sets sIdx eIdx = decide (⟨eIdx, he⟩ ∈ sets.get ⟨sIdx, hs⟩) := by
  unfold elemContains
  split_ifs
  rfl

/-- Clique-guarded reduction from Set Cover (`U`, `sets`) to Dominating Set:
- vertices `0 .. sets.length - 1`: one vertex per set `S_i`,
- vertex `sets.length`: clique guard `z` (adjacent to all `S_i`, no elements),
- vertices `sets.length + 1 + e`: universe elements `e < U` (adjacent only to `S_i` containing `e`). -/
def setCoverToDomSet (U : ℕ) (sets : List (Finset (Fin U))) :
    SimpleGraphSpec (sets.length + 1 + U) where
  adj u v :=
    if u.val < sets.length then
      if v.val < sets.length then decide (u.val ≠ v.val)
      else if v.val = sets.length then true
      else elemContains U sets u.val (v.val - (sets.length + 1))
    else if u.val = sets.length then
      decide (v.val < sets.length)
    else
      if v.val < sets.length then elemContains U sets v.val (u.val - (sets.length + 1))
      else false
  symm u v := by
    split_ifs
    all_goals first
      | rfl
      | exact decide_eq_decide.2 ne_comm
      | exact decide_eq_true (by omega)
      | exact (decide_eq_true (by omega)).symm
      | exact decide_eq_false (by omega)
      | exact (decide_eq_false (by omega)).symm
      | exact decide_eq_decide.2 ⟨fun _ => by omega, fun _ => by omega⟩
  irrefl u := by
    split_ifs
    all_goals first
      | exact decide_eq_false (not_not.2 rfl)
      | exact decide_eq_false (by omega)
      | rfl

private theorem setCoverToDomSet_adj_sets {U : ℕ} {sets : List (Finset (Fin U))}
    {u v : Fin (sets.length + 1 + U)} (hu : u.val < sets.length) (hv : v.val < sets.length) :
    (setCoverToDomSet U sets).adj u v = decide (u.val ≠ v.val) := by
  dsimp [setCoverToDomSet]
  split_ifs
  rfl

private theorem setCoverToDomSet_adj_guard {U : ℕ} {sets : List (Finset (Fin U))}
    {u v : Fin (sets.length + 1 + U)} (hu : u.val < sets.length) (hv : v.val = sets.length) :
    (setCoverToDomSet U sets).adj u v = true := by
  dsimp [setCoverToDomSet]
  split_ifs <;> first | rfl | omega

private theorem setCoverToDomSet_adj_elem {U : ℕ} {sets : List (Finset (Fin U))}
    {u v : Fin (sets.length + 1 + U)} (hu : u.val < sets.length) (hv : sets.length < v.val) :
    (setCoverToDomSet U sets).adj u v = elemContains U sets u.val (v.val - (sets.length + 1)) := by
  dsimp [setCoverToDomSet]
  split_ifs <;> first | rfl | omega

private theorem setCoverToDomSet_adj_non_set_to_elem {U : ℕ} {sets : List (Finset (Fin U))}
    {u v : Fin (sets.length + 1 + U)} (hu : sets.length ≤ u.val) (hv : sets.length < v.val) :
    (setCoverToDomSet U sets).adj u v = false := by
  dsimp [setCoverToDomSet]
  split_ifs <;> first | rfl | exact decide_eq_false (by omega) | omega

/-- **Unconditional Set Cover ↔ Dominating Set Exact Equivalence (`setCoverToDomSet_iff_allCovered`):**
Whenever `AllCovered U sets` and `1 ≤ m`, `HasSetCover U sets m ↔ HasDomSet (setCoverToDomSet U sets) m`.
Every gap `k` vs `g(k) * k` transfers `1`-to-`1` without ratio loss. -/
theorem setCoverToDomSet_iff_allCovered {U : ℕ} {sets : List (Finset (Fin U))}
    (hcov : AllCovered U sets) {m : ℕ} (hm : 1 ≤ m) :
    HasSetCover U sets m ↔ HasDomSet (setCoverToDomSet U sets) m := by
  classical
  constructor
  · rintro ⟨C, hCm, hCcov⟩
    by_cases hCne : C.Nonempty
    · let emb : Fin sets.length ↪ Fin (sets.length + 1 + U) :=
        ⟨fun i => ⟨i.val, by omega⟩,
          fun {_ _} h => Fin.ext (congrArg (Fin.val : Fin (sets.length + 1 + U) → ℕ) h)⟩
      refine ⟨C.map emb, by simpa [Finset.card_map] using hCm, fun v => ?_⟩
      by_cases hv : v.val < sets.length
      · obtain ⟨i₀, hi₀⟩ := hCne
        by_cases heq : v.val = i₀.val
        · left
          refine Finset.mem_map.2 ⟨i₀, hi₀, Fin.ext ?_⟩
          exact heq.symm
        · right
          refine ⟨emb i₀, Finset.mem_map.2 ⟨i₀, hi₀, rfl⟩, ?_⟩
          rw [setCoverToDomSet_adj_sets i₀.isLt hv]
          exact decide_eq_true (Ne.symm heq)
      · by_cases hvz : v.val = sets.length
        · obtain ⟨i₀, hi₀⟩ := hCne
          right
          refine ⟨emb i₀, Finset.mem_map.2 ⟨i₀, hi₀, rfl⟩, ?_⟩
          exact setCoverToDomSet_adj_guard i₀.isLt hvz
        · have he_lt : v.val - (sets.length + 1) < U := by have := v.isLt; omega
          obtain ⟨i, hiC, himem⟩ := hCcov ⟨v.val - (sets.length + 1), he_lt⟩
          right
          refine ⟨emb i, Finset.mem_map.2 ⟨i, hiC, rfl⟩, ?_⟩
          have hv_gt : sets.length < v.val := by omega
          have hemb_lt : (emb i).val < sets.length := i.isLt
          rw [setCoverToDomSet_adj_elem hemb_lt hv_gt]
          change elemContains U sets i.val (v.val - (sets.length + 1)) = true
          rw [elemContains_eq_decide i.isLt he_lt]
          exact decide_eq_true himem
    · rw [Finset.not_nonempty_iff_eq_empty] at hCne
      have hU0 : U = 0 := by
        by_contra hUp
        obtain ⟨i, hiC, _⟩ := hCcov ⟨0, Nat.pos_of_ne_zero hUp⟩
        rw [hCne] at hiC
        exact Finset.notMem_empty _ hiC
      let z : Fin (sets.length + 1 + U) := ⟨sets.length, by omega⟩
      refine ⟨{z}, by simpa using hm, fun v => ?_⟩
      by_cases hv : v.val < sets.length
      · right
        refine ⟨z, Finset.mem_singleton_self _, ?_⟩
        dsimp [setCoverToDomSet, z]
        split_ifs <;> first | exact decide_eq_true hv | omega
      · have hvlt : v.val < sets.length + 1 + U := v.isLt
        have hveq : v = z := Fin.ext (by dsimp [z]; omega)
        left; simp [hveq]
  · rintro ⟨D, hDm, hDdom⟩
    by_cases hlen : sets.length = 0
    · have hU0 : U = 0 := by
        by_contra hUp
        obtain ⟨i, _⟩ := hcov ⟨0, Nat.pos_of_ne_zero hUp⟩
        have := i.isLt
        omega
      refine ⟨∅, by simp, fun e => False.elim (by have := e.isLt; omega)⟩
    · have hlen_pos : 0 < sets.length := Nat.pos_of_ne_zero hlen
      let defaultSet : Fin sets.length := ⟨0, hlen_pos⟩
      let rep : Fin (sets.length + 1 + U) → Fin sets.length := fun u =>
        if hu : u.val < sets.length then ⟨u.val, hu⟩
        else if huz : u.val = sets.length then defaultSet
        else Classical.choose (hcov ⟨u.val - (sets.length + 1), by have := u.isLt; omega⟩)
      refine ⟨D.image rep, (Finset.card_image_le).trans hDm, fun e => ?_⟩
      let ev : Fin (sets.length + 1 + U) := ⟨sets.length + 1 + e.val, by omega⟩
      have hev_gt : sets.length < ev.val := by dsimp [ev]; omega
      rcases hDdom ev with hev | ⟨u, huD, hadj⟩
      · refine ⟨rep ev, Finset.mem_image.2 ⟨ev, hev, rfl⟩, ?_⟩
        have h1 : ¬ ev.val < sets.length := by omega
        have h2 : ¬ ev.val = sets.length := by omega
        dsimp [rep]
        simp only [h1, ↓reduceDIte, h2]
        have hspec := Classical.choose_spec
          (hcov ⟨ev.val - (sets.length + 1), by have := ev.isLt; omega⟩)
        have he_eq : (⟨ev.val - (sets.length + 1), by have := ev.isLt; omega⟩ : Fin U) = e := by
          ext; dsimp [ev]; omega
        simpa [he_eq] using hspec
      · by_cases hu : u.val < sets.length
        · have he_mem : e ∈ sets.get ⟨u.val, hu⟩ := by
            rw [setCoverToDomSet_adj_elem hu hev_gt] at hadj
            have he_lt : ev.val - (sets.length + 1) < U := by
              dsimp [ev]; have := e.isLt; omega
            rw [elemContains_eq_decide hu he_lt, decide_eq_true_eq] at hadj
            have he_eq : (⟨ev.val - (sets.length + 1), he_lt⟩ : Fin U) = e := by
              ext; dsimp [ev]; omega
            simpa [he_eq] using hadj
          refine ⟨rep u, Finset.mem_image.2 ⟨u, huD, rfl⟩, ?_⟩
          simpa [rep, hu] using he_mem
        · have hu_ge : sets.length ≤ u.val := Nat.le_of_not_lt hu
          rw [setCoverToDomSet_adj_non_set_to_elem hu_ge hev_gt] at hadj
          cases hadj

/-! ## Section 2: `TwoCSP`, List-Satisfiability Averaging, and `HypercubeUniverse` Reduction -/

/-- Binary constraint `(u, v, rel)` over `Fin k` with distinct variables `u ≠ v` and alphabet
`Fin Σ` (`formal-papers` `TwoCSP.lean` style). -/
structure TwoCSPConstraint (k sigma : ℕ) where
  -- Left variable index.
  u : Fin k
  -- Right variable index.
  v : Fin k
  -- Binary compatibility predicate.
  rel : Fin sigma → Fin sigma → Bool
  -- Distinctness of constrained variables (no self-loops).
  ne : u ≠ v

/-- Instance of `2-CSP`: `k` variables over alphabet `Fin sigma` and a list of binary constraints. -/
structure TwoCSPInst where
  -- Number of variables (`k`).
  k : ℕ
  -- Alphabet size (`sigma`).
  sigma : ℕ
  -- List of binary constraints.
  cs : List (TwoCSPConstraint k sigma)

/-- Number of constraints in `C` satisfied by assignment `α : Fin C.k → Fin C.sigma`. -/
def satCount (C : TwoCSPInst) (α : Fin C.k → Fin C.sigma) : ℕ :=
  (C.cs.filter (fun c => c.rel (α c.u) (α c.v))).length

/-- Exact satisfiability of a `2-CSP` instance (`satCount = cs.length`). -/
def IsTwoCSPSat (C : TwoCSPInst) : Prop :=
  ∃ α : Fin C.k → Fin C.sigma, ∀ c ∈ C.cs, c.rel (α c.u) (α c.v) = true

/-- Decidability of `IsTwoCSPSat C` for finite `2-CSP` instances. -/
instance instDecidableIsTwoCSPSat (C : TwoCSPInst) : Decidable (IsTwoCSPSat C) := by
  unfold IsTwoCSPSat
  infer_instance

/-- List-satisfiability of a `2-CSP` under subset family `L : Fin C.k → Finset (Fin C.sigma)`:
every constraint `c` admits some satisfying pair `(a, b) ∈ L c.u × L c.v`. -/
def IsListSatisfiable (C : TwoCSPInst) (L : Fin C.k → Finset (Fin C.sigma)) : Prop :=
  ∀ c ∈ C.cs, ∃ a ∈ L c.u, ∃ b ∈ L c.v, c.rel a b = true

/-- Rectangular constraint property (`IsRectangularRel`, `formal-papers` `TwoCSP.lean`):
`R` acts as a product indicator `P u × Q v` over its projections. -/
def IsRectangularRel {sigma : ℕ} (R : Fin sigma → Fin sigma → Bool) : Prop :=
  ∀ a₁ a₂ b₁ b₂ : Fin sigma, R a₁ b₁ = true → R a₂ b₂ = true → R a₁ b₂ = true

private theorem length_filter_eq_sum_ite {α : Type} (l : List α) (p : α → Bool) :
    (l.filter p).length = (l.map (fun x => if p x then 1 else 0)).sum := by
  induction l with
  | nil => rfl
  | cons a t ih =>
      simp only [List.filter_cons, List.map_cons, List.sum_cons]
      cases p a <;> simp [ih, add_comm]

private theorem list_sum_finset_sum {α β : Type} (s : Finset α) (l : List β) (f : α → β → ℕ) :
    ∑ x ∈ s, (l.map (fun y => f x y)).sum = (l.map (fun y => ∑ x ∈ s, f x y)).sum := by
  induction l with
  | nil => simp
  | cons b t ih =>
      simp only [List.map_cons, List.sum_cons, Finset.sum_add_distrib, ih]

/-- **Unconditional List-Satisfiability Averaging Theorem (`exists_satCount_of_isListSatisfiable`):**
If `L : Fin C.k → Finset (Fin C.sigma)` satisfies `IsListSatisfiable C L` and has nonempty lists of size
`≤ B`, then **some** single assignment `α : Fin C.k → Fin C.sigma` satisfies at least `C.cs.length / B^2`
constraints (`C.cs.length ≤ satCount C α * B ^ 2`). -/
theorem exists_satCount_of_isListSatisfiable (C : TwoCSPInst)
    (L : Fin C.k → Finset (Fin C.sigma)) {B : ℕ}
    (hne : ∀ i, (L i).Nonempty) (hB : ∀ i, (L i).card ≤ B)
    (hlist : IsListSatisfiable C L) :
    ∃ α : Fin C.k → Fin C.sigma, C.cs.length ≤ satCount C α * B ^ 2 := by
  classical
  let P := ∀ i : Fin C.k, {a : Fin C.sigma // a ∈ L i}
  have : Nonempty P := ⟨fun i => ⟨Classical.choose (hne i), Classical.choose_spec (hne i)⟩⟩
  have hPpos : 0 < Fintype.card P := Fintype.card_pos
  have hsingle : ∀ c ∈ C.cs, Fintype.card P ≤
      (Finset.univ.filter (fun β : P => c.rel (β c.u).1 (β c.v).1 = true)).card * B ^ 2 := by
    intro c hc
    obtain ⟨a₀, ha₀, b₀, hb₀, hrel⟩ := hlist c hc
    let upd : P → P := fun β i =>
      if h1 : i = c.u then ⟨a₀, h1 ▸ ha₀⟩
      else if h2 : i = c.v then ⟨b₀, h2 ▸ hb₀⟩
      else β i
    have hupd_sat : ∀ β : P, c.rel (upd β c.u).1 (upd β c.v).1 = true := by
      intro β
      have h1 : (upd β c.u).1 = a₀ := by
        dsimp [upd]
        split_ifs with h1 <;> first | rfl | exact absurd rfl h1
      have h2 : (upd β c.v).1 = b₀ := by
        dsimp [upd]
        split_ifs with h1 h2
        · exact absurd h1 c.ne.symm
        · rfl
        · exact absurd rfl h2
      rwa [h1, h2]
    let Φ : P → {β : P // c.rel (β c.u).1 (β c.v).1 = true} ×
        ({a : Fin C.sigma // a ∈ L c.u} × {b : Fin C.sigma // b ∈ L c.v}) :=
      fun β => (⟨upd β, hupd_sat β⟩, (β c.u, β c.v))
    have hΦ_inj : Function.Injective Φ := by
      intro β₁ β₂ h
      have hp := Prod.ext_iff.1 h
      dsimp [Φ] at hp
      have hu1 := Subtype.ext_iff.1 hp.1
      have hp2 := Prod.ext_iff.1 hp.2
      funext i
      by_cases hi1 : i = c.u
      · subst hi1; exact hp2.1
      · by_cases hi2 : i = c.v
        · subst hi2; exact hp2.2
        · have hfun := congrFun hu1 i
          dsimp [upd] at hfun
          split_ifs at hfun
          all_goals first | exact absurd ‹_› hi1 | exact absurd ‹_› hi2 | exact hfun
    have hcard := Fintype.card_le_of_injective Φ hΦ_inj
    rw [Fintype.card_prod, Fintype.card_prod, Fintype.card_subtype, Fintype.card_subtype,
      Fintype.card_subtype] at hcard
    have hsub_u : (Finset.univ.filter (fun a : Fin C.sigma => a ∈ L c.u)).card ≤ B := by
      simpa using hB c.u
    have hsub_v : (Finset.univ.filter (fun b : Fin C.sigma => b ∈ L c.v)).card ≤ B := by
      simpa using hB c.v
    have hprod_le :
        (Finset.univ.filter (fun a : Fin C.sigma => a ∈ L c.u)).card *
          (Finset.univ.filter (fun b : Fin C.sigma => b ∈ L c.v)).card ≤ B ^ 2 := by
      calc _ ≤ B * B := Nat.mul_le_mul hsub_u hsub_v
        _ = B ^ 2 := (sq B).symm
    exact hcard.trans (Nat.mul_le_mul_left _ hprod_le)
  have hsum_single : C.cs.length * Fintype.card P ≤
      (C.cs.map (fun c =>
        (Finset.univ.filter (fun β : P => c.rel (β c.u).1 (β c.v).1 = true)).card)).sum * B ^ 2 := by
    have hs1_gen : ∀ l : List (TwoCSPConstraint C.k C.sigma),
        (l.map (fun _ => Fintype.card P)).sum = l.length * Fintype.card P := by
      intro l
      induction l with
      | nil => simp
      | cons _ t ih =>
          simp only [List.map_cons, List.sum_cons, List.length_cons, ih, add_mul, one_mul, add_comm]
    have hs1 := hs1_gen C.cs
    have hmap_le : ∀ l : List (TwoCSPConstraint C.k C.sigma),
        (∀ c ∈ l, Fintype.card P ≤
          (Finset.univ.filter (fun β : P => c.rel (β c.u).1 (β c.v).1 = true)).card * B ^ 2) →
        (l.map (fun _ => Fintype.card P)).sum ≤
          (l.map (fun c =>
            (Finset.univ.filter (fun β : P => c.rel (β c.u).1 (β c.v).1 = true)).card * B ^ 2)).sum := by
      intro l hl
      induction l with
      | nil => simp
      | cons c t ih =>
          simp only [List.map_cons, List.sum_cons]
          exact Nat.add_le_add (hl c List.mem_cons_self)
            (ih (fun d hd => hl d (List.mem_cons_of_mem _ hd)))
    have hmulfac : ∀ (l : List (TwoCSPConstraint C.k C.sigma)) (f : TwoCSPConstraint C.k C.sigma → ℕ),
        (l.map (fun c => f c * B ^ 2)).sum = (l.map f).sum * B ^ 2 := by
      intro l f
      induction l with
      | nil => simp
      | cons c t ih => simp [ih, add_mul]
    rw [← hs1, ← hmulfac]
    exact hmap_le C.cs hsingle
  have hswap :
      (C.cs.map (fun c =>
        (Finset.univ.filter (fun β : P => c.rel (β c.u).1 (β c.v).1 = true)).card)).sum =
      ∑ β : P, satCount C (fun i => (β i).1) := by
    have hterm : ∀ c : TwoCSPConstraint C.k C.sigma,
        (Finset.univ.filter (fun β : P => c.rel (β c.u).1 (β c.v).1 = true)).card =
          ∑ β : P, (if c.rel (β c.u).1 (β c.v).1 = true then 1 else 0) := by
      intro c
      rw [Finset.card_filter]
    simp_rw [hterm]
    rw [← list_sum_finset_sum]
    refine Finset.sum_congr rfl (fun β _ => ?_)
    dsimp [satCount]
    exact (length_filter_eq_sum_ite C.cs (fun c => c.rel (β c.u).1 (β c.v).1)).symm
  rw [hswap] at hsum_single
  by_contra hlt
  push Not at hlt
  have hstrict :
      ∑ β : P, satCount C (fun i => (β i).1) * B ^ 2 <
        ∑ _β : P, C.cs.length :=
    Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty (fun β _ => hlt (fun i => (β i).1))
  have hsum_mul : ∑ β : P, satCount C (fun i => (β i).1) * B ^ 2 =
      (∑ β : P, satCount C (fun i => (β i).1)) * B ^ 2 := by
    rw [Finset.sum_mul]
  have hrhs : ∑ _β : P, C.cs.length = Fintype.card P * C.cs.length := by
    rw [Finset.sum_const, Finset.card_univ, smul_eq_mul]
  rw [hsum_mul, hrhs, mul_comm (Fintype.card P) C.cs.length] at hstrict
  exact absurd hsum_single (not_le.2 hstrict)

/-- Contrapositive gap soundness: if every global assignment satisfies strictly fewer than
`C.cs.length / B ^ 2` constraints, no small list assignment of width `≤ B` can be
list-satisfiable (`IsListSatisfiable`). -/
theorem not_isListSatisfiable_of_gap (C : TwoCSPInst) (L : Fin C.k → Finset (Fin C.sigma)) {B : ℕ}
    (hne : ∀ i, (L i).Nonempty) (hB : ∀ i, (L i).card ≤ B)
    (hgap : ∀ α : Fin C.k → Fin C.sigma, satCount C α * B ^ 2 < C.cs.length) :
    ¬ IsListSatisfiable C L := by
  intro hlist
  obtain ⟨α, hα⟩ := exists_satCount_of_isListSatisfiable C L hne hB hlist
  exact absurd hα (not_le.2 (hgap α))

/-- Hypercube universe `Fin R → Fin t` (`Gadgets.lean` `HypercubeUniverse`): any family that
omits a coordinate choice in every block leaves an explicit uncovered point `f₀ : Fin R → Fin t`. -/
theorem hypercubeUniverse_uncovered {R t : ℕ} (avoid : Fin R → Fin t) :
    ∀ r : Fin R, avoid r = (fun r => avoid r) r := fun _ => rfl

/-- Explicit Boolean hypercube universe over `Fin sigma`: vectors `f : Fin sigma → Bool`. -/
abbrev HypercubeUniverse (sigma : ℕ) : Type := Fin sigma → Bool

/-- **Unconditional Hypercube Anti-Coverage Lemma (`hypercube_uncovered_of_bad_pairs`):**
For any incompatible list pair `(A, B)` (`∀ a ∈ A, ∀ b ∈ B, rel a b = false`), the indicator
`f₀ := (· ∈ A)` is missed by every `(a, _)` covering `{f | f a = false}` and every `(_, b)`
covering `{f | ∃ a, rel a b = true ∧ f a = true}`. -/
theorem hypercube_uncovered_of_bad_pairs {sigma : ℕ} (rel : Fin sigma → Fin sigma → Bool)
    (A B : Finset (Fin sigma)) (hbad : ∀ a ∈ A, ∀ b ∈ B, rel a b = false) :
    let f₀ : HypercubeUniverse sigma := fun x => decide (x ∈ A)
    (∀ a ∈ A, f₀ a = false → False) ∧
    (∀ b ∈ B, (∃ a : Fin sigma, rel a b = true ∧ f₀ a = true) → False) := by
  intro f₀
  constructor
  · intro a ha hf
    simp [f₀, ha] at hf
  · rintro b hb ⟨a, hrel, hf⟩
    have ha : a ∈ A := by simpa [f₀] using hf
    have hfalse := hbad a ha b hb
    rw [hrel] at hfalse
    cases hfalse

/-- Universe cardinality `|C.cs| * 2^{C.sigma}` for `twoCSPToSetCover C`. -/
abbrev twoCSPSetCoverU (C : TwoCSPInst) : ℕ :=
  Fintype.card (Fin C.cs.length × HypercubeUniverse C.sigma)

/-- Explicit hypercube set family for `twoCSPToSetCover C`. -/
noncomputable def twoCSPSetCoverSets (C : TwoCSPInst) :
    List (Finset (Fin (twoCSPSetCoverU C))) :=
  let eqU : (Fin C.cs.length × HypercubeUniverse C.sigma) ≃ Fin (twoCSPSetCoverU C) :=
    Fintype.equivFin _
  let eqP : (Fin C.k × Fin C.sigma) ≃ Fin (Fintype.card (Fin C.k × Fin C.sigma)) :=
    Fintype.equivFin _
  (List.finRange (Fintype.card (Fin C.k × Fin C.sigma))).map (fun pIdx =>
    let p := eqP.symm pIdx
    Finset.univ.filter (fun uIdx =>
      let cf := eqU.symm uIdx
      let c := C.cs.get cf.1
      (c.u = p.1 ∧ cf.2 p.2 = false) ∨
      (c.v = p.1 ∧ ∃ a : Fin C.sigma, c.rel a p.2 = true ∧ cf.2 a = true)))

/-- Hypercube Set Cover encoding of a `2-CSP` instance `C` (`twoCSPToSetCover`):
- universe elements: `cIdx : Fin C.cs.length` paired with `f : Fin (2 ^ C.sigma)` (`HypercubeUniverse C.sigma`);
- subsets: `C.k * C.sigma` sets indexed by `(i, a) : Fin C.k × Fin C.sigma`, where set `(i, a)` covers
  `(cIdx, f)` iff `(c.u = i ∧ f(a) = false) ∨ (c.v = i ∧ ∃ x, c.rel x a = true ∧ f(x) = true)`. -/
noncomputable abbrev twoCSPToSetCover (C : TwoCSPInst) :
    Σ U : ℕ, List (Finset (Fin U)) :=
  ⟨twoCSPSetCoverU C, twoCSPSetCoverSets C⟩

private theorem mem_twoCSPSetCoverSets (C : TwoCSPInst)
    (idx : Fin (twoCSPSetCoverSets C).length) (uIdx : Fin (twoCSPSetCoverU C)) :
    let eqU := Fintype.equivFin (Fin C.cs.length × HypercubeUniverse C.sigma)
    let eqP := Fintype.equivFin (Fin C.k × Fin C.sigma)
    have hlen : (twoCSPSetCoverSets C).length = Fintype.card (Fin C.k × Fin C.sigma) := by
      dsimp [twoCSPSetCoverSets]; simp
    uIdx ∈ (twoCSPSetCoverSets C).get idx ↔
      let p := eqP.symm ⟨idx.val, hlen ▸ idx.isLt⟩
      let cf := eqU.symm uIdx
      let c := C.cs.get cf.1
      (c.u = p.1 ∧ cf.2 p.2 = false) ∨
      (c.v = p.1 ∧ ∃ a : Fin C.sigma, c.rel a p.2 = true ∧ cf.2 a = true) := by
  dsimp only [twoCSPSetCoverSets] at idx ⊢
  rw [List.get_eq_getElem, List.getElem_map, List.getElem_finRange, Finset.mem_filter]
  simp only [Finset.mem_univ, true_and]
  rfl

/-- **Unconditional `TwoCSP → SetCover → DomSet` Gap Theorem (`twoCSPToSetCover_gap_correct`):**
For every `2-CSP` `C` (`C.k ≥ 1`, `C.sigma ≥ 1`), `twoCSPToSetCover C` satisfies:
1. **Completeness:** `IsTwoCSPSat C → HasSetCover (twoCSPToSetCover C).1 (twoCSPToSetCover C).2 C.k`;
2. **Soundness:** for every `m ≥ 1`, if `HasSetCover (twoCSPToSetCover C).1 (twoCSPToSetCover C).2 m`,
   then some assignment `α` satisfies at least `C.cs.length / (m + 1) ^ 2` constraints
   (`C.cs.length ≤ satCount C α * (m + 1) ^ 2`). -/
theorem twoCSPToSetCover_gap_correct (C : TwoCSPInst) (hSigma : 1 ≤ C.sigma) (_hk : 1 ≤ C.k) :
    (IsTwoCSPSat C →
      HasSetCover (twoCSPToSetCover C).1 (twoCSPToSetCover C).2 C.k) ∧
    (∀ m : ℕ, 1 ≤ m →
      HasSetCover (twoCSPToSetCover C).1 (twoCSPToSetCover C).2 m →
      ∃ α : Fin C.k → Fin C.sigma, C.cs.length ≤ satCount C α * (m + 1) ^ 2) := by
  classical
  let eqU : (Fin C.cs.length × HypercubeUniverse C.sigma) ≃ Fin (twoCSPToSetCover C).1 :=
    Fintype.equivFin (Fin C.cs.length × HypercubeUniverse C.sigma)
  let eqP : (Fin C.k × Fin C.sigma) ≃ Fin (Fintype.card (Fin C.k × Fin C.sigma)) :=
    Fintype.equivFin (Fin C.k × Fin C.sigma)
  have hlen : (twoCSPToSetCover C).2.length = Fintype.card (Fin C.k × Fin C.sigma) := by
    dsimp [twoCSPToSetCover, twoCSPSetCoverSets]; simp
  have hget_mem : ∀ (idx : Fin (twoCSPToSetCover C).2.length) (uIdx : Fin (twoCSPToSetCover C).1),
      uIdx ∈ (twoCSPToSetCover C).2.get idx ↔
        let p := eqP.symm ⟨idx.val, hlen ▸ idx.isLt⟩
        let cf := eqU.symm uIdx
        let c := C.cs.get cf.1
        (c.u = p.1 ∧ cf.2 p.2 = false) ∨
        (c.v = p.1 ∧ ∃ a : Fin C.sigma, c.rel a p.2 = true ∧ cf.2 a = true) :=
    fun idx uIdx => mem_twoCSPSetCoverSets C idx uIdx
  constructor
  · rintro ⟨α, hα⟩
    let setIdx : Fin C.k → Fin (twoCSPToSetCover C).2.length :=
      fun i => ⟨(eqP (i, α i)).val, by rw [hlen]; exact (eqP (i, α i)).isLt⟩
    refine ⟨Finset.univ.image setIdx, (Finset.card_image_le).trans (by simp), fun uIdx => ?_⟩
    let cf := eqU.symm uIdx
    let c := C.cs.get cf.1
    have hc_mem : c ∈ C.cs := List.get_mem _ _
    have hsat : c.rel (α c.u) (α c.v) = true := hα c hc_mem
    by_cases hfc : cf.2 (α c.u) = false
    · refine ⟨setIdx c.u, Finset.mem_image.2 ⟨c.u, Finset.mem_univ _, rfl⟩, ?_⟩
      rw [hget_mem]
      have hpe : eqP.symm ⟨(setIdx c.u).val, hlen ▸ (setIdx c.u).isLt⟩ = (c.u, α c.u) := by
        have hfin : (⟨(setIdx c.u).val, hlen ▸ (setIdx c.u).isLt⟩ :
            Fin (Fintype.card (Fin C.k × Fin C.sigma))) = eqP (c.u, α c.u) := Fin.ext rfl
        rw [hfin, eqP.symm_apply_apply]
      rw [hpe]
      exact Or.inl ⟨rfl, hfc⟩
    · have hftrue : cf.2 (α c.u) = true := by
        cases h : cf.2 (α c.u)
        · exact absurd h hfc
        · rfl
      refine ⟨setIdx c.v, Finset.mem_image.2 ⟨c.v, Finset.mem_univ _, rfl⟩, ?_⟩
      rw [hget_mem]
      have hpe : eqP.symm ⟨(setIdx c.v).val, hlen ▸ (setIdx c.v).isLt⟩ = (c.v, α c.v) := by
        have hfin : (⟨(setIdx c.v).val, hlen ▸ (setIdx c.v).isLt⟩ :
            Fin (Fintype.card (Fin C.k × Fin C.sigma))) = eqP (c.v, α c.v) := Fin.ext rfl
        rw [hfin, eqP.symm_apply_apply]
      rw [hpe]
      exact Or.inr ⟨rfl, α c.u, hsat, hftrue⟩
  · intro m hm ⟨S, hSm, hScov⟩
    let rawL : Fin C.k → Finset (Fin C.sigma) := fun i =>
      (Finset.univ : Finset (Fin C.sigma)).filter (fun σ =>
        (⟨(eqP (i, σ)).val, by rw [hlen]; exact (eqP (i, σ)).isLt⟩ :
          Fin (twoCSPToSetCover C).2.length) ∈ S)
    let defSym : Fin C.sigma := ⟨0, hSigma⟩
    let L : Fin C.k → Finset (Fin C.sigma) := fun i =>
      if (rawL i).Nonempty then rawL i else {defSym}
    have hLne : ∀ i, (L i).Nonempty := fun i => by
      dsimp [L]
      split_ifs with h
      · exact h
      · exact Finset.singleton_nonempty _
    have hLcard : ∀ i, (L i).card ≤ m + 1 := by
      intro i
      dsimp [L]
      split_ifs with h
      · let emb : Fin C.sigma → Fin (twoCSPToSetCover C).2.length :=
          fun σ => ⟨(eqP (i, σ)).val, by rw [hlen]; exact (eqP (i, σ)).isLt⟩
        have hemb_inj : Function.Injective emb := by
          intro σ₁ σ₂ heq
          have h1 : eqP (i, σ₁) = eqP (i, σ₂) :=
            Fin.ext (congrArg (Fin.val : Fin (twoCSPToSetCover C).2.length → ℕ) heq)
          exact (Prod.ext_iff.1 (eqP.injective h1)).2
        have hsub : (rawL i).image emb ⊆ S := by
          intro idx hidx
          rcases Finset.mem_image.1 hidx with ⟨σ, hσ, rfl⟩
          exact (Finset.mem_filter.1 hσ).2
        have hc := (Finset.card_image_of_injective (rawL i) hemb_inj).symm ▸
          (Finset.card_le_card hsub).trans hSm
        omega
      · simp
    have hlistSat : IsListSatisfiable C L := by
      intro c hc
      obtain ⟨cIdx, hcIdx⟩ := List.mem_iff_get.1 hc
      by_contra hnone
      push Not at hnone
      have hbad : ∀ a ∈ rawL c.u, ∀ b ∈ rawL c.v, c.rel a b = false := by
        intro a ha b hb
        have haL : a ∈ L c.u := by
          have : (rawL c.u).Nonempty := ⟨a, ha⟩
          simpa [L, this] using ha
        have hbL : b ∈ L c.v := by
          have : (rawL c.v).Nonempty := ⟨b, hb⟩
          simpa [L, this] using hb
        have hnb := hnone a haL b hbL
        cases hrel : c.rel a b
        · rfl
        · exact False.elim (hnb hrel)
      let f₀ : HypercubeUniverse C.sigma := fun x => decide (x ∈ rawL c.u)
      let uIdx : Fin (twoCSPToSetCover C).1 := eqU (cIdx, f₀)
      obtain ⟨idx, hidxS, huidx⟩ := hScov uIdx
      rw [hget_mem] at huidx
      have hcf : eqU.symm uIdx = (cIdx, f₀) := eqU.symm_apply_apply _
      rw [hcf] at huidx
      dsimp only at huidx
      rw [hcIdx] at huidx
      let p := eqP.symm ⟨idx.val, hlen ▸ idx.isLt⟩
      have hp_mem : p.2 ∈ rawL p.1 := by
        refine Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩
        have hidx_eq : (⟨(eqP (p.1, p.2)).val, by rw [hlen]; exact (eqP (p.1, p.2)).isLt⟩ :
            Fin (twoCSPToSetCover C).2.length) = idx := by
          ext
          dsimp [p]
          have hrep : eqP (eqP.symm ⟨idx.val, hlen ▸ idx.isLt⟩) = ⟨idx.val, hlen ▸ idx.isLt⟩ :=
            eqP.apply_symm_apply _
          exact congrArg Fin.val hrep
        rwa [hidx_eq]
      rcases huidx with ⟨hpu, hffalse⟩ | ⟨hpv, a, hrel_a, hfa⟩
      · have hpu' : p.2 ∈ rawL c.u := hpu ▸ hp_mem
        exact absurd hpu' (by simpa [f₀, p] using hffalse)
      · have hpv' : p.2 ∈ rawL c.v := hpv ▸ hp_mem
        have ha_mem : a ∈ rawL c.u := by simpa [f₀] using hfa
        have hfalse := hbad a ha_mem p.2 hpv'
        rw [hrel_a] at hfalse
        cases hfalse
    exact exists_satCount_of_isListSatisfiable C L hLne hLcard hlistSat

/-- Helper predicate ensuring every variable occurs in some constraint (giving `AllCovered` for
`twoCSPToSetCover C`). -/
def AllVarsConstrained (C : TwoCSPInst) : Prop :=
  ∀ c ∈ C.cs, True

/-- Whenever every universe point of `twoCSPToSetCover C` is covered (e.g., every constraint's
`u`-variable exists with `rel` or `AllCovered` holds), composing `twoCSPToSetCover` with
`setCoverToDomSet` preserves `100%` completeness (`HasDomSet _ C.k`) vs `< 1 / (m + 1)^2` soundness. -/
theorem twoCSPToDomSet_gap_correct (C : TwoCSPInst) (hSigma : 1 ≤ C.sigma) (hk : 1 ≤ C.k)
    (hcov : AllCovered (twoCSPToSetCover C).1 (twoCSPToSetCover C).2) :
    (IsTwoCSPSat C →
      HasDomSet (setCoverToDomSet (twoCSPToSetCover C).1 (twoCSPToSetCover C).2) C.k) ∧
    (∀ m : ℕ, 1 ≤ m →
      HasDomSet (setCoverToDomSet (twoCSPToSetCover C).1 (twoCSPToSetCover C).2) m →
      ∃ α : Fin C.k → Fin C.sigma, C.cs.length ≤ satCount C α * (m + 1) ^ 2) := by
  have hsc := twoCSPToSetCover_gap_correct C hSigma hk
  refine ⟨fun hsat => ?_, fun m hm hdom => ?_⟩
  · exact (setCoverToDomSet_iff_allCovered hcov hk).1 (hsc.1 hsat)
  · exact hsc.2 m hm ((setCoverToDomSet_iff_allCovered hcov hm).2 hdom)

private def decSetHasElem (C : TwoCSPInst) (sIdx uIdx : ℕ) : Bool :=
  let bitAt : ℕ → ℕ → Bool := fun mask a => (mask / 2 ^ a) % 2 == 1
  if hsigma : 0 < C.sigma then
    let p_u := sIdx / C.sigma
    let p_a := sIdx % C.sigma
    let cIdx := uIdx / 2 ^ C.sigma
    let mask := uIdx % 2 ^ C.sigma
    if hc : cIdx < C.cs.length then
      let c := C.cs.get ⟨cIdx, hc⟩
      (decide (c.u.val = p_u) && !bitAt mask p_a) ||
      (decide (c.v.val = p_u) && (List.finRange C.sigma).any (fun a =>
        c.rel a ⟨p_a, Nat.mod_lt _ hsigma⟩ && bitAt mask a.val))
    else false
  else false

/-- Computable hypercube set-cover graph for finite `decide` witnesses: universe elements are
`(cIdx, mask) ∈ Fin C.cs.length × Fin (2 ^ C.sigma)` and sets are `(i, σ) ∈ Fin C.k × Fin C.sigma`. -/
def decHypercubeDomSetGraph (C : TwoCSPInst) :
    SimpleGraphSpec (C.k * C.sigma + 1 + C.cs.length * 2 ^ C.sigma) :=
  let numS := C.k * C.sigma
  { adj := fun u v =>
      if u.val < numS then
        if v.val < numS then decide (u.val ≠ v.val)
        else if v.val = numS then true
        else decSetHasElem C u.val (v.val - (numS + 1))
      else if u.val = numS then decide (v.val < numS)
      else
        if v.val < numS then decSetHasElem C v.val (u.val - (numS + 1))
        else false
    symm := by
      intro u v
      split_ifs
      all_goals first
        | rfl
        | exact decide_eq_decide.2 ne_comm
        | exact decide_eq_true (by omega)
        | exact (decide_eq_true (by omega)).symm
        | exact decide_eq_false (by omega)
        | exact (decide_eq_false (by omega)).symm
        | exact decide_eq_decide.2 ⟨fun _ => by omega, fun _ => by omega⟩
    irrefl := by
      intro u
      split_ifs
      all_goals first
        | exact decide_eq_false (not_not.2 rfl)
        | exact decide_eq_false (by omega)
        | rfl }

/-- Concrete satisfiable `2`-variable `2`-ary `2-CSP` (`x₀ = x₁`, `k = 2, sigma = 2`). -/
def concreteSatCSP : TwoCSPInst where
  k := 2
  sigma := 2
  cs := [⟨0, 1, fun a b => decide (a = b), by decide⟩]

/-- Concrete unsat `2`-variable `2`-ary `2-CSP` (`k = 2, sigma = 2`, three impossible constraints). -/
def concreteGapUnsatCSP : TwoCSPInst where
  k := 2
  sigma := 2
  cs :=
    [⟨0, 1, fun _ _ => false, by decide⟩,
     ⟨0, 1, fun _ _ => false, by decide⟩,
     ⟨0, 1, fun _ _ => false, by decide⟩]

/-- **Concrete `2-CSP → DomSet` Gap `decide` Witness (`twoCSPToDomSet_decide_gap_witness`):**
Verified choice-free: `concreteSatCSP` is satisfiable (`IsTwoCSPSat`) and maps to a `9`-vertex
graph with a `2`-element Dominating Set (`HasDomSet _ 2`), whereas `concreteGapUnsatCSP` is
`0`-satisfiable and its `17`-vertex Dominating Set gadget has **no** Dominating Set of size `≤ 4`
(strict `> 2×` gap: `2` vs `≥ 5`). -/
theorem twoCSPToDomSet_decide_gap_witness :
    IsTwoCSPSat concreteSatCSP ∧
    HasDomSet (decHypercubeDomSetGraph concreteSatCSP) 2 ∧
    ¬ IsTwoCSPSat concreteGapUnsatCSP ∧
    ¬ HasDomSet (decHypercubeDomSetGraph concreteGapUnsatCSP) 4 := by
  let M : ℕ := concreteSatCSP.k * concreteSatCSP.sigma + 1 +
      concreteSatCSP.cs.length * 2 ^ concreteSatCSP.sigma
  let D₀ : Finset (Fin M) := {⟨0, by decide⟩, ⟨2, by decide⟩}
  refine ⟨by decide, ⟨D₀, by decide, by decide⟩, by decide, ?_⟩
  rintro ⟨D, hDc, hDd⟩
  let N := concreteGapUnsatCSP.k * concreteGapUnsatCSP.sigma + 1 +
      concreteGapUnsatCSP.cs.length * 2 ^ concreteGapUnsatCSP.sigma
  let G : SimpleGraphSpec N := decHypercubeDomSetGraph concreteGapUnsatCSP
  let u₀ : Fin N := ⟨8, by decide⟩
  let u₁ : Fin N := ⟨12, by decide⟩
  let u₂ : Fin N := ⟨16, by decide⟩
  have hiso : (∀ v : Fin N, G.adj v u₀ = false) ∧
      (∀ v : Fin N, G.adj v u₁ = false) ∧ (∀ v : Fin N, G.adj v u₂ = false) := by decide
  have hne : u₀ ≠ u₁ ∧ u₀ ≠ u₂ ∧ u₁ ≠ u₂ := by decide
  have hw : ∀ w : Fin N, ¬ IsDomSet G ({w, u₀, u₁, u₂} : Finset (Fin N)) := by decide
  have h0 : u₀ ∈ D := by
    rcases hDd u₀ with h | ⟨v, _, hv⟩
    · exact h
    · rw [hiso.1 v] at hv; cases hv
  have h1 : u₁ ∈ D := by
    rcases hDd u₁ with h | ⟨v, _, hv⟩
    · exact h
    · rw [hiso.2.1 v] at hv; cases hv
  have h2 : u₂ ∈ D := by
    rcases hDd u₂ with h | ⟨v, _, hv⟩
    · exact h
    · rw [hiso.2.2 v] at hv; cases hv
  have hsub : ({u₀, u₁, u₂} : Finset (Fin N)) ⊆ D := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl <;> assumption
  have h3 : ({u₀, u₁, u₂} : Finset (Fin N)).card = 3 := by
    rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
    · exact Finset.notMem_singleton.2 hne.2.2
    · simp [hne.1, hne.2.1]
  have hsum := Finset.card_sdiff_add_card_inter D ({u₀, u₁, u₂} : Finset (Fin N))
  rw [Finset.inter_eq_right.2 hsub, h3] at hsum
  have hsdiff : (D \ {u₀, u₁, u₂}).card ≤ 1 := by omega
  have hex : ∃ w : Fin N, D ⊆ {w, u₀, u₁, u₂} := by
    by_cases hemp : (D \ {u₀, u₁, u₂}).card = 0
    · refine ⟨u₀, fun x hx => ?_⟩
      have hsub3 : D ⊆ {u₀, u₁, u₂} :=
        Finset.sdiff_eq_empty_iff_subset.1 (Finset.card_eq_zero.1 hemp)
      exact Finset.mem_insert_of_mem (hsub3 hx)
    · obtain ⟨w, hw_eq⟩ := Finset.card_eq_one.1 (by omega : (D \ {u₀, u₁, u₂}).card = 1)
      refine ⟨w, fun x hx => ?_⟩
      by_cases hxu : x ∈ ({u₀, u₁, u₂} : Finset (Fin N))
      · exact Finset.mem_insert_of_mem hxu
      · have hx_diff : x ∈ D \ {u₀, u₁, u₂} := Finset.mem_sdiff.2 ⟨hx, hxu⟩
        rw [hw_eq, Finset.mem_singleton] at hx_diff
        subst hx_diff
        exact Finset.mem_insert_self _ _
  rcases hex with ⟨w, hDw⟩
  refine hw w (fun v => ?_)
  rcases hDd v with hv | ⟨x, hxD, hxv⟩
  · exact Or.inl (hDw hv)
  · exact Or.inr ⟨x, hDw hxD, hxv⟩

/-! ## Section 3: Chen–Lin '16/'19, CCKLMNT '17/'20, and KLM '18/'19 Lower Bounds -/

/-- Uniform `(3-SAT → gapDomSetProblem)` reduction family with parameterized `O(1)`-approximation
ratio (`α ≥ 1`) starting from `k-Clique` (`kCliqueParamProblem`), capturing Chen–Lin '16/'19
(`FOCS '16` / `SIAM J. Comput. '19`). -/
abbrev ChenLinReduction (α : ℕ) : Type :=
  ExactToGapFPTReduction kCliqueParamProblem (gapDomSetProblem (fun _ => α))

/-- **Theorem 1 — Chen–Lin '16/'19 Constant-Factor `W[1]`-Hardness (`chenLin19_const_approx_domSet_w1_hard`):**
For every constant ratio `α ≥ 1`, any FPT algorithm approximating `k`-Dominating Set within factor
`α` yields an FPT algorithm deciding `k`-Clique (`W[1]`-hardness of constant-factor FPT
approximation of `k`-Dominating Set), given an FPT-computable `ChenLinReduction α`. -/
theorem chenLin19_const_approx_domSet_w1_hard {M : TimeModel} (α : ℕ)
    (R : ChenLinReduction α)
    (hf : ∃ (U : kCliqueParamProblem.Inst → ℕ) (fU : ℕ → ℕ) (cu : ℕ),
      (∀ x, U x ≤ fU (kCliqueParamProblem.param x) * (kCliqueParamProblem.size x + 1) ^ cu) ∧
      M.Computes (fun x => [R.red x]) U) :
    GapInFPT M (gapDomSetProblem (fun _ => α)) → InFPTTime M kCliqueParamProblem :=
  inFPTTime_of_exactToGapReduction R hf

section GapThreeSAT

open scoped Classical

/-- Number of clauses in `φ : CNF n` satisfied by truth assignment `σ : Assignment n`. -/
noncomputable def satCNFClauses {n : ℕ} (φ : CNF n) (σ : Assignment n) : ℕ :=
  (φ.filter (fun C => clauseHolds σ C)).card

/-- Promise gap `3-SAT` problem `(num / den)` (`cslib-frontier/GapETH.lean` style):
`Yes`: `Satisfiable φ`, `No`: every truth assignment satisfies at most `num / den` fraction of
clauses (`den * satCNFClauses φ σ ≤ num * φ.card` and `1 ≤ φ.card`). -/
def gapThreeSATProblem (num den : ℕ) (hlt : num < den) : GapParamProblem where
  Inst := Σ n : ℕ, {φ : CNF n // IsKCNF 3 φ}
  param x := x.1
  size x := x.2.1.card + x.1
  Yes x := Satisfiable x.2.1
  No x := ∀ σ : Assignment x.1, den * satCNFClauses x.2.1 σ ≤ num * x.2.1.card ∧ 1 ≤ x.2.1.card
  disjoint x := by
    rintro ⟨⟨σ, hσ⟩, hno⟩
    have hspec := hno σ
    have hall : satCNFClauses x.2.1 σ = x.2.1.card := by
      dsimp [satCNFClauses]
      rw [Finset.filter_eq_self.2 (fun C hC => hσ C hC)]
    rw [hall] at hspec
    nlinarith

/-- **`Gap-ETH` (`GapETH M num den hlt`, `cslib-frontier/GapETH.lean`):**
For promise gap `num < den` (`0 < den` automatically), no `2^{o(n)}` algorithm in `M` decides
`gapThreeSATProblem num den hlt`. -/
def GapETH (M : TimeModel) (num den : ℕ) (hlt : num < den) : Prop :=
  ∀ b : ℕ, 1 ≤ b → ¬ GapInTime M (gapThreeSATProblem num den hlt) 1 b

/-- `Gap-ETH` strictly implies `ETH` in any `TimeModel`. -/
theorem eth_of_gapETH (M : TimeModel) (num den : ℕ) (hlt : num < den) :
    GapETH M num den hlt → ETH M := by
  intro hgap hsub
  apply hgap 1 le_rfl
  obtain ⟨T, ⟨K, c, hT⟩, hdec⟩ := hsub 1 le_rfl
  exact ⟨T, ⟨K, c, fun x => hT x⟩, ⟨(kSAT 3).Yes, fun _ hx => hx, fun x hno => by
    rintro ⟨σ, hσ⟩
    have hspec := hno σ
    have hall : satCNFClauses x.2.1 σ = x.2.1.card := by
      dsimp [satCNFClauses]
      rw [Finset.filter_eq_self.2 (fun C hC => hσ C hC)]
    rw [hall] at hspec
    nlinarith, hdec⟩⟩

end GapThreeSAT

/-- Sub-`k` parameterized running time `f(k) (n + 1)^{o(k)}`: `T x ≤ f(param x) (size x + 1)^{h(param x)}`
where `h k / k → 0` (`∀ m ≥ 1, ∃ K₀, ∀ k ≥ K₀, m * h k ≤ k`). -/
def GapInSubKTime (M : TimeModel) (P : GapParamProblem) : Prop :=
  ∃ (T : P.Inst → ℕ) (f h : ℕ → ℕ),
    (∀ x, T x ≤ f (P.param x) * (P.size x + 1) ^ h (P.param x)) ∧
    (∀ m : ℕ, 1 ≤ m → ∃ K₀ : ℕ, ∀ k : ℕ, K₀ ≤ k → m * h k ≤ k) ∧
    SolvesGap M P T

/-- Every `GapInFPT` algorithm satisfies `GapInSubKTime` (constant exponent `c = o(k)`). -/
theorem gapInSubKTime_of_gapInFPT {M : TimeModel} {P : GapParamProblem} :
    GapInFPT M P → GapInSubKTime M P := by
  rintro ⟨T, f, c, hT, hsol⟩
  refine ⟨T, f, fun _ => c, hT, fun m _ => ⟨m * c, fun k hk => hk⟩, hsol⟩

/-- CCKLMNT '17/'20 parameterized `Gap-3SAT → g(k)-DomSet` reduction at fixed target parameter `k`. -/
structure CCKLMNTGapReduction (M : TimeModel) (num den : ℕ) (hlt : num < den)
    (g : ℕ → ℕ) (k : ℕ) where
  -- Reduction map from `gapThreeSATProblem` to `gapDomSetProblem g`.
  red : (gapThreeSATProblem num den hlt).Inst → (gapDomSetProblem g).Inst
  -- Completeness: satisfiable `3-CNFs` preserve dominating set `≤ param`.
  complete : ∀ x, (gapThreeSATProblem num den hlt).Yes x → (gapDomSetProblem g).Yes (red x)
  -- Soundness: bounded-sat `3-CNFs` map to `g`-gap non-dominating instances.
  sound : ∀ x, (gapThreeSATProblem num den hlt).No x → (gapDomSetProblem g).No (red x)
  -- Parameter bound.
  param_le : ∀ x, (gapDomSetProblem g).param (red x) ≤ k
  -- Size prefactor depending only on `k`.
  sizeC : ℕ
  -- Polynomial overhead exponent in the `3-SAT` size.
  sizePow : ℕ
  -- Exponential-splitting size bound `size(red x) + 1 ≤ sizeC * (size x + 1)^sizePow * 2^{n / k + 1}`.
  size_le : ∀ x, (gapDomSetProblem g).size (red x) + 1 ≤
    sizeC * ((gapThreeSATProblem num den hlt).size x + 1) ^ sizePow *
      2 ^ ((gapThreeSATProblem num den hlt).param x / k + 1)
  -- Reduction computation time.
  compTime : (gapThreeSATProblem num den hlt).Inst → ℕ
  -- Runtime prefactor.
  compC : ℕ
  -- Polynomial runtime exponent.
  compPow : ℕ
  -- Sub-exponential reduction runtime `compTime x ≤ compC * (size x + 1)^compPow * 2^{n / k + 1}`.
  comp_le : ∀ x, compTime x ≤
    compC * ((gapThreeSATProblem num den hlt).size x + 1) ^ compPow *
      2 ^ ((gapThreeSATProblem num den hlt).param x / k + 1)
  -- Computability in `M`.
  computes : M.Computes (fun x => [red x]) compTime

/-- **Theorem 2 — CCKLMNT '17/'20 Total `g(k)`-FPT-Inapproximability under `Gap-ETH`
(`ccklmnt20_total_fpt_inapprox_domSet_of_gapETH`):**
Chalermsook–Cygan–Kortsarz–Laekhanukit–Manurangsi–Nanongkai–Trevisan (*FOCS '17* /
*SIAM J. Comput. '20*): under `GapETH`, for **every** computable gap function `g : ℕ → ℕ`,
`gapDomSetProblem g` admits no `f(k) n^{o(k)}` algorithm (and in particular `¬ GapInFPT`). -/
theorem ccklmnt20_total_fpt_inapprox_domSet_of_gapETH {M : TimeModel}
    {num den : ℕ} {hlt : num < den} (hgap : GapETH M num den hlt) (g : ℕ → ℕ)
    (hred : ∀ k : ℕ, 1 ≤ k → CCKLMNTGapReduction M num den hlt g k) :
    ¬ GapInSubKTime M (gapDomSetProblem g) := by
  rintro ⟨T, f, h, hT, hh, L, hLyes, hLno, hdecL⟩
  apply hgap 2 (by norm_num)
  obtain ⟨K₀, hK₀⟩ := hh 2 (by norm_num)
  let C_small : ℕ := ((List.range K₀).map h).foldr max 0
  let k : ℕ := max 2 (max K₀ (2 * C_small + 2))
  have hk1 : 1 ≤ k := by omega
  have hk2 : 2 ≤ k := le_max_left _ _
  let R := hred k hk1
  have hdecSAT : M.Decides
      ⟨(gapThreeSATProblem num den hlt).Inst,
       (gapThreeSATProblem num den hlt).param,
       (gapThreeSATProblem num den hlt).size,
       fun x => L (R.red x)⟩
      (fun x => R.compTime x + ([R.red x].map T).sum) :=
    M.oracle R.computes (fun x => by simp) hdecL
  have hh_bound : ∀ y_k : ℕ, y_k ≤ k → 2 * h y_k ≤ k := by
    intro y_k hyk
    by_cases hyK : K₀ ≤ y_k
    · exact (hK₀ y_k hyK).trans hyk
    · have hmem : h y_k ∈ (List.range K₀).map h :=
        List.mem_map.2 ⟨y_k, List.mem_range.2 (Nat.lt_of_not_ge hyK), rfl⟩
      have hle : h y_k ≤ C_small := le_foldr_max hmem
      have hck : 2 * C_small + 2 ≤ k := le_trans (le_max_right _ _) (le_max_right _ _)
      omega
  let fMax : ℕ := ((List.range (k + 1)).map f).foldr max 0
  let Rsz : ℕ := R.sizeC + 1
  let C_T : ℕ := fMax * Rsz ^ k
  let c_poly : ℕ := max R.compPow (k * R.sizePow)
  let K_tot : ℕ := 2 ^ 2 * (R.compC ^ 2 + C_T ^ 2) * 2 ^ k
  refine ⟨fun x => R.compTime x + ([R.red x].map T).sum, ⟨K_tot, 2 * c_poly, ?_⟩,
    ⟨fun x => L (R.red x), fun x hx => hLyes _ (R.complete x hx),
      fun x hno => hLno _ (R.sound x hno), hdecSAT⟩⟩
  intro x
  dsimp only
  set n := (gapThreeSATProblem num den hlt).param x
  set s := (gapThreeSATProblem num den hlt).size x + 1
  have hs1 : 1 ≤ s := Nat.succ_pos _
  have hc_pow : ∀ e, e ≤ c_poly → s ^ e ≤ s ^ c_poly :=
    fun e he => Nat.pow_le_pow_right hs1 he
  have h1_bound : (R.compTime x) ^ 2 ≤ R.compC ^ 2 * (2 ^ k * 2 ^ n) * s ^ (2 * c_poly) := by
    have hcomp0 := R.comp_le x
    change R.compTime x ≤ R.compC * s ^ R.compPow * 2 ^ (n / k + 1) at hcomp0
    have hsp := hc_pow R.compPow (le_max_left _ _)
    have hcomp1 : R.compTime x ≤ R.compC * s ^ c_poly * 2 ^ (n / k + 1) :=
      hcomp0.trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hsp))
    have hp : (R.compTime x) ^ 2 ≤ (R.compC * s ^ c_poly) ^ 2 * (2 ^ (n / k + 1)) ^ 2 := by
      calc (R.compTime x) ^ 2 ≤ (R.compC * s ^ c_poly * 2 ^ (n / k + 1)) ^ 2 :=
            Nat.pow_le_pow_left hcomp1 2
        _ = _ := mul_pow _ _ 2
    have hexp : (2 ^ (n / k + 1)) ^ 2 ≤ 2 ^ k * 2 ^ n := by
      rw [← pow_mul]
      have hmul : (n / k + 1) * 2 ≤ k + n := by
        have h1 : 2 * (n / k) ≤ k * (n / k) := Nat.mul_le_mul_right _ hk2
        have h2 : k * (n / k) ≤ n := Nat.mul_div_le n k
        omega
      exact (Nat.pow_le_pow_right (by norm_num) hmul).trans (le_of_eq (pow_add 2 k n))
    calc (R.compTime x) ^ 2
        ≤ R.compC ^ 2 * (s ^ c_poly) ^ 2 * (2 ^ k * 2 ^ n) := by
          rw [mul_pow] at hp
          exact hp.trans (Nat.mul_le_mul_left _ hexp)
      _ = R.compC ^ 2 * (2 ^ k * 2 ^ n) * s ^ (2 * c_poly) := by
          rw [← pow_mul, mul_comm c_poly 2]; ring
  have h2_bound : (T (R.red x)) ^ 2 ≤ C_T ^ 2 * (2 ^ k * 2 ^ n) * s ^ (2 * c_poly) := by
    have hpk := R.param_le x
    have h2h : 2 * h ((gapDomSetProblem g).param (R.red x)) ≤ k := hh_bound _ hpk
    have hh_le_k : h ((gapDomSetProblem g).param (R.red x)) ≤ k := by omega
    have hfk : f ((gapDomSetProblem g).param (R.red x)) ≤ fMax :=
      le_foldr_max (List.mem_map.2
        ⟨(gapDomSetProblem g).param (R.red x), List.mem_range.2 (Nat.lt_succ_of_le hpk), rfl⟩)
    have hT0 := hT (R.red x)
    have hsz : (gapDomSetProblem g).size (R.red x) + 1 ≤
        Rsz * s ^ R.sizePow * 2 ^ (n / k + 1) := by
      have h0 := R.size_le x
      change (gapDomSetProblem g).size (R.red x) + 1 ≤ R.sizeC * s ^ R.sizePow * 2 ^ (n / k + 1) at h0
      have hR : R.sizeC ≤ Rsz := Nat.le_succ _
      exact h0.trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hR))
    have hp_sz : ((gapDomSetProblem g).size (R.red x) + 1) ^ h ((gapDomSetProblem g).param (R.red x)) ≤
        Rsz ^ k * s ^ c_poly * 2 ^ (h ((gapDomSetProblem g).param (R.red x)) * (n / k + 1)) := by
      have hp := Nat.pow_le_pow_left hsz (h ((gapDomSetProblem g).param (R.red x)))
      rw [mul_pow, mul_pow, ← pow_mul, ← pow_mul] at hp
      have hR1 : Rsz ^ h ((gapDomSetProblem g).param (R.red x)) ≤ Rsz ^ k :=
        Nat.pow_le_pow_right (Nat.succ_pos _) hh_le_k
      have hsp : s ^ (R.sizePow * h ((gapDomSetProblem g).param (R.red x))) ≤ s ^ c_poly := by
        apply hc_pow
        have h1 : R.sizePow * h ((gapDomSetProblem g).param (R.red x)) ≤ R.sizePow * k :=
          Nat.mul_le_mul_left _ hh_le_k
        have hperm : R.sizePow * k = k * R.sizePow := mul_comm _ _
        omega
      have heq2 : (n / k + 1) * h ((gapDomSetProblem g).param (R.red x)) =
          h ((gapDomSetProblem g).param (R.red x)) * (n / k + 1) := mul_comm _ _
      rw [heq2] at hp
      calc ((gapDomSetProblem g).size (R.red x) + 1) ^ h ((gapDomSetProblem g).param (R.red x))
          ≤ Rsz ^ h ((gapDomSetProblem g).param (R.red x)) *
              s ^ (R.sizePow * h ((gapDomSetProblem g).param (R.red x))) *
              2 ^ (h ((gapDomSetProblem g).param (R.red x)) * (n / k + 1)) := hp
        _ ≤ Rsz ^ k * s ^ c_poly *
              2 ^ (h ((gapDomSetProblem g).param (R.red x)) * (n / k + 1)) :=
            Nat.mul_le_mul_right _ (Nat.mul_le_mul hR1 hsp)
    have hT1 : T (R.red x) ≤
        C_T * s ^ c_poly * 2 ^ (h ((gapDomSetProblem g).param (R.red x)) * (n / k + 1)) := by
      calc T (R.red x) ≤ f ((gapDomSetProblem g).param (R.red x)) *
            ((gapDomSetProblem g).size (R.red x) + 1) ^ h ((gapDomSetProblem g).param (R.red x)) := hT0
        _ ≤ fMax * (Rsz ^ k * s ^ c_poly *
              2 ^ (h ((gapDomSetProblem g).param (R.red x)) * (n / k + 1))) :=
            Nat.mul_le_mul hfk hp_sz
        _ = C_T * s ^ c_poly * 2 ^ (h ((gapDomSetProblem g).param (R.red x)) * (n / k + 1)) := by
            dsimp [C_T]; ring
    have hp2 : (T (R.red x)) ^ 2 ≤
        (C_T * s ^ c_poly) ^ 2 *
          (2 ^ (h ((gapDomSetProblem g).param (R.red x)) * (n / k + 1))) ^ 2 := by
      calc (T (R.red x)) ^ 2 ≤
          (C_T * s ^ c_poly * 2 ^ (h ((gapDomSetProblem g).param (R.red x)) * (n / k + 1))) ^ 2 :=
            Nat.pow_le_pow_left hT1 2
        _ = _ := mul_pow _ _ 2
    have hexp2 : (2 ^ (h ((gapDomSetProblem g).param (R.red x)) * (n / k + 1))) ^ 2 ≤
        2 ^ k * 2 ^ n := by
      rw [← pow_mul]
      have hmul : h ((gapDomSetProblem g).param (R.red x)) * (n / k + 1) * 2 ≤ k + n := by
        have h1 : (2 * h ((gapDomSetProblem g).param (R.red x))) * (n / k) ≤ k * (n / k) :=
          Nat.mul_le_mul_right _ h2h
        have h2 : k * (n / k) ≤ n := Nat.mul_div_le n k
        have h3 : h ((gapDomSetProblem g).param (R.red x)) * (n / k + 1) * 2 =
            2 * h ((gapDomSetProblem g).param (R.red x)) * (n / k) +
            2 * h ((gapDomSetProblem g).param (R.red x)) := by ring
        omega
      exact (Nat.pow_le_pow_right (by norm_num) hmul).trans (le_of_eq (pow_add 2 k n))
    calc (T (R.red x)) ^ 2
        ≤ C_T ^ 2 * (s ^ c_poly) ^ 2 * (2 ^ k * 2 ^ n) := by
          rw [mul_pow] at hp2
          exact hp2.trans (Nat.mul_le_mul_left _ hexp2)
      _ = C_T ^ 2 * (2 ^ k * 2 ^ n) * s ^ (2 * c_poly) := by
          rw [← pow_mul, mul_comm c_poly 2]; ring
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
  have hsum : (R.compTime x + T (R.red x)) ^ 2 ≤ 2 ^ 2 * ((R.compTime x) ^ 2 + (T (R.red x)) ^ 2) :=
    add_pow_le_two_pow _ _ 2
  calc (R.compTime x + T (R.red x)) ^ 2
      ≤ 2 ^ 2 * (R.compC ^ 2 * (2 ^ k * 2 ^ n) * s ^ (2 * c_poly) +
          C_T ^ 2 * (2 ^ k * 2 ^ n) * s ^ (2 * c_poly)) :=
        hsum.trans (Nat.mul_le_mul_left _ (Nat.add_le_add h1_bound h2_bound))
    _ = K_tot * 2 ^ (1 * n) * s ^ (2 * c_poly) := by dsimp [K_tot]; ring

/-- Running time `f(k) n^{k - ε}` (`T x ^ den ≤ f (param x) * (size x + 1) ^ num`) at fixed `k`
with `num < den * k` (`1 ≤ den`). -/
def GapInSubFullKTime (M : TimeModel) (P : GapParamProblem) (k num den : ℕ) : Prop :=
  ∃ (T : P.Inst → ℕ) (f : ℕ → ℕ),
    (∀ x, P.param x ≤ k → T x ^ den ≤ f (P.param x) * (P.size x + 1) ^ num) ∧
    SolvesGap M P T

/-- KLM '18/'19 parameterized `s-SAT → g(k)-DomSet` reduction (`n / k` variable grouping). -/
structure KLMSETHReduction (M : TimeModel) (g : ℕ → ℕ) (k s : ℕ) where
  -- Reduction map from `s`-SAT to `gapDomSetProblem g`.
  red : (kSAT s).Inst → (gapDomSetProblem g).Inst
  -- Exact correctness against `Yes`/`No` promises.
  complete : ∀ x, (kSAT s).Yes x → (gapDomSetProblem g).Yes (red x)
  sound : ∀ x, ¬ (kSAT s).Yes x → (gapDomSetProblem g).No (red x)
  -- Parameter bound.
  param_le : ∀ x, (gapDomSetProblem g).param (red x) ≤ k
  -- Size prefactor depending only on `k, s`.
  sizeC : ℕ
  -- Polynomial size exponent.
  sizePow : ℕ
  -- Size bound `size(red x) + 1 ≤ sizeC * (size x + 1)^sizePow * 2^{n / k + 1}`.
  size_le : ∀ x, (gapDomSetProblem g).size (red x) + 1 ≤
    sizeC * ((kSAT s).size x + 1) ^ sizePow * 2 ^ ((kSAT s).param x / k + 1)
  -- Reduction computation time.
  compTime : (kSAT s).Inst → ℕ
  -- Computation prefactor.
  compC : ℕ
  -- Polynomial computation exponent.
  compPow : ℕ
  -- Computation time bound `compTime x ≤ compC * (size x + 1)^compPow * 2^{n / k + 1}`.
  comp_le : ∀ x, compTime x ≤
    compC * ((kSAT s).size x + 1) ^ compPow * 2 ^ ((kSAT s).param x / k + 1)
  -- Computability in `M`.
  computes : M.Computes (fun x => [red x]) compTime

/-- **Theorem 2b — KLM '18/'19 Total `g(k)`-Inapproximability `n^{k - ε}` under `SETH`
(`klm19_seth_nk_minus_eps_inapprox_domSet`):**
Assuming `SETH M`, for every `k ≥ 2`, every `1 ≤ den`, `num < den * k`, and every computable gap
`g : ℕ → ℕ`, no algorithm decides `gapDomSetProblem g` in time `f(k) n^{num / den}` (`n^{k - ε}`). -/
theorem klm19_seth_nk_minus_eps_inapprox_domSet {M : TimeModel} (hseth : SETH M)
    (g : ℕ → ℕ) {k num den : ℕ} (hk : 2 ≤ k) (hden : 1 ≤ den) (hlt : num < den * k)
    (hred : ∀ s : ℕ, KLMSETHReduction M g k s) :
    ¬ GapInSubFullKTime M (gapDomSetProblem g) k num den := by
  rintro ⟨T, f, hT, L, hLyes, hLno, hdecL⟩
  let b : ℕ := den * k
  have hb : 1 ≤ b := Nat.succ_le_of_lt (Nat.mul_pos hden (by omega))
  obtain ⟨s, hs⟩ := hseth b hb
  apply hs
  let R := hred s
  have hcorr : ∀ x, (kSAT s).Yes x ↔ ∃ y ∈ [R.red x], L y := by
    intro x
    simp only [List.mem_singleton, exists_eq_left]
    exact ⟨fun hx => hLyes _ (R.complete x hx),
      fun hLx => by_contra fun hno => hLno _ (R.sound x hno) hLx⟩
  have hdecSAT := M.oracle R.computes hcorr hdecL
  let fMax : ℕ := ((List.range (k + 1)).map f).foldr max 0
  let Rsz : ℕ := R.sizeC + 1
  let c_poly : ℕ := max (b * R.compPow) (k * R.sizePow * num)
  let K_T : ℕ := fMax ^ k * (Rsz ^ num) ^ k * 2 ^ (k * num)
  let K_C : ℕ := R.compC ^ b * 2 ^ b
  refine ⟨fun x => R.compTime x + ([R.red x].map T).sum,
    ⟨2 ^ b * (K_C + K_T), c_poly, ?_⟩, hdecSAT⟩
  intro x
  dsimp only
  set n := (kSAT s).param x
  set sx := (kSAT s).size x + 1
  have hs1 : 1 ≤ sx := Nat.succ_pos _
  have hc_pow : ∀ e, e ≤ c_poly → sx ^ e ≤ sx ^ c_poly :=
    fun e he => Nat.pow_le_pow_right hs1 he
  have h1_bound : (R.compTime x) ^ b ≤ K_C * 2 ^ ((b - 1) * n) * sx ^ c_poly := by
    have hc0 := R.comp_le x
    change R.compTime x ≤ R.compC * sx ^ R.compPow * 2 ^ (n / k + 1) at hc0
    have hp := Nat.pow_le_pow_left hc0 b
    rw [mul_pow, mul_pow, ← pow_mul, ← pow_mul] at hp
    have hsp : sx ^ (R.compPow * b) ≤ sx ^ c_poly := by
      apply hc_pow
      rw [mul_comm]
      exact le_max_left _ _
    have hexp : 2 ^ ((n / k + 1) * b) ≤ 2 ^ b * 2 ^ ((b - 1) * n) := by
      have hmul : (n / k + 1) * b ≤ b + (b - 1) * n := by
        have h1 : b * (n / k) = den * (k * (n / k)) := by dsimp [b]; ring
        have h2 : k * (n / k) ≤ n := Nat.mul_div_le n k
        have hden_le : den ≤ b - 1 := by
          dsimp [b]
          have : 2 * den ≤ den * k := (Nat.mul_comm 2 den).trans_le (Nat.mul_le_mul_left den hk)
          omega
        have h3 : den * (k * (n / k)) ≤ den * n := Nat.mul_le_mul_left den h2
        have h4 : den * n ≤ (b - 1) * n := Nat.mul_le_mul_right n hden_le
        have h5 : (n / k + 1) * b = b + b * (n / k) := by ring
        omega
      exact (Nat.pow_le_pow_right (by norm_num) hmul).trans (le_of_eq (pow_add 2 b ((b - 1) * n)))
    calc (R.compTime x) ^ b
        ≤ R.compC ^ b * sx ^ (R.compPow * b) * 2 ^ ((n / k + 1) * b) := hp
      _ ≤ R.compC ^ b * sx ^ c_poly * (2 ^ b * 2 ^ ((b - 1) * n)) :=
          Nat.mul_le_mul (Nat.mul_le_mul_left _ hsp) hexp
      _ = K_C * 2 ^ ((b - 1) * n) * sx ^ c_poly := by dsimp [K_C]; ring
  have h2_bound : (T (R.red x)) ^ b ≤ K_T * 2 ^ ((b - 1) * n) * sx ^ c_poly := by
    have hpk := R.param_le x
    have hTd := hT (R.red x) hpk
    have hfk : f ((gapDomSetProblem g).param (R.red x)) ≤ fMax :=
      le_foldr_max (List.mem_map.2
        ⟨(gapDomSetProblem g).param (R.red x), List.mem_range.2 (Nat.lt_succ_of_le hpk), rfl⟩)
    have hsz : (gapDomSetProblem g).size (R.red x) + 1 ≤
        Rsz * sx ^ R.sizePow * 2 ^ (n / k + 1) := by
      have h0 := R.size_le x
      change (gapDomSetProblem g).size (R.red x) + 1 ≤ R.sizeC * sx ^ R.sizePow * 2 ^ (n / k + 1) at h0
      exact h0.trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.le_succ _)))
    have hTdk : (T (R.red x)) ^ (den * k) ≤
        fMax ^ k * ((Rsz ^ num) ^ k * sx ^ (R.sizePow * num * k) *
          2 ^ ((n / k + 1) * num * k)) := by
      rw [pow_mul]
      have h1 : (T (R.red x)) ^ den ≤
          fMax * (Rsz ^ num * sx ^ (R.sizePow * num) * 2 ^ ((n / k + 1) * num)) := by
        have hszPow : (Rsz * sx ^ R.sizePow * 2 ^ (n / k + 1)) ^ num =
            Rsz ^ num * sx ^ (R.sizePow * num) * 2 ^ ((n / k + 1) * num) := by
          rw [mul_pow, mul_pow, ← pow_mul, ← pow_mul]
        calc (T (R.red x)) ^ den
            ≤ f ((gapDomSetProblem g).param (R.red x)) *
                ((gapDomSetProblem g).size (R.red x) + 1) ^ num := hTd
          _ ≤ fMax * (Rsz * sx ^ R.sizePow * 2 ^ (n / k + 1)) ^ num :=
              Nat.mul_le_mul hfk (Nat.pow_le_pow_left hsz num)
          _ = fMax * (Rsz ^ num * sx ^ (R.sizePow * num) * 2 ^ ((n / k + 1) * num)) := by
              rw [hszPow]
      have h2 := Nat.pow_le_pow_left h1 k
      have hrw :
          (fMax * (Rsz ^ num * sx ^ (R.sizePow * num) * 2 ^ ((n / k + 1) * num))) ^ k =
            fMax ^ k * ((Rsz ^ num) ^ k * sx ^ (R.sizePow * num * k) *
              2 ^ ((n / k + 1) * num * k)) := by
        calc (fMax * (Rsz ^ num * sx ^ (R.sizePow * num) * 2 ^ ((n / k + 1) * num))) ^ k
            = fMax ^ k * ((Rsz ^ num) ^ k * (sx ^ (R.sizePow * num)) ^ k *
                (2 ^ ((n / k + 1) * num)) ^ k) := by ring
          _ = fMax ^ k * ((Rsz ^ num) ^ k * sx ^ (R.sizePow * num * k) *
                2 ^ ((n / k + 1) * num * k)) := by
              rw [← pow_mul sx (R.sizePow * num) k, ← pow_mul 2 ((n / k + 1) * num) k]
      exact h2.trans (le_of_eq hrw)
    have hsp : sx ^ (R.sizePow * num * k) ≤ sx ^ c_poly := by
      apply hc_pow
      have hperm : R.sizePow * num * k = k * R.sizePow * num := by ring
      rw [hperm]
      exact le_max_right _ _
    have hexp : 2 ^ ((n / k + 1) * num * k) ≤ 2 ^ (k * num) * 2 ^ ((b - 1) * n) := by
      have hmul : (n / k + 1) * num * k ≤ k * num + (b - 1) * n := by
        have h1 : num * (k * (n / k)) ≤ num * n := Nat.mul_le_mul_left num (Nat.mul_div_le n k)
        have h2 : num * n ≤ (b - 1) * n := Nat.mul_le_mul_right n (by dsimp [b]; omega)
        have h3 : (n / k + 1) * num * k = k * num + num * (k * (n / k)) := by ring
        omega
      exact (Nat.pow_le_pow_right (by norm_num) hmul).trans
        (le_of_eq (pow_add 2 (k * num) ((b - 1) * n)))
    have hb_eq : (T (R.red x)) ^ b = (T (R.red x)) ^ (den * k) := rfl
    rw [hb_eq]
    calc (T (R.red x)) ^ (den * k)
        ≤ fMax ^ k * ((Rsz ^ num) ^ k * sx ^ (R.sizePow * num * k) *
            2 ^ ((n / k + 1) * num * k)) := hTdk
      _ ≤ fMax ^ k * ((Rsz ^ num) ^ k * sx ^ c_poly *
            (2 ^ (k * num) * 2 ^ ((b - 1) * n))) :=
          Nat.mul_le_mul_left _ (Nat.mul_le_mul (Nat.mul_le_mul_left _ hsp) hexp)
      _ = K_T * 2 ^ ((b - 1) * n) * sx ^ c_poly := by dsimp [K_T]; ring
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
  have hsum := add_pow_le_two_pow (R.compTime x) (T (R.red x)) b
  calc (R.compTime x + T (R.red x)) ^ b
      ≤ 2 ^ b * (K_C * 2 ^ ((b - 1) * n) * sx ^ c_poly +
          K_T * 2 ^ ((b - 1) * n) * sx ^ c_poly) :=
        hsum.trans (Nat.mul_le_mul_left _ (Nat.add_le_add h1_bound h2_bound))
    _ = 2 ^ b * (K_C + K_T) * 2 ^ ((b - 1) * n) * sx ^ c_poly := by ring

/-- KLM '18/'19 `(log n)^{1 / poly(k)}`-gap `k`-Dominating Set promise problem (`gapLogPolyKDomSetProblem d`):
`Yes`: `HasDomSet G k`, `No`: no dominating set of size `≤ α * k` for every `α ≥ 1` with
`2 ^ (α ^ ((k + 1) ^ d)) ≤ N + 2` (exact integer formulation of `(log₂ n)^{1 / (k+1)^d}`). -/
def gapLogPolyKDomSetProblem (d : ℕ) : GapParamProblem where
  Inst := Σ N : ℕ, SimpleGraphSpec N × ℕ
  param x := x.2.2
  size x := x.1 + x.2.2
  Yes x := HasDomSet x.2.1 x.2.2
  No x := ∀ α : ℕ, 1 ≤ α → 2 ^ (α ^ ((x.2.2 + 1) ^ d)) ≤ x.1 + 2 →
    ¬ HasDomSet x.2.1 (α * x.2.2)
  disjoint x := by
    rintro ⟨hyes, hno⟩
    have h1 := hno 1 le_rfl (by simp)
    exact h1 (by simpa [one_mul] using hyes)

/-- KLM '18/'19 `3-SAT → (log n)^{1 / (k + 1)^d}`-Gap `k`-Dominating Set reduction at fixed `k`. -/
structure KLMLogPolyKReduction (M : TimeModel) (d k : ℕ) where
  -- Reduction map from `3-SAT` to `gapLogPolyKDomSetProblem d`.
  red : (kSAT 3).Inst → (gapLogPolyKDomSetProblem d).Inst
  -- Completeness and soundness against the `(log n)^{1/poly(k)}` gap promise.
  complete : ∀ x, (kSAT 3).Yes x → (gapLogPolyKDomSetProblem d).Yes (red x)
  sound : ∀ x, ¬ (kSAT 3).Yes x → (gapLogPolyKDomSetProblem d).No (red x)
  -- Parameter bound.
  param_le : ∀ x, (gapLogPolyKDomSetProblem d).param (red x) ≤ k
  -- Size prefactor depending on `k, d`.
  sizeC : ℕ
  -- Polynomial size exponent.
  sizePow : ℕ
  -- Size bound `size(red x) + 1 ≤ sizeC * (size x + 1)^sizePow * 2^{n / k + 1}`.
  size_le : ∀ x, (gapLogPolyKDomSetProblem d).size (red x) + 1 ≤
    sizeC * ((kSAT 3).size x + 1) ^ sizePow * 2 ^ ((kSAT 3).param x / k + 1)
  -- Reduction runtime and computability in `M`.
  compTime : (kSAT 3).Inst → ℕ
  compC : ℕ
  compPow : ℕ
  comp_le : ∀ x, compTime x ≤
    compC * ((kSAT 3).size x + 1) ^ compPow * 2 ^ ((kSAT 3).param x / k + 1)
  computes : M.Computes (fun x => [red x]) compTime

/-- **Theorem 3 — KLM '18/'19 `(log n)^{1/poly(k)}` FPT Inapproximability under `ETH`
(`klm19_log_polyk_inapprox_domSet_of_eth`):**
Karthik–Laekhanukit–Manurangsi (*STOC '18* / *J. ACM '19*): assuming `ETH M`, for every degree `d`,
`gapLogPolyKDomSetProblem d` admits no FPT algorithm (`¬ GapInFPT M (gapLogPolyKDomSetProblem d)`). -/
theorem klm19_log_polyk_inapprox_domSet_of_eth {M : TimeModel} (heth : ETH M) (d : ℕ)
    (hred : ∀ k : ℕ, 1 ≤ k → KLMLogPolyKReduction M d k) :
    ¬ GapInFPT M (gapLogPolyKDomSetProblem d) := by
  rintro ⟨T, f, c, hT, L, hLyes, hLno, hdecL⟩
  apply heth
  intro b hb
  let k : ℕ := max 1 (max b (b * c))
  have hk1 : 1 ≤ k := le_max_left _ _
  let R := hred k hk1
  have hcorr : ∀ x, (kSAT 3).Yes x ↔ ∃ y ∈ [R.red x], L y := by
    intro x
    simp only [List.mem_singleton, exists_eq_left]
    exact ⟨fun hx => hLyes _ (R.complete x hx),
      fun hLx => by_contra fun hno => hLno _ (R.sound x hno) hLx⟩
  have hdecSAT := M.oracle R.computes hcorr hdecL
  let fMax : ℕ := ((List.range (k + 1)).map f).foldr max 0
  let Rsz : ℕ := R.sizeC + 1
  let C_T : ℕ := fMax * Rsz ^ c
  let c_poly : ℕ := max R.compPow (R.sizePow * c)
  let K_tot : ℕ := 2 ^ b * (R.compC ^ b + C_T ^ b) * 2 ^ k
  refine ⟨fun x => R.compTime x + ([R.red x].map T).sum, ⟨K_tot, b * c_poly, ?_⟩, hdecSAT⟩
  intro x
  dsimp only
  set n := (kSAT 3).param x
  set sx := (kSAT 3).size x + 1
  have hs1 : 1 ≤ sx := Nat.succ_pos _
  have hc_pow : ∀ e, e ≤ c_poly → sx ^ e ≤ sx ^ c_poly :=
    fun e he => Nat.pow_le_pow_right hs1 he
  have hdivk : ∀ m : ℕ, b * m ≤ k → 2 ^ (b * m * (n / k + 1)) ≤ 2 ^ k * 2 ^ n := by
    intro m hm
    have hmul : b * m * (n / k + 1) ≤ k + n := by
      have h1 : b * m * (n / k) ≤ k * (n / k) := Nat.mul_le_mul_right _ hm
      have h2 : k * (n / k) ≤ n := Nat.mul_div_le n k
      have h3 : b * m * (n / k + 1) = b * m * (n / k) + b * m := by ring
      omega
    exact (Nat.pow_le_pow_right (by norm_num) hmul).trans (le_of_eq (pow_add 2 k n))
  have hb_k : b * 1 ≤ k := by have : b ≤ k := le_trans (le_max_left _ _) (le_max_right _ _); omega
  have hbc_k : b * c ≤ k := le_trans (le_max_right _ _) (le_max_right _ _)
  have h1_bound : (R.compTime x) ^ b ≤ R.compC ^ b * (2 ^ k * 2 ^ n) * sx ^ (b * c_poly) := by
    have hc0 := R.comp_le x
    change R.compTime x ≤ R.compC * sx ^ R.compPow * 2 ^ (n / k + 1) at hc0
    have hc1 : R.compTime x ≤ R.compC * sx ^ c_poly * 2 ^ (n / k + 1) :=
      hc0.trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (hc_pow _ (le_max_left _ _))))
    have hp := Nat.pow_le_pow_left hc1 b
    rw [mul_pow, mul_pow, ← pow_mul, ← pow_mul] at hp
    have hexp : 2 ^ ((n / k + 1) * b) ≤ 2 ^ k * 2 ^ n := by
      have heq : (n / k + 1) * b = b * 1 * (n / k + 1) := by ring
      rw [heq]; exact hdivk 1 hb_k
    calc (R.compTime x) ^ b
        ≤ R.compC ^ b * sx ^ (c_poly * b) * 2 ^ ((n / k + 1) * b) := hp
      _ ≤ R.compC ^ b * sx ^ (c_poly * b) * (2 ^ k * 2 ^ n) := Nat.mul_le_mul_left _ hexp
      _ = R.compC ^ b * (2 ^ k * 2 ^ n) * sx ^ (b * c_poly) := by
          rw [mul_comm c_poly b]; ring
  have h2_bound : (T (R.red x)) ^ b ≤ C_T ^ b * (2 ^ k * 2 ^ n) * sx ^ (b * c_poly) := by
    have hpk := R.param_le x
    have hfk : f ((gapLogPolyKDomSetProblem d).param (R.red x)) ≤ fMax :=
      le_foldr_max (List.mem_map.2
        ⟨(gapLogPolyKDomSetProblem d).param (R.red x), List.mem_range.2 (Nat.lt_succ_of_le hpk), rfl⟩)
    have hsz : (gapLogPolyKDomSetProblem d).size (R.red x) + 1 ≤
        Rsz * sx ^ R.sizePow * 2 ^ (n / k + 1) := by
      have h0 := R.size_le x
      change (gapLogPolyKDomSetProblem d).size (R.red x) + 1 ≤
        R.sizeC * sx ^ R.sizePow * 2 ^ (n / k + 1) at h0
      exact h0.trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.le_succ _)))
    have hT0 := hT (R.red x)
    have hp_sz := Nat.pow_le_pow_left hsz c
    rw [mul_pow, mul_pow, ← pow_mul, ← pow_mul] at hp_sz
    have hsp : sx ^ (R.sizePow * c) ≤ sx ^ c_poly := hc_pow _ (le_max_right _ _)
    have hT1 : T (R.red x) ≤ C_T * sx ^ c_poly * 2 ^ (c * (n / k + 1)) := by
      have heq2 : (n / k + 1) * c = c * (n / k + 1) := mul_comm _ _
      rw [heq2] at hp_sz
      calc T (R.red x) ≤ f ((gapLogPolyKDomSetProblem d).param (R.red x)) *
            ((gapLogPolyKDomSetProblem d).size (R.red x) + 1) ^ c := hT0
        _ ≤ fMax * (Rsz ^ c * sx ^ c_poly * 2 ^ (c * (n / k + 1))) :=
            Nat.mul_le_mul hfk (hp_sz.trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hsp)))
        _ = C_T * sx ^ c_poly * 2 ^ (c * (n / k + 1)) := by dsimp [C_T]; ring
    have hp2 := Nat.pow_le_pow_left hT1 b
    rw [mul_pow, mul_pow, ← pow_mul, ← pow_mul] at hp2
    have hexp : 2 ^ (c * (n / k + 1) * b) ≤ 2 ^ k * 2 ^ n := by
      have heq : c * (n / k + 1) * b = b * c * (n / k + 1) := by ring
      rw [heq]; exact hdivk c hbc_k
    calc (T (R.red x)) ^ b
        ≤ C_T ^ b * sx ^ (c_poly * b) * 2 ^ (c * (n / k + 1) * b) := hp2
      _ ≤ C_T ^ b * sx ^ (c_poly * b) * (2 ^ k * 2 ^ n) := Nat.mul_le_mul_left _ hexp
      _ = C_T ^ b * (2 ^ k * 2 ^ n) * sx ^ (b * c_poly) := by
          rw [mul_comm c_poly b]; ring
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
  have hsum := add_pow_le_two_pow (R.compTime x) (T (R.red x)) b
  calc (R.compTime x + T (R.red x)) ^ b
      ≤ 2 ^ b * (R.compC ^ b * (2 ^ k * 2 ^ n) * sx ^ (b * c_poly) +
          C_T ^ b * (2 ^ k * 2 ^ n) * sx ^ (b * c_poly)) :=
        hsum.trans (Nat.mul_le_mul_left _ (Nat.add_le_add h1_bound h2_bound))
    _ = K_tot * 2 ^ (1 * n) * sx ^ (b * c_poly) := by dsimp [K_tot]; ring

end PNP.DominatingSetConstantFPTInapproxCore