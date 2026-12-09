/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Data.Finset.Powerset
import PNP.GKPV12DenselyRegularAndHash
import PNP.RandomizedQueryAndCommCore

/-!
# Resilient Pointer Separation Core (`GapID`, `BlueRed`, `PtrFcn`, Inline GV, & `Theorem 1`)

This module formalizes Sections 1.1, 1.3, and 2 of Eric Blais and Joshua Brody,
*Optimal Separation and Strong Direct Sum for Randomized Query Complexity* (*34th CCC*,
LIPIcs Vol. 137, pp. 29:1–29:17, 2019, `https://doi.org/10.4230/LIPIcs.CCC.2019.29`):

1. **Generalized Query & Average-Query Complexity (`GenRandDT`, `HasAvgRandDT`):**
   - Extends `PNP.QueryTFNP.QueryDT` with exact path query counts (`genQueries`), queried
     coordinate lists (`genQueriedList`), finite product combinators (`finDistPi`), and
     worst-case and average-case randomized complexity predicates for total and partial functions,
     including `(2k + 1)`-fold majority amplification preserving expected query complexity.
2. **Gap Identity Lower Bound (`gapID`, `lemma7_gapID_lb`):**
   - Establishes `R̄_ε(GapID) ≥ (1 / 8) * min (log₂(1 / ε)) m` uniformly for all `m ≥ 3` (both
     even and odd `⌊m / 2⌋` and `⌈m / 2⌉` thresholds) on `0 < ε ≤ 1 / 4`, plus the `ε = 0` bound
     and an explicit `0 / 1`-query counterexample showing why uniform `Ω(log(1 / ε))` fails as
     `ε → 1 / 2`.
3. **Blue-Red Grid Reduction (`blueRed`, `lemma8_blueRed_ge_gapID`):**
   - Defines `BlueRed` over `{black, red, blue}` `n × m` grids and proves the exact expected query
     reduction `R̄_ε(BlueRed) ≥ (n / 4) * R̄_ε(GapID)` for every `n ≥ 1, m ≥ 1, ε ≥ 0`.
4. **Pointer Function Separation & Algorithm 1 (`ptrFcn`, `claim6`, `lemma9`, `lemma10`):**
   - Formalizes `PtrFcn`, proves the special-cell probe lemma (`Claim 6`), reduces `BlueRed` at
     weight `⌈m / 2⌉ = 1 + ⌊(m - 1) / 2⌋` to `PtrFcn` (`Lemma 9`: `R̄_{2ε}(BlueRed) ≤ R̄_ε(PtrFcn)`),
     and constructs `PtrFcnSolver` (`Algorithm 1`) with `m ≥ 3`, explicit `row_ℓ = none` guard,
     and special-column preservation (`Lemma 10`: `R_ε(PtrFcn) = O(n log(1 / ε) + m)`).
5. **Inline `𝔽₂` Gilbert–Varshamov Resilient Map & `Theorem 1`:**
   - Constructs a self-contained `(5 d)`-resilient linear map `φ : {0,1}^{15 d} → {0,1}^d`
     for every `d ≥ 1` via `2 * 3^15 < 2^25` and `fact32_transpose_resilient`, proves exact
     linear-fiber cardinalities `2^{C - |S| - d}` and both worst-case and average-case `Lemma 13`
     lifting, and establishes **Theorem 1** (`R_ε(EncFcn) ≥ R̄_ε(EncFcn) = Ω(R(EncFcn) · log(1/ε))`
     across `2^{-(log₂ N)^{1/3}} < ε ≤ 1/3`, using `1/8 < ε ≤ 1/3` majority amplification).

## References

- Eric Blais and Joshua Brody (2019), *Optimal Separation and Strong Direct Sum for Randomized
  Query Complexity*, *34th Computational Complexity Conference (CCC 2019)*, LIPIcs Vol. 137,
  pp. 29:1–29:17, `https://doi.org/10.4230/LIPIcs.CCC.2019.29`.
-/

set_option autoImplicit false

namespace PNP.BB19ResilientPtrSeparationCore

open scoped BigOperators
open PNP.FiniteSearch (Assignment)
open PNP.QueryTFNP (QueryDT)
open PNP.DeterministicQueryLiftingCore (dtDepth dtComputeFn HasDTDepth fullQueryDT fullQueryDT_spec)
open PNP.RandomizedQueryAndCommCore (FinDist InputDist RandDT HasRandDTDepth dtDistErr
  majorityDT majorityDT_eval majorityDT_depth_le seqDT countTrueDT)
open PNP.GKPV12XORCircuitAndChernoffCore (boolToZ2 z2ToBool boolToZ2_z2ToBool z2ToBool_boolToZ2
  z2_eq_zero_or_one z2ToBool_sum_eq_odd hammingWeight XORCircuit)
open PNP.GKPV12DenselyRegularAndHash (IsResilient fact32_transpose_resilient)

/-! ## Section 1: Generalized Query Trees, Average Query Complexity, & Distribution Helpers -/

/-- Exact worst-case depth of a generalized query decision tree `QueryDT Q Ans α`. -/
def genDepth {Q Ans α : Type} [Fintype Ans] [Nonempty Ans] : QueryDT Q Ans α → Nat
  | .leaf _ => 0
  | .branch _ k => (Finset.univ.sup fun a : Ans => genDepth (k a)) + 1

/-- Number of queries performed by `t : QueryDT Q Ans α` along input oracle `x : Q → Ans`. -/
def genQueries {Q Ans α : Type} : QueryDT Q Ans α → (Q → Ans) → Nat
  | .leaf _, _ => 0
  | .branch q k, x => 1 + genQueries (k (x q)) x

/-- List of coordinates queried by `t : QueryDT Q Ans α` on input `x : Q → Ans`, in order. -/
def genQueriedList {Q Ans α : Type} : QueryDT Q Ans α → (Q → Ans) → List Q
  | .leaf _, _ => []
  | .branch q k, x => q :: genQueriedList (k (x q)) x

/-- Length of `genQueriedList t x` equals `genQueries t x`. -/
theorem genQueriedList_length {Q Ans α : Type} (t : QueryDT Q Ans α) (x : Q → Ans) :
    (genQueriedList t x).length = genQueries t x := by
  induction t with
  | leaf _ => rfl
  | branch q k ih => dsimp only [genQueriedList, genQueries, List.length_cons]; rw [ih (x q)]; omega

/-- On any finite nonempty answer alphabet, `genQueries t x ≤ genDepth t`. -/
theorem genQueries_le_genDepth {Q Ans α : Type} [Fintype Ans] [Nonempty Ans]
    (t : QueryDT Q Ans α) (x : Q → Ans) : genQueries t x ≤ genDepth t := by
  induction t with
  | leaf _ => exact Nat.le_refl 0
  | branch q k ih =>
      dsimp only [genQueries, genDepth]
      have hsub := Nat.le_trans (ih (x q))
        (Finset.le_sup (f := fun a : Ans => genDepth (k a)) (Finset.mem_univ (x q)))
      omega

/-- Exact agreement along `genQueriedList t x` guarantees identical evaluation and query count. -/
theorem genEval_eq_of_agree {Q Ans α : Type} (t : QueryDT Q Ans α) (x y : Q → Ans)
    (hag : ∀ q ∈ genQueriedList t x, x q = y q) :
    t.eval x = t.eval y ∧ genQueries t x = genQueries t y ∧ genQueriedList t x = genQueriedList t y := by
  induction t with
  | leaf a => exact ⟨rfl, rfl, rfl⟩
  | branch q k ih =>
      have hq : x q = y q := hag q List.mem_cons_self
      obtain ⟨heval, hlen, hlist⟩ := ih (x q) fun r hr => hag r (List.mem_cons_of_mem q hr)
      dsimp only [QueryDT.eval, genQueries, genQueriedList]; rw [← hq, heval, hlen, hlist]; exact ⟨rfl, rfl, rfl⟩

/-- Boolean `QueryDT (Fin n) Bool α` specialized query count `dtQueries t x`. -/
abbrev dtQueries {n : Nat} {α : Type} (t : QueryDT (Fin n) Bool α) (x : Assignment n) : Nat := genQueries t x

/-- For Boolean decision trees, `dtQueries t x ≤ dtDepth t`. -/
theorem dtQueries_le_dtDepth {n : Nat} {α : Type} (t : QueryDT (Fin n) Bool α) (x : Assignment n) :
    dtQueries t x ≤ dtDepth t := by
  induction t with
  | leaf _ => exact Nat.le_refl 0
  | branch q k ih =>
      dsimp only [dtQueries, genQueries, dtDepth]; have hsub : genQueries (k (x q)) x ≤ dtDepth (k (x q)) := ih (x q)
      cases hxq : x q <;> rw [hxq] at hsub
      · have hle : dtDepth (k false) ≤ max (dtDepth (k false)) (dtDepth (k true)) := le_max_left _ _; omega
      · have hle : dtDepth (k true) ≤ max (dtDepth (k false)) (dtDepth (k true)) := le_max_right _ _; omega

/-- A generalized randomized decision tree over oracle domain `Q` and answer type `Ans`. -/
abbrev GenRandDT (Q Ans α : Type) := FinDist (QueryDT Q Ans α)

/-- Expected number of queries performed by `T : GenRandDT Q Ans α` on input `x : Q → Ans`. -/
def GenRandDT.avgQueries {Q Ans α : Type} (T : GenRandDT Q Ans α) (x : Q → Ans) : ℝ :=
  T.expect fun t => (genQueries t x : ℝ)

/-- Expected queries are always nonnegative. -/
theorem GenRandDT.avgQueries_nonneg {Q Ans α : Type} (T : GenRandDT Q Ans α) (x : Q → Ans) : 0 ≤ T.avgQueries x := by
  rw [← T.expect_const 0]; exact T.expect_le_expect fun _ _ => Nat.cast_nonneg _

/-- Worst-case depth of `T : GenRandDT Q Ans α` over its support. -/
def GenRandDT.depth {Q Ans α : Type} [Fintype Ans] [Nonempty Ans] (T : GenRandDT Q Ans α) : Nat :=
  T.entries.foldr (fun e acc => max (genDepth e.2) acc) 0

/-- Every tree in the support of `T` has `genDepth ≤ T.depth`. -/
theorem GenRandDT.genDepth_le_depth {Q Ans α : Type} [Fintype Ans] [Nonempty Ans]
    (T : GenRandDT Q Ans α) : ∀ e ∈ T.entries, genDepth e.2 ≤ T.depth := by
  dsimp only [GenRandDT.depth]
  induction T.entries with
  | nil => intro _ h; cases h
  | cons a rest ih =>
      intro e he; simp only [List.foldr_cons]
      rcases List.mem_cons.mp he with rfl | hrest
      · exact Nat.le_max_left _ _
      · exact Nat.le_trans (ih e hrest) (Nat.le_max_right _ _)

/-- Upper bound criterion for `GenRandDT.depth`. -/
theorem GenRandDT.depth_le_of_all {Q Ans α : Type} [Fintype Ans] [Nonempty Ans]
    (T : GenRandDT Q Ans α) (d : Nat) (h : ∀ e ∈ T.entries, genDepth e.2 ≤ d) : T.depth ≤ d := by
  dsimp only [GenRandDT.depth]
  have haux : ∀ L : List (ℝ × QueryDT Q Ans α), (∀ e ∈ L, genDepth e.2 ≤ d) →
      L.foldr (fun e acc => max (genDepth e.2) acc) 0 ≤ d := by
    intro L
    induction L with
    | nil => intro _; exact Nat.zero_le d
    | cons a rest ih =>
        intro hL; simp only [List.foldr_cons]
        exact max_le (hL a List.mem_cons_self) (ih fun e he => hL e (List.mem_cons_of_mem a he))
  exact haux T.entries h

/-- Probability that `T : GenRandDT Q Ans α` fails to output `v` on input `x`. -/
noncomputable def GenRandDT.errAt {Q Ans α : Type} (T : GenRandDT Q Ans α) (x : Q → Ans) (v : α) : ℝ := by
  classical
  exact T.expect fun t => if t.eval x = v then 0 else 1

/-- Worst-case depth complexity predicate `R_ε^{dt}(f) ≤ d` for partial functions `f`. -/
def HasGenRandDepth {Q Ans α : Type} [Fintype Ans] [Nonempty Ans]
    (f : (Q → Ans) → Option α) (ε : ℝ) (d : Nat) : Prop :=
  ∃ T : GenRandDT Q Ans α, T.depth ≤ d ∧ ∀ x v, f x = some v → T.errAt x v ≤ ε

/-- Average-query randomized complexity predicate `R̄_ε(f) ≤ q` for partial functions `f`. -/
def HasGenAvgRandQueries {Q Ans α : Type} (f : (Q → Ans) → Option α) (ε q : ℝ) : Prop :=
  ∃ T : GenRandDT Q Ans α, (∀ x v, f x = some v → T.errAt x v ≤ ε) ∧ (∀ x v, f x = some v → T.avgQueries x ≤ q)

/-- Every worst-case depth bound on a partial function yields the same average-query bound. -/
theorem hasGenRandDepth_to_avg {Q Ans α : Type} [Fintype Ans] [Nonempty Ans]
    {f : (Q → Ans) → Option α} {ε : ℝ} {d : Nat} (h : HasGenRandDepth f ε d) :
    HasGenAvgRandQueries f ε (d : ℝ) := by
  obtain ⟨T, hdep, herr⟩ := h
  refine ⟨T, herr, fun x _ _ => ?_⟩; rw [← T.expect_const (d : ℝ)]
  exact T.expect_le_expect fun e he => by
    exact_mod_cast Nat.le_trans (genQueries_le_genDepth e.2 x) (Nat.le_trans (T.genDepth_le_depth e he) hdep)

/-- Expected query count of `T : RandDT n α` on Boolean assignment `z : Assignment n`. -/
def RandDT.avgQueries {n : Nat} {α : Type} (T : RandDT n α) (z : Assignment n) : ℝ := GenRandDT.avgQueries T z

/-- Average randomized query complexity predicate `R̄_ε(f) ≤ q` for total functions `f`. -/
def HasAvgRandDT {n : Nat} {α : Type} (f : Assignment n → α) (ε q : ℝ) : Prop :=
  ∃ T : RandDT n α, (∀ z, T.fnErrProb f z ≤ ε) ∧ (∀ z, RandDT.avgQueries T z ≤ q)

/-- Equivalence between total `HasAvgRandDT` and partial `HasGenAvgRandQueries` on `some ∘ f`. -/
theorem hasAvgRandDT_iff_gen {n : Nat} {α : Type} (f : Assignment n → α) (ε q : ℝ) :
    HasAvgRandDT f ε q ↔ HasGenAvgRandQueries (fun z => some (f z)) ε q := by
  constructor
  · rintro ⟨T, herr, havg⟩; refine ⟨T, fun z v hv => ?_, fun z _ _ => havg z⟩
    have hfz : f z = v := Option.some.inj hv; subst hfz; exact herr z
  · rintro ⟨T, herr, havg⟩; exact ⟨T, fun z => herr z (f z) rfl, fun z => havg z (f z) rfl⟩

/-- Worst-case randomized query depth `HasRandDTDepth f ε d` implies `HasAvgRandDT f ε d`. -/
theorem hasRandDTDepth_to_avg {n : Nat} {α : Type} {f : Assignment n → α} {ε : ℝ} {d : Nat}
    (h : HasRandDTDepth f ε d) : HasAvgRandDT f ε (d : ℝ) := by
  obtain ⟨T, hdep, herr⟩ := h; refine ⟨T, herr, fun z => ?_⟩
  dsimp only [RandDT.avgQueries, GenRandDT.avgQueries]; rw [← T.expect_const (d : ℝ)]
  exact T.expect_le_expect fun e he => by
    exact_mod_cast Nat.le_trans (dtQueries_le_dtDepth e.2 z) (Nat.le_trans (T.dtDepth_le_depth e he) hdep)

/-- Finite linear-expectation identity for `FinDist`. -/
theorem finDist_expect_add {α : Type} (D : FinDist α) (g₁ g₂ : α → ℝ) :
    D.expect (fun a => g₁ a + g₂ a) = D.expect g₁ + D.expect g₂ := by
  dsimp only [FinDist.expect]
  induction D.entries with | nil => simp | cons _ _ ih => simp only [List.map_cons, List.sum_cons, ih]; ring

/-- Subtraction linearity for `FinDist.expect`. -/
theorem finDist_expect_sub {α : Type} (D : FinDist α) (g₁ g₂ : α → ℝ) :
    D.expect (fun a => g₁ a - g₂ a) = D.expect g₁ - D.expect g₂ := by
  rw [show (fun a => g₁ a - g₂ a) = fun a => g₁ a + (-1) * g₂ a from funext fun a => by ring,
    finDist_expect_add, D.expect_const_mul]; ring

private theorem finDist_expect_swap {α β : Type} (D₁ : FinDist α) (D₂ : FinDist β) (F : α → β → ℝ) :
    D₁.expect (fun a => D₂.expect (fun b => F a b)) = D₂.expect (fun b => D₁.expect (fun a => F a b)) := by
  dsimp only [FinDist.expect]
  have haux : ∀ (L₁ : List (ℝ × α)) (L₂ : List (ℝ × β)),
      (L₁.map fun e₁ => e₁.1 * (L₂.map fun e₂ => e₂.1 * F e₁.2 e₂.2).sum).sum =
        (L₂.map fun e₂ => e₂.1 * (L₁.map fun e₁ => e₁.1 * F e₁.2 e₂.2).sum).sum := fun L₁ => by
    induction L₁ with
    | nil => intro L₂; simp only [List.map_nil, List.sum_nil]
             induction L₂ with
             | nil => simp
             | cons _ _ ih => rw [List.map_cons, List.sum_cons, mul_zero, zero_add]; exact ih
    | cons e₁ r₁ ih₁ =>
        intro L₂; simp only [List.map_cons, List.sum_cons, ih₁ L₂]
        induction L₂ with
        | nil => simp
        | cons e₂ _ ih =>
            simp only [List.map_cons, List.sum_cons]; rw [mul_add, mul_add]
            linarith [mul_left_comm e₁.1 e₂.1 (F e₁.2 e₂.2)]
  exact haux D₁.entries D₂.entries

/-- Uniform finite distribution over a nonempty `Finset`. -/
noncomputable def finDistUniformFinset {α : Type} (S : Finset α) (hS : S.Nonempty) : FinDist α where
  entries := S.toList.map fun a => ((S.card : ℝ)⁻¹, a)
  nonneg := fun _ he => by obtain ⟨_, _, rfl⟩ := List.mem_map.mp he; exact inv_nonneg.mpr (Nat.cast_nonneg _)
  sum_one := by
    rw [List.map_map]; change (S.toList.map fun _ => (S.card : ℝ)⁻¹).sum = 1
    have haux : ∀ L : List α, (L.map fun _ => (S.card : ℝ)⁻¹).sum = (L.length : ℝ) * (S.card : ℝ)⁻¹ := fun L => by
      induction L with
      | nil => simp
      | cons _ _ ih => simp only [List.map_cons, List.sum_cons, List.length_cons, ih]; push_cast; ring
    rw [haux S.toList, Finset.length_toList]; exact mul_inv_cancel₀ (Nat.cast_ne_zero.mpr hS.card_pos.ne')

/-- Expectation under `finDistUniformFinset` equals the uniform average over `S`. -/
theorem finDistUniformFinset_expect {α : Type} (S : Finset α) (hS : S.Nonempty) (g : α → ℝ) :
    (finDistUniformFinset S hS).expect g = (S.card : ℝ)⁻¹ * ∑ a ∈ S, g a := by
  dsimp only [finDistUniformFinset, FinDist.expect]; rw [List.map_map]
  change (S.toList.map fun a => (S.card : ℝ)⁻¹ * g a).sum = (S.card : ℝ)⁻¹ * ∑ a ∈ S, g a
  have haux : ∀ L : List α, (L.map fun a => (S.card : ℝ)⁻¹ * g a).sum = (S.card : ℝ)⁻¹ * (L.map g).sum := fun L => by
    induction L with | nil => simp | cons _ _ ih => simp only [List.map_cons, List.sum_cons, ih]; ring
  rw [haux S.toList]; congr 1
  change (S.toList.map g).sum = (S.val.map g).sum
  rw [← Multiset.sum_coe, ← Multiset.map_coe, Finset.coe_toList]

/-- Auxiliary list-indexed product distribution builder over explicit coordinate lists. -/
noncomputable def finDistPiAux {γ δ : Type} [DecidableEq γ] :
    List γ → (γ → FinDist δ) → (γ → δ) → FinDist (γ → δ)
  | [], _, base => FinDist.pure base
  | c :: cs, D, base => ((D c).prod (finDistPiAux cs D base)).map fun p x => if x = c then p.1 else p.2 x

private theorem finDistPiAux_expect_apply {γ δ : Type} [DecidableEq γ] (D : γ → FinDist δ) (base : γ → δ) (g : δ → ℝ) :
    ∀ (l : List γ), l.Nodup → ∀ c₀ ∈ l, (finDistPiAux l D base).expect (fun f => g (f c₀)) = (D c₀).expect g
  | [], _, _, h => False.elim (List.not_mem_nil h)
  | c :: cs, hnd, c₀, hc₀ => by
      obtain ⟨hc_not, hcs_nd⟩ := List.nodup_cons.mp hnd
      dsimp only [finDistPiAux]; rw [FinDist.expect_map, FinDist.expect_prod]
      rcases List.mem_cons.mp hc₀ with rfl | hmem
      · exact (D c₀).expect_congr fun _ _ => by
          dsimp only; simp only [↓reduceIte]; exact (finDistPiAux cs D base).expect_const _
      · have hne : c₀ ≠ c := fun h => hc_not (h ▸ hmem)
        have hrew : (D c).expect (fun a => (finDistPiAux cs D base).expect
              fun b => g (if c₀ = c then a else b c₀)) =
            (D c).expect (fun _ => (D c₀).expect g) :=
          (D c).expect_congr fun _ _ => by
            simp only [hne, ↓reduceIte]; exact finDistPiAux_expect_apply D base g cs hcs_nd c₀ hmem
        rw [hrew, (D c).expect_const]

private theorem finDistPiAux_mem_support {γ δ : Type} [DecidableEq γ] (D : γ → FinDist δ) (base : γ → δ) :
    ∀ (l : List γ) (e : ℝ × (γ → δ)), e ∈ (finDistPiAux l D base).entries → ∀ c ∈ l, ∃ w, (w, e.2 c) ∈ (D c).entries
  | [], _, _, _, hc => False.elim (List.not_mem_nil hc)
  | c :: cs, e, he, c₀, hc₀ => by
      dsimp only [finDistPiAux, FinDist.map, FinDist.prod] at he
      obtain ⟨e₀, he₀, rfl⟩ := List.mem_map.mp he; obtain ⟨e₁, he₁, hm⟩ := List.mem_flatMap.mp he₀
      obtain ⟨e₂, he₂, rfl⟩ := List.mem_map.mp hm
      rcases List.mem_cons.mp hc₀ with rfl | hmem
      · simp only [↓reduceIte]; exact ⟨e₁.1, he₁⟩
      · by_cases heq : c₀ = c
        · subst heq; simp only [↓reduceIte]; exact ⟨e₁.1, he₁⟩
        · simp only [heq, ↓reduceIte]; exact finDistPiAux_mem_support D base cs e₂ he₂ c₀ hmem

/-- Product distribution over a finite family `D : γ → FinDist δ` (`[Fintype γ] [DecidableEq γ]`). -/
noncomputable def finDistPi {γ δ : Type} [Fintype γ] [DecidableEq γ] [Inhabited δ]
    (D : γ → FinDist δ) : FinDist (γ → δ) := finDistPiAux (Finset.univ : Finset γ).toList D (fun _ => default)

/-- Marginal expectation under `finDistPi D` on coordinate `c₀` equals `(D c₀).expect g`. -/
theorem finDistPi_expect_apply {γ δ : Type} [Fintype γ] [DecidableEq γ] [Inhabited δ]
    (D : γ → FinDist δ) (c₀ : γ) (g : δ → ℝ) : (finDistPi D).expect (fun f => g (f c₀)) = (D c₀).expect g :=
  finDistPiAux_expect_apply D (fun _ => default) g (Finset.univ : Finset γ).toList
    (Finset.nodup_toList _) c₀ (Finset.mem_toList.mpr (Finset.mem_univ c₀))

/-- Support invariant for `finDistPi`: every sampled function `f` maps each `c` to an entry of `D c`. -/
theorem finDistPi_mem_support {γ δ : Type} [Fintype γ] [DecidableEq γ] [Inhabited δ]
    (D : γ → FinDist δ) (e : ℝ × (γ → δ)) (he : e ∈ (finDistPi D).entries) (c : γ) :
    ∃ w, (w, e.2 c) ∈ (D c).entries :=
  finDistPiAux_mem_support D (fun _ => default) (Finset.univ : Finset γ).toList e he c
    (Finset.mem_toList.mpr (Finset.mem_univ c))

/-- Product distribution over `m`-tuples `(Fin m → δ)` from `D : FinDist δ` using `finDistPi`. -/
noncomputable def finDistVec {δ : Type} [Inhabited δ] (m : Nat) (D : FinDist δ) : FinDist (Fin m → δ) :=
  finDistPi (fun _ : Fin m => D)

/-- Length of `FinDist.iidList m D` entries equals `m`. -/
theorem iidList_entry_length {α : Type} (D : FinDist α) :
    ∀ (m : Nat) (e : ℝ × List α), e ∈ (FinDist.iidList m D).entries → e.2.length = m
  | 0, e, he => by simp only [FinDist.iidList, FinDist.pure, List.mem_singleton] at he; rw [he]; rfl
  | m + 1, e, he => by
      dsimp only [FinDist.iidList, FinDist.map, FinDist.prod] at he
      obtain ⟨e₀, he₀, rfl⟩ := List.mem_map.mp he; obtain ⟨_, _, hm⟩ := List.mem_flatMap.mp he₀
      obtain ⟨e₂, he₂, rfl⟩ := List.mem_map.mp hm; simp only [List.length_cons, iidList_entry_length D m e₂ he₂]

/-- Every element in a sampled `iidList m D` belongs to `D.entries`. -/
theorem iidList_entry_mem {α : Type} (D : FinDist α) :
    ∀ (m : Nat) (e : ℝ × List α), e ∈ (FinDist.iidList m D).entries → ∀ a ∈ e.2, ∃ w, (w, a) ∈ D.entries
  | 0, _, he, _, ha => by simp only [FinDist.iidList, FinDist.pure, List.mem_singleton] at he; rw [he] at ha; cases ha
  | m + 1, e, he, a, ha => by
      dsimp only [FinDist.iidList, FinDist.map, FinDist.prod] at he
      obtain ⟨e₀, he₀, rfl⟩ := List.mem_map.mp he; obtain ⟨e₁, he₁, hm⟩ := List.mem_flatMap.mp he₀
      obtain ⟨e₂, he₂, rfl⟩ := List.mem_map.mp hm
      rcases List.mem_cons.mp ha with rfl | hrest; exact ⟨e₁.1, he₁⟩; exact iidList_entry_mem D m e₂ he₂ a hrest

private theorem iidList_exp_moment_pub {α : Type} (D : FinDist α) (fail : α → Bool) (r : ℝ) :
    ∀ m : Nat, (FinDist.iidList m D).expect (fun ls => r ^ (ls.filter fail).length) =
      (1 - D.prob fail + D.prob fail * r) ^ m
  | 0 => by simp [FinDist.iidList]
  | m + 1 => by
      dsimp only [FinDist.iidList]; rw [FinDist.expect_map, FinDist.expect_prod]
      have hstep : ∀ a : α, (FinDist.iidList m D).expect (fun ls => r ^ ((a :: ls).filter fail).length) =
          (if fail a then r else 1) * (1 - D.prob fail + D.prob fail * r) ^ m := fun a => by
        cases hfa : fail a
        · simp only [List.filter_cons, hfa, Bool.false_eq_true, ↓reduceIte, one_mul]
          exact iidList_exp_moment_pub D fail r m
        · simp only [List.filter_cons, hfa, ↓reduceIte, List.length_cons, pow_succ']
          rw [FinDist.expect_const_mul, iidList_exp_moment_pub D fail r m]
      have hrew : D.expect (fun a => (FinDist.iidList m D).expect fun b => r ^ ((a :: b).filter fail).length) =
          D.expect fun a => (if fail a then r else 1) * (1 - D.prob fail + D.prob fail * r) ^ m :=
        D.expect_congr fun e _ => hstep e.2
      rw [hrew]
      have hpull : D.expect (fun a => (if fail a then r else 1) * (1 - D.prob fail + D.prob fail * r) ^ m) =
          D.expect (fun a => if fail a then r else 1) * (1 - D.prob fail + D.prob fail * r) ^ m := by
        rw [mul_comm (D.expect _), ← D.expect_const_mul]; exact D.expect_congr fun _ _ => mul_comm _ _
      rw [hpull, pow_succ']; congr 1
      have hlin : D.expect (fun a => if fail a then r else 1) =
          D.expect (fun a => 1 + (r - 1) * (if fail a then 1 else 0)) :=
        D.expect_congr fun e _ => by cases fail e.2 <;> (simp; try ring)
      rw [hlin, finDist_expect_add, D.expect_const, D.expect_const_mul]; dsimp only [FinDist.prob]; ring

/-- Reusable Chernoff majority-tail bound for `(2 * k + 1)` independent samples from `D`:
when `D.prob fail ≤ ε < 1/2`, the probability that at least `k + 1` samples fail is at most
`(4 * ε * (1 - ε)) ^ k`. -/
theorem iidList_fail_tail_bound {α : Type} (D : FinDist α) (fail : α → Bool)
    {ε : ℝ} (hε0 : 0 ≤ ε) (hεhalf : ε < 1 / 2) (hprob : D.prob fail ≤ ε) (k : Nat) :
    (FinDist.iidList (2 * k + 1) D).expect (fun ls => if k + 1 ≤ (ls.filter fail).length then (1 : ℝ) else 0) ≤
      (4 * ε * (1 - ε)) ^ k := by
  have hp0 : 0 ≤ D.prob fail := (D.prob_bounds fail).1
  by_cases hε_zero : ε = 0
  · subst hε_zero
    have hp_zero : D.prob fail = 0 := le_antisymm hprob hp0
    have hmom := iidList_exp_moment_pub D fail 2 (2 * k + 1)
    rw [hp_zero] at hmom; simp only [sub_zero, zero_mul, add_zero, one_pow] at hmom
    have hle : (FinDist.iidList (2 * k + 1) D).expect
          (fun ls => if k + 1 ≤ (ls.filter fail).length then (1 : ℝ) else 0) ≤
        (FinDist.iidList (2 * k + 1) D).expect (fun ls => (2 : ℝ) ^ (ls.filter fail).length - 1) := by
      refine FinDist.expect_le_expect _ fun e _ => ?_
      by_cases hc : k + 1 ≤ (e.2.filter fail).length
      · simp only [hc, ↓reduceIte]
        have h2 : (2 : ℝ) ^ 1 ≤ (2 : ℝ) ^ (e.2.filter fail).length := pow_le_pow_right₀ (by norm_num) (by omega)
        norm_num at h2; linarith
      · simp only [hc, ↓reduceIte]; linarith [one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2) (n := (e.2.filter fail).length)]
    rw [finDist_expect_sub, FinDist.expect_const, hmom, sub_self] at hle; exact le_trans hle (by positivity)
  · have hεpos : 0 < ε := lt_of_le_of_ne hε0 (Ne.symm hε_zero)
    have h1mε : 0 < 1 - ε := by linarith
    let r : ℝ := (1 - ε) / ε
    have hr_ge1 : 1 ≤ r := by dsimp only [r]; rw [one_le_div hεpos]; linarith
    have hr_pos : 0 < r := lt_of_lt_of_le zero_lt_one hr_ge1
    have h1 : (FinDist.iidList (2 * k + 1) D).expect
          (fun ls => if k + 1 ≤ (ls.filter fail).length then (1 : ℝ) else 0) ≤
        (r ^ (k + 1))⁻¹ * (FinDist.iidList (2 * k + 1) D).expect (fun ls => r ^ (ls.filter fail).length) := by
      rw [← FinDist.expect_const_mul]; refine FinDist.expect_le_expect _ fun e _ => ?_
      by_cases hc : k + 1 ≤ (e.2.filter fail).length
      · simp only [hc, ↓reduceIte]; rw [inv_mul_eq_div, one_le_div (pow_pos hr_pos _)]
        exact pow_le_pow_right₀ hr_ge1 hc
      · simp only [hc, ↓reduceIte]; exact mul_nonneg (inv_nonneg.mpr (pow_nonneg (le_of_lt hr_pos) _))
          (pow_nonneg (le_of_lt hr_pos) _)
    rw [iidList_exp_moment_pub] at h1
    have hbase_le : 1 - D.prob fail + D.prob fail * r ≤ 1 - ε + ε * r := by
      nlinarith [mul_nonneg (by linarith : 0 ≤ ε - D.prob fail) (by linarith : 0 ≤ r - 1)]
    have hbase_nn : 0 ≤ 1 - D.prob fail + D.prob fail * r := by have := (D.prob_bounds fail).2; nlinarith
    have hpow_le := pow_le_pow_left₀ hbase_nn hbase_le (2 * k + 1)
    have hcalc : (r ^ (k + 1))⁻¹ * (1 - ε + ε * r) ^ (2 * k + 1) ≤ (4 * ε * (1 - ε)) ^ k := by
      have hmgf : 1 - ε + ε * r = 2 * (1 - ε) := by dsimp only [r]; field_simp [ne_of_gt hεpos]; ring
      rw [hmgf, ← inv_pow, show r⁻¹ = ε / (1 - ε) by dsimp only [r]; rw [inv_div],
        pow_succ, pow_succ, pow_mul, mul_pow, show (2 : ℝ) ^ 2 = 4 by norm_num]
      have hstep : (ε / (1 - ε)) ^ k * (4 * (1 - ε) ^ 2) ^ k = (4 * ε * (1 - ε)) ^ k := by
        rw [← mul_pow]; congr 1; field_simp [ne_of_gt h1mε]
      have hhead : (ε / (1 - ε)) * (2 * (1 - ε)) = 2 * ε := by field_simp [ne_of_gt h1mε]
      calc ((ε / (1 - ε)) ^ k * (ε / (1 - ε))) * ((4 * (1 - ε) ^ 2) ^ k * (2 * (1 - ε)))
          = ((ε / (1 - ε)) * (2 * (1 - ε))) * ((ε / (1 - ε)) ^ k * (4 * (1 - ε) ^ 2) ^ k) := by ring
        _ = (2 * ε) * (4 * ε * (1 - ε)) ^ k := by rw [hhead, hstep]
        _ ≤ 1 * (4 * ε * (1 - ε)) ^ k := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
        _ = (4 * ε * (1 - ε)) ^ k := one_mul _
    exact le_trans h1 (le_trans (mul_le_mul_of_nonneg_left hpow_le
      (inv_nonneg.mpr (pow_nonneg (le_of_lt hr_pos) _))) hcalc)

private theorem seqDT_dtQueries {n : Nat} {α β : Type} :
    ∀ (t : QueryDT (Fin n) Bool α) (cont : α → QueryDT (Fin n) Bool β) (z : Assignment n),
      dtQueries (seqDT t cont) z = dtQueries t z + dtQueries (cont (t.eval z)) z
  | .leaf _, _, _ => by simp [seqDT, dtQueries, genQueries, QueryDT.eval]
  | .branch v k, cont, z => by
      dsimp only [seqDT, dtQueries, genQueries, QueryDT.eval]
      have hsub := seqDT_dtQueries (k (z v)) cont z; dsimp only [dtQueries] at hsub; omega

private theorem countTrueDT_dtQueries {n : Nat} :
    ∀ (ts : List (QueryDT (Fin n) Bool Bool)) (acc : Nat) (z : Assignment n),
      dtQueries (countTrueDT ts acc) z = (ts.map fun t => dtQueries t z).sum
  | [], _, _ => by simp [countTrueDT, dtQueries, genQueries]
  | t :: ts, acc, z => by
      dsimp only [countTrueDT]; rw [seqDT_dtQueries, countTrueDT_dtQueries ts _ z, List.map_cons, List.sum_cons]

private theorem majorityDT_dtQueries {n : Nat} (ts : List (QueryDT (Fin n) Bool Bool)) (z : Assignment n) :
    dtQueries (majorityDT ts) z = (ts.map fun t => dtQueries t z).sum := by
  dsimp only [majorityDT]; rw [seqDT_dtQueries, countTrueDT_dtQueries]; simp [dtQueries, genQueries]

private theorem iidList_expect_sum {α : Type} (D : FinDist α) (g : α → ℝ) :
    ∀ m : Nat, (FinDist.iidList m D).expect (fun ls => (ls.map g).sum) = (m : ℝ) * D.expect g
  | 0 => by simp [FinDist.iidList]
  | m + 1 => by
      dsimp only [FinDist.iidList]; rw [FinDist.expect_map, FinDist.expect_prod]
      have hinner : ∀ a : α, (FinDist.iidList m D).expect (fun b => ((a :: b).map g).sum) =
          g a + (m : ℝ) * D.expect g := fun a => by
        rw [show (fun b : List α => ((a :: b).map g).sum) = fun b => g a + (b.map g).sum from
              funext fun b => by simp [List.map_cons, List.sum_cons],
            finDist_expect_add, (FinDist.iidList m D).expect_const, iidList_expect_sum D g m]
      have hrew : D.expect (fun a => (FinDist.iidList m D).expect fun b => ((a :: b).map g).sum) =
          D.expect fun a => g a + (m : ℝ) * D.expect g := D.expect_congr fun e _ => hinner e.2
      rw [hrew, finDist_expect_add, D.expect_const]; push_cast; ring

/-- Majority-vote error amplification preserving average query complexity: repeating an
`ε`-error algorithm (`ε < 1/2`) `2 * k + 1` times reduces error to `(4 * ε * (1 - ε)) ^ k`
while multiplying expected queries by `2 * k + 1`. -/
theorem hasAvgRandDT_majority_amplify {n : Nat} {f : Assignment n → Bool} {ε q : ℝ}
    (hε0 : 0 ≤ ε) (hεhalf : ε < 1 / 2) (havg : HasAvgRandDT f ε q) (k : Nat) :
    HasAvgRandDT f ((4 * ε * (1 - ε)) ^ k) (((2 * k + 1 : Nat) : ℝ) * q) := by
  classical
  obtain ⟨T, hTerr, hTavg⟩ := havg
  let Tmaj : RandDT n Bool := (FinDist.iidList (2 * k + 1) T).map majorityDT
  refine ⟨Tmaj, fun z => ?_, fun z => ?_⟩
  · dsimp only [RandDT.fnErrProb, Tmaj]; rw [FinDist.expect_map]
    let fail : QueryDT (Fin n) Bool Bool → Bool := fun t => decide (t.eval z ≠ f z)
    have hprob : T.prob fail ≤ ε := by
      have hrew : T.prob fail = T.fnErrProb f z := by
        dsimp only [FinDist.prob, RandDT.fnErrProb, fail]
        exact T.expect_congr fun e _ => by by_cases h : e.2.eval z = f z <;> simp [h]
      rw [hrew]; exact hTerr z
    have hcomp : ∀ e ∈ (FinDist.iidList (2 * k + 1) T).entries,
        (if (majorityDT e.2).eval z = f z then (0 : ℝ) else 1) ≤
          if k + 1 ≤ (e.2.filter fail).length then 1 else 0 := fun e he => by
      have hlen := iidList_entry_length T (2 * k + 1) e he
      have hpart : (e.2.filter fun t => t.eval z).length +
          (e.2.filter fun t => !t.eval z).length = 2 * k + 1 := by
        rw [← hlen]; clear hlen he
        induction e.2 with
        | nil => simp
        | cons t _ ih => simp only [List.filter_cons, List.length_cons]; cases t.eval z <;> (simp; omega)
      by_cases hfail : k + 1 ≤ (e.2.filter fail).length
      · simp only [hfail, ↓reduceIte]; by_cases hm : (majorityDT e.2).eval z = f z <;> simp [hm]
      · simp only [hfail, ↓reduceIte]
        have hok : (majorityDT e.2).eval z = f z := by
          rw [majorityDT_eval, hlen]
          cases hfz : f z with
          | true =>
              rw [show e.2.filter fail = e.2.filter fun t => !t.eval z from List.filter_congr fun t _ => by
                dsimp only [fail]; rw [hfz]; cases t.eval z <;> decide] at hfail
              exact decide_eq_true (by omega)
          | false =>
              rw [show e.2.filter fail = e.2.filter fun t => t.eval z from List.filter_congr fun t _ => by
                dsimp only [fail]; rw [hfz]; cases t.eval z <;> decide] at hfail
              exact decide_eq_false (by omega)
        simp [hok]
    refine le_trans (FinDist.expect_le_expect _ fun e he => ?_)
      (iidList_fail_tail_bound T fail hε0 hεhalf hprob k)
    have hc := hcomp e he; by_cases hm : (majorityDT e.2).eval z = f z <;> simpa [hm] using hc
  · dsimp only [RandDT.avgQueries, GenRandDT.avgQueries, Tmaj]; rw [FinDist.expect_map]
    have hcongr : (FinDist.iidList (2 * k + 1) T).expect (fun ls => (dtQueries (majorityDT ls) z : ℝ)) =
        (FinDist.iidList (2 * k + 1) T).expect (fun ls => (ls.map fun t => (dtQueries t z : ℝ)).sum) := by
      refine (FinDist.iidList (2 * k + 1) T).expect_congr fun e _ => ?_
      rw [majorityDT_dtQueries]
      have hcast : ∀ L : List (QueryDT (Fin n) Bool Bool),
          ((L.map fun t => dtQueries t z).sum : ℝ) = (L.map fun t => (dtQueries t z : ℝ)).sum := fun L => by
        induction L with | nil => simp | cons _ _ ih => simp only [List.map_cons, List.sum_cons, Nat.cast_add, ih]
      exact hcast e.2
    rw [hcongr, iidList_expect_sum T (fun t => (dtQueries t z : ℝ)) (2 * k + 1)]
    exact mul_le_mul_of_nonneg_left (hTavg z) (Nat.cast_nonneg _)

/-! ## Section 2: `GapID` and `Lemma 7` (Even & Odd `m ≥ 3`, `0 ≤ ε ≤ 1/4`) -/

/-- The partial gap-identity function `GapID_{m, k} : {0, 1}^m → {0, 1, ∗}` returning `true` when
`hammingWeight x = 0`, `false` when `hammingWeight x = k`, and `none` otherwise. -/
def gapID (m k : Nat) (x : Assignment m) : Option Bool :=
  if hammingWeight x = 0 then some true
  else if hammingWeight x = k then some false
  else none

private theorem choose_succ_mul_eq :
    ∀ n k : Nat, (k + 1) * Nat.choose (n + 1) (k + 1) = (n + 1) * Nat.choose n k
  | 0, 0 => by decide
  | 0, k + 1 => by simp [Nat.choose_eq_zero_of_lt]
  | n + 1, 0 => by simp [Nat.choose_one_right]
  | n + 1, k + 1 => by
      have ih1 := choose_succ_mul_eq n k
      have ih2 := choose_succ_mul_eq n (k + 1)
      change (k + 2) * Nat.choose (n + 2) (k + 2) = (n + 2) * Nat.choose (n + 1) (k + 1)
      rw [Nat.choose_succ_succ (n + 1) (k + 1)]
      have h1 : (k + 2) * (Nat.choose (n + 1) (k + 1) + Nat.choose (n + 1) (k + 2)) =
          (k + 1) * Nat.choose (n + 1) (k + 1) + Nat.choose (n + 1) (k + 1) +
          (k + 2) * Nat.choose (n + 1) (k + 2) := by ring
      rw [h1, ih1, ih2]
      have h2 : (n + 1) * Nat.choose n k + Nat.choose (n + 1) (k + 1) +
          (n + 1) * Nat.choose n (k + 1) =
          (n + 1) * (Nat.choose n k + Nat.choose n (k + 1)) +
          Nat.choose (n + 1) (k + 1) := by ring
      rw [h2, ← Nat.choose_succ_succ n k]
      ring

private theorem choose_sub_mul_eq (n k : Nat) (hk : k ≤ n + 1) :
    (n + 1 - k) * Nat.choose (n + 1) k = (n + 1) * Nat.choose n k := by
  cases k with
  | zero => simp
  | succ j =>
      have hmul := choose_succ_mul_eq n j
      have hsum : (n + 1 - (j + 1)) * Nat.choose (n + 1) (j + 1) +
          (j + 1) * Nat.choose (n + 1) (j + 1) =
          (n + 1) * Nat.choose (n + 1) (j + 1) := by
        rw [← Nat.add_mul, Nat.sub_add_cancel hk]
      have hstep : (n + 1 - (j + 1)) * Nat.choose (n + 1) (j + 1) + (n + 1) * Nat.choose n j =
          (n + 1) * Nat.choose n (j + 1) + (n + 1) * Nat.choose n j := by
        calc (n + 1 - (j + 1)) * Nat.choose (n + 1) (j + 1) + (n + 1) * Nat.choose n j
            = (n + 1 - (j + 1)) * Nat.choose (n + 1) (j + 1) +
                (j + 1) * Nat.choose (n + 1) (j + 1) := by rw [hmul]
          _ = (n + 1) * Nat.choose (n + 1) (j + 1) := hsum
          _ = (n + 1) * (Nat.choose n j + Nat.choose n (j + 1)) := by
              rw [Nat.choose_succ_succ n j]
          _ = (n + 1) * Nat.choose n (j + 1) + (n + 1) * Nat.choose n j := by ring
      exact Nat.add_right_cancel hstep

/-- Pure `Nat` hypergeometric survival inequality for `GapID` (`Lemma 7` / `[BB19-F1]`):
for all `m ≥ 3`, `1 ≤ k ≤ (m + 1) / 2`, and `q ≤ m / 3`,
`Nat.choose m k ≤ 4 ^ q * Nat.choose (m - q) k` holds uniformly for both even and odd `m`. -/
theorem choose_le_four_pow_sub {m k q : Nat} (hm : 3 ≤ m) (hk1 : 1 ≤ k)
    (hkm : k ≤ (m + 1) / 2) (hq : q ≤ m / 3) : Nat.choose m k ≤ 4 ^ q * Nat.choose (m - q) k := by
  induction q with
  | zero => simp
  | succ j ih =>
      have ihj := ih (by omega)
      have h3j : 3 * j ≤ m - 3 := by omega
      have h4k : 4 * k ≤ 2 * m + 2 := by omega
      have heq := choose_sub_mul_eq (m - (j + 1)) k (by omega)
      rw [show m - (j + 1) + 1 = m - j by omega] at heq
      have hden_pos : 0 < m - j - k := by omega
      have hstep : Nat.choose (m - j) k ≤ 4 * Nat.choose (m - (j + 1)) k := Nat.le_of_mul_le_mul_right (calc
        Nat.choose (m - j) k * (m - j - k) = (m - j - k) * Nat.choose (m - j) k := Nat.mul_comm _ _
        _ = (m - j) * Nat.choose (m - (j + 1)) k := heq
        _ ≤ (4 * (m - j - k)) * Nat.choose (m - (j + 1)) k := Nat.mul_le_mul_right _ (by omega)
        _ = (4 * Nat.choose (m - (j + 1)) k) * (m - j - k) := by ring) hden_pos
      calc Nat.choose m k ≤ 4 ^ j * Nat.choose (m - j) k := ihj
        _ ≤ 4 ^ j * (4 * Nat.choose (m - (j + 1)) k) := Nat.mul_le_mul_left _ hstep
        _ = 4 ^ (j + 1) * Nat.choose (m - (j + 1)) k := by rw [Nat.pow_succ]; ring

private def weightFinset (m k : Nat) : Finset (Assignment m) :=
  Finset.univ.filter fun x : Assignment m => hammingWeight x = k

private def assignEquivSubset (m : Nat) : Assignment m ≃ Finset (Fin m) where
  toFun x := Finset.univ.filter fun i : Fin m => x i = true
  invFun S i := decide (i ∈ S)
  left_inv x := by funext i; simp
  right_inv S := by ext i; simp

private theorem weightFinset_card (m k : Nat) : (weightFinset m k).card = Nat.choose m k := by
  have hbij : (weightFinset m k).card = ((Finset.univ : Finset (Fin m)).powersetCard k).card :=
    Finset.card_bij (fun x _ => assignEquivSubset m x)
      (fun x hx => by
        rw [weightFinset, Finset.mem_filter] at hx; exact Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hx.2⟩)
      (fun _ _ _ _ hxy => (assignEquivSubset m).injective hxy)
      (fun S hS => ⟨(assignEquivSubset m).symm S, by
        rw [Finset.mem_powersetCard] at hS; rw [weightFinset, Finset.mem_filter]
        refine ⟨Finset.mem_univ _, ?_⟩
        unfold hammingWeight; rw [show Finset.univ.filter (fun i : Fin m => ((assignEquivSubset m).symm S) i = true) = S
          from Finset.ext fun i => by simp [assignEquivSubset], hS.2], (assignEquivSubset m).right_inv S⟩)
  rw [hbij, Finset.card_powersetCard, Finset.card_fin]

private theorem weightFinset_zero_on_card (m k : Nat) (S : Finset (Fin m)) :
    ((weightFinset m k).filter fun x => ∀ j ∈ S, x j = false).card = Nat.choose (m - S.card) k := by
  have hbij : ((weightFinset m k).filter fun x => ∀ j ∈ S, x j = false).card =
      (((Finset.univ : Finset (Fin m)) \ S).powersetCard k).card :=
    Finset.card_bij (fun x _ => assignEquivSubset m x)
      (fun x hx => by
        rw [Finset.mem_filter, weightFinset, Finset.mem_filter] at hx; rw [Finset.mem_powersetCard]
        refine ⟨fun i hi => Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, fun hiS => by
          have hxi : x i = true := by simpa [assignEquivSubset] using hi
          rw [hx.2 i hiS] at hxi; cases hxi⟩, hx.1.2⟩)
      (fun _ _ _ _ hxy => (assignEquivSubset m).injective hxy)
      (fun T hT => ⟨(assignEquivSubset m).symm T, by
        rw [Finset.mem_powersetCard] at hT; rw [Finset.mem_filter, weightFinset, Finset.mem_filter]
        refine ⟨⟨Finset.mem_univ _, ?_⟩, fun j hj => by
          have hnj : j ∉ T := fun h => (Finset.mem_sdiff.mp (hT.1 h)).2 hj
          simp [assignEquivSubset, hnj]⟩
        unfold hammingWeight; rw [show Finset.univ.filter (fun i : Fin m => ((assignEquivSubset m).symm T) i = true) = T
          from Finset.ext fun i => by simp [assignEquivSubset], hT.2], (assignEquivSubset m).right_inv T⟩)
  rw [hbij, Finset.card_powersetCard, Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin]

private def zeroPathLen {n : Nat} {α : Type} : QueryDT (Fin n) Bool α → Nat
  | .leaf _ => 0 | .branch _ k => 1 + zeroPathLen (k false)

private def zeroPathCoords {n : Nat} {α : Type} : QueryDT (Fin n) Bool α → Finset (Fin n)
  | .leaf _ => ∅ | .branch q k => insert q (zeroPathCoords (k false))

private theorem zeroPathCoords_card_le {n : Nat} {α : Type} :
    ∀ t : QueryDT (Fin n) Bool α, (zeroPathCoords t).card ≤ zeroPathLen t
  | .leaf _ => Nat.le_refl 0
  | .branch q k => by
      dsimp only [zeroPathCoords, zeroPathLen]
      have h1 := Finset.card_insert_le q (zeroPathCoords (k false)); have h2 := zeroPathCoords_card_le (k false); omega

private theorem zeroPathLen_eq_genQueries_zero {n : Nat} {α : Type} :
    ∀ t : QueryDT (Fin n) Bool α, zeroPathLen t = genQueries t (fun _ => false)
  | .leaf _ => rfl
  | .branch _ k => by dsimp only [zeroPathLen, genQueries]; rw [zeroPathLen_eq_genQueries_zero (k false)]

private theorem eval_eq_zero_of_zeroPathCoords {n : Nat} {α : Type} :
    ∀ (t : QueryDT (Fin n) Bool α) (x : Assignment n),
      (∀ j ∈ zeroPathCoords t, x j = false) → t.eval x = t.eval (fun _ => false)
  | .leaf _, _, _ => rfl
  | .branch q k, x, hx => by
      dsimp only [QueryDT.eval]; rw [hx q (Finset.mem_insert_self q _)]
      exact eval_eq_zero_of_zeroPathCoords (k false) x fun j hj => hx j (Finset.mem_insert_of_mem hj)

private theorem lemma7_base_prob {m k q0 : Nat} (hm : 3 ≤ m) (hk1 : 1 ≤ k)
    (hkm : k ≤ (m + 1) / 2) (hq0 : q0 ≤ m / 3)
    {ε : ℝ} (hε0 : 0 ≤ ε) (h4eps : (4 : ℝ) ^ q0 * (4 * ε) ≤ 1)
    (T : GenRandDT (Fin m) Bool Bool) (herr : ∀ x v, gapID m k x = some v → T.errAt x v ≤ ε) :
    T.prob (fun t => decide (zeroPathLen t ≤ q0)) ≤ 1 / 2 := by
  classical
  have hcard_pos : 0 < (weightFinset m k).card := by rw [weightFinset_card]; exact Nat.choose_pos (by omega)
  have hne : (weightFinset m k).Nonempty := Finset.card_pos.mp hcard_pos
  let μ := finDistUniformFinset (weightFinset m k) hne
  let z0 : Assignment m := fun _ => false
  have hz0_id : gapID m k z0 = some true := by simp [gapID, hammingWeight, z0]
  have herr_z0 : T.errAt z0 true ≤ ε := herr z0 true hz0_id
  have herr_mu : μ.expect (fun x => T.errAt x false) ≤ ε := by
    rw [← μ.expect_const ε]; refine μ.expect_le_expect fun e he => ?_
    dsimp only [μ, finDistUniformFinset] at he; obtain ⟨a, ha, rfl⟩ := List.mem_map.mp he
    have hk0 : k ≠ 0 := by omega
    exact herr _ false (by simp [gapID, (Finset.mem_filter.mp ((Finset.mem_toList).mp ha)).2, hk0])
  let phi : QueryDT (Fin m) Bool Bool → Assignment m → ℝ := fun t x =>
    if zeroPathLen t ≤ q0 ∧ ∀ j ∈ zeroPathCoords t, x j = false then 1 else 0
  have hpt : ∀ t x, phi t x ≤
      (if t.eval x = true then (1 : ℝ) else 0) + (if t.eval z0 = false then (1 : ℝ) else 0) := fun t x => by
    by_cases h1 : zeroPathLen t ≤ q0 ∧ ∀ j ∈ zeroPathCoords t, x j = false
    · rw [show phi t x = 1 from ite_eq_left_of_eq_true (1 : ℝ) (0 : ℝ) (eq_true h1)]
      have heq := eval_eq_zero_of_zeroPathCoords t x h1.2
      cases hz : t.eval z0 <;> [ (simp only [↓reduceIte]; by_cases hx1 : t.eval x = true <;> simp [hx1]);
        simp [show t.eval x = true by rw [heq]; exact hz] ]
    · rw [show phi t x = 0 from ite_eq_right_of_eq_false (1 : ℝ) (0 : ℝ) (eq_false h1)]; split_ifs <;> norm_num
  have hupper : T.expect (fun t => μ.expect (fun x => phi t x)) ≤ 2 * ε := by
    rw [finDist_expect_swap T μ phi]
    have h1 : μ.expect (fun x => T.expect (fun t => phi t x)) ≤
        μ.expect (fun x => T.expect (fun t =>
          (if t.eval x = true then (1 : ℝ) else 0) + (if t.eval z0 = false then (1 : ℝ) else 0))) :=
      μ.expect_le_expect fun ex _ => T.expect_le_expect fun et _ => hpt et.2 ex.2
    have h2 : μ.expect (fun x => T.expect (fun t =>
          (if t.eval x = true then (1 : ℝ) else 0) + (if t.eval z0 = false then (1 : ℝ) else 0))) =
        μ.expect (fun x => T.errAt x false) + T.errAt z0 true := by
      have hlin : (fun x => T.expect (fun t =>
            (if t.eval x = true then (1 : ℝ) else 0) + (if t.eval z0 = false then (1 : ℝ) else 0))) =
          fun x => T.errAt x false + T.errAt z0 true := funext fun x => by
        rw [finDist_expect_add]; dsimp only [GenRandDT.errAt]
        exact congrArg₂ (· + ·) (T.expect_congr fun e _ => by cases e.2.eval x <;> simp)
          (T.expect_congr fun e _ => by cases e.2.eval z0 <;> simp)
      rw [hlin, finDist_expect_add, μ.expect_const]
    linarith
  have hexp_bound : T.expect (fun t => if zeroPathLen t ≤ q0 then
      μ.expect (fun x => if ∀ j ∈ zeroPathCoords t, x j = false then (1 : ℝ) else 0) else 0) ≤ 2 * ε := by
    refine le_trans (T.expect_le_expect fun e _ => ?_) hupper
    by_cases hlen : zeroPathLen e.2 ≤ q0
    · simp only [hlen, ↓reduceIte]; exact μ.expect_le_expect fun ex _ => by dsimp only [phi]; simp [hlen]
    · simp only [hlen, ↓reduceIte]; rw [← μ.expect_const 0]
      exact μ.expect_le_expect fun ex _ => by dsimp only [phi]; simp [hlen]
  have hsurv : ∀ t : QueryDT (Fin m) Bool Bool, zeroPathLen t ≤ q0 → (1 : ℝ) / (4 : ℝ) ^ q0 ≤
      μ.expect (fun x => if ∀ j ∈ zeroPathCoords t, x j = false then (1 : ℝ) else 0) := fun t hlen => by
    dsimp only [μ]; rw [finDistUniformFinset_expect]
    have hcard_eq : (∑ a ∈ weightFinset m k, if ∀ j ∈ zeroPathCoords t, a j = false then (1 : ℝ) else 0) =
        ((Nat.choose (m - (zeroPathCoords t).card) k : Nat) : ℝ) := by
      rw [← Finset.sum_filter]; simp only [Finset.sum_const, nsmul_eq_mul, mul_one]
      exact_mod_cast weightFinset_zero_on_card m k (zeroPathCoords t)
    rw [hcard_eq, weightFinset_card]
    have hsc := Nat.le_trans (zeroPathCoords_card_le t) hlen
    have hch := Nat.le_trans (choose_le_four_pow_sub hm hk1 hkm (Nat.le_trans hsc hq0))
      (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) hsc))
    rw [one_div, inv_mul_eq_div, le_div_iff₀ (Nat.cast_pos.mpr (Nat.choose_pos (by omega))),
      inv_mul_le_iff₀ (by positivity)]
    exact_mod_cast hch
  by_cases hεz : ε = 0
  · subst hεz
    have hzero : T.expect (fun t => if zeroPathLen t ≤ q0 then (1 : ℝ) else 0) ≤ 0 := by
      have hmul : ((1 : ℝ) / (4 : ℝ) ^ q0) *
          T.expect (fun t => if zeroPathLen t ≤ q0 then (1 : ℝ) else 0) ≤ 0 := by
        rw [← T.expect_const_mul]; refine le_trans (T.expect_le_expect fun e _ => ?_) (by simpa using hexp_bound)
        by_cases hlen : zeroPathLen e.2 ≤ q0
        · simp only [hlen, ↓reduceIte, mul_one]; exact hsurv e.2 hlen
        · simp [hlen]
      nlinarith [show (0 : ℝ) < (1 : ℝ) / (4 : ℝ) ^ q0 by positivity]
    have hrew : (T.expect fun t => if decide (zeroPathLen t ≤ q0) = true then (1 : ℝ) else 0) =
        T.expect fun t => if zeroPathLen t ≤ q0 then (1 : ℝ) else 0 :=
      T.expect_congr fun e _ => by by_cases h : zeroPathLen e.2 ≤ q0 <;> simp [h]
    dsimp only [FinDist.prob]; linarith
  · have hεpos : 0 < ε := lt_of_le_of_ne hε0 (Ne.symm hεz)
    have hmul : (4 * ε) * T.prob (fun t => decide (zeroPathLen t ≤ q0)) ≤ 2 * ε := by
      rw [FinDist.prob, ← T.expect_const_mul]; refine le_trans (T.expect_le_expect fun e _ => ?_) hexp_bound
      by_cases hlen : zeroPathLen e.2 ≤ q0
      · simp only [hlen, decide_true, ↓reduceIte, mul_one]
        exact le_trans (by rw [le_div_iff₀ (by positivity : (0 : ℝ) < (4 : ℝ) ^ q0)]; linarith) (hsurv e.2 hlen)
      · simp [hlen]
    nlinarith

/-- **Lemma 7 (`GapID` Expected Query Lower Bound, All `m ≥ 3` Even/Odd, `0 < ε ≤ 1/4`):**
For every `m ≥ 3`, threshold `1 ≤ k ≤ (m + 1) / 2` (covering both `⌊m / 2⌋` and `⌈m / 2⌉`),
and `0 < ε ≤ 1 / 4`, every randomized algorithm computing `gapID m k` with error `≤ ε` has
expected query cost at least `(1 / 8) * min (Real.logb 2 (1 / ε)) m`. -/
theorem lemma7_gapID_lb {m k : Nat} (hm : 3 ≤ m) (hk1 : 1 ≤ k) (hkm : k ≤ (m + 1) / 2)
    {ε q : ℝ} (hεpos : 0 < ε) (hεle : ε ≤ 1 / 4) (havg : HasGenAvgRandQueries (gapID m k) ε q) :
    (1 / 8 : ℝ) * min (Real.logb 2 (1 / ε)) (m : ℝ) ≤ q := by
  obtain ⟨T, herr, hTavg⟩ := havg
  let z0 : Assignment m := fun _ => false
  have hz0_id : gapID m k z0 = some true := by simp [gapID, hammingWeight, z0]
  have havg0 : T.avgQueries z0 ≤ q := hTavg z0 true hz0_id
  let goodQs := (Finset.range (m / 3 + 1)).filter fun q0 => (4 : ℝ) ^ q0 * (4 * ε) ≤ 1
  have h0_mem : 0 ∈ goodQs := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.zero_lt_succ _), by simp; linarith⟩
  let q0 : Nat := goodQs.max' ⟨0, h0_mem⟩
  have hq0_mem := Finset.mem_filter.mp (Finset.max'_mem goodQs ⟨0, h0_mem⟩)
  have hq0_le : q0 ≤ m / 3 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hq0_mem.1)
  have hp_le := lemma7_base_prob hm hk1 hkm hq0_le (le_of_lt hεpos) hq0_mem.2 T herr
  have hgt_prob : 1 / 2 ≤ T.prob (fun t => decide (q0 + 1 ≤ zeroPathLen t)) := by
    have hsum1 : T.prob (fun t => decide (zeroPathLen t ≤ q0)) +
        T.prob (fun t => decide (q0 + 1 ≤ zeroPathLen t)) = 1 := by
      dsimp only [FinDist.prob]; rw [← finDist_expect_add]
      have h1 : T.expect (fun a => (if decide (zeroPathLen a ≤ q0) = true then (1 : ℝ) else 0) +
            (if decide (q0 + 1 ≤ zeroPathLen a) = true then (1 : ℝ) else 0)) = T.expect (fun _ => (1 : ℝ)) :=
        T.expect_congr fun e _ => by
          by_cases h : zeroPathLen e.2 ≤ q0
          · have hnot : ¬ (q0 + 1 ≤ zeroPathLen e.2) := by omega
            simp [h, hnot]
          · have hlt : q0 + 1 ≤ zeroPathLen e.2 := by omega
            simp [h, hlt]
      rw [h1, T.expect_const]
    linarith
  have havg_lb : ((q0 + 1 : Nat) : ℝ) / 2 ≤ T.avgQueries z0 := by
    dsimp only [GenRandDT.avgQueries]
    have h1 : ((q0 + 1 : Nat) : ℝ) * T.prob (fun t => decide (q0 + 1 ≤ zeroPathLen t)) ≤
        T.expect (fun t => (genQueries t z0 : ℝ)) := by
      rw [FinDist.prob, ← T.expect_const_mul]; refine T.expect_le_expect fun e _ => ?_
      rw [← zeroPathLen_eq_genQueries_zero e.2]
      by_cases h : q0 + 1 ≤ zeroPathLen e.2
      · simp only [h, decide_true, ↓reduceIte, mul_one]; exact_mod_cast h
      · simp only [h, decide_false, Bool.false_eq_true, ↓reduceIte, mul_zero]; exact Nat.cast_nonneg _
    have : (0 : ℝ) ≤ ((q0 + 1 : Nat) : ℝ) := Nat.cast_nonneg _; nlinarith
  have hfinal_lb : (1 / 8 : ℝ) * min (Real.logb 2 (1 / ε)) (m : ℝ) ≤ ((q0 + 1 : Nat) : ℝ) / 2 := by
    by_cases hcap : q0 = m / 3
    · have hm_lt : (m : ℝ) < 3 * ((q0 + 1 : Nat) : ℝ) := by rw [hcap]; exact_mod_cast (by omega : m < 3 * (m / 3 + 1))
      have : (0 : ℝ) ≤ ((q0 + 1 : Nat) : ℝ) := Nat.cast_nonneg _
      nlinarith [min_le_right (Real.logb 2 (1 / ε)) (m : ℝ)]
    · have hgt1 : 1 < (4 : ℝ) ^ (q0 + 1) * (4 * ε) := by
        by_contra hok; push Not at hok
        have := Finset.le_max' goodQs (q0 + 1) (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hok⟩)
        omega
      have hpow_lt : 1 / ε < (2 : ℝ) ^ (4 * (q0 + 1)) := by
        have h4eq : (4 : ℝ) ^ (q0 + 1) * 4 = (2 : ℝ) ^ (2 * q0 + 4) := by
          rw [show (4 : ℝ) = 2 ^ 2 by norm_num, ← pow_mul, ← pow_add]; ring_nf
        have hmono : (2 : ℝ) ^ (2 * q0 + 4) ≤ (2 : ℝ) ^ (4 * (q0 + 1)) := pow_le_pow_right₀ (by norm_num) (by omega)
        have hinv : 1 / ε < (4 : ℝ) ^ (q0 + 1) * 4 := by rw [div_lt_iff₀ hεpos]; linarith
        linarith
      have hlog_le : Real.logb 2 (1 / ε) ≤ ((4 * (q0 + 1) : Nat) : ℝ) := by
        have hlog_m := Real.logb_le_logb_of_le (b := 2) (by norm_num) (by positivity) (le_of_lt hpow_lt)
        rw [Real.logb_pow, Real.logb_self_eq_one (by norm_num), mul_one] at hlog_m; simpa using hlog_m
      have hcalc : (1 / 8 : ℝ) * ((4 * (q0 + 1) : Nat) : ℝ) = ((q0 + 1 : Nat) : ℝ) / 2 := by push_cast; ring
      nlinarith [min_le_left (Real.logb 2 (1 / ε)) (m : ℝ)]
  exact le_trans hfinal_lb (le_trans havg_lb havg0)

private theorem list_sum_nonneg_weighted {α : Type} (g : α → ℝ) :
    ∀ L : List (ℝ × α), (∀ p ∈ L, 0 ≤ p.1 * g p.2) → 0 ≤ (L.map fun p => p.1 * g p.2).sum
  | [], _ => by simp
  | b :: bs, h => by
      simp only [List.map_cons, List.sum_cons]
      linarith [h b List.mem_cons_self, list_sum_nonneg_weighted g bs fun p hp => h p (List.mem_cons_of_mem b hp)]

private theorem finDist_expect_pos_mem_le {α : Type} (D : FinDist α) (g : α → ℝ)
    (hnn : ∀ a, 0 ≤ g a) {e : ℝ × α} (he : e ∈ D.entries) : e.1 * g e.2 ≤ D.expect g := by
  dsimp only [FinDist.expect]
  have haux : ∀ L : List (ℝ × α), (∀ p ∈ L, 0 ≤ p.1 * g p.2) → e ∈ L →
      e.1 * g e.2 ≤ (L.map fun p => p.1 * g p.2).sum := fun L => by
    induction L with
    | nil => intro _ h; cases h
    | cons a rest ih =>
        intro hpos hmem; simp only [List.map_cons, List.sum_cons]
        rcases List.mem_cons.mp hmem with rfl | hrest
        · linarith [list_sum_nonneg_weighted g rest fun p hp => hpos p (List.mem_cons_of_mem e hp)]
        · linarith [ih (fun p hp => hpos p (List.mem_cons_of_mem a hp)) hrest, hpos a List.mem_cons_self]
  exact haux D.entries (fun p hp => mul_nonneg (D.nonneg p hp) (hnn p.2)) he

/-- **Lemma 7 (`ε = 0` Zero-Error Bound):** Every zero-error randomized algorithm for `gapID m k`
(`m ≥ 3, 1 ≤ k ≤ (m + 1) / 2`) uses at least `m / 3 + 1` expected queries on `0^m`. -/
theorem lemma7_gapID_zero_lb {m k : Nat} (hm : 3 ≤ m) (hk1 : 1 ≤ k) (hkm : k ≤ (m + 1) / 2)
    {q : ℝ} (havg : HasGenAvgRandQueries (gapID m k) 0 q) : ((m / 3 + 1 : Nat) : ℝ) ≤ q := by
  obtain ⟨T, herr, hTavg⟩ := havg
  let z0 : Assignment m := fun _ => false
  have hz0_id : gapID m k z0 = some true := by simp [gapID, hammingWeight, z0]
  have hzero_all : ∀ e ∈ T.entries, 0 < e.1 → m / 3 + 1 ≤ zeroPathLen e.2 := by
    intro e he hpos; by_contra hlt
    have hsc := Nat.le_trans (zeroPathCoords_card_le e.2) (by omega : zeroPathLen e.2 ≤ m / 3)
    have hch_pos : 0 < ((weightFinset m k).filter fun x => ∀ j ∈ zeroPathCoords e.2, x j = false).card := by
      rw [weightFinset_zero_on_card]; exact Nat.choose_pos (by omega)
    obtain ⟨x0, hx0⟩ := Finset.card_pos.mp hch_pos
    rw [Finset.mem_filter, weightFinset, Finset.mem_filter] at hx0
    have heq := eval_eq_zero_of_zeroPathCoords e.2 x0 hx0.2
    have hx0_eval : e.2.eval x0 = false := by
      have herr_x0 : T.expect (fun t => if t.eval x0 = false then (0 : ℝ) else 1) ≤ 0 := by
        have hk0 : k ≠ 0 := by omega
        refine le_trans (le_of_eq ?_) (herr x0 false (by simp only [gapID, hx0.1.2, hk0, ↓reduceIte]))
        dsimp only [GenRandDT.errAt]
        exact T.expect_congr fun et _ => by by_cases h : et.2.eval x0 = false <;> simp [h]
      by_contra hne_eval
      have h1 := finDist_expect_pos_mem_le T (fun t => if t.eval x0 = false then (0 : ℝ) else 1)
        (fun _ => by split_ifs <;> norm_num) he
      simp [hne_eval] at h1; linarith
    have hz0_eval : e.2.eval z0 = true := by
      have herr_z0 : T.expect (fun t => if t.eval z0 = true then (0 : ℝ) else 1) ≤ 0 := by
        refine le_trans (le_of_eq ?_) (herr z0 true hz0_id)
        dsimp only [GenRandDT.errAt]
        exact T.expect_congr fun et _ => by by_cases h : et.2.eval z0 = true <;> simp [h]
      by_contra hne_eval
      have h1 := finDist_expect_pos_mem_le T (fun t => if t.eval z0 = true then (0 : ℝ) else 1)
        (fun _ => by split_ifs <;> norm_num) he
      simp [hne_eval] at h1; linarith
    rw [heq, hz0_eval] at hx0_eval; cases hx0_eval
  have hle_avg : ((m / 3 + 1 : Nat) : ℝ) ≤ T.avgQueries z0 := by
    rw [← T.expect_const ((m / 3 + 1 : Nat) : ℝ)]; dsimp only [GenRandDT.avgQueries, FinDist.expect]
    have haux : ∀ L : List (ℝ × QueryDT (Fin m) Bool Bool),
        (∀ e ∈ L, 0 ≤ e.1) → (∀ e ∈ L, 0 < e.1 → m / 3 + 1 ≤ zeroPathLen e.2) →
        (L.map fun e => e.1 * ((m / 3 + 1 : Nat) : ℝ)).sum ≤ (L.map fun e => e.1 * (genQueries e.2 z0 : ℝ)).sum := by
      intro L; induction L with
      | nil => intro _ _; simp
      | cons a rest ih =>
          intro hnn hza; simp only [List.map_cons, List.sum_cons]
          have ha_nn : 0 ≤ a.1 := hnn a List.mem_cons_self
          have ha_term : a.1 * ((m / 3 + 1 : Nat) : ℝ) ≤ a.1 * (genQueries a.2 z0 : ℝ) := by
            by_cases ha0 : a.1 = 0; simp [ha0]
            have hlen := hza a List.mem_cons_self (lt_of_le_of_ne ha_nn (Ne.symm ha0))
            rw [zeroPathLen_eq_genQueries_zero] at hlen; exact mul_le_mul_of_nonneg_left (by exact_mod_cast hlen) ha_nn
          linarith [ih (fun e he => hnn e (List.mem_cons_of_mem a he))
            (fun e he hp => hza e (List.mem_cons_of_mem a he) hp)]
    exact haux T.entries T.nonneg hzero_all
  exact le_trans hle_avg (hTavg z0 true hz0_id)

/-- **Negative Control (`[BB19-F1]` — Uniform `Lemma 7` Failure as `ε → 1 / 2`):**
For every `m ≥ 2` and `ε = 495 / 1000 < 1 / 2`, an explicit `0 / 1`-query randomized algorithm
solves `gapID m (m / 2)` with error `≤ 495 / 1000` and expected query cost `1 / 10 = o(log(1/ε))`
uniformly across all `m ≥ 2`. -/
theorem gapID_eps_near_half_counterexample (m : Nat) (hm : 2 ≤ m) :
    HasGenAvgRandQueries (gapID m (m / 2)) (495 / 1000) (1 / 10) := by
  classical
  have hne_m : (Finset.univ : Finset (Fin m)).Nonempty := ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
  let U : FinDist (Fin m) := finDistUniformFinset (Finset.univ : Finset (Fin m)) hne_m
  let dZeroF : FinDist (QueryDT (Fin m) Bool Bool) := FinDist.pure (.leaf false)
  let dZeroT : FinDist (QueryDT (Fin m) Bool Bool) := FinDist.pure (.leaf true)
  let dOne : FinDist (QueryDT (Fin m) Bool Bool) := U.map fun j => .branch j fun b => .leaf (!b)
  let T : GenRandDT (Fin m) Bool Bool := FinDist.mix [((9 : ℝ) / 10 * (19 / 40), dZeroT),
      ((9 : ℝ) / 10 * (21 / 40), dZeroF), ((1 : ℝ) / 10, dOne)]
      (by intro e he; rcases List.mem_cons.mp he with rfl | h1; norm_num
          rcases List.mem_cons.mp h1 with rfl | h2; norm_num
          rcases List.mem_cons.mp h2 with rfl | h3; norm_num; cases h3) (by norm_num)
  refine ⟨T, fun x v hx => ?_, fun x _ _ => ?_⟩
  · have herr_eq : T.errAt x v = (9 / 10 * (19 / 40)) * GenRandDT.errAt dZeroT x v +
        (9 / 10 * (21 / 40)) * GenRandDT.errAt dZeroF x v + (1 / 10) * GenRandDT.errAt dOne x v := by
      dsimp only [GenRandDT.errAt, T]; rw [FinDist.expect_mix]; simp [List.map_cons, List.sum_cons]; ring
    rw [herr_eq]
    have hdone : GenRandDT.errAt dOne x v = ((Finset.univ : Finset (Fin m)).card : ℝ)⁻¹ *
        ∑ j : Fin m, (if (!(x j) = v) then (0 : ℝ) else 1) := by
      dsimp only [GenRandDT.errAt, dOne]
      rw [FinDist.expect_map, finDistUniformFinset_expect (Finset.univ : Finset (Fin m)) hne_m]
      exact congrArg _ (Finset.sum_congr rfl fun j _ => by
        dsimp only [QueryDT.eval]; by_cases hxj : x j <;> by_cases hv1 : v <;> simp [hxj, hv1])
    dsimp only [gapID] at hx; split_ifs at hx with hw0 hwk
    · cases Option.some.inj hx
      have hx_all : ∀ j : Fin m, x j = false := fun j => by
        by_contra hjt; have hjt' : x j = true := by cases h : x j <;> simp_all
        have hpos : 0 < hammingWeight x := Finset.card_pos.mpr ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hjt'⟩⟩
        omega
      rw [show GenRandDT.errAt dZeroT x true = 0 by simp [GenRandDT.errAt, dZeroT, QueryDT.eval],
        show GenRandDT.errAt dZeroF x true = 1 by simp [GenRandDT.errAt, dZeroF, QueryDT.eval],
        hdone, Finset.sum_eq_zero fun j _ => by simp [hx_all j]]; norm_num
    · cases Option.some.inj hx
      have h1_le : GenRandDT.errAt dOne x false ≤ 2 / 3 := by
        rw [hdone, Finset.card_fin]
        have hsum_rew : (∑ j : Fin m, if !(x j) = false then (0 : ℝ) else 1) =
            ∑ j : Fin m, if x j = false then (1 : ℝ) else 0 :=
          Finset.sum_congr rfl fun j _ => by cases x j <;> simp
        rw [hsum_rew, ← Finset.sum_filter]; simp only [Finset.sum_const, nsmul_eq_mul, mul_one]
        have hc := Finset.card_filter_add_card_filter_not (s := Finset.univ) (p := fun j : Fin m => x j = true)
        have hneg : (Finset.univ.filter fun j : Fin m => ¬ (x j = true)) =
            Finset.univ.filter fun j : Fin m => x j = false := by ext j; simp
        rw [Finset.card_fin, hneg, show (Finset.univ.filter fun j : Fin m => x j = true).card = m / 2 from hwk]
          at hc
        rw [show (Finset.univ.filter fun j : Fin m => x j = false).card = m - m / 2 by omega,
          inv_mul_eq_div, div_le_iff₀ (Nat.cast_pos.mpr (by omega))]
        have hreal : ((3 * (m - m / 2) : Nat) : ℝ) ≤ ((2 * m : Nat) : ℝ) := by exact_mod_cast (by omega : _)
        push_cast at hreal; linarith
      rw [show GenRandDT.errAt dZeroT x false = 1 by simp [GenRandDT.errAt, dZeroT, QueryDT.eval],
        show GenRandDT.errAt dZeroF x false = 0 by simp [GenRandDT.errAt, dZeroF, QueryDT.eval]]; linarith
  · have havg_eq : T.avgQueries x = (9 / 10 * (19 / 40)) * GenRandDT.avgQueries dZeroT x +
        (9 / 10 * (21 / 40)) * GenRandDT.avgQueries dZeroF x + (1 / 10) * GenRandDT.avgQueries dOne x := by
      dsimp only [GenRandDT.avgQueries, T]; rw [FinDist.expect_mix]; simp [List.map_cons, List.sum_cons]; ring
    have h1 : GenRandDT.avgQueries dOne x = 1 := by
      dsimp only [GenRandDT.avgQueries, dOne]; rw [FinDist.expect_map]
      have hrew : U.expect (fun j => (genQueries (QueryDT.branch j fun b => QueryDT.leaf !b) x : ℝ)) =
          U.expect (fun _ => (1 : ℝ)) := U.expect_congr fun _ _ => by simp [genQueries]
      rw [hrew, U.expect_const]
    rw [havg_eq, show GenRandDT.avgQueries dZeroT x = 0 by simp [GenRandDT.avgQueries, dZeroT, genQueries],
      show GenRandDT.avgQueries dZeroF x = 0 by simp [GenRandDT.avgQueries, dZeroF, genQueries], h1]; norm_num

/-! ## Section 3: `BlueRed` Grid Problem and `Lemma 8` Reduction -/

/-- Symbols of the `BlueRed` grid problem (`black`, `red`, `blue`). -/
inductive BlueRedSym : Type where
  | black
  | red
  | blue
  deriving DecidableEq, Repr

instance : Inhabited BlueRedSym := ⟨.black⟩

private def blueRedSymEquivFin3 : BlueRedSym ≃ Fin 3 where
  toFun
    | .black => 0
    | .red => 1
    | .blue => 2
  invFun
    | ⟨0, _⟩ => .black
    | ⟨1, _⟩ => .red
    | ⟨2, _⟩ => .blue
  left_inv s := by cases s <;> rfl
  right_inv i := by fin_cases i <;> rfl

instance : Fintype BlueRedSym := Fintype.ofEquiv (Fin 3) blueRedSymEquivFin3.symm

/-- Partial `BlueRed_{n, m, k}` function over `n × m` grids with entries in `{black, red, blue}`:
requires each column `j` to contain a unique colored (`≠ black`) entry, outputting `true` if all
are `red`, `false` if exactly `k` columns have `blue`, and `none` otherwise. -/
def blueRed (n m k : Nat) (x : Fin n × Fin m → BlueRedSym) : Option Bool :=
  if ∀ j : Fin m, (Finset.univ.filter fun i : Fin n => x (i, j) ≠ .black).card = 1 then
    let blueCols := (Finset.univ.filter fun j : Fin m =>
      ∃ i : Fin n, x (i, j) = .blue).card
    let redCols := (Finset.univ.filter fun j : Fin m =>
      ∃ i : Fin n, x (i, j) = .red).card
    if blueCols = 0 ∧ redCols = m then some true
    else if blueCols = k ∧ blueCols + redCols = m then some false
    else none
  else none

private def blueRedGrid {n m : Nat} (r : Fin m → Fin n) (x : Assignment m) :
    Fin n × Fin m → BlueRedSym
  | (i, j) => if i = r j then (if x j then .blue else .red) else .black

private theorem blueRedGrid_valid {n m k : Nat} (hk : 1 ≤ k) (r : Fin m → Fin n)
    (x : Assignment m) {v : Bool} (hx : gapID m k x = some v) : blueRed n m k (blueRedGrid r x) = some v := by
  dsimp only [blueRed]
  have huniq : ∀ j : Fin m,
      (Finset.univ.filter fun i : Fin n => blueRedGrid r x (i, j) ≠ .black).card = 1 := fun j => by
    have hfilt : Finset.univ.filter (fun i : Fin n => blueRedGrid r x (i, j) ≠ .black) = {r j} := by
      ext i; rw [Finset.mem_filter, Finset.mem_singleton]
      exact ⟨fun ⟨_, h⟩ => by by_contra hij; simp [blueRedGrid, hij] at h,
        fun hi => ⟨Finset.mem_univ _, by subst hi; cases hx : x j <;> simp [blueRedGrid, hx]⟩⟩
    rw [hfilt, Finset.card_singleton]
  simp only [huniq]
  have hblue : (Finset.univ.filter fun j : Fin m => ∃ i : Fin n, blueRedGrid r x (i, j) = .blue).card =
      hammingWeight x := by
    unfold hammingWeight
    have hbeq : (Finset.univ.filter fun j : Fin m => ∃ i : Fin n, blueRedGrid r x (i, j) = .blue) =
        Finset.univ.filter (fun j : Fin m => x j = true) := Finset.ext fun j => by
      rw [Finset.mem_filter, Finset.mem_filter]; simp only [Finset.mem_univ, true_and]
      refine ⟨fun ⟨i, hi⟩ => ?_, fun hx => ⟨r j, by simp [blueRedGrid, hx]⟩⟩
      by_cases hij : i = r j
      · subst hij; cases hxj : x j with | true => rfl | false => simp [blueRedGrid, hxj] at hi
      · simp [blueRedGrid, hij] at hi
    rw [hbeq]
  have hred : (Finset.univ.filter fun j : Fin m => ∃ i : Fin n, blueRedGrid r x (i, j) = .red).card =
      m - hammingWeight x := by
    have hc := Finset.card_filter_add_card_filter_not (s := Finset.univ) (p := fun j : Fin m => x j = true)
    have hneg : (Finset.univ.filter fun j : Fin m => ¬ (x j = true)) =
        Finset.univ.filter fun j : Fin m => x j = false := by ext j; simp
    rw [Finset.card_fin, hneg] at hc
    have hreq : Finset.univ.filter (fun j : Fin m => ∃ i : Fin n, blueRedGrid r x (i, j) = .red) =
        Finset.univ.filter (fun j : Fin m => x j = false) := Finset.ext fun j => by
      rw [Finset.mem_filter, Finset.mem_filter]; simp only [Finset.mem_univ, true_and]
      refine ⟨fun ⟨i, hi⟩ => ?_, fun hx => ⟨r j, by simp [blueRedGrid, hx]⟩⟩
      by_cases hij : i = r j
      · subst hij; cases hxj : x j with | false => rfl | true => simp [blueRedGrid, hxj] at hi
      · simp [blueRedGrid, hij] at hi
    rw [hreq]; unfold hammingWeight; omega
  dsimp only [gapID] at hx
  split_ifs at hx with hw0 hwk
  · obtain rfl := Option.some.inj hx; rw [hblue, hred, hw0, Nat.sub_zero]; simp
  · obtain rfl := Option.some.inj hx; rw [hblue, hred, hwk]
    have hkm : k ≤ m := by have := PNP.GKPV12XORCircuitAndChernoffCore.hammingWeight_le x; omega
    simp [show ¬ (k = 0 ∧ m - k = m) from fun h => by omega, Nat.add_sub_of_le hkm]

private def blueRedSimTree {n m : Nat} (r : Fin m → Fin n) :
    QueryDT (Fin n × Fin m) BlueRedSym Bool → (Fin m → Option Bool) → QueryDT (Fin m) Bool Bool
  | .leaf out, _ => .leaf out
  | .branch ij cont, cache =>
      if ij.1 ≠ r ij.2 then blueRedSimTree r (cont .black) cache
      else match cache ij.2 with
        | some b => blueRedSimTree r (cont (if b then BlueRedSym.blue else BlueRedSym.red)) cache
        | none => .branch ij.2 fun b =>
            blueRedSimTree r (cont (if b then BlueRedSym.blue else BlueRedSym.red))
              (fun j' => if j' = ij.2 then some b else cache j')

private theorem blueRedSimTree_eval_and_queried {n m : Nat} (r : Fin m → Fin n) (x : Assignment m) :
    ∀ (t : QueryDT (Fin n × Fin m) BlueRedSym Bool) (cache : Fin m → Option Bool),
      (∀ j b, cache j = some b → x j = b) →
      (blueRedSimTree r t cache).eval x = t.eval (blueRedGrid r x) ∧
      (∀ c ∈ genQueriedList (blueRedSimTree r t cache) x,
        cache c = none ∧ (r c, c) ∈ genQueriedList t (blueRedGrid r x)) ∧
      (genQueriedList (blueRedSimTree r t cache) x).Nodup
  | .leaf _, _, _ => ⟨rfl, fun _ h => False.elim (List.not_mem_nil h), List.nodup_nil⟩
  | .branch (i, j) cont, cache, hcache => by
      by_cases hne : i ≠ r j
      · have hsym : blueRedGrid r x (i, j) = .black := by simp [blueRedGrid, hne]
        rw [blueRedSimTree, QueryDT.eval, genQueriedList]; dsimp only; rw [hsym]; split_ifs
        obtain ⟨hev, hq, hnd⟩ := blueRedSimTree_eval_and_queried r x (cont .black) cache hcache
        exact ⟨hev, fun c hc => ⟨(hq c hc).1, List.mem_cons_of_mem (i, j) (hq c hc).2⟩, hnd⟩
      · obtain rfl : i = r j := Classical.not_not.mp hne
        have hsym : blueRedGrid r x (r j, j) = if x j then .blue else .red := by
          dsimp only [blueRedGrid]; exact ite_eq_left_iff.mpr fun h => False.elim (h rfl)
        cases hcj : cache j with
        | some b =>
            have hxb : x j = b := hcache j b hcj
            rw [blueRedSimTree, QueryDT.eval, genQueriedList]; dsimp only; rw [hsym, hxb, hcj]
            simp only [ne_eq, not_true_eq_false, ↓reduceIte]
            obtain ⟨hev, hq, hnd⟩ := blueRedSimTree_eval_and_queried r x
              (cont (if b then BlueRedSym.blue else .red)) cache hcache
            exact ⟨hev, fun c hc => ⟨(hq c hc).1, List.mem_cons_of_mem (r j, j) (hq c hc).2⟩, hnd⟩
        | none =>
            rw [blueRedSimTree, QueryDT.eval, genQueriedList]; dsimp only; rw [hsym, hcj]
            simp only [ne_eq, not_true_eq_false, ↓reduceIte, QueryDT.eval, genQueriedList]
            let cache' : Fin m → Option Bool := fun j' => if j' = j then some (x j) else cache j'
            have hcache' : ∀ c b, cache' c = some b → x c = b := fun c b hcb => by
              dsimp only [cache'] at hcb; by_cases hcj' : c = j
              · subst hcj'; simpa using hcb
              · simp only [hcj', ↓reduceIte] at hcb; exact hcache c b hcb
            obtain ⟨hev, hq, hnd⟩ := blueRedSimTree_eval_and_queried r x
              (cont (if x j then BlueRedSym.blue else BlueRedSym.red)) cache' hcache'
            refine ⟨hev, fun c hc => ?_, List.nodup_cons.mpr ⟨fun hjmem => by
              have hj1 := (hq j hjmem).1; simp [cache'] at hj1, hnd⟩⟩
            rcases List.mem_cons.mp hc with rfl | hrest
            · exact ⟨hcj, List.mem_cons_self⟩
            · obtain ⟨hnone', hmem⟩ := hq c hrest
              have hne_c : c ≠ j := fun heqc => by subst heqc; simp [cache'] at hnone'
              exact ⟨by simpa [cache', hne_c] using hnone', List.mem_cons_of_mem (r j, j) hmem⟩

private def firstOcc {n m : Nat} (j : Fin m) (seen : Finset (Fin n)) : List (Fin n × Fin m) → List (Fin n)
  | [] => []
  | (i, c) :: rest => if c = j ∧ i ∉ seen then i :: firstOcc j (insert i seen) rest else firstOcc j seen rest

private theorem firstOcc_nodup_and_not_mem {n m : Nat} (j : Fin m) :
    ∀ (L : List (Fin n × Fin m)) (seen : Finset (Fin n)), (firstOcc j seen L).Nodup ∧
      (∀ i ∈ firstOcc j seen L, i ∉ seen ∧ (i, j) ∈ L) ∧ (∀ i, i ∉ seen → (i, j) ∈ L → i ∈ firstOcc j seen L)
  | [], _ => ⟨List.nodup_nil, fun _ h => False.elim (List.not_mem_nil h), fun _ _ h => False.elim (List.not_mem_nil h)⟩
  | (i, c) :: rest, seen => by
      dsimp only [firstOcc]; split_ifs with hc
      · obtain ⟨hnd, hsub, hmem_all⟩ := firstOcc_nodup_and_not_mem j rest (insert i seen)
        refine ⟨List.nodup_cons.mpr ⟨fun him => (hsub i him).1 (Finset.mem_insert_self i seen), hnd⟩,
          fun x hx => ?_, fun x hxnot hxL => ?_⟩
        · rcases List.mem_cons.mp hx with rfl | hrest
          · exact ⟨hc.2, hc.1 ▸ List.mem_cons_self⟩
          · exact ⟨fun hxs => (hsub x hrest).1 (Finset.mem_insert_of_mem hxs),
              List.mem_cons_of_mem (i, c) (hsub x hrest).2⟩
        · rcases List.mem_cons.mp hxL with hh | ht
          · obtain ⟨rfl, _⟩ := Prod.mk.inj hh; exact List.mem_cons_self
          · by_cases hxi : x = i
            · subst hxi; exact List.mem_cons_self
            · exact List.mem_cons_of_mem i (hmem_all x (by simp [hxi, hxnot]) ht)
      · obtain ⟨hnd, hsub, hmem_all⟩ := firstOcc_nodup_and_not_mem j rest seen
        refine ⟨hnd, fun x hx => ⟨(hsub x hx).1, List.mem_cons_of_mem (i, c) (hsub x hx).2⟩, fun x hxnot hxL => ?_⟩
        rcases List.mem_cons.mp hxL with hh | ht
        · obtain ⟨rfl, rfl⟩ := Prod.mk.inj hh; exact False.elim (hc ⟨rfl, hxnot⟩)
        · exact hmem_all x hxnot ht

private theorem firstOcc_length_le_filter {n m : Nat} (j : Fin m) :
    ∀ (L : List (Fin n × Fin m)) (seen : Finset (Fin n)),
      (firstOcc j seen L).length ≤ (L.filter fun p => decide (p.2 = j)).length
  | [], _ => Nat.le_refl 0
  | (i, c) :: rest, seen => by
      dsimp only [firstOcc]; rw [List.filter_cons]; dsimp only
      have h1 := firstOcc_length_le_filter j rest (insert i seen)
      have h2 := firstOcc_length_le_filter j rest seen
      split_ifs with h1c h2c
      · rw [List.length_cons, List.length_cons]; omega
      · exact False.elim (h2c (decide_eq_true h1c.1))
      · rw [List.length_cons]; omega
      · exact h2

private theorem sum_col_filter_length {n m : Nat} (L : List (Fin n × Fin m)) :
    (∑ j : Fin m, (L.filter fun p => decide (p.2 = j)).length) = L.length := by
  induction L with
  | nil => simp
  | cons p rest ih =>
      simp only [List.filter_cons, List.length_cons, apply_ite List.length]
      have hsplit : (∑ j : Fin m, if decide (p.2 = j) = true then
            (rest.filter fun q => decide (q.2 = j)).length + 1 else (rest.filter fun q => decide (q.2 = j)).length) =
          (∑ j : Fin m, (rest.filter fun q => decide (q.2 = j)).length) + ∑ j : Fin m, (if p.2 = j then 1 else 0) := by
        rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun j _ => by by_cases h : p.2 = j <;> simp [h]
      rw [hsplit, ih, Finset.sum_ite_eq Finset.univ p.2]; simp

private theorem firstOcc_agree_all {n m : Nat} (j : Fin m) (r_j : Fin n)
    (o₁ o₂ : Fin n × Fin m → BlueRedSym) (hdiff : ∀ p, p ≠ (r_j, j) → o₁ p = o₂ p) :
    ∀ (t : QueryDT (Fin n × Fin m) BlueRedSym Bool) (seen : Finset (Fin n)),
      r_j ∉ seen → r_j ∉ firstOcc j seen (genQueriedList t o₁) → genQueriedList t o₂ = genQueriedList t o₁
  | .leaf _, _, _, _ => rfl
  | .branch (i, c) cont, seen, hr_seen, hr_fo => by
      dsimp only [genQueriedList]
      by_cases heq : (i, c) = (r_j, j)
      · obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq; dsimp only [genQueriedList, firstOcc] at hr_fo
        split_ifs at hr_fo with hok; exact False.elim (hr_fo List.mem_cons_self); exact False.elim (hok ⟨rfl, hr_seen⟩)
      · rw [← hdiff (i, c) heq]; congr 1
        dsimp only [genQueriedList, firstOcc] at hr_fo; split_ifs at hr_fo with hc
        · exact firstOcc_agree_all j r_j o₁ o₂ hdiff (cont (o₁ (i, c))) (insert i seen)
            (Finset.mem_insert.not.mpr (not_or.mpr ⟨fun h => heq (Prod.ext h.symm hc.1), hr_seen⟩))
            (fun hm => hr_fo (List.mem_cons_of_mem i hm))
        · exact firstOcc_agree_all j r_j o₁ o₂ hdiff (cont (o₁ (i, c))) seen hr_seen hr_fo

private theorem firstOcc_take_prefix_len {n m : Nat} (j : Fin m) (r_j : Fin n)
    (o₁ o₂ : Fin n × Fin m → BlueRedSym) (hdiff : ∀ p, p ≠ (r_j, j) → o₁ p = o₂ p) :
    ∀ (t : QueryDT (Fin n × Fin m) BlueRedSym Bool) (seen : Finset (Fin n)) (s : Nat),
      r_j ∉ seen → s < (firstOcc j seen (genQueriedList t o₁)).length →
      r_j ∉ (firstOcc j seen (genQueriedList t o₁)).take s → s + 1 ≤ (firstOcc j seen (genQueriedList t o₂)).length
  | .leaf _, _, _, _, hlt, _ => by simp [genQueriedList, firstOcc] at hlt
  | .branch (i, c) cont, seen, s, hr_seen, hlt, hr_take => by
      by_cases heq : (i, c) = (r_j, j)
      · obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq
        cases s with
        | zero =>
            dsimp only [genQueriedList, firstOcc]; split_ifs with hok
            · rw [List.length_cons]; omega
            · exact False.elim (hok ⟨rfl, hr_seen⟩)
        | succ _ =>
            dsimp only [genQueriedList, firstOcc] at hr_take; split_ifs at hr_take with hok
            · rw [List.take_succ_cons] at hr_take; exact False.elim (hr_take List.mem_cons_self)
            · exact False.elim (hok ⟨rfl, hr_seen⟩)
      · dsimp only [genQueriedList, firstOcc] at hlt hr_take ⊢; rw [← hdiff (i, c) heq]
        split_ifs at hlt hr_take ⊢ with hc
        · have hne_i : i ≠ r_j := fun h => heq (Prod.ext h hc.1)
          have hr_ins : r_j ∉ insert i seen := by simp [hne_i.symm, hr_seen]
          cases s with
          | zero => simp only [List.length_cons]; omega
          | succ s' =>
              simp only [List.length_cons] at hlt ⊢; simp only [List.take_succ_cons] at hr_take
              have := firstOcc_take_prefix_len j r_j o₁ o₂ hdiff (cont (o₁ (i, c))) (insert i seen) s' hr_ins
                (by omega) (fun hm => hr_take (List.mem_cons_of_mem i hm))
              omega
        · exact firstOcc_take_prefix_len j r_j o₁ o₂ hdiff (cont (o₁ (i, c))) seen s hr_seen hlt hr_take

private theorem lemma8_column_nat_bound {n m : Nat} (hn : 1 ≤ n) (t : QueryDT (Fin n × Fin m) BlueRedSym Bool)
    (x : Assignment m) (j : Fin m) (r_rest : {c : Fin m // c ≠ j} → Fin n) :
    let plant : Fin n → (Fin m → Fin n) := fun r_j c => if hc : c = j then r_j else r_rest ⟨c, hc⟩
    n * (∑ r_j : Fin n, if (r_j, j) ∈ genQueriedList t (blueRedGrid (plant r_j) x) then 1 else 0) ≤
      4 * (∑ r_j : Fin n, (firstOcc j ∅ (genQueriedList t (blueRedGrid (plant r_j) x))).length) := by
  intro plant
  let o_black : Fin n × Fin m → BlueRedSym := fun (i, c) =>
    if c = j then .black else blueRedGrid (plant ⟨0, hn⟩) x (i, c)
  have hdiff : ∀ r_j : Fin n, ∀ p, p ≠ (r_j, j) → o_black p = blueRedGrid (plant r_j) x p := fun r_j ⟨i, c⟩ hp => by
    dsimp only [o_black, blueRedGrid, plant]
    by_cases hcj : c = j
    · subst hcj; have hir : i ≠ r_j := fun h => hp (Prod.ext h rfl); simp [hir]
    · simp [hcj]
  let R := firstOcc j ∅ (genQueriedList t o_black); let k := R.length
  have hR_props := firstOcc_nodup_and_not_mem j (genQueriedList t o_black) ∅
  have hhit_not_mem : ∀ r_j : Fin n, r_j ∉ R →
      (r_j, j) ∉ genQueriedList t (blueRedGrid (plant r_j) x) := fun r_j hr => by
    rw [firstOcc_agree_all j r_j o_black _ (hdiff r_j) t ∅ (Finset.notMem_empty _) hr]
    exact fun hmem => hr (hR_props.2.2 r_j (Finset.notMem_empty _) hmem)
  have hq_not_mem : ∀ r_j : Fin n, r_j ∉ R →
      (firstOcc j ∅ (genQueriedList t (blueRedGrid (plant r_j) x))).length = k := fun r_j hr => by
    rw [firstOcc_agree_all j r_j o_black _ (hdiff r_j) t ∅ (Finset.notMem_empty _) hr]
  have hhit_le_k : (∑ r_j : Fin n, if (r_j, j) ∈ genQueriedList t (blueRedGrid (plant r_j) x) then 1 else 0) ≤ k := by
    calc (∑ r_j : Fin n, if (r_j, j) ∈ genQueriedList t (blueRedGrid (plant r_j) x) then 1 else 0)
        ≤ ∑ r_j : Fin n, if r_j ∈ R then 1 else 0 := Finset.sum_le_sum fun r_j _ => by
          by_cases h : r_j ∈ R
          · simp [h]; split_ifs <;> omega
          · simp [h, hhit_not_mem r_j h]
      _ = R.toFinset.card := by
          rw [← Finset.sum_filter]; simp only [Finset.sum_const, smul_eq_mul, mul_one]; congr 1; ext; simp
      _ ≤ R.length := List.toFinset_card_le R
  have hq_not_mem_count : (Finset.univ.filter fun r_j : Fin n => r_j ∉ R).card = n - R.toFinset.card := by
    have hc := Finset.card_filter_add_card_filter_not (s := Finset.univ) (p := fun r_j : Fin n => r_j ∈ R)
    have h1 : (Finset.univ.filter fun r_j : Fin n => r_j ∈ R).card = R.toFinset.card := by congr 1; ext; simp
    rw [Finset.card_fin] at hc; omega
  by_cases hk : k ≤ n / 2
  · have hsum_q : (n - k) * k ≤
        ∑ r_j : Fin n, (firstOcc j ∅ (genQueriedList t (blueRedGrid (plant r_j) x))).length := by
      calc (n - k) * k ≤ (Finset.univ.filter fun r_j : Fin n => r_j ∉ R).card * k :=
            Nat.mul_le_mul_right k (by have := List.toFinset_card_le R; omega)
        _ = ∑ _r_j ∈ Finset.univ.filter (fun r_j : Fin n => r_j ∉ R), k := by simp [Finset.sum_const, smul_eq_mul]
        _ = ∑ r_j ∈ Finset.univ.filter (fun r_j : Fin n => r_j ∉ R),
              (firstOcc j ∅ (genQueriedList t (blueRedGrid (plant r_j) x))).length :=
            Finset.sum_congr rfl fun r_j hr => (hq_not_mem r_j (Finset.mem_filter.mp hr).2).symm
        _ ≤ ∑ r_j : Fin n, (firstOcc j ∅ (genQueriedList t (blueRedGrid (plant r_j) x))).length :=
            Finset.sum_le_univ_sum_of_nonneg fun _ => Nat.zero_le _
    calc n * (∑ r_j : Fin n, if (r_j, j) ∈ genQueriedList t (blueRedGrid (plant r_j) x) then 1 else 0)
        ≤ n * k := Nat.mul_le_mul_left n hhit_le_k
      _ ≤ (4 * (n - k)) * k := Nat.mul_le_mul_right k (by omega)
      _ ≤ 4 * (∑ r_j : Fin n, (firstOcc j ∅ (genQueriedList t (blueRedGrid (plant r_j) x))).length) := by
          rw [mul_assoc]; exact Nat.mul_le_mul_left 4 hsum_q
  · have hk_gt : n / 2 < k := by omega
    let R_pref := R.take (n / 2)
    have hpref_len : R_pref.toFinset.card ≤ n / 2 :=
      Nat.le_trans (List.toFinset_card_le R_pref) (List.length_take_le _ _)
    have hhit_le_n : (∑ r_j : Fin n, if (r_j, j) ∈ genQueriedList t (blueRedGrid (plant r_j) x) then 1 else 0) ≤ n := by
      calc _ ≤ ∑ _r_j : Fin n, 1 := Finset.sum_le_sum fun _ _ => by split_ifs <;> omega
        _ = n := by simp [Finset.sum_const, smul_eq_mul]
    have hsum_q : (n - n / 2) * (n / 2 + 1) ≤
        ∑ r_j : Fin n, (firstOcc j ∅ (genQueriedList t (blueRedGrid (plant r_j) x))).length := by
      have hcard_out : n - n / 2 ≤ (Finset.univ.filter fun r_j : Fin n => r_j ∉ R_pref).card := by
        have hc := Finset.card_filter_add_card_filter_not (s := Finset.univ) (p := fun r_j : Fin n => r_j ∈ R_pref)
        have h1 : (Finset.univ.filter fun r_j : Fin n => r_j ∈ R_pref).card = R_pref.toFinset.card := by
          congr 1; ext; simp
        rw [Finset.card_fin] at hc; omega
      calc (n - n / 2) * (n / 2 + 1)
          ≤ (Finset.univ.filter fun r_j : Fin n => r_j ∉ R_pref).card * (n / 2 + 1) := Nat.mul_le_mul_right _ hcard_out
        _ = ∑ _r_j ∈ Finset.univ.filter (fun r_j : Fin n => r_j ∉ R_pref), (n / 2 + 1) := by
            simp [Finset.sum_const, smul_eq_mul]
        _ ≤ ∑ r_j ∈ Finset.univ.filter (fun r_j : Fin n => r_j ∉ R_pref),
              (firstOcc j ∅ (genQueriedList t (blueRedGrid (plant r_j) x))).length :=
            Finset.sum_le_sum fun r_j hr => firstOcc_take_prefix_len j r_j o_black _ (hdiff r_j) t ∅ (n / 2)
              (Finset.notMem_empty _) hk_gt (Finset.mem_filter.mp hr).2
        _ ≤ ∑ r_j : Fin n, (firstOcc j ∅ (genQueriedList t (blueRedGrid (plant r_j) x))).length :=
            Finset.sum_le_univ_sum_of_nonneg fun _ => Nat.zero_le _
    have hn_sq : n * n ≤ 4 * ((n - n / 2) * (n / 2 + 1)) := by
      rcases Nat.even_or_odd n with ⟨s, hs⟩ | ⟨s, hs⟩
      · have hs1 : n / 2 = s := by omega
        have hs2 : n - n / 2 = s := by omega
        rw [hs2, hs1, hs]; nlinarith
      · have hs1 : n / 2 = s := by omega
        have hs2 : n - n / 2 = s + 1 := by omega
        rw [hs2, hs1, hs]; nlinarith
    exact le_trans (Nat.mul_le_mul_left n hhit_le_n) (le_trans hn_sq (Nat.mul_le_mul_left 4 hsum_q))

private theorem lemma8_total_nat_bound {n m : Nat} (hn : 1 ≤ n)
    (t : QueryDT (Fin n × Fin m) BlueRedSym Bool) (x : Assignment m) :
    n * (∑ r : Fin m → Fin n, genQueries (blueRedSimTree r t (fun _ => none)) x) ≤
      4 * (∑ r : Fin m → Fin n, genQueries t (blueRedGrid r x)) := by
  classical
  have hcol : ∀ j : Fin m,
      n * (∑ r : Fin m → Fin n, if (r j, j) ∈ genQueriedList t (blueRedGrid r x) then 1 else 0) ≤
      4 * (∑ r : Fin m → Fin n, (firstOcc j ∅ (genQueriedList t (blueRedGrid r x))).length) := fun j => by
    let eqv : (Fin m → Fin n) ≃ Fin n × ({c : Fin m // c ≠ j} → Fin n) :=
      { toFun := fun r => (r j, fun c => r c.1)
        invFun := fun ⟨rj, rrest⟩ c => if hc : c = j then rj else rrest ⟨c, hc⟩
        left_inv := fun r => by funext c; dsimp only; split_ifs with hc <;> simp [hc]
        right_inv := fun ⟨_, _⟩ => Prod.ext (by simp) (funext fun ⟨_, hc⟩ => by simp [hc]) }
    rw [← Equiv.sum_comp eqv.symm, ← Equiv.sum_comp eqv.symm, Fintype.sum_prod_type, Fintype.sum_prod_type]
    conv_lhs => rw [Finset.sum_comm]
    conv_rhs => rw [Finset.sum_comm]
    rw [Finset.mul_sum, Finset.mul_sum]; refine Finset.sum_le_sum fun r_rest _ => ?_
    have heqv_j : ∀ x_1 : Fin n, eqv.symm (x_1, r_rest) j = x_1 := fun _ => dite_eq_left_of_eq_true (eq_true rfl)
    have heqv_fn : ∀ x_1 : Fin n, eqv.symm (x_1, r_rest) = (fun c => if hc : c = j then x_1 else r_rest ⟨c, hc⟩) :=
      fun _ => rfl
    simp_rw [heqv_j, heqv_fn]; exact lemma8_column_nat_bound hn t x j r_rest
  have hsim_le : ∀ r : Fin m → Fin n, genQueries (blueRedSimTree r t (fun _ => none)) x ≤
      ∑ j : Fin m, if (r j, j) ∈ genQueriedList t (blueRedGrid r x) then 1 else 0 := fun r => by
    rw [← genQueriedList_length]
    have hsub := blueRedSimTree_eval_and_queried r x t (fun _ => none) (fun _ _ h => by cases h)
    rw [← List.toFinset_card_of_nodup hsub.2.2]
    calc (genQueriedList (blueRedSimTree r t (fun _ => none)) x).toFinset.card
        ≤ (Finset.univ.filter fun j : Fin m => (r j, j) ∈ genQueriedList t (blueRedGrid r x)).card :=
          Finset.card_le_card fun j hj => Finset.mem_filter.mpr
            ⟨Finset.mem_univ _, (hsub.2.1 j (List.mem_toFinset.mp hj)).2⟩
      _ = ∑ j : Fin m, if (r j, j) ∈ genQueriedList t (blueRedGrid r x) then 1 else 0 := by
          rw [← Finset.sum_filter]; simp
  have hsum_q_le : ∀ r : Fin m → Fin n,
      (∑ j : Fin m, (firstOcc j ∅ (genQueriedList t (blueRedGrid r x))).length) ≤ genQueries t (blueRedGrid r x) :=
    fun r => calc (∑ j : Fin m, (firstOcc j ∅ (genQueriedList t (blueRedGrid r x))).length)
        ≤ ∑ j : Fin m, ((genQueriedList t (blueRedGrid r x)).filter fun p => decide (p.2 = j)).length :=
          Finset.sum_le_sum fun j _ => firstOcc_length_le_filter j _ ∅
      _ = genQueries t (blueRedGrid r x) := by rw [sum_col_filter_length, genQueriedList_length]
  calc n * (∑ r : Fin m → Fin n, genQueries (blueRedSimTree r t (fun _ => none)) x)
      ≤ n * (∑ r : Fin m → Fin n, ∑ j : Fin m, if (r j, j) ∈ genQueriedList t (blueRedGrid r x) then 1 else 0) :=
        Nat.mul_le_mul_left n (Finset.sum_le_sum fun r _ => hsim_le r)
    _ = ∑ j : Fin m, n * (∑ r : Fin m → Fin n, if (r j, j) ∈ genQueriedList t (blueRedGrid r x) then 1 else 0) := by
        rw [Finset.sum_comm, Finset.mul_sum]
    _ ≤ ∑ j : Fin m, 4 * (∑ r : Fin m → Fin n, (firstOcc j ∅ (genQueriedList t (blueRedGrid r x))).length) :=
        Finset.sum_le_sum fun j _ => hcol j
    _ ≤ 4 * (∑ r : Fin m → Fin n, genQueries t (blueRedGrid r x)) := by
        rw [← Finset.mul_sum, Finset.sum_comm]; exact Nat.mul_le_mul_left 4 (Finset.sum_le_sum fun r _ => hsum_q_le r)

/-- **Lemma 8 (`BlueRed` to `GapID` Expected Query Reduction):**
For all `n ≥ 1`, `m ≥ 1`, `1 ≤ k`, `ε ≥ 0`, and `q ≥ 0`:
`R̄_ε(GapID_{m, k}) ≤ (4 / n) · R̄_ε(BlueRed_{n, m, k})`. -/
theorem lemma8_blueRed_ge_gapID {n m k : Nat} (hn : 1 ≤ n) (hk : 1 ≤ k)
    {ε q : ℝ} (havg : HasGenAvgRandQueries (blueRed n m k) ε q) :
    HasGenAvgRandQueries (gapID m k) ε ((4 / (n : ℝ)) * q) := by
  classical
  obtain ⟨T, herr, hTavg⟩ := havg
  have hne : (Finset.univ : Finset (Fin m → Fin n)).Nonempty := ⟨fun _ => ⟨0, hn⟩, Finset.mem_univ _⟩
  let D_r := finDistUniformFinset (Finset.univ : Finset (Fin m → Fin n)) hne
  let B : GenRandDT (Fin m) Bool Bool := (T.prod D_r).map fun p => blueRedSimTree p.2 p.1 (fun _ => none)
  refine ⟨B, fun x v hx => ?_, fun x v hx => ?_⟩
  · dsimp only [GenRandDT.errAt, B]; rw [FinDist.expect_map, FinDist.expect_prod]; dsimp only
    rw [finDist_expect_swap T D_r, ← D_r.expect_const ε]
    refine D_r.expect_le_expect fun er _ => le_trans (le_of_eq ?_)
      (herr (blueRedGrid er.2 x) v (blueRedGrid_valid hk er.2 x hx))
    dsimp only [GenRandDT.errAt]
    refine T.expect_congr fun et _ => ?_
    have hev := (blueRedSimTree_eval_and_queried er.2 x et.2 (fun _ => none) (fun _ _ h => by cases h)).1
    by_cases h : et.2.eval (blueRedGrid er.2 x) = v <;> simp [hev, h]
  · dsimp only [GenRandDT.avgQueries, B]; rw [FinDist.expect_map, FinDist.expect_prod]; dsimp only
    have hpt : ∀ t, D_r.expect (fun r => (genQueries (blueRedSimTree r t (fun _ => none)) x : ℝ)) ≤
        (4 / (n : ℝ)) * D_r.expect (fun r => (genQueries t (blueRedGrid r x) : ℝ)) := fun t => by
      dsimp only [D_r]; rw [finDistUniformFinset_expect, finDistUniformFinset_expect]
      have hcard_pos : (0 : ℝ) < ((Finset.univ : Finset (Fin m → Fin n)).card : ℝ) := Nat.cast_pos.mpr hne.card_pos
      have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
      have hreal : (n : ℝ) * ∑ r : Fin m → Fin n, (genQueries (blueRedSimTree r t (fun _ => none)) x : ℝ) ≤
          4 * ∑ r : Fin m → Fin n, (genQueries t (blueRedGrid r x) : ℝ) := by
        exact_mod_cast lemma8_total_nat_bound hn t x
      have hdiv : ∑ r : Fin m → Fin n, (genQueries (blueRedSimTree r t (fun _ => none)) x : ℝ) ≤
          (4 / (n : ℝ)) * ∑ r : Fin m → Fin n, (genQueries t (blueRedGrid r x) : ℝ) := by
        rw [div_mul_eq_mul_div, le_div_iff₀ hn_pos]; linarith
      calc ((Finset.univ : Finset (Fin m → Fin n)).card : ℝ)⁻¹ * _
          ≤ ((Finset.univ : Finset (Fin m → Fin n)).card : ℝ)⁻¹ * ((4 / (n : ℝ)) * _) :=
            mul_le_mul_of_nonneg_left hdiv (inv_nonneg.mpr (le_of_lt hcard_pos))
        _ = (4 / (n : ℝ)) * _ := by ring
    have hmono : (T.expect fun t =>
          D_r.expect fun r => (genQueries (blueRedSimTree r t (fun _ => none)) x : ℝ)) ≤
        T.expect fun t =>
          (4 / (n : ℝ)) * D_r.expect fun r => (genQueries t (blueRedGrid r x) : ℝ) :=
      T.expect_le_expect fun et _ => hpt et.2
    rw [T.expect_const_mul, finDist_expect_swap T D_r (fun t r => (genQueries t (blueRedGrid r x) : ℝ))] at hmono
    refine le_trans hmono (mul_le_mul_of_nonneg_left ?_ (by positivity))
    rw [← D_r.expect_const q]
    exact D_r.expect_le_expect fun er _ => hTavg (blueRedGrid er.2 x) v (blueRedGrid_valid hk er.2 x hx)

/-! ## Section 4: `PtrFcn`, `Claim 6`, `Lemma 9`, & `Algorithm 1` (`Lemma 10`) -/

/-- A cell symbol of the Göös–Pitassi–Watson / Blais–Brody pointer function `PtrFcn`: consists of
a Boolean `val`, `m` row pointers `rows : Fin m → Option (Fin n)`, and a column pointer
`col : Option (Fin m)`. -/
structure PtrCell (n m : Nat) : Type where
  -- Cell Boolean value.
  val : Bool
  -- Row pointers for each column `j : Fin m`.
  rows : Fin m → Option (Fin n)
  -- Column back-pointer.
  col : Option (Fin m)
  deriving DecidableEq

instance {n m : Nat} : Inhabited (PtrCell n m) := ⟨⟨false, fun _ => none, none⟩⟩

private def ptrCellEquivProd (n m : Nat) : PtrCell n m ≃ Bool × (Fin m → Option (Fin n)) × Option (Fin m) where
  toFun c := (c.val, c.rows, c.col); invFun p := ⟨p.1, p.2.1, p.2.2⟩
  left_inv c := by cases c; rfl
  right_inv _ := rfl

instance {n m : Nat} : Fintype (PtrCell n m) := Fintype.ofEquiv _ (ptrCellEquivProd n m).symm

/-- Column `j` is special for `x` iff every cell `(i, j)` in column `j` has `val = true`. -/
def isSpecialCol {n m : Nat} (x : Fin n × Fin m → PtrCell n m) (j : Fin m) : Prop := ∀ i : Fin n, (x (i, j)).val = true

/-- Explicit witness predicate that `(iStar, jStar)` is the special cell witnessing
`PtrFcn x = true`: `jStar` is the unique special column, non-special cells in column `jStar`
have `rows j = none` for `j ≠ jStar`, the special cell links every `j ≠ jStar` to a cell
`(ij, j)` with `val = false`, and `(m - 1) / 2` linked cells point back to `(iStar, jStar)`. -/
def PtrWitness {n m : Nat} (x : Fin n × Fin m → PtrCell n m) (jStar : Fin m) (iStar : Fin n) : Prop :=
  isSpecialCol x jStar ∧ (∀ j : Fin m, j ≠ jStar → ¬ isSpecialCol x j) ∧
  (∀ i : Fin n, i ≠ iStar → ∀ j : Fin m, j ≠ jStar → (x (i, jStar)).rows j = none) ∧
  (∀ j : Fin m, j ≠ jStar → ∃ ij : Fin n, (x (iStar, jStar)).rows j = some ij ∧ (x (ij, j)).val = false) ∧
  (Finset.univ.filter fun j : Fin m => j ≠ jStar ∧ ∃ ij : Fin n, (x (iStar, jStar)).rows j = some ij ∧
    (x (ij, j)).col = some jStar ∧ (x (ij, j)).rows jStar = some iStar).card = (m - 1) / 2

private theorem ptrWitness_unique {n m : Nat} (hm : 2 ≤ m)
    {x : Fin n × Fin m → PtrCell n m} {j₁ j₂ : Fin m} {i₁ i₂ : Fin n}
    (h₁ : PtrWitness x j₁ i₁) (h₂ : PtrWitness x j₂ i₂) : j₁ = j₂ ∧ i₁ = i₂ := by
  have hj : j₁ = j₂ := by by_contra hne; exact h₂.2.1 j₁ hne h₁.1
  subst hj
  obtain ⟨j, hj⟩ : ∃ j : Fin m, j ≠ j₁ := if h0 : j₁ = ⟨0, by omega⟩ then
    ⟨⟨1, by omega⟩, fun h => by subst h0; simp at h⟩ else ⟨⟨0, by omega⟩, Ne.symm h0⟩
  obtain ⟨ij, hij, _⟩ := h₁.2.2.2.1 j hj
  have hi : i₁ = i₂ := by by_contra hne; have hnone := h₂.2.2.1 i₁ hne j hj; rw [hnone] at hij; cases hij
  exact ⟨rfl, hi⟩

/-- Total Boolean pointer function `PtrFcn_{n, m} : (Fin n × Fin m → PtrCell n m) → Bool`:
evaluates to `true` iff there exists a valid special cell `(iStar, jStar)` satisfying `PtrWitness`. -/
noncomputable def ptrFcn (n m : Nat) (x : Fin n × Fin m → PtrCell n m) : Bool := by
  classical
  exact decide (∃ jStar : Fin m, ∃ iStar : Fin n, PtrWitness x jStar iStar)

/-- Characterization `ptrFcn n m x = true ↔ ∃ jStar iStar, PtrWitness x jStar iStar`. -/
theorem ptrFcn_eq_true_iff {n m : Nat} {x : Fin n × Fin m → PtrCell n m} :
    ptrFcn n m x = true ↔ ∃ jStar : Fin m, ∃ iStar : Fin n, PtrWitness x jStar iStar := by
  classical
  dsimp only [ptrFcn]; exact decide_eq_true_iff

/-- **Claim 6 (`claim6_ptrFcn_special_probe`):** Every randomized algorithm solving `ptrFcn` with
error `≤ ε` on every `1`-input `z` (witnessed by special cell `(iStar, jStar)`) must query
`(iStar, jStar)` with probability at least `1 - 2 * ε`. -/
theorem claim6_ptrFcn_special_probe {n m : Nat} (T : GenRandDT (Fin n × Fin m) (PtrCell n m) Bool) {ε : ℝ}
    (herr : ∀ x : Fin n × Fin m → PtrCell n m, T.errAt x (ptrFcn n m x) ≤ ε)
    (z : Fin n × Fin m → PtrCell n m) {jStar : Fin m} {iStar : Fin n} (hz : PtrWitness z jStar iStar) :
    T.prob (fun t => decide ((iStar, jStar) ∉ genQueriedList t z)) ≤ 2 * ε := by
  classical
  let zBar : Fin n × Fin m → PtrCell n m := fun p => if p = (iStar, jStar) then { z p with val := false } else z p
  have hz_true : ptrFcn n m z = true := ptrFcn_eq_true_iff.mpr ⟨jStar, iStar, hz⟩
  have hzBar_false : ptrFcn n m zBar = false := by
    by_contra hne; have htr : ptrFcn n m zBar = true := by cases h : ptrFcn n m zBar <;> simp_all
    obtain ⟨j', i', hw'⟩ := ptrFcn_eq_true_iff.mp htr
    by_cases hjj : j' = jStar
    · subst hjj; have hval := hw'.1 iStar; simp [zBar] at hval
    · exact hz.2.1 j' hjj fun i => by
        simpa [zBar, show (i, j') ≠ (iStar, jStar) from fun hp => hjj (congrArg Prod.snd hp)] using hw'.1 i
  have hpt : ∀ t : QueryDT (Fin n × Fin m) (PtrCell n m) Bool,
      (if decide ((iStar, jStar) ∉ genQueriedList t z) = true then (1 : ℝ) else 0) ≤
        (if t.eval z = true then (0 : ℝ) else 1) + (if t.eval zBar = false then (0 : ℝ) else 1) := fun t => by
    by_cases hq : (iStar, jStar) ∈ genQueriedList t z
    · simp only [hq, not_true_eq_false, decide_false, Bool.false_eq_true, ↓reduceIte]; split_ifs <;> norm_num
    · have hev := (genEval_eq_of_agree t z zBar fun p hp => by
        simp [zBar, show p ≠ (iStar, jStar) from fun h => hq (h ▸ hp)]).1
      cases htz : t.eval z
      · simp only [hq, not_false_eq_true, decide_true, ↓reduceIte]; cases t.eval zBar <;> norm_num
      · have htb : t.eval zBar = true := by rw [← hev, htz]
        simp only [hq, not_false_eq_true, decide_true, ↓reduceIte, htb]; norm_num
  have h1 : T.prob (fun t => decide ((iStar, jStar) ∉ genQueriedList t z)) ≤ T.errAt z true + T.errAt zBar false := by
    dsimp only [FinDist.prob, GenRandDT.errAt]; rw [← finDist_expect_add]
    refine T.expect_le_expect fun et _ => ?_; have hsub := hpt et.2
    by_cases hq : (iStar, jStar) ∈ genQueriedList et.2 z <;> by_cases hzt : et.2.eval z = true <;>
      by_cases hzbt : et.2.eval zBar = false <;> (simp [hq, hzt, hzbt] at hsub ⊢; try linarith)
  have hz_err : T.errAt z true ≤ ε := by rw [← hz_true]; exact herr z
  have hzBar_err : T.errAt zBar false ≤ ε := by rw [← hzBar_false]; exact herr zBar
  linarith

private def ptrBlackCell (n m : Nat) : PtrCell n m := ⟨true, fun _ => none, none⟩
private def ptrRedCell (n m : Nat) : PtrCell n m := ⟨false, fun _ => none, none⟩

private def blueRedToPtrTree {n m : Nat} :
    QueryDT (Fin n × Fin m) (PtrCell n m) Bool → QueryDT (Fin n × Fin m) BlueRedSym Bool
  | .leaf out => .leaf (!out)
  | .branch ij cont => .branch ij fun | .black => blueRedToPtrTree (cont (ptrBlackCell n m))
                                      | .red => blueRedToPtrTree (cont (ptrRedCell n m)) | .blue => .leaf false

private theorem blueRedToPtrTree_spec {n m : Nat} (x : Fin n × Fin m → BlueRedSym) (z : Fin n × Fin m → PtrCell n m)
    (hmatch : ∀ p, (x p = .black → z p = ptrBlackCell n m) ∧ (x p = .red → z p = ptrRedCell n m)) :
    ∀ t : QueryDT (Fin n × Fin m) (PtrCell n m) Bool, genQueries (blueRedToPtrTree t) x ≤ genQueries t z ∧
      ((∀ p ∈ genQueriedList t z, x p ≠ .blue) → (blueRedToPtrTree t).eval x = !(t.eval z)) ∧
      ((∃ p ∈ genQueriedList t z, x p = .blue) → (blueRedToPtrTree t).eval x = false)
  | .leaf _ => ⟨Nat.le_refl 0, fun _ => rfl, fun ⟨_, hp, _⟩ => False.elim (List.not_mem_nil hp)⟩
  | .branch ij cont => by
      cases hx : x ij with
      | blue =>
          refine ⟨by dsimp only [blueRedToPtrTree, genQueries]; rw [hx]; simp only [genQueries]; omega,
            fun hno => False.elim (hno ij List.mem_cons_self hx),
            fun _ => by dsimp only [blueRedToPtrTree, QueryDT.eval]; rw [hx]; rfl⟩
      | black =>
          have hz : z ij = ptrBlackCell n m := (hmatch ij).1 hx
          have hsub := blueRedToPtrTree_spec x z hmatch (cont (ptrBlackCell n m))
          refine ⟨by dsimp only [blueRedToPtrTree, genQueries]; rw [hx, hz]; simp only; omega,
            fun hno => by
              dsimp only [blueRedToPtrTree, QueryDT.eval]; rw [hx, hz]; simp only
              exact hsub.2.1 fun p hp => hno p
                (by dsimp only [genQueriedList]; rw [hz]; exact List.mem_cons_of_mem ij hp),
            by rintro ⟨p, hp, hpb⟩; dsimp only [genQueriedList] at hp; rw [hz] at hp
               rcases List.mem_cons.mp hp with rfl | hrest
               · rw [hx] at hpb; cases hpb
               · dsimp only [blueRedToPtrTree, QueryDT.eval]; rw [hx]; exact hsub.2.2 ⟨p, hrest, hpb⟩⟩
      | red =>
          have hz : z ij = ptrRedCell n m := (hmatch ij).2 hx
          have hsub := blueRedToPtrTree_spec x z hmatch (cont (ptrRedCell n m))
          refine ⟨by dsimp only [blueRedToPtrTree, genQueries]; rw [hx, hz]; simp only; omega,
            fun hno => by
              dsimp only [blueRedToPtrTree, QueryDT.eval]; rw [hx, hz]; simp only
              exact hsub.2.1 fun p hp => hno p
                (by dsimp only [genQueriedList]; rw [hz]; exact List.mem_cons_of_mem ij hp),
            by rintro ⟨p, hp, hpb⟩; dsimp only [genQueriedList] at hp; rw [hz] at hp
               rcases List.mem_cons.mp hp with rfl | hrest
               · rw [hx] at hpb; cases hpb
               · dsimp only [blueRedToPtrTree, QueryDT.eval]; rw [hx]; exact hsub.2.2 ⟨p, hrest, hpb⟩⟩

/-- **Lemma 9 (`PtrFcn` to `BlueRed` Expected Query Reduction, `[BB19-F1]`):**
For all `1 ≤ n`, `3 ≤ m`, `0 ≤ ε`, and `q`,
`R̄_{2ε}(BlueRed_{n, m, (m + 1) / 2}) ≤ R̄_ε(PtrFcn_{n, m})`, covering both even and odd `m ≥ 3`. -/
theorem lemma9_ptrFcn_ge_blueRed {n m : Nat} (_hn : 1 ≤ n) (hm : 3 ≤ m)
    {ε q : ℝ} (_hε : 0 ≤ ε) (havg : HasGenAvgRandQueries (fun z => some (ptrFcn n m z)) ε q) :
    HasGenAvgRandQueries (blueRed n m ((m + 1) / 2)) (2 * ε) q := by
  classical
  obtain ⟨T, herr, hTavg⟩ := havg
  have hT_tot : ∀ z, T.errAt z (ptrFcn n m z) ≤ ε := fun z => herr z (ptrFcn n m z) rfl
  let B : GenRandDT (Fin n × Fin m) BlueRedSym Bool := T.map blueRedToPtrTree
  let zBlank : (Fin n × Fin m → BlueRedSym) → Fin n × Fin m → PtrCell n m := fun x p =>
    if x p = .black then ptrBlackCell n m else ptrRedCell n m
  have hzBlank_match : ∀ x p, (x p = .black → zBlank x p = ptrBlackCell n m) ∧
      (x p = .red → zBlank x p = ptrRedCell n m) := fun x p =>
    ⟨fun h => by simp [zBlank, h], fun h => by simp [zBlank, h]⟩
  refine ⟨B, fun x v hx => ?_, fun x v hx => ?_⟩
  · dsimp only [blueRed] at hx
    split_ifs at hx with huniq hall hhalf
    · cases Option.some.inj hx
      have hx_red : ∀ j : Fin m, ∃ i : Fin n, x (i, j) = .red := fun j => by
        by_contra hno
        have hnot : j ∉ Finset.univ.filter (fun j : Fin m => ∃ i : Fin n, x (i, j) = .red) := by simp [hno]
        have hss : (Finset.univ.filter fun j : Fin m => ∃ i : Fin n, x (i, j) = .red) ≠ Finset.univ :=
          fun h => hnot (h.symm ▸ Finset.mem_univ j)
        have hlt := Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨Finset.subset_univ _, hss⟩)
        rw [Finset.card_fin] at hlt; omega
      have hno_blue : ∀ p, x p ≠ .blue := fun ⟨i, j⟩ hb => by
        have : 0 < (Finset.univ.filter fun j : Fin m => ∃ i : Fin n, x (i, j) = .blue).card :=
          Finset.card_pos.mpr ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, i, hb⟩⟩; omega
      have hz_false : ptrFcn n m (zBlank x) = false := by
        by_contra htr
        have htr' : ptrFcn n m (zBlank x) = true := by cases h : ptrFcn n m (zBlank x) <;> simp_all
        obtain ⟨j', _, hw'⟩ := ptrFcn_eq_true_iff.mp htr'
        obtain ⟨ir, hir⟩ := hx_red j'
        have := hw'.1 ir; simp [zBlank, hir, ptrRedCell] at this
      have herr_eq : B.errAt x true = T.errAt (zBlank x) false := by
        dsimp only [GenRandDT.errAt, B]; rw [FinDist.expect_map]
        refine T.expect_congr fun et _ => ?_
        rw [(blueRedToPtrTree_spec x (zBlank x) (hzBlank_match x) et.2).2.1 (fun p _ => hno_blue p)]
        cases et.2.eval (zBlank x) <;> simp
      rw [herr_eq]; have hle := hT_tot (zBlank x); rw [hz_false] at hle; linarith
    · cases Option.some.inj hx
      let B_cols := Finset.univ.filter fun j : Fin m => ∃ i : Fin n, x (i, j) = .blue
      obtain ⟨jStar, hjStar⟩ := Finset.card_pos.mp (show 0 < B_cols.card by dsimp only [B_cols]; omega)
      have hcol_pick : ∀ j : Fin m, ∃ i : Fin n, x (i, j) ≠ .black ∧
          ∀ i', x (i', j) ≠ .black → i' = i := fun j => by
        obtain ⟨i, hi⟩ := Finset.card_eq_one.mp (huniq j)
        have hm1 : i ∈ Finset.univ.filter (fun i : Fin n => x (i, j) ≠ .black) := by
          rw [hi]; exact Finset.mem_singleton_self _
        refine ⟨i, (Finset.mem_filter.mp hm1).2, fun i' hi' => ?_⟩
        have hm2 : i' ∈ Finset.univ.filter (fun i : Fin n => x (i, j) ≠ .black) :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi'⟩
        rw [hi, Finset.mem_singleton] at hm2; exact hm2
      choose r hr_ne hr_uniq using hcol_pick
      let iStar := r jStar
      have hiStar_blue : x (iStar, jStar) = .blue := by
        obtain ⟨ib, hib⟩ := (Finset.mem_filter.mp hjStar).2
        dsimp only [iStar]; rwa [← hr_uniq jStar ib (by rw [hib]; decide)]
      let z : Fin n × Fin m → PtrCell n m := fun (i, j) =>
        if x (i, j) = .black then ptrBlackCell n m else if x (i, j) = .red then ptrRedCell n m
        else if j = jStar then ⟨true, fun c => if c = jStar then none else some (r c), none⟩
        else ⟨false, fun c => if c = jStar then some iStar else none, some jStar⟩
      have hmatch : ∀ p, (x p = .black → z p = ptrBlackCell n m) ∧ (x p = .red → z p = ptrRedCell n m) :=
        fun ⟨i, j⟩ => ⟨fun hp => by simp [z, hp], fun hp => by simp [z, hp]⟩
      have hnb : ∀ j : Fin m, x (r j, j) = .blue ∨ x (r j, j) = .red := fun j => by
        cases hxj : x (r j, j)
        · exact False.elim (hr_ne j hxj)
        · exact Or.inr rfl
        · exact Or.inl rfl
      have hz_witness : PtrWitness z jStar iStar := by
        refine ⟨fun i => ?_, fun j hjj hspec => ?_, fun i hii j hjj => ?_, fun j hjj => ?_, ?_⟩
        · by_cases hi : i = iStar
          · subst hi; simp [z, hiStar_blue]
          · have hbl : x (i, jStar) = .black := by by_contra hne; exact hi (hr_uniq jStar i hne)
            simp [z, hbl, ptrBlackCell]
        · have hv := hspec (r j)
          rcases hnb j with hb | hr
          · simp [z, hb, hjj] at hv
          · simp [z, hr, ptrRedCell] at hv
        · have hbl : x (i, jStar) = .black := by by_contra hne; exact hii (hr_uniq jStar i hne)
          simp [z, hbl, ptrBlackCell]
        · refine ⟨r j, by simp [z, hiStar_blue, hjj], ?_⟩
          rcases hnb j with hb | hr
          · simp [z, hb, hjj]
          · simp [z, hr, ptrRedCell]
        · have heq_set : (Finset.univ.filter fun j : Fin m => j ≠ jStar ∧ ∃ ij : Fin n,
              (z (iStar, jStar)).rows j = some ij ∧ (z (ij, j)).col = some jStar ∧
              (z (ij, j)).rows jStar = some iStar) = B_cols.erase jStar := by
            ext j; rw [Finset.mem_filter, Finset.mem_erase]; constructor
            · rintro ⟨_, hjj, ij, hrow, hcol, _⟩
              obtain rfl := (Option.some.inj (by simpa [z, hiStar_blue, hjj] using hrow)).symm
              refine ⟨hjj, Finset.mem_filter.mpr ⟨Finset.mem_univ _, r j, ?_⟩⟩
              rcases hnb j with hb | hr; exact hb; simp [z, hr, ptrRedCell] at hcol
            · rintro ⟨hjj, hjB⟩; obtain ⟨ib, hib⟩ := (Finset.mem_filter.mp hjB).2
              obtain rfl := hr_uniq j ib (by rw [hib]; decide)
              exact ⟨Finset.mem_univ _, hjj, r j, by simp [z, hiStar_blue, hjj],
                by simp [z, hib, hjj], by simp [z, hib, hjj]⟩
          rw [heq_set, Finset.card_erase_of_mem hjStar, hhalf.1]; omega
      dsimp only [GenRandDT.errAt, B]; rw [FinDist.expect_map]
      refine le_trans ?_ (claim6_ptrFcn_special_probe T hT_tot z hz_witness)
      dsimp only [FinDist.prob]; refine T.expect_le_expect fun et _ => ?_
      by_cases hmem : (iStar, jStar) ∈ genQueriedList et.2 z
      · simp [(blueRedToPtrTree_spec x z hmatch et.2).2.2 ⟨(iStar, jStar), hmem, hiStar_blue⟩, hmem]
      · simp only [hmem, not_false_eq_true, decide_true, ↓reduceIte]
        by_cases h : (blueRedToPtrTree et.2).eval x = false <;> simp [h]
  · have havg0 : T.avgQueries (zBlank x) ≤ q := hTavg (zBlank x) (ptrFcn n m (zBlank x)) rfl
    dsimp only [GenRandDT.avgQueries, B]; rw [FinDist.expect_map]
    exact le_trans (T.expect_le_expect fun et _ => by
      exact_mod_cast (blueRedToPtrTree_spec x (zBlank x) (hzBlank_match x) et.2).1) havg0

private def finsetList {m : Nat} (S : Finset (Fin m)) : List (Fin m) :=
  (List.finRange m).filter (· ∈ S)

private theorem finsetList_nodup {m : Nat} (S : Finset (Fin m)) : (finsetList S).Nodup :=
  (List.nodup_finRange m).filter _

private theorem mem_finsetList {m : Nat} (S : Finset (Fin m)) (j : Fin m) :
    j ∈ finsetList S ↔ j ∈ S := by
  simp [finsetList]

private theorem finsetList_singleton {m : Nat} (j : Fin m) :
    finsetList ({j} : Finset (Fin m)) = [j] := by
  have hnd := finsetList_nodup ({j} : Finset (Fin m))
  cases h : finsetList ({j} : Finset (Fin m)) with
  | nil =>
      exact False.elim (by
        simpa [h] using (mem_finsetList ({j} : Finset (Fin m)) j).mpr (Finset.mem_singleton_self j))
  | cons a as =>
      have ha : a = j := Finset.mem_singleton.mp
        ((mem_finsetList ({j} : Finset (Fin m)) a).mp (h ▸ List.mem_cons_self))
      subst ha; cases as with
      | nil => rfl
      | cons b _ =>
          have hb : b = a := Finset.mem_singleton.mp
            ((mem_finsetList ({a} : Finset (Fin m)) b).mp (h ▸ List.mem_cons_of_mem _ List.mem_cons_self))
          rw [h, List.nodup_cons] at hnd; exact False.elim (hnd.1 (hb ▸ List.mem_cons_self))

private theorem finsetList_filter_card {m : Nat} (P Q : Fin m → Bool) :
    (((List.finRange m).filter P).filter Q).length =
      (Finset.univ.filter fun j : Fin m => P j = true ∧ Q j = true).card := by
  have hnd : (((List.finRange m).filter P).filter Q).Nodup := ((List.nodup_finRange m).filter _).filter _
  rw [← List.toFinset_card_of_nodup hnd]
  congr 1; ext j
  simp [and_comm]

private def ptrElimInner {n m : Nat} (cStar : PtrCell n m) (S : Finset (Fin m)) :
    List (Fin m) → (Finset (Fin m) → QueryDT (Fin n × Fin m) (PtrCell n m) Bool) →
    QueryDT (Fin n × Fin m) (PtrCell n m) Bool
  | [], cont => cont S
  | ℓ :: ℓs, cont =>
      match cStar.rows ℓ with
      | none => cont S
      | some iℓ =>
          .branch (iℓ, ℓ) fun c =>
            if c.val = false then ptrElimInner cStar (S.erase ℓ) ℓs cont else cont S

private def ptrElimInnerState {n m : Nat} (x : Fin n × Fin m → PtrCell n m)
    (cStar : PtrCell n m) (S : Finset (Fin m)) : List (Fin m) → Finset (Fin m)
  | [] => S
  | ℓ :: ℓs =>
      match cStar.rows ℓ with
      | none => S
      | some iℓ =>
          if (x (iℓ, ℓ)).val = false then ptrElimInnerState x cStar (S.erase ℓ) ℓs else S

private theorem ptrElimInner_eval {n m : Nat} (x : Fin n × Fin m → PtrCell n m) (cStar : PtrCell n m) :
    ∀ (rem : List (Fin m)) (S : Finset (Fin m)) (cont : Finset (Fin m) → QueryDT (Fin n × Fin m) (PtrCell n m) Bool),
      (ptrElimInner cStar S rem cont).eval x = (cont (ptrElimInnerState x cStar S rem)).eval x
  | [], _, _ => rfl
  | ℓ :: ℓs, S, cont => by
      dsimp only [ptrElimInner, ptrElimInnerState]
      cases hrow : cStar.rows ℓ with
      | none => rfl
      | some iℓ =>
          dsimp only [QueryDT.eval]; cases hv : (x (iℓ, ℓ)).val
          · simp only [↓reduceIte]; exact ptrElimInner_eval x cStar ℓs (S.erase ℓ) cont
          · simp only [Bool.true_eq_false, ↓reduceIte]

private theorem ptrElimInner_depth_le {n m : Nat} (cStar : PtrCell n m) (A : Nat) :
    ∀ (rem : List (Fin m)) (S : Finset (Fin m)) (cont : Finset (Fin m) → QueryDT (Fin n × Fin m) (PtrCell n m) Bool),
      rem.Nodup → (∀ ℓ ∈ rem, ℓ ∈ S) → (∀ S', S' ⊆ S → genDepth (cont S') ≤ A + S'.card) →
      genDepth (ptrElimInner cStar S rem cont) ≤ A + S.card + 1
  | [], S, cont, _, _, hcont => Nat.le_trans (hcont S (Finset.Subset.refl S)) (Nat.le_succ _)
  | ℓ :: ℓs, S, cont, hnd, hmem, hcont => by
      obtain ⟨hℓ_not, hℓs_nd⟩ := List.nodup_cons.mp hnd
      dsimp only [ptrElimInner]
      cases hrow : cStar.rows ℓ with
      | none => exact Nat.le_trans (hcont S (Finset.Subset.refl S)) (Nat.le_succ _)
      | some iℓ =>
          dsimp only [genDepth]
          have hcard_er : (S.erase ℓ).card + 1 = S.card := Finset.card_erase_add_one (hmem ℓ List.mem_cons_self)
          have hsup : (Finset.univ.sup fun c : PtrCell n m =>
              genDepth (if c.val = false then ptrElimInner cStar (S.erase ℓ) ℓs cont else cont S)) ≤ A + S.card := by
            refine Finset.sup_le fun c _ => ?_
            cases hc : c.val
            · simp only [↓reduceIte]
              have hih := ptrElimInner_depth_le cStar A ℓs (S.erase ℓ) cont hℓs_nd
                (fun ℓ' hℓ' => Finset.mem_erase.mpr ⟨fun e => hℓ_not (e ▸ hℓ'), hmem ℓ' (List.mem_cons_of_mem ℓ hℓ')⟩)
                (fun S' hS' => hcont S' (Finset.Subset.trans hS' (Finset.erase_subset ℓ S)))
              omega
            · simp only [Bool.true_eq_false, ↓reduceIte]; exact hcont S (Finset.Subset.refl S)
          omega

private theorem ptrElimInnerState_preserves_special {n m : Nat}
    (x : Fin n × Fin m → PtrCell n m) {jStar : Fin m} (hspec : isSpecialCol x jStar) (cStar : PtrCell n m) :
    ∀ (rem : List (Fin m)) (S : Finset (Fin m)), jStar ∈ S → jStar ∈ ptrElimInnerState x cStar S rem
  | [], _, hj => hj
  | ℓ :: ℓs, S, hj => by
      dsimp only [ptrElimInnerState]
      cases cStar.rows ℓ with
      | none => exact hj
      | some iℓ =>
          dsimp only; cases hv : (x (iℓ, ℓ)).val
          · simp only [↓reduceIte]
            have hne : jStar ≠ ℓ := fun h => by subst h; have ht := hspec iℓ; rw [hv] at ht; cases ht
            exact ptrElimInnerState_preserves_special x hspec cStar ℓs (S.erase ℓ) (Finset.mem_erase.mpr ⟨hne, hj⟩)
          · simp only [Bool.true_eq_false, ↓reduceIte]; exact hj

private theorem ptrElimInnerState_erase_all {n m : Nat} (x : Fin n × Fin m → PtrCell n m) (cStar : PtrCell n m) :
    ∀ (rem : List (Fin m)) (S : Finset (Fin m)),
      (∀ ℓ ∈ rem, ∃ iℓ : Fin n, cStar.rows ℓ = some iℓ ∧ (x (iℓ, ℓ)).val = false) →
      ptrElimInnerState x cStar S rem = S \ rem.toFinset
  | [], S, _ => by simp [ptrElimInnerState]
  | ℓ :: ℓs, S, h => by
      obtain ⟨iℓ, hrow, hv⟩ := h ℓ List.mem_cons_self
      dsimp only [ptrElimInnerState]; rw [hrow]; dsimp only; simp only [hv, ↓reduceIte]
      rw [ptrElimInnerState_erase_all x cStar ℓs (S.erase ℓ) fun ℓ' hℓ' => h ℓ' (List.mem_cons_of_mem ℓ hℓ')]
      ext y; simp [Finset.mem_sdiff, Finset.mem_erase, List.mem_toFinset]; tauto

private def ptrElimOuter {n m : Nat} :
    List (Fin n × Fin m) → Finset (Fin m) →
    (Finset (Fin m) → QueryDT (Fin n × Fin m) (PtrCell n m) Bool) →
    QueryDT (Fin n × Fin m) (PtrCell n m) Bool
  | [], S, finalCont => finalCont S
  | p :: ps, S, finalCont =>
      if S.card ≤ 1 then finalCont S
      else
        .branch p fun c =>
          match c.col with
          | some jCand =>
              match c.rows jCand with
              | some iCand =>
                  if c.val = false ∧ jCand ∈ S then
                    .branch (iCand, jCand) fun cStar =>
                      ptrElimInner cStar S (finsetList (S.erase jCand)) fun S' =>
                        ptrElimOuter ps S' finalCont
                  else ptrElimOuter ps S finalCont
              | none => ptrElimOuter ps S finalCont
          | none => ptrElimOuter ps S finalCont

private def ptrElimOuterState {n m : Nat} (x : Fin n × Fin m → PtrCell n m) :
    List (Fin n × Fin m) → Finset (Fin m) → Finset (Fin m)
  | [], S => S
  | p :: ps, S =>
      if S.card ≤ 1 then S
      else
        let c := x p
        match c.col with
        | some jCand =>
            match c.rows jCand with
            | some iCand =>
                if c.val = false ∧ jCand ∈ S then
                  ptrElimOuterState x ps
                    (ptrElimInnerState x (x (iCand, jCand)) S (finsetList (S.erase jCand)))
                else ptrElimOuterState x ps S
            | none => ptrElimOuterState x ps S
        | none => ptrElimOuterState x ps S

private theorem ptrElimOuter_eval {n m : Nat} (x : Fin n × Fin m → PtrCell n m) :
    ∀ (cells : List (Fin n × Fin m)) (S : Finset (Fin m))
      (finalCont : Finset (Fin m) → QueryDT (Fin n × Fin m) (PtrCell n m) Bool),
      (ptrElimOuter cells S finalCont).eval x = (finalCont (ptrElimOuterState x cells S)).eval x
  | [], _, _ => rfl
  | p :: ps, S, finalCont => by
      dsimp only [ptrElimOuter, ptrElimOuterState]
      by_cases hcard : S.card ≤ 1
      · simp only [hcard, ↓reduceIte]
      · simp only [hcard, ↓reduceIte, QueryDT.eval]
        cases hcol : (x p).col with
        | none => dsimp only; exact ptrElimOuter_eval x ps S finalCont
        | some jCand =>
            dsimp only
            cases hrow : (x p).rows jCand with
            | none => dsimp only; exact ptrElimOuter_eval x ps S finalCont
            | some iCand =>
                dsimp only
                by_cases hcond : (x p).val = false ∧ jCand ∈ S
                · simp only [hcond, and_self, ↓reduceIte, QueryDT.eval]; rw [ptrElimInner_eval]
                  exact ptrElimOuter_eval x ps _ finalCont
                · simp only [hcond, ↓reduceIte]; exact ptrElimOuter_eval x ps S finalCont

private theorem ptrElimOuter_depth_le {n m : Nat} (fd : Nat)
    (finalCont : Finset (Fin m) → QueryDT (Fin n × Fin m) (PtrCell n m) Bool)
    (hfd : ∀ S : Finset (Fin m), genDepth (finalCont S) ≤ fd) :
    ∀ (cells : List (Fin n × Fin m)) (S : Finset (Fin m)),
      genDepth (ptrElimOuter cells S finalCont) ≤ 3 * cells.length + S.card + fd
  | [], S => by dsimp only [ptrElimOuter, List.length_nil]; have := hfd S; omega
  | p :: ps, S => by
      dsimp only [ptrElimOuter]
      by_cases hcard : S.card ≤ 1
      · simp only [hcard, ↓reduceIte]; have := hfd S; omega
      · simp only [hcard, ↓reduceIte, genDepth, List.length_cons]
        have hstep := ptrElimOuter_depth_le fd finalCont hfd ps S
        have hsup : (Finset.univ.sup fun c : PtrCell n m => genDepth
            (match c.col with
             | some jCand => match c.rows jCand with
               | some iCand => if c.val = false ∧ jCand ∈ S then .branch (iCand, jCand) fun cStar =>
                   ptrElimInner cStar S (finsetList (S.erase jCand)) fun S' => ptrElimOuter ps S' finalCont
                 else ptrElimOuter ps S finalCont
               | none => ptrElimOuter ps S finalCont
             | none => ptrElimOuter ps S finalCont)) ≤ 3 * ps.length + S.card + fd + 2 := by
          refine Finset.sup_le fun c _ => ?_
          cases hcol : c.col with
          | none => dsimp only; exact Nat.le_trans hstep (by omega)
          | some jCand =>
              dsimp only
              cases hrow : c.rows jCand with
              | none => dsimp only; exact Nat.le_trans hstep (by omega)
              | some iCand =>
                  dsimp only
                  by_cases hcond : c.val = false ∧ jCand ∈ S
                  · simp only [hcond, and_self, ↓reduceIte, genDepth]
                    have hsup2 : (Finset.univ.sup fun cStar : PtrCell n m =>
                        genDepth (ptrElimInner cStar S (finsetList (S.erase jCand)) fun S' =>
                          ptrElimOuter ps S' finalCont)) ≤ 3 * ps.length + S.card + fd + 1 :=
                      Finset.sup_le fun cStar _ => by
                        have h1 := ptrElimInner_depth_le cStar (3 * ps.length + fd)
                          (finsetList (S.erase jCand)) S (fun S' => ptrElimOuter ps S' finalCont)
                          (finsetList_nodup _) (fun ℓ hℓ => (Finset.mem_erase.mp ((mem_finsetList _ _).mp hℓ)).2)
                          (fun S' _ => by have := ptrElimOuter_depth_le fd finalCont hfd ps S'; omega)
                        omega
                    omega
                  · simp only [hcond, ↓reduceIte]; exact Nat.le_trans hstep (by omega)
        omega

private theorem ptrElimOuterState_finds_good {n m : Nat}
    (x : Fin n × Fin m → PtrCell n m) {jStar : Fin m} {iStar : Fin n} (hw : PtrWitness x jStar iStar) :
    ∀ (cells : List (Fin n × Fin m)) (S : Finset (Fin m)), jStar ∈ S →
      (∃ p ∈ cells, (x p).val = false ∧ (x p).col = some jStar ∧ (x p).rows jStar = some iStar) →
      ptrElimOuterState x cells S = {jStar}
  | [], _, _, ⟨_, hp, _⟩ => False.elim (List.not_mem_nil hp)
  | p :: ps, S, hjS, ⟨q, hq, hqv, hqc, hqr⟩ => by
      dsimp only [ptrElimOuterState]; by_cases hcard : S.card ≤ 1
      · simp only [hcard, ↓reduceIte]
        have h1 : S.card = 1 := Nat.le_antisymm hcard (Finset.card_pos.mpr ⟨jStar, hjS⟩)
        obtain ⟨a, ha⟩ := Finset.card_eq_one.mp h1; rw [ha] at hjS ⊢; rw [Finset.mem_singleton.mp hjS]
      · simp only [hcard, ↓reduceIte]
        rcases List.mem_cons.mp hq with rfl | hps
        · rw [hqc]; dsimp only; rw [hqr]; dsimp only
          simp only [show (x q).val = false ∧ jStar ∈ S from ⟨hqv, hjS⟩, and_self, ↓reduceIte]
          have her : ptrElimInnerState x (x (iStar, jStar)) S (finsetList (S.erase jStar)) = {jStar} := by
            rw [ptrElimInnerState_erase_all x (x (iStar, jStar)) (finsetList (S.erase jStar)) S
              (fun ℓ hℓ => hw.2.2.2.1 ℓ (Finset.mem_erase.mp ((mem_finsetList _ _).mp hℓ)).1)]
            ext y
            simp only [Finset.mem_sdiff, List.mem_toFinset, mem_finsetList, Finset.mem_erase, Finset.mem_singleton]
            refine ⟨fun ⟨h1, h2⟩ => by by_contra hne; exact h2 ⟨hne, h1⟩, ?_⟩
            rintro rfl; exact ⟨hjS, fun hb => hb.1 rfl⟩
          rw [her]; cases ps <;> simp [ptrElimOuterState, Finset.card_singleton]
        · cases (x p).col with
          | none => dsimp only; exact ptrElimOuterState_finds_good x hw ps S hjS ⟨q, hps, hqv, hqc, hqr⟩
          | some jCand =>
              dsimp only
              cases (x p).rows jCand with
              | none => dsimp only; exact ptrElimOuterState_finds_good x hw ps S hjS ⟨q, hps, hqv, hqc, hqr⟩
              | some iCand =>
                  dsimp only
                  by_cases hcond : (x p).val = false ∧ jCand ∈ S
                  · simp only [hcond, and_self, ↓reduceIte]
                    exact ptrElimOuterState_finds_good x hw ps _ (ptrElimInnerState_preserves_special x hw.1 _ _ S hjS)
                      ⟨q, hps, hqv, hqc, hqr⟩
                  · simp only [hcond, ↓reduceIte]
                    exact ptrElimOuterState_finds_good x hw ps S hjS ⟨q, hps, hqv, hqc, hqr⟩

private def queryColCells {n m : Nat} (j : Fin m) :
    List (Fin n) → List (Fin n × PtrCell n m) →
    (List (Fin n × PtrCell n m) → QueryDT (Fin n × Fin m) (PtrCell n m) Bool) →
    QueryDT (Fin n × Fin m) (PtrCell n m) Bool
  | [], acc, cont => cont acc
  | i :: is, acc, cont => .branch (i, j) fun c => queryColCells j is ((i, c) :: acc) cont

private theorem queryColCells_eval {n m : Nat} (x : Fin n × Fin m → PtrCell n m) (j : Fin m) :
    ∀ (rs : List (Fin n)) (acc : List (Fin n × PtrCell n m))
      (cont : List (Fin n × PtrCell n m) → QueryDT (Fin n × Fin m) (PtrCell n m) Bool),
      (queryColCells j rs acc cont).eval x = (cont (rs.reverse.map (fun i => (i, x (i, j))) ++ acc)).eval x
  | [], _, _ => rfl
  | i :: is, acc, cont => by
      dsimp only [queryColCells, QueryDT.eval]; rw [queryColCells_eval x j is ((i, x (i, j)) :: acc) cont]
      simp [List.reverse_cons]

private theorem queryColCells_depth_le {n m : Nat} (j : Fin m) (d : Nat)
    (cont : List (Fin n × PtrCell n m) → QueryDT (Fin n × Fin m) (PtrCell n m) Bool)
    (hcont : ∀ acc, genDepth (cont acc) ≤ d) :
    ∀ (rs : List (Fin n)) (acc : List (Fin n × PtrCell n m)), genDepth (queryColCells j rs acc cont) ≤ rs.length + d
  | [], acc => by simpa [queryColCells] using hcont acc
  | i :: is, acc => by
      dsimp only [queryColCells, genDepth, List.length_cons]
      have hsup : (Finset.univ.sup fun c : PtrCell n m => genDepth (queryColCells j is ((i, c) :: acc) cont)) ≤
          is.length + d := Finset.sup_le fun c _ => queryColCells_depth_le j d cont hcont is ((i, c) :: acc)
      omega

private def queryLinkedCells {n m : Nat} (jStar : Fin m) (iStar : Fin n) (cStar : PtrCell n m) :
    List (Fin m) → Nat → QueryDT (Fin n × Fin m) (PtrCell n m) Bool
  | [], goodAcc => .leaf (decide (goodAcc = (m - 1) / 2))
  | j :: js, goodAcc => match cStar.rows j with
      | none => .leaf false
      | some ij => .branch (ij, j) fun c => if c.val = false then queryLinkedCells jStar iStar cStar js
          (goodAcc + if c.col = some jStar ∧ c.rows jStar = some iStar then 1 else 0) else .leaf false

private theorem queryLinkedCells_depth_le {n m : Nat} (jStar : Fin m) (iStar : Fin n) (cStar : PtrCell n m) :
    ∀ (js : List (Fin m)) (acc : Nat), genDepth (queryLinkedCells jStar iStar cStar js acc) ≤ js.length
  | [], _ => Nat.le_refl 0
  | j :: js, acc => by
      dsimp only [queryLinkedCells, List.length_cons]; cases cStar.rows j with
      | none => simp [genDepth]
      | some ij =>
          dsimp only [genDepth]
          have hsup : (Finset.univ.sup fun c : PtrCell n m => genDepth
              (if c.val = false then queryLinkedCells jStar iStar cStar js
                (acc + if c.col = some jStar ∧ c.rows jStar = some iStar then 1 else 0) else .leaf false)) ≤
              js.length := Finset.sup_le fun c _ => by
            cases hv : c.val
            · simp only [↓reduceIte]; exact queryLinkedCells_depth_le jStar iStar cStar js _
            · simp [genDepth]
          omega

private theorem queryLinkedCells_spec {n m : Nat} (x : Fin n × Fin m → PtrCell n m)
    (jStar : Fin m) (iStar : Fin n) (cStar : PtrCell n m) :
    ∀ (js : List (Fin m)) (acc : Nat), (queryLinkedCells jStar iStar cStar js acc).eval x = true ↔
      (∀ j ∈ js, ∃ ij : Fin n, cStar.rows j = some ij ∧ (x (ij, j)).val = false) ∧
      acc + (js.filter fun j => decide (∃ ij : Fin n, cStar.rows j = some ij ∧
        (x (ij, j)).col = some jStar ∧ (x (ij, j)).rows jStar = some iStar)).length = (m - 1) / 2
  | [], acc => by simp [queryLinkedCells, QueryDT.eval]
  | j :: js, acc => by
      dsimp only [queryLinkedCells]; cases hrow : cStar.rows j with
      | none =>
          simp only [QueryDT.eval, Bool.false_eq_true, false_iff, not_and]; intro hall _
          obtain ⟨_, hbad, _⟩ := hall j List.mem_cons_self; rw [hrow] at hbad; cases hbad
      | some ij =>
          dsimp only [QueryDT.eval]; by_cases hv : (x (ij, j)).val = false
          · simp only [hv, ↓reduceIte]; rw [queryLinkedCells_spec x jStar iStar cStar js _, List.filter_cons]
            have heq_inc : (if (x (ij, j)).col = some jStar ∧ (x (ij, j)).rows jStar = some iStar then 1 else 0) =
                (if decide (∃ ij' : Fin n, cStar.rows j = some ij' ∧ (x (ij', j)).col = some jStar ∧
                    (x (ij', j)).rows jStar = some iStar) = true then 1 else 0) := by
              by_cases hg : (x (ij, j)).col = some jStar ∧ (x (ij, j)).rows jStar = some iStar
              · have hd : decide (∃ ij', cStar.rows j = some ij' ∧ (x (ij', j)).col = some jStar ∧
                    (x (ij', j)).rows jStar = some iStar) = true := decide_eq_true ⟨ij, hrow, hg⟩
                simp only [hg, and_self, ↓reduceIte, hd]
              · have hd : decide (∃ ij', cStar.rows j = some ij' ∧ (x (ij', j)).col = some jStar ∧
                    (x (ij', j)).rows jStar = some iStar) = false := by
                  rw [decide_eq_false_iff_not]; rintro ⟨ij', hr', hg'⟩
                  rw [hrow] at hr'; cases Option.some.inj hr'; exact hg hg'
                simp only [hg, ↓reduceIte, hd, Bool.false_eq_true]
            have hstep_len : (if (x (ij, j)).col = some jStar ∧ (x (ij, j)).rows jStar = some iStar then 1 else 0) +
                (js.filter fun j => decide (∃ ij, cStar.rows j = some ij ∧
                  (x (ij, j)).col = some jStar ∧ (x (ij, j)).rows jStar = some iStar)).length =
                ((if decide (∃ ij, cStar.rows j = some ij ∧
                    (x (ij, j)).col = some jStar ∧ (x (ij, j)).rows jStar = some iStar) = true
                  then j :: js.filter (fun j => decide (∃ ij, cStar.rows j = some ij ∧
                    (x (ij, j)).col = some jStar ∧ (x (ij, j)).rows jStar = some iStar))
                  else js.filter (fun j => decide (∃ ij, cStar.rows j = some ij ∧
                    (x (ij, j)).col = some jStar ∧ (x (ij, j)).rows jStar = some iStar)))).length := by
              rw [heq_inc]
              cases decide (∃ ij' : Fin n, cStar.rows j = some ij' ∧
                  (x (ij', j)).col = some jStar ∧ (x (ij', j)).rows jStar = some iStar) <;>
                simp [List.length_cons, Nat.add_comm]
            constructor
            · rintro ⟨hall, hcnt⟩; exact ⟨fun j' hj' => by
                rcases List.mem_cons.mp hj' with rfl | hr; exact ⟨ij, hrow, hv⟩; exact hall j' hr, by omega⟩
            · rintro ⟨hall, hcnt⟩; exact ⟨fun j' hj' => hall j' (List.mem_cons_of_mem j hj'), by omega⟩
          · have hvt : (x (ij, j)).val = true := Bool.eq_true_of_not_eq_false hv
            simp only [hvt, Bool.true_eq_false, ↓reduceIte, QueryDT.eval, Bool.false_eq_true, false_iff, not_and]
            intro hall _; obtain ⟨ij', hr', hv'⟩ := hall j List.mem_cons_self
            rw [hrow] at hr'; cases Option.some.inj hr'; exact hv hv'

private def hasOutPtr (m : Nat) (jCand : Fin m) {n : Nat} (p : Fin n × PtrCell n m) : Bool :=
  (List.finRange m).any fun j => decide (j ≠ jCand) && (p.2.rows j).isSome

private def ptrFinalVerify (n m : Nat) (S : Finset (Fin m)) : QueryDT (Fin n × Fin m) (PtrCell n m) Bool :=
  match finsetList S with
  | [jCand] => queryColCells jCand (List.finRange n) [] fun colData =>
      match colData.all (fun p => p.2.val), colData.filter (hasOutPtr m jCand) with
      | true, [(iStar, cStar)] =>
          queryLinkedCells jCand iStar cStar ((List.finRange m).filter fun j => j ≠ jCand) 0
      | _, _ => .leaf false
  | _ => .leaf false

private theorem ptrFinalVerify_depth_le (n m : Nat) (S : Finset (Fin m)) :
    genDepth (ptrFinalVerify n m S) ≤ n + m := by
  dsimp only [ptrFinalVerify]; split
  next jCand _ =>
    refine Nat.le_trans (queryColCells_depth_le jCand m _ (fun colData => ?_) (List.finRange n) [])
      (by simp [List.length_finRange])
    split
    · refine Nat.le_trans (queryLinkedCells_depth_le _ _ _ _ 0) ?_
      simpa [List.length_finRange] using List.length_filter_le (fun j : Fin m => decide (j ≠ jCand)) (List.finRange m)
    · exact Nat.zero_le m
  · exact Nat.zero_le _

private theorem ptrFinalVerify_sound {n m : Nat} (x : Fin n × Fin m → PtrCell n m) (S : Finset (Fin m)) :
    (ptrFinalVerify n m S).eval x = true → ∃ jStar iStar, PtrWitness x jStar iStar := by
  classical
  dsimp only [ptrFinalVerify]; split
  next jCand _ =>
    rw [queryColCells_eval]
    set colData := (List.finRange n).reverse.map (fun i => (i, x (i, jCand))) ++ []
    have hmem_col : ∀ i : Fin n, (i, x (i, jCand)) ∈ colData := fun i => by
      dsimp only [colData]; rw [List.append_nil, List.mem_map]
      exact ⟨i, List.mem_reverse.mpr (List.mem_finRange i), rfl⟩
    have hmem_iff : ∀ p ∈ colData, p = (p.1, x (p.1, jCand)) := fun p hp => by
      dsimp only [colData] at hp; rw [List.append_nil, List.mem_map] at hp; obtain ⟨_, _, rfl⟩ := hp; rfl
    split
    next heq_true hptrs =>
      intro hlink; next iStar cStar =>
      have hspec : isSpecialCol x jCand := fun i => (List.all_eq_true.mp heq_true) _ (hmem_col i)
      have hic_mem : (iStar, cStar) ∈ colData := (List.mem_filter.mp (hptrs ▸ List.mem_cons_self)).1
      have hc_eq : cStar = x (iStar, jCand) := congrArg Prod.snd (hmem_iff (iStar, cStar) hic_mem)
      subst hc_eq
      have hnone : ∀ i : Fin n, i ≠ iStar → ∀ j : Fin m, j ≠ jCand → (x (i, jCand)).rows j = none :=
        fun i hi j hj => by
          by_contra hsome
          have hmem_p : (i, x (i, jCand)) ∈ colData.filter (hasOutPtr m jCand) := List.mem_filter.mpr ⟨hmem_col i,
            List.any_eq_true.mpr ⟨j, List.mem_finRange j, by simp [Option.isSome_iff_ne_none, hj, hsome]⟩⟩
          rw [hptrs, List.mem_singleton] at hmem_p; exact hi (congrArg Prod.fst hmem_p)
      rw [queryLinkedCells_spec] at hlink
      have hlink_all : ∀ j : Fin m, j ≠ jCand → ∃ ij : Fin n,
          (x (iStar, jCand)).rows j = some ij ∧ (x (ij, j)).val = false := fun j hj =>
        hlink.1 j (List.mem_filter.mpr ⟨List.mem_finRange j, decide_eq_true hj⟩)
      have huniq : ∀ j : Fin m, j ≠ jCand → ¬ isSpecialCol x j := fun j hj hsp => by
        obtain ⟨ij, _, hv⟩ := hlink_all j hj; have ht := hsp ij; rw [hv] at ht; cases ht
      have hc := finsetList_filter_card (fun j : Fin m => decide (j ≠ jCand))
        (fun j : Fin m => decide (∃ ij : Fin n, (x (iStar, jCand)).rows j = some ij ∧
          (x (ij, j)).col = some jCand ∧ (x (ij, j)).rows jCand = some iStar))
      have hset : (Finset.univ.filter fun j : Fin m => decide (j ≠ jCand) = true ∧
            decide (∃ ij : Fin n, (x (iStar, jCand)).rows j = some ij ∧ (x (ij, j)).col = some jCand ∧
              (x (ij, j)).rows jCand = some iStar) = true) =
          Finset.univ.filter fun j : Fin m => j ≠ jCand ∧ ∃ ij : Fin n,
            (x (iStar, jCand)).rows j = some ij ∧ (x (ij, j)).col = some jCand ∧
            (x (ij, j)).rows jCand = some iStar := by
        ext j; simp
      rw [hset] at hc
      exact ⟨jCand, iStar, hspec, huniq, hnone, hlink_all, by have := hlink.2; omega⟩
    · simp [QueryDT.eval]
  · simp [QueryDT.eval]

private theorem ptrFinalVerify_complete {n m : Nat} (hm : 3 ≤ m) (x : Fin n × Fin m → PtrCell n m)
    {jStar : Fin m} {iStar : Fin n} (hw : PtrWitness x jStar iStar) : (ptrFinalVerify n m {jStar}).eval x = true := by
  classical
  dsimp only [ptrFinalVerify]; rw [finsetList_singleton jStar, queryColCells_eval]
  set colData := (List.finRange n).reverse.map (fun i => (i, x (i, jStar))) ++ []
  have hall : (colData.all fun p => p.2.val) = true := List.all_eq_true.mpr fun p hp => by
    dsimp only [colData] at hp; rw [List.append_nil, List.mem_map] at hp; obtain ⟨i, _, rfl⟩ := hp; exact hw.1 i
  have hptrs : colData.filter (hasOutPtr m jStar) = [(iStar, x (iStar, jStar))] := by
    have hother : ∃ j : Fin m, j ≠ jStar := if h0 : jStar = ⟨0, by omega⟩ then
      ⟨⟨1, by omega⟩, fun h => by subst h0; simp at h⟩ else ⟨⟨0, by omega⟩, Ne.symm h0⟩
    have hnd : colData.Nodup := by
      dsimp only [colData]; rw [List.append_nil]
      exact List.Nodup.map (f := fun i => (i, x (i, jStar))) (fun _ _ h => congrArg Prod.fst h)
        (List.nodup_reverse.mpr (List.nodup_finRange n))
    have hnd_filt := hnd.filter (hasOutPtr m jStar)
    have hmem_only : ∀ p, p ∈ colData.filter (hasOutPtr m jStar) ↔ p = (iStar, x (iStar, jStar)) := fun p => by
      rw [List.mem_filter]; constructor
      · rintro ⟨hp_mem, hp_any⟩
        dsimp only [colData] at hp_mem; rw [List.append_nil, List.mem_map] at hp_mem
        obtain ⟨i, _, rfl⟩ := hp_mem; obtain ⟨j, _, hj_and⟩ := List.any_eq_true.mp hp_any
        simp only [Bool.and_eq_true, decide_eq_true_eq, Option.isSome_iff_ne_none] at hj_and
        have hii : i = iStar := by by_contra hne; exact hj_and.2 (hw.2.2.1 i hne j hj_and.1)
        subst hii; rfl
      · rintro rfl
        refine ⟨by dsimp only [colData]; rw [List.append_nil, List.mem_map]
                   exact ⟨iStar, List.mem_reverse.mpr (List.mem_finRange iStar), rfl⟩,
          List.any_eq_true.mpr ?_⟩
        obtain ⟨j, hj⟩ := hother; obtain ⟨ij, hij, _⟩ := hw.2.2.2.1 j hj
        exact ⟨j, List.mem_finRange j, by simp [hj, hij]⟩
    cases hres : colData.filter (hasOutPtr m jStar) with
    | nil => have hf := (hmem_only (iStar, x (iStar, jStar))).mpr rfl; rw [hres] at hf; cases hf
    | cons a as =>
        obtain rfl := (hmem_only a).mp (hres ▸ List.mem_cons_self)
        cases as with
        | nil => rfl
        | cons b _ =>
            have hb_eq := (hmem_only b).mp (hres ▸ List.mem_cons_of_mem _ List.mem_cons_self)
            rw [hres, List.nodup_cons] at hnd_filt; exact False.elim (hnd_filt.1 (hb_eq ▸ List.mem_cons_self))
  rw [hall, hptrs, queryLinkedCells_spec]
  refine ⟨fun j hj => hw.2.2.2.1 j (of_decide_eq_true (List.mem_filter.mp hj).2), ?_⟩
  have hc := finsetList_filter_card (fun j : Fin m => decide (j ≠ jStar))
    (fun j : Fin m => decide (∃ ij : Fin n, (x (iStar, jStar)).rows j = some ij ∧
      (x (ij, j)).col = some jStar ∧ (x (ij, j)).rows jStar = some iStar))
  have hset : (Finset.univ.filter fun j : Fin m => decide (j ≠ jStar) = true ∧
        decide (∃ ij : Fin n, (x (iStar, jStar)).rows j = some ij ∧ (x (ij, j)).col = some jStar ∧
          (x (ij, j)).rows jStar = some iStar) = true) =
      Finset.univ.filter fun j : Fin m => j ≠ jStar ∧ ∃ ij : Fin n,
        (x (iStar, jStar)).rows j = some ij ∧ (x (ij, j)).col = some jStar ∧ (x (ij, j)).rows jStar = some iStar := by
    ext j; simp
  rw [hset, hw.2.2.2.2] at hc; omega

private def ptrSolverTree (n m : Nat) (cols : List (Fin m)) : QueryDT (Fin n × Fin m) (PtrCell n m) Bool :=
  ptrElimOuter (cols.flatMap fun j => (List.finRange n).map fun i => (i, j)) Finset.univ (ptrFinalVerify n m)

private theorem ptrSolverTree_depth_le (n m : Nat) (cols : List (Fin m)) :
    genDepth (ptrSolverTree n m cols) ≤ 3 * n * cols.length + n + 2 * m := by
  dsimp only [ptrSolverTree]
  have h1 := ptrElimOuter_depth_le (n + m) (ptrFinalVerify n m) (ptrFinalVerify_depth_le n m)
    (cols.flatMap fun j => (List.finRange n).map fun i => (i, j)) Finset.univ
  have hlen : (cols.flatMap fun j => (List.finRange n).map fun i => (i, j)).length = n * cols.length := by
    clear h1; induction cols with
    | nil => simp
    | cons _ _ ih => simp [List.flatMap_cons, List.length_append, List.length_finRange, ih]; ring
  rw [hlen, Finset.card_fin, show 3 * (n * cols.length) = 3 * n * cols.length by ring] at h1; omega

private theorem iidList_all_pred_prob {α : Type} (D : FinDist α) (p : α → Bool) :
    ∀ k : Nat, (FinDist.iidList k D).prob (fun ls => ls.all p) = (D.prob p) ^ k
  | 0 => by simp [FinDist.iidList, FinDist.prob]
  | k + 1 => by
      show (FinDist.iidList (k + 1) D).expect (fun ls => if ls.all p = true then (1 : ℝ) else 0) = (D.prob p) ^ (k + 1)
      dsimp only [FinDist.iidList]; rw [FinDist.expect_map, FinDist.expect_prod]; dsimp only
      have hrew : (D.expect fun a =>
            (FinDist.iidList k D).expect fun b => if (a :: b).all p = true then (1 : ℝ) else 0) =
          D.expect fun a => (if p a = true then (1 : ℝ) else 0) * (D.prob p) ^ k := by
        refine D.expect_congr fun ea _ => ?_
        cases hp : p ea.2 with
        | false => simp only [List.all_cons, hp, Bool.false_and, Bool.false_eq_true, ↓reduceIte, zero_mul]
                   exact (FinDist.iidList k D).expect_const 0
        | true => simp only [List.all_cons, hp, Bool.true_and, ↓reduceIte, one_mul]; exact iidList_all_pred_prob D p k
      have hpull : (D.expect fun a => (if p a = true then (1 : ℝ) else 0) * (D.prob p) ^ k) =
          (D.prob p) ^ k * D.prob p := by
        calc (D.expect fun a => (if p a = true then (1 : ℝ) else 0) * (D.prob p) ^ k)
            = D.expect fun a => (D.prob p) ^ k * (if p a = true then (1 : ℝ) else 0) :=
              D.expect_congr fun _ _ => mul_comm _ _
          _ = (D.prob p) ^ k * D.prob p := by rw [FinDist.expect_const_mul]; rfl
      rw [hrew, hpull, mul_comm, ← pow_succ']

/-- **Algorithm 1 (`lemma10_ptrFcn_ub`, `[BB19-F2]`):**
For every `n ≥ 1`, odd `m ≥ 3` (including `m = 2 ^ ℓ - 1` for `ℓ ≥ 2`), and `0 < ε ≤ 1`,
`PtrFcn_{n, m}` has worst-case randomized query depth at most
`3 * n * ⌈log_{3/2}(1 / ε)⌉ + n + 2 * m` with one-sided soundness (zero false positives) and
explicit `rows ℓ = none` guard plus `j* ∈ S` preservation. -/
theorem lemma10_ptrFcn_ub {n m : Nat} (_hn : 1 ≤ n) (hm : 3 ≤ m) (hodd : m % 2 = 1)
    {ε : ℝ} (hεpos : 0 < ε) :
    let T_cnt := Nat.ceil (Real.logb (3 / 2) (1 / ε))
    HasGenRandDepth (fun x : Fin n × Fin m → PtrCell n m => some (ptrFcn n m x)) ε
      (3 * n * T_cnt + n + 2 * m) := by
  classical
  intro T_cnt
  let U := finDistUniformFinset (Finset.univ : Finset (Fin m)) ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
  let T : GenRandDT (Fin n × Fin m) (PtrCell n m) Bool := (FinDist.iidList T_cnt U).map (ptrSolverTree n m)
  refine ⟨T, GenRandDT.depth_le_of_all T _ fun e he => ?_, fun x v hv => ?_⟩
  · obtain ⟨e₀, he₀, rfl⟩ := List.mem_map.mp he
    have hdep := ptrSolverTree_depth_le n m e₀.2; rwa [iidList_entry_length U T_cnt e₀ he₀] at hdep
  · cases Option.some.inj hv; dsimp only [GenRandDT.errAt, T]; rw [FinDist.expect_map]
    cases hval : ptrFcn n m x with
    | false =>
        refine le_trans (le_of_eq ?_) (le_of_lt hεpos)
        rw [(FinDist.iidList T_cnt U).expect_congr fun e _ => ?_, (FinDist.iidList T_cnt U).expect_const]
        have hns : (ptrSolverTree n m e.2).eval x = false := by
          dsimp only [ptrSolverTree]; rw [ptrElimOuter_eval]
          cases hev : (ptrFinalVerify n m (ptrElimOuterState x
              (e.2.flatMap fun j => (List.finRange n).map fun i => (i, j)) Finset.univ)).eval x
          · rfl
          · exfalso; obtain ⟨j', i', hw'⟩ := ptrFinalVerify_sound x _ hev
            have htr : ptrFcn n m x = true := ptrFcn_eq_true_iff.mpr ⟨j', i', hw'⟩; rw [htr] at hval; cases hval
        simp [hns]
    | true =>
        obtain ⟨jStar, iStar, hw⟩ := ptrFcn_eq_true_iff.mp hval
        let goodCols : Finset (Fin m) := Finset.univ.filter fun j : Fin m => j ≠ jStar ∧ ∃ ij : Fin n,
          (x (iStar, jStar)).rows j = some ij ∧ (x (ij, j)).col = some jStar ∧ (x (ij, j)).rows jStar = some iStar
        let miss : Fin m → Bool := fun j => decide (j ∉ goodCols)
        have hmiss_prob : U.prob miss ≤ 2 / 3 := by
          dsimp only [FinDist.prob, U]
          rw [finDistUniformFinset_expect (Finset.univ : Finset (Fin m)) ⟨⟨0, by omega⟩, Finset.mem_univ _⟩,
            Finset.card_fin]
          have hsum_eq : (∑ j : Fin m, if miss j = true then (1 : ℝ) else 0) = ((m - (m - 1) / 2 : Nat) : ℝ) := by
            rw [← Finset.sum_filter]; simp only [Finset.sum_const, nsmul_eq_mul, mul_one]
            have hc := Finset.card_filter_add_card_filter_not (s := Finset.univ) (p := fun j : Fin m => j ∈ goodCols)
            have h1 : (Finset.univ.filter fun j : Fin m => j ∈ goodCols) = goodCols := by ext j; simp [goodCols]
            have h2 : (Finset.univ.filter fun j : Fin m => ¬ (j ∈ goodCols)) =
                Finset.univ.filter fun j : Fin m => miss j = true := by ext j; simp [miss]
            rw [Finset.card_fin, h1, h2, hw.2.2.2.2] at hc
            rw [show (Finset.univ.filter fun j : Fin m => miss j = true).card = m - (m - 1) / 2 by omega]
          rw [hsum_eq, inv_mul_eq_div, div_le_iff₀ (Nat.cast_pos.mpr (by omega))]
          have hnat : 3 * (m - (m - 1) / 2) ≤ 2 * m := by omega
          have hreal : ((3 * (m - (m - 1) / 2) : Nat) : ℝ) ≤ ((2 * m : Nat) : ℝ) := by exact_mod_cast hnat
          push_cast at hreal; linarith
        have hpow_le : (U.prob miss) ^ T_cnt ≤ ε := by
          calc (U.prob miss) ^ T_cnt ≤ (2 / 3 : ℝ) ^ T_cnt := pow_le_pow_left₀ (U.prob_bounds miss).1 hmiss_prob T_cnt
            _ ≤ ε := by
                by_cases hlog : Real.logb (3 / 2) (1 / ε) ≤ 0
                · have hT0 : T_cnt = 0 := Nat.ceil_eq_zero.mpr hlog
                  have h1le : 1 / ε ≤ 1 := by
                    by_contra hlt; push Not at hlt
                    linarith [Real.logb_pos (b := 3 / 2) (by norm_num) hlt]
                  rw [hT0, pow_zero]; exact (div_le_one hεpos).mp h1le
                · have hpow32 : 1 / ε ≤ (3 / 2 : ℝ) ^ (T_cnt : ℝ) := by
                    have h1e : 1 / ε = (3 / 2 : ℝ) ^ Real.logb (3 / 2) (1 / ε) :=
                      (Real.rpow_logb (by norm_num) (by norm_num) (one_div_pos.mpr hεpos)).symm
                    conv_lhs => rw [h1e]
                    exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (Nat.le_ceil _)
                  rw [Real.rpow_natCast] at hpow32
                  have hinv : (2 / 3 : ℝ) ^ T_cnt = 1 / (3 / 2 : ℝ) ^ T_cnt := by rw [one_div, ← inv_pow]; norm_num
                  rw [hinv, div_le_iff₀ (by positivity)]; rw [div_le_iff₀ hεpos] at hpow32; nlinarith
        refine le_trans (le_trans (FinDist.expect_le_expect _ fun e _ => ?_)
          (le_of_eq (iidList_all_pred_prob U miss T_cnt))) hpow_le
        by_cases hall : e.2.all miss = true
        · simp only [hall, ↓reduceIte]; split_ifs <;> norm_num
        · obtain ⟨jg, hjg_mem, hjg_good⟩ : ∃ j ∈ e.2, j ∈ goodCols := by
            by_contra hnone; push Not at hnone
            exact hall (List.all_eq_true.mpr fun j hj => by simp [miss, hnone j hj])
          obtain ⟨_, hjg_ne, ij, hrow_ij, hcol_ij, hback_ij⟩ := Finset.mem_filter.mp hjg_good
          have hcell_mem : (ij, jg) ∈ e.2.flatMap fun j => (List.finRange n).map fun i => (i, j) :=
            List.mem_flatMap.mpr ⟨jg, hjg_mem, List.mem_map.mpr ⟨ij, List.mem_finRange ij, rfl⟩⟩
          have hgood_val : (x (ij, jg)).val = false := by
            obtain ⟨ij', hrow', hv'⟩ := hw.2.2.2.1 jg hjg_ne
            rw [hrow_ij] at hrow'; cases Option.some.inj hrow'; exact hv'
          have hev_true : (ptrSolverTree n m e.2).eval x = true := by
            dsimp only [ptrSolverTree]
            rw [ptrElimOuter_eval, ptrElimOuterState_finds_good x hw _ Finset.univ
              (Finset.mem_univ jStar) ⟨(ij, jg), hcell_mem, hgood_val, hcol_ij, hback_ij⟩]
            exact ptrFinalVerify_complete hm x hw
          simp [hev_true, hall]

/-! ## Section 5: Inline `𝔽₂` Gilbert–Varshamov Resilient Map (`[BB19-GV-INLINE]`), `Lemma 13`, & `Theorem 1` -/

private def dotParity {d : Nat} (r x : Fin d → Bool) : Bool :=
  decide ((Finset.univ.filter fun i : Fin d => r i = true ∧ x i = true).card % 2 = 1)

private theorem dotParity_flip_count {d : Nat} (x : Fin d → Bool) (hx : 1 ≤ hammingWeight x) (b : Bool) :
    (Finset.univ.filter fun r : Fin d → Bool => dotParity r x = b).card = 2 ^ (d - 1) := by
  obtain ⟨i₀, hi₀⟩ := Finset.card_pos.mp hx
  have hx0 : x i₀ = true := (Finset.mem_filter.mp hi₀).2
  let flip : (Fin d → Bool) → (Fin d → Bool) := fun r i => if i = i₀ then !(r i) else r i
  have hflip_inv : ∀ r, flip (flip r) = r := fun r => funext fun i => by
    dsimp only [flip]; by_cases hi : i = i₀ <;> simp [hi]
  have hflip_true : ∀ r, r i₀ = true → dotParity (flip r) x = !(dotParity r x) := fun r hr0 => by
    let Sr := Finset.univ.filter fun i : Fin d => r i = true ∧ x i = true
    let Sfr := Finset.univ.filter fun i : Fin d => flip r i = true ∧ x i = true
    have hsub : Sfr = Sr.erase i₀ := by
      ext i; simp only [Sfr, Sr, Finset.mem_filter, Finset.mem_erase, Finset.mem_univ, true_and, flip]
      by_cases hi : i = i₀
      · subst hi; simp [hr0, hx0]
      · simp [hi]
    have hcard := Finset.card_erase_add_one (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hr0, hx0⟩ : i₀ ∈ Sr)
    rw [← hsub] at hcard; dsimp only [dotParity]; change decide (Sfr.card % 2 = 1) = !(decide (Sr.card % 2 = 1))
    rw [← hcard]; rcases Nat.mod_two_eq_zero_or_one Sfr.card with hm | hm <;> simp [Nat.add_mod, hm]
  have hflip_par : ∀ r, dotParity (flip r) x = !(dotParity r x) := fun r => by
    by_cases hr0 : r i₀ = true; exact hflip_true r hr0
    have h := hflip_true (flip r) (by simp [flip, Bool.eq_false_iff.mpr hr0])
    rw [hflip_inv] at h; cases h1 : dotParity (flip r) x <;> simp_all
  have hbij : (Finset.univ.filter fun r : Fin d → Bool => dotParity r x = false).card =
      (Finset.univ.filter fun r : Fin d → Bool => dotParity r x = true).card :=
    Finset.card_bij (fun r _ => flip r)
      (fun r hr => Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rw [hflip_par, (Finset.mem_filter.mp hr).2]; rfl⟩)
      (fun r₁ _ r₂ _ heq => by rw [← hflip_inv r₁, ← hflip_inv r₂, heq])
      (fun r hr => ⟨flip r, Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, by rw [hflip_par, (Finset.mem_filter.mp hr).2]; rfl⟩, hflip_inv r⟩)
  have hsum := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin d → Bool)))
    (p := fun r => dotParity r x = true)
  have hneg : (Finset.univ.filter fun r : Fin d → Bool => ¬ (dotParity r x = true)) =
      Finset.univ.filter fun r : Fin d → Bool => dotParity r x = false := by ext r; simp
  rw [Finset.card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin, hneg] at hsum
  have hd : 1 ≤ d := Nat.pos_of_ne_zero fun h0 => by subst h0; exact Fin.elim0 i₀
  have hpow : 2 ^ d = 2 * 2 ^ (d - 1) := by conv_lhs => rw [show d = d - 1 + 1 by omega, pow_succ']
  cases b <;> omega

private theorem matrices_with_codeword_card {d C : Nat} {x : Fin d → Bool}
    (hx : 1 ≤ hammingWeight x) (w : Fin C → Bool) :
    (Finset.univ.filter fun M : Fin C → Fin d → Bool =>
      (XORCircuit.ofBipartite M).eval x = w).card = (2 ^ (d - 1)) ^ C := by
  classical
  have heq : (Finset.univ.filter fun M : Fin C → Fin d → Bool => (XORCircuit.ofBipartite M).eval x = w) =
      Fintype.piFinset fun j : Fin C => Finset.univ.filter fun r : Fin d → Bool => dotParity r x = w j := by
    ext M; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fintype.mem_piFinset, funext_iff]
    exact forall_congr' fun j => by rw [XORCircuit.ofBipartite_eval]; rfl
  rw [heq, Fintype.card_piFinset]; simp [dotParity_flip_count x hx]

private theorem sum_pow_three_eq : ∀ C : Nat, (∑ w : Fin C → Bool, ∏ j : Fin C, (if w j then (1 : Nat) else 2)) = 3 ^ C
  | 0 => by simp
  | C + 1 => by
      let eqv : (Fin (C + 1) → Bool) ≃ Bool × (Fin C → Bool) :=
        { toFun := fun w => (w 0, fun j => w j.succ), invFun := fun p => Fin.cases p.1 p.2
          left_inv := fun w => funext (Fin.cases rfl fun _ => rfl), right_inv := fun ⟨_, _⟩ => rfl }
      rw [← Equiv.sum_comp eqv.symm, Fintype.sum_prod_type]
      have hterm : ∀ (b : Bool) (u : Fin C → Bool), (∏ j : Fin (C + 1), if (eqv.symm (b, u)) j then (1 : Nat) else 2) =
          (if b then (1 : Nat) else 2) * ∏ j : Fin C, (if u j then (1 : Nat) else 2) := fun b u => by
        dsimp only [eqv]; rw [Fin.prod_univ_succ]; cases b <;> simp
        all_goals exact Finset.prod_congr rfl fun _ _ => rfl
      simp_rw [hterm, ← Finset.mul_sum, sum_pow_three_eq C, ← Finset.sum_mul]
      have hsum_b : (∑ b : Bool, if b then (1 : Nat) else 2) = 3 := by decide
      rw [hsum_b, pow_succ']

private theorem weightLe_card_mul_le (C k : Nat) (hk : k ≤ C) :
    (Finset.univ.filter fun w : Fin C → Bool => hammingWeight w ≤ k).card * 2 ^ (C - k) ≤ 3 ^ C := by
  have hitem : ∀ w : Fin C → Bool, hammingWeight w ≤ k → 2 ^ (C - k) ≤ ∏ j : Fin C, (if w j then (1 : Nat) else 2) :=
    fun w hw => by
      have hneg : (Finset.univ.filter fun j : Fin C => ¬ w j = true) =
          Finset.univ.filter fun j : Fin C => w j = false := by ext j; simp
      have hprod : (∏ j : Fin C, (if w j then (1 : Nat) else 2)) =
          2 ^ (Finset.univ.filter fun j : Fin C => w j = false).card := by
        rw [← Finset.prod_filter_mul_prod_filter_not (s := Finset.univ) (p := fun j : Fin C => w j = true)]
        have h1 : (∏ j ∈ Finset.univ.filter (fun j : Fin C => w j = true), (if w j then (1 : Nat) else 2)) = 1 :=
          Finset.prod_eq_one fun j hj => by simp [(Finset.mem_filter.mp hj).2]
        have h2 : (∏ j ∈ Finset.univ.filter (fun j : Fin C => w j = false), (if w j then (1 : Nat) else 2)) =
            2 ^ (Finset.univ.filter fun j : Fin C => w j = false).card := by
          trans ∏ _j ∈ Finset.univ.filter (fun j : Fin C => w j = false), (2 : Nat)
          · exact Finset.prod_congr rfl fun j hj => by simp [(Finset.mem_filter.mp hj).2]
          · simp
        rw [h1, one_mul, hneg, h2]
      have hc := Finset.card_filter_add_card_filter_not (s := Finset.univ) (p := fun j : Fin C => w j = true)
      rw [Finset.card_fin, hneg] at hc
      change hammingWeight w + (Finset.univ.filter fun j : Fin C => w j = false).card = C at hc
      rw [hprod]; exact Nat.pow_le_pow_right (by decide) (by omega)
  calc (Finset.univ.filter fun w : Fin C → Bool => hammingWeight w ≤ k).card * 2 ^ (C - k)
      = ∑ _w ∈ Finset.univ.filter (fun w : Fin C → Bool => hammingWeight w ≤ k), 2 ^ (C - k) := by simp
    _ ≤ ∑ w ∈ Finset.univ.filter (fun w : Fin C → Bool => hammingWeight w ≤ k),
          ∏ j : Fin C, (if w j then (1 : Nat) else 2) :=
        Finset.sum_le_sum fun w hw => hitem w (Finset.mem_filter.mp hw).2
    _ ≤ ∑ w : Fin C → Bool, ∏ j : Fin C, (if w j then (1 : Nat) else 2) :=
        Finset.sum_le_univ_sum_of_nonneg fun _ => Nat.zero_le _
    _ = 3 ^ C := sum_pow_three_eq C

/-- **Theorem 12 (Inline `𝔽₂` Gilbert–Varshamov Resilient Map, `[BB19-GV-INLINE]`):**
For every `d ≥ 1`, there exists an explicit linear `(5 * d)`-resilient map
`φ : (Fin (15 * d) → Bool) → (Fin d → Bool)`, proved via `2 * 3^{15} < 2^{25}` and
`GKPV12DenselyRegularAndHash.fact32_transpose_resilient`. -/
theorem theorem12_gv_resilient_code (d : Nat) (hd : 1 ≤ d) :
    ∃ φ : (Fin (15 * d) → Bool) → (Fin d → Bool), IsResilient φ (5 * d) := by
  classical
  let C := 15 * d; let k := 5 * d
  let nonZero := Finset.univ.filter fun x : Fin d → Bool => 1 ≤ hammingWeight x
  let weightLe := Finset.univ.filter fun w : Fin C → Bool => hammingWeight w ≤ k
  let badM : Finset (Fin C → Fin d → Bool) := nonZero.biUnion fun x => weightLe.biUnion fun w =>
    Finset.univ.filter fun M : Fin C → Fin d → Bool => (XORCircuit.ofBipartite M).eval x = w
  have hnz_lt : nonZero.card < 2 ^ d := by
    have hnot : (fun _ : Fin d => false) ∉ nonZero := by simp [nonZero, hammingWeight]
    have hlt_c := Finset.card_lt_card (Finset.ssubset_univ_iff.mpr fun h => hnot (by
      have hmem : (fun _ : Fin d => false) ∈ (Finset.univ : Finset (Fin d → Bool)) := Finset.mem_univ _
      rw [← h] at hmem; exact hmem))
    rwa [Finset.card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin] at hlt_c
  have hbad_le : badM.card ≤ nonZero.card * weightLe.card * (2 ^ (d - 1)) ^ C := calc
    badM.card ≤ ∑ x ∈ nonZero, (weightLe.biUnion fun w =>
        Finset.univ.filter fun M : Fin C → Fin d → Bool => (XORCircuit.ofBipartite M).eval x = w).card :=
      Finset.card_biUnion_le
    _ ≤ ∑ x ∈ nonZero, ∑ _w ∈ weightLe, (2 ^ (d - 1)) ^ C := Finset.sum_le_sum fun x hx =>
        le_trans Finset.card_biUnion_le (Finset.sum_le_sum fun w _ =>
          le_of_eq (matrices_with_codeword_card (Finset.mem_filter.mp hx).2 w))
    _ = nonZero.card * weightLe.card * (2 ^ (d - 1)) ^ C := by simp [Finset.sum_const, smul_eq_mul, mul_assoc]
  have hw_le : weightLe.card * 2 ^ (10 * d) ≤ 3 ^ (15 * d) := by
    simpa [C, k, show 15 * d - 5 * d = 10 * d by omega] using weightLe_card_mul_le C k (by omega)
  have hprod_lt : nonZero.card * weightLe.card < 2 ^ C := by
    have hmul : nonZero.card * weightLe.card * 2 ^ (10 * d) < 2 ^ C * 2 ^ (10 * d) := calc
      nonZero.card * weightLe.card * 2 ^ (10 * d) ≤ nonZero.card * (weightLe.card * 2 ^ (10 * d)) := by rw [mul_assoc]
      _ ≤ nonZero.card * 3 ^ (15 * d) := Nat.mul_le_mul_left _ hw_le
      _ ≤ 2 ^ d * 3 ^ (15 * d) := Nat.mul_le_mul_right _ (Nat.le_of_lt hnz_lt)
      _ < 2 ^ (15 * d) * 2 ^ (10 * d) := by
          rw [show 2 ^ d * 3 ^ (15 * d) = (2 * 3 ^ 15) ^ d by rw [mul_pow, pow_mul],
            show 2 ^ (15 * d) * 2 ^ (10 * d) = (2 ^ 25) ^ d by
              rw [← pow_add, show 15 * d + 10 * d = 25 * d by omega, pow_mul]]
          exact Nat.pow_lt_pow_left (by decide : 2 * 3 ^ 15 < 2 ^ 25) (by omega)
    exact Nat.lt_of_mul_lt_mul_right hmul
  have hbad_lt : badM.card < (Finset.univ : Finset (Fin C → Fin d → Bool)).card := by
    have htot : (Finset.univ : Finset (Fin C → Fin d → Bool)).card = 2 ^ C * (2 ^ (d - 1)) ^ C := by
      rw [Finset.card_univ, Fintype.card_fun, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin, Fintype.card_fin,
        show (2 : Nat) ^ d = 2 * 2 ^ (d - 1) by conv_lhs => rw [show d = d - 1 + 1 by omega, pow_succ'], mul_pow]
    rw [htot]
    exact lt_of_le_of_lt hbad_le (Nat.mul_lt_mul_of_pos_right hprod_lt (Nat.pow_pos (Nat.pow_pos (by decide))))
  obtain ⟨M, _, hM_not⟩ := Finset.exists_mem_notMem_of_card_lt_card hbad_lt
  refine ⟨(XORCircuit.ofBipartite M).transpose.eval, fact32_transpose_resilient (XORCircuit.ofBipartite M)
    (fun x hx => by by_contra hlt; exact hM_not (Finset.mem_biUnion.mpr ⟨x, Finset.mem_filter.mpr
      ⟨Finset.mem_univ _, hx⟩, Finset.mem_biUnion.mpr ⟨_, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩⟩⟩)) (Nat.lt_succ_self k)⟩

private def fiberSet {C d : Nat} (φ : (Fin C → Bool) → (Fin d → Bool))
    (Fix : Finset (Fin C)) (vals : Fin C → Bool) (y : Fin d → Bool) : Finset (Fin C → Bool) :=
  Finset.univ.filter fun u => (∀ j ∈ Fix, u j = vals j) ∧ φ u = y

private theorem resilient_fiber_card {C d k : Nat} {φ : (Fin C → Bool) → (Fin d → Bool)}
    (hres : IsResilient φ k) {Fix : Finset (Fin C)} (hFix : Fix.card ≤ k) (hCd : d + k ≤ C)
    (vals : Fin C → Bool) (y : Fin d → Bool) : (fiberSet φ Fix vals y).card = 2 ^ (C - Fix.card - d) := by
  classical
  have hbij : (fiberSet φ Fix vals y).card = (Finset.univ.filter fun z : {j : Fin C // j ∉ Fix} → Bool =>
      φ (fun j => if hj : j ∈ Fix then vals j else z ⟨j, hj⟩) = y).card := by
    refine Finset.card_bij (fun u _ j => u j.1) (fun u hu => ?_) (fun u₁ hu₁ u₂ hu₂ heq => ?_) (fun z hz => ?_)
    · rw [fiberSet, Finset.mem_filter] at hu; refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      rw [show (fun j => if hj : j ∈ Fix then vals j else u j) = u from
        funext fun j => by split_ifs with hj <;> [exact (hu.2.1 j hj).symm; rfl]]; exact hu.2.2
    · rw [fiberSet, Finset.mem_filter] at hu₁ hu₂
      funext j; by_cases hj : j ∈ Fix; rw [hu₁.2.1 j hj, hu₂.2.1 j hj]; exact congrFun heq ⟨j, hj⟩
    · rw [Finset.mem_filter] at hz; exact ⟨_, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        fun j hj => by simp [hj], hz.2⟩, funext fun ⟨j, hj⟩ => by simp [hj]⟩
  have hr := hres Fix hFix vals y
  rw [← hbij, div_eq_div_iff (by positivity) (by positivity), one_mul] at hr
  have hmul : (fiberSet φ Fix vals y).card * 2 ^ d = 2 ^ (C - Fix.card) := by exact_mod_cast hr
  rw [show 2 ^ (C - Fix.card) = 2 ^ (C - Fix.card - d) * 2 ^ d by rw [← pow_add, Nat.sub_add_cancel (by omega)]] at hmul
  exact Nat.mul_right_cancel (Nat.pow_pos (by decide)) hmul

private theorem fiberSet_nonempty {C d k : Nat} {φ : (Fin C → Bool) → (Fin d → Bool)}
    (hres : IsResilient φ k) {Fix : Finset (Fin C)} (hFix : Fix.card ≤ k) (hCd : d + k ≤ C)
    (vals : Fin C → Bool) (y : Fin d → Bool) : (fiberSet φ Fix vals y).Nonempty := by
  rw [← Finset.card_pos, resilient_fiber_card hres hFix hCd]; exact Nat.pow_pos (by decide)

private theorem finDistUniformFinset_mem {α : Type} (S : Finset α) (hS : S.Nonempty)
    {e : ℝ × α} (he : e ∈ (finDistUniformFinset S hS).entries) : e.2 ∈ S := by
  classical dsimp only [finDistUniformFinset] at he
  obtain ⟨u, hu, heq⟩ := List.mem_map.mp he; rw [← congrArg Prod.snd heq]; exact Finset.mem_toList.mp hu

private theorem fiberSet_split_expect {C d k : Nat} {φ : (Fin C → Bool) → (Fin d → Bool)}
    (hres : IsResilient φ k) {Fix : Finset (Fin C)} (hlt : Fix.card < k) (hCd : d + k ≤ C)
    (vals : Fin C → Bool) {j₀ : Fin C} (hj₀ : j₀ ∉ Fix) (y : Fin d → Bool) (g : (Fin C → Bool) → ℝ) :
    let vF := fun j => if j = j₀ then false else vals j
    let vT := fun j => if j = j₀ then true else vals j
    (finDistUniformFinset (fiberSet φ Fix vals y) (fiberSet_nonempty hres (le_of_lt hlt) hCd vals y)).expect g =
      (1 / 2 : ℝ) * (finDistUniformFinset (fiberSet φ (insert j₀ Fix) vF y)
        (fiberSet_nonempty hres (by rw [Finset.card_insert_of_notMem hj₀]; omega) hCd vF y)).expect g +
      (1 / 2 : ℝ) * (finDistUniformFinset (fiberSet φ (insert j₀ Fix) vT y)
        (fiberSet_nonempty hres (by rw [Finset.card_insert_of_notMem hj₀]; omega) hCd vT y)).expect g := by
  classical
  intro vF vT; rw [finDistUniformFinset_expect, finDistUniformFinset_expect, finDistUniformFinset_expect]
  have hpart_b : ∀ (b : Bool), (fiberSet φ Fix vals y).filter (fun u => u j₀ = b) =
      fiberSet φ (insert j₀ Fix) (fun j => if j = j₀ then b else vals j) y := fun b => by
    ext u; simp only [fiberSet, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
    exact ⟨fun ⟨⟨ha, hφ⟩, hub⟩ => ⟨fun j hj => by
      rcases hj with rfl | hjF
      · simp [hub]
      · simp [show j ≠ j₀ from fun h => hj₀ (h ▸ hjF), ha j hjF], hφ⟩,
      fun ⟨ha, hφ⟩ => ⟨⟨fun j hjF => by simpa [show j ≠ j₀ from fun h => hj₀ (h ▸ hjF)] using ha j (Or.inr hjF),
        hφ⟩, by simpa using ha j₀ (Or.inl rfl)⟩⟩
  have hneg : (fiberSet φ Fix vals y).filter (fun u => ¬ u j₀ = false) =
      (fiberSet φ Fix vals y).filter (fun u => u j₀ = true) := by ext u; cases u j₀ <;> simp
  have hsum : ∑ u ∈ fiberSet φ Fix vals y, g u =
      ∑ u ∈ fiberSet φ (insert j₀ Fix) vF y, g u + ∑ u ∈ fiberSet φ (insert j₀ Fix) vT y, g u := by
    rw [← hpart_b false, ← hpart_b true, ← hneg, Finset.sum_filter_add_sum_filter_not]
  have hc0 := resilient_fiber_card hres (le_of_lt hlt) hCd vals y
  have hcF := resilient_fiber_card hres (by rw [Finset.card_insert_of_notMem hj₀]; omega) hCd vF y
  have hcT := resilient_fiber_card hres (by rw [Finset.card_insert_of_notMem hj₀]; omega) hCd vT y
  rw [Finset.card_insert_of_notMem hj₀] at hcF hcT
  have hc_rel : (fiberSet φ Fix vals y).card = 2 * (fiberSet φ (insert j₀ Fix) vF y).card := by
    rw [hc0, hcF, show C - Fix.card - d = (C - (Fix.card + 1) - d) + 1 by omega, pow_succ']
  have hcF_pos : (0 : ℝ) < ((fiberSet φ (insert j₀ Fix) vF y).card : ℝ) := by rw [hcF]; positivity
  rw [hsum, hc_rel,
    show (fiberSet φ (insert j₀ Fix) vT y).card = (fiberSet φ (insert j₀ Fix) vF y).card by rw [hcT, hcF]]
  push_cast; field_simp [ne_of_gt hcF_pos]

private def finDistBind {α β : Type} (D : FinDist α) (f : α → FinDist β) : FinDist β where
  entries := D.entries.flatMap fun e => (f e.2).entries.map fun e' => (e.1 * e'.1, e'.2)
  nonneg := fun _ he => by
    obtain ⟨e₁, he₁, hm⟩ := List.mem_flatMap.mp he; obtain ⟨e₂, he₂, rfl⟩ := List.mem_map.mp hm
    exact mul_nonneg (D.nonneg e₁ he₁) ((f e₁.2).nonneg e₂ he₂)
  sum_one := by
    have haux : ∀ L : List (ℝ × α),
        ((L.flatMap fun e => (f e.2).entries.map fun e' => (e.1 * e'.1, e'.2)).map Prod.fst).sum =
        (L.map Prod.fst).sum := fun L => by
      induction L with
      | nil => simp
      | cons e _ ih =>
          rw [List.flatMap_cons, List.map_append, List.sum_append, ih, List.map_cons, List.sum_cons, List.map_map]
          have hm : ∀ L₂ : List (ℝ × β), (L₂.map (Prod.fst ∘ fun e' => (e.1 * e'.1, e'.2))).sum =
              e.1 * (L₂.map Prod.fst).sum := fun L₂ => by
            induction L₂ with
            | nil => simp
            | cons _ _ ih₂ => simp only [List.map_cons, Function.comp_apply, List.sum_cons, ih₂, mul_add]
          rw [hm, (f e.2).sum_one, mul_one]
    rw [haux, D.sum_one]

private theorem expect_finDistBind {α β : Type} (D : FinDist α) (f : α → FinDist β) (g : β → ℝ) :
    (finDistBind D f).expect g = D.expect fun a => (f a).expect g := by
  dsimp only [finDistBind, FinDist.expect]
  induction D.entries with
  | nil => simp
  | cons e _ ih =>
      rw [List.flatMap_cons, List.map_append, List.sum_append, ih, List.map_cons, List.sum_cons, List.map_map]; congr 1
      have hm : ∀ L₂ : List (ℝ × β), (L₂.map ((fun e' : ℝ × β => e'.1 * g e'.2) ∘ fun e' => (e.1 * e'.1, e'.2))).sum =
          e.1 * (L₂.map fun e' => e'.1 * g e'.2).sum := fun L₂ => by
        induction L₂ with | nil => simp | cons _ _ ih₂ =>
          simp only [List.map_cons, Function.comp_apply, List.sum_cons, ih₂, mul_add]; ring
      exact hm (f e.2).entries

private theorem finDistPiAux_congr {γ δ : Type} [DecidableEq γ] (D₁ D₂ : γ → FinDist δ) (base : γ → δ) :
    ∀ l : List γ, (∀ q ∈ l, D₁ q = D₂ q) → finDistPiAux l D₁ base = finDistPiAux l D₂ base
  | [], _ => rfl
  | d :: ds, h => by
      dsimp only [finDistPiAux]
      rw [h d List.mem_cons_self, finDistPiAux_congr D₁ D₂ base ds fun q hq => h q (List.mem_cons_of_mem d hq)]

private theorem finDistPiAux_split_at {γ δ : Type} [DecidableEq γ]
    (D : γ → FinDist δ) (base : γ → δ) (p₀ : γ) (g : (γ → δ) → ℝ) :
    ∀ (l : List γ), l.Nodup → p₀ ∈ l →
      (finDistPiAux l D base).expect g =
        (D p₀).expect fun u => (finDistPiAux l (fun q => if q = p₀ then FinDist.pure u else D q) base).expect g
  | [], _, h => False.elim (List.not_mem_nil h)
  | c :: cs, hnd, hp₀ => by
      obtain ⟨hc_not, hcs_nd⟩ := List.nodup_cons.mp hnd
      dsimp only [finDistPiAux]; rw [FinDist.expect_map, FinDist.expect_prod]
      rcases List.mem_cons.mp hp₀ with rfl | hmem
      · have hcl : ∀ u : δ,
            finDistPiAux cs (fun q => if q = p₀ then FinDist.pure u else D q) base = finDistPiAux cs D base :=
          fun u => finDistPiAux_congr _ D base cs fun q hq => by simp [show q ≠ p₀ from fun h => hc_not (h ▸ hq)]
        refine (D p₀).expect_congr fun eu _ => ?_
        rw [hcl eu.2]; dsimp only; rw [FinDist.expect_map, FinDist.expect_prod]
        simp only [↓reduceIte, FinDist.expect_pure]
      · have hne : c ≠ p₀ := fun h => hc_not (h ▸ hmem)
        have h1 : (D c).expect (fun a => (finDistPiAux cs D base).expect fun b => g fun x => if x = c then a else b x) =
            (D c).expect fun a => (D p₀).expect fun u =>
              (finDistPiAux cs (fun q => if q = p₀ then FinDist.pure u else D q) base).expect
                fun b => g fun x => if x = c then a else b x :=
          (D c).expect_congr fun ea _ =>
            finDistPiAux_split_at D base p₀ (fun b => g fun x => if x = c then ea.2 else b x) cs hcs_nd hmem
        rw [h1, finDist_expect_swap]; refine (D p₀).expect_congr fun eu _ => ?_
        rw [FinDist.expect_map, FinDist.expect_prod]
        simp only [hne, ↓reduceIte]

private theorem finDistPi_split_at {γ δ : Type} [Fintype γ] [DecidableEq γ] [Inhabited δ]
    (D : γ → FinDist δ) (p₀ : γ) (g : (γ → δ) → ℝ) :
    (finDistPi D).expect g =
      (D p₀).expect fun u => (finDistPi (fun q => if q = p₀ then FinDist.pure u else D q)).expect g :=
  finDistPiAux_split_at D (fun _ => default) p₀ g (Finset.univ : Finset γ).toList
    (Finset.nodup_toList _) (Finset.mem_toList.mpr (Finset.mem_univ p₀))

private def genSeqDT {Q Ans α β : Type} : QueryDT Q Ans α → (α → QueryDT Q Ans β) → QueryDT Q Ans β
  | .leaf a, cont => cont a
  | .branch q k, cont => .branch q fun a => genSeqDT (k a) cont

private theorem genSeqDT_spec {Q Ans α β : Type} [Fintype Ans] [Nonempty Ans] (x : Q → Ans) :
    ∀ (t : QueryDT Q Ans α) (cont : α → QueryDT Q Ans β),
      (genSeqDT t cont).eval x = (cont (t.eval x)).eval x ∧
      genQueries (genSeqDT t cont) x = genQueries t x + genQueries (cont (t.eval x)) x ∧
      (∀ d₂, (∀ a, genDepth (cont a) ≤ d₂) → genDepth (genSeqDT t cont) ≤ genDepth t + d₂)
  | .leaf a, _ =>
      ⟨rfl, by simp [genSeqDT, genQueries, QueryDT.eval], fun _ h => by simpa [genSeqDT, genDepth] using h a⟩
  | .branch q k, cont => by
      obtain ⟨hev, hq, _⟩ := genSeqDT_spec x (k (x q)) cont
      refine ⟨hev, by dsimp only [genSeqDT, genQueries, QueryDT.eval]; omega, fun d₂ hc => ?_⟩
      dsimp only [genSeqDT, genDepth]
      have hsup : (Finset.univ.sup fun a : Ans => genDepth (genSeqDT (k a) cont)) ≤
          (Finset.univ.sup fun a : Ans => genDepth (k a)) + d₂ :=
        Finset.sup_le fun a _ => Nat.le_trans ((genSeqDT_spec x (k a) cont).2.2 d₂ hc)
          (Nat.add_le_add_right (Finset.le_sup (f := fun b => genDepth (k b)) (Finset.mem_univ a)) d₂)
      omega

private def queryBlockDT {N C : Nat} (p : Fin N) :
    List (Fin C) → (Fin C → Bool) → QueryDT (Fin N × Fin C) Bool (Fin C → Bool)
  | [], acc => .leaf acc
  | b :: bs, acc => .branch (p, b) fun v => queryBlockDT p bs fun k => if k = b then v else acc k

private theorem queryBlockDT_eval {N C : Nat} (p : Fin N) (y : Fin N × Fin C → Bool) :
    ∀ (bs : List (Fin C)) (acc : Fin C → Bool) (k : Fin C),
      (queryBlockDT p bs acc).eval y k = if k ∈ bs then y (p, k) else acc k
  | [], _, _ => by simp [queryBlockDT, QueryDT.eval]
  | b :: bs, acc, k => by
      dsimp only [queryBlockDT, QueryDT.eval]; rw [queryBlockDT_eval p y bs _ k]
      by_cases hk : k = b; subst hk; by_cases hm : k ∈ bs <;> simp [hm]; simp [hk]

private theorem queryBlockDT_depth_le {N C : Nat} (p : Fin N) :
    ∀ (bs : List (Fin C)) (acc : Fin C → Bool), genDepth (queryBlockDT p bs acc) ≤ bs.length
  | [], _ => Nat.le_refl 0
  | b :: bs, acc => by
      dsimp only [queryBlockDT, genDepth, List.length_cons]
      have hsup : (Finset.univ.sup fun v : Bool => genDepth (queryBlockDT p bs fun k => if k = b then v else acc k)) ≤
          bs.length := Finset.sup_le fun _ _ => queryBlockDT_depth_le p bs _
      omega

private def simUpdCached {N C : Nat} (p : Fin N) (j : Fin C) (c : Fin N → Finset (Fin C)) : Fin N → Finset (Fin C) :=
  fun q => if q = p then insert j (c p) else c q

private def simUpdVals {N C : Nat} (p : Fin N) (j : Fin C) (b : Bool)
    (v : Fin N → Fin C → Bool) : Fin N → Fin C → Bool := fun q i => if q = p ∧ i = j then b else v q i

private def simUpdRev {N C : Nat} (p : Fin N) (u : Fin C → Bool)
    (r : Fin N → Option (Fin C → Bool)) : Fin N → Option (Fin C → Bool) := fun q => if q = p then some u else r q

private def simValid {N C : Nat} (k : Nat) (rev : Fin N → Option (Fin C → Bool))
    (cached : Fin N → Finset (Fin C)) (vals : Fin N → Fin C → Bool) : Prop :=
  (∀ p, (cached p).card ≤ k) ∧ (∀ p u, rev p = some u → ∀ j ∈ cached p, u j = vals p j)

private def simCredit {N C : Nat} (rev : Fin N → Option (Fin C → Bool)) (cached : Fin N → Finset (Fin C)) : Nat :=
  ∑ p : Fin N, if (rev p).isSome then 0 else (cached p).card

private theorem simCredit_inc {N C : Nat} (rev : Fin N → Option (Fin C → Bool)) (cached : Fin N → Finset (Fin C))
    {p : Fin N} {j : Fin C} (hrv : rev p = none) (hj : j ∉ cached p) :
    simCredit rev (simUpdCached p j cached) = simCredit rev cached + 1 := by
  dsimp only [simCredit, simUpdCached]
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ p), ← Finset.add_sum_erase _ _ (Finset.mem_univ p)]
  have hrest : ∑ q ∈ Finset.univ.erase p,
        (if (rev q).isSome then 0 else (if q = p then insert j (cached p) else cached q).card) =
      ∑ q ∈ Finset.univ.erase p, (if (rev q).isSome then 0 else (cached q).card) :=
    Finset.sum_congr rfl fun q hq => by simp [(Finset.mem_erase.mp hq).1]
  simp [hrv, Finset.card_insert_of_notMem hj, hrest]; omega

private theorem simCredit_reveal {N C : Nat} (rev : Fin N → Option (Fin C → Bool)) (cached : Fin N → Finset (Fin C))
    {p : Fin N} (u : Fin C → Bool) (hrv : rev p = none) :
    simCredit (simUpdRev p u rev) cached + (cached p).card = simCredit rev cached := by
  dsimp only [simCredit]
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ p), ← Finset.add_sum_erase _ _ (Finset.mem_univ p)]
  have hrest : ∑ q ∈ Finset.univ.erase p, (if (simUpdRev p u rev q).isSome then 0 else (cached q).card) =
      ∑ q ∈ Finset.univ.erase p, (if (rev q).isSome then 0 else (cached q).card) :=
    Finset.sum_congr rfl fun q hq => by simp [simUpdRev, (Finset.mem_erase.mp hq).1]
  rw [hrest]; simp [simUpdRev, hrv]; omega

local instance {Q Ans α : Type} [Inhabited α] : Inhabited (QueryDT Q Ans α) := ⟨.leaf default⟩

private noncomputable def simTree {N C d k : Nat} {α : Type} [Inhabited α]
    (φ : (Fin C → Bool) → (Fin d → Bool)) (hres : IsResilient φ k) (hCd : d + k ≤ C) :
    QueryDT (Fin N × Fin C) Bool α →
    (Fin N → Option (Fin C → Bool)) → (Fin N → Finset (Fin C)) → (Fin N → Fin C → Bool) →
    FinDist (QueryDT (Fin N) (Fin d → Bool) α)
  | .leaf out, _, _, _ => FinDist.pure (.leaf out)
  | .branch (p, j) cont, rev, cached, vals =>
      match rev p with
      | some u => simTree φ hres hCd (cont (u j)) rev cached vals
      | none =>
          if j ∈ cached p then simTree φ hres hCd (cont (vals p j)) rev cached vals
          else if hlt : (cached p).card < k then
            FinDist.mix
              [(1 / 2, simTree φ hres hCd (cont false) rev (simUpdCached p j cached) (simUpdVals p j false vals)),
               (1 / 2, simTree φ hres hCd (cont true) rev (simUpdCached p j cached) (simUpdVals p j true vals))]
              (by intro e he; rcases List.mem_cons.mp he with rfl | h1; norm_num
                  rcases List.mem_cons.mp h1 with rfl | h2; norm_num; cases h2) (by norm_num)
          else if heq : (cached p).card = k then
            let D_branch : (Fin d → Bool) → FinDist (QueryDT (Fin N) (Fin d → Bool) α) := fun yp =>
              finDistBind (finDistUniformFinset (fiberSet φ (cached p) (vals p) yp)
                  (fiberSet_nonempty hres (le_of_eq heq) hCd (vals p) yp))
                fun u => simTree φ hres hCd (cont (u j)) (simUpdRev p u rev) cached vals
            (finDistPi D_branch).map fun f_trees => .branch p f_trees
          else FinDist.pure (QueryDT.leaf (default : α))

private theorem simTree_depth_le {N C d k : Nat} {α : Type} [Inhabited α]
    (φ : (Fin C → Bool) → (Fin d → Bool)) (hres : IsResilient φ k) (hCd : d + k ≤ C) :
    ∀ (t : QueryDT (Fin N × Fin C) Bool α)
      (rev : Fin N → Option (Fin C → Bool)) (cached : Fin N → Finset (Fin C)) (vals : Fin N → Fin C → Bool),
      (∀ p, (cached p).card ≤ k) →
      ∀ e ∈ (simTree φ hres hCd t rev cached vals).entries,
        (k + 1) * genDepth e.2 ≤ simCredit rev cached + genDepth t
  | .leaf out, _, _, _, _, e, he => by
      simp only [simTree, FinDist.pure, List.mem_singleton] at he; rw [he]; simp [genDepth]
  | .branch (p, j) cont, rev, cached, vals, hcap, e, he => by
      rw [simTree] at he
      have hsub_d : ∀ b : Bool, genDepth (cont b) + 1 ≤ genDepth (.branch (p, j) cont) := fun b => by
        dsimp only [genDepth]
        exact Nat.add_le_add_right (Finset.le_sup (f := fun a : Bool => genDepth (cont a)) (Finset.mem_univ b)) 1
      cases hrv : rev p with
      | some u =>
          rw [hrv] at he
          have := simTree_depth_le φ hres hCd (cont (u j)) rev cached vals hcap e he
          have := hsub_d (u j); omega
      | none =>
          rw [hrv] at he; dsimp only at he
          by_cases hmem : j ∈ cached p
          · simp only [hmem, ↓reduceIte] at he
            have hs := simTree_depth_le φ hres hCd (cont (vals p j)) rev cached vals hcap e he
            have hd := hsub_d (vals p j); omega
          · simp only [hmem, ↓reduceIte] at he
            by_cases hlt : (cached p).card < k
            · simp only [hlt, ↓reduceDIte] at he; dsimp only [FinDist.mix] at he
              rcases List.mem_flatMap.mp he with ⟨w, hw, hm⟩; obtain ⟨e', he', rfl⟩ := List.mem_map.mp hm
              have hcap' : ∀ q, (simUpdCached p j cached q).card ≤ k := fun q => by
                by_cases hqp : q = p <;> simp [simUpdCached, hqp, Finset.card_insert_of_notMem hmem, hcap q]; omega
              have hcred := simCredit_inc rev cached hrv hmem
              rcases List.mem_cons.mp hw with rfl | h1
              · have hs := simTree_depth_le φ hres hCd (cont false) rev _ _ hcap' e' he'
                have hd := hsub_d false; rw [hcred] at hs; dsimp only at *; omega
              · rcases List.mem_cons.mp h1 with rfl | h2
                · have hs := simTree_depth_le φ hres hCd (cont true) rev _ _ hcap' e' he'
                  have hd := hsub_d true; rw [hcred] at hs; dsimp only at *; omega
                · cases h2
            · have heq : (cached p).card = k := by have := hcap p; omega
              simp only [hlt, ↓reduceDIte] at he; simp only [heq, ↓reduceDIte] at he
              dsimp only [FinDist.map] at he; obtain ⟨⟨w, f_trees⟩, hf_mem, rfl⟩ := List.mem_map.mp he
              have hsup : ∀ yp : Fin d → Bool, (k + 1) * genDepth (f_trees yp) ≤
                  simCredit rev cached + genDepth (.branch (p, j) cont) - (k + 1) := fun yp => by
                obtain ⟨_, hwt⟩ := finDistPi_mem_support _ (w, f_trees) hf_mem yp
                dsimp only [finDistBind] at hwt; rcases List.mem_flatMap.mp hwt with ⟨eu, _, hm⟩
                obtain ⟨et, het, heq_et⟩ := List.mem_map.mp hm
                have het2 : et.2 = f_trees yp := (Prod.mk.inj heq_et).2
                rw [← het2]
                have hs := simTree_depth_le φ hres hCd (cont (eu.2 j)) (simUpdRev p eu.2 rev) cached vals hcap et het
                have hr := simCredit_reveal rev cached eu.2 hrv; have hd := hsub_d (eu.2 j); omega
              obtain ⟨yp₀, _, hyp₀⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty
                (fun yp : Fin d → Bool => genDepth (f_trees yp))
              have hmax := hsup yp₀; rw [← hyp₀] at hmax
              have hge : k + 1 ≤ simCredit rev cached + genDepth (.branch (p, j) cont) := by
                have hr := simCredit_reveal rev cached (fun _ => false) hrv; have hd := hsub_d false; omega
              calc (k + 1) * genDepth (QueryDT.branch p f_trees)
                  = (k + 1) * (Finset.univ.sup fun yp => genDepth (f_trees yp)) + (k + 1) := by
                    dsimp only [genDepth]; ring
                _ ≤ (simCredit rev cached + genDepth (.branch (p, j) cont) - (k + 1)) + (k + 1) :=
                    Nat.add_le_add_right hmax _
                _ = simCredit rev cached + genDepth (.branch (p, j) cont) := Nat.sub_add_cancel hge

private noncomputable def fiberEntry {C : Nat}
    (S : Finset (Fin C → Bool)) (hS : S.Nonempty) (r : Option (Fin C → Bool)) :
    FinDist (Fin C → Bool) :=
  r.elim (finDistUniformFinset S hS) FinDist.pure

private noncomputable def fiberDist {N C d k : Nat}
    (φ : (Fin C → Bool) → (Fin d → Bool)) (hres : IsResilient φ k) (hCd : d + k ≤ C)
    (y : Fin N → Fin d → Bool) (rev : Fin N → Option (Fin C → Bool)) (cached : Fin N → Finset (Fin C))
    (vals : Fin N → Fin C → Bool) (hcap : ∀ p, (cached p).card ≤ k) : FinDist (Fin N → Fin C → Bool) :=
  finDistPi fun p => fiberEntry (fiberSet φ (cached p) (vals p) (y p))
    (fiberSet_nonempty hres (hcap p) hCd (vals p) (y p)) (rev p)

private theorem finDistUniformFinset_congr {α : Type} {S₁ S₂ : Finset α} (hS : S₁ = S₂)
    {h1 : S₁.Nonempty} {h2 : S₂.Nonempty} : finDistUniformFinset S₁ h1 = finDistUniformFinset S₂ h2 := by
  subst hS; rfl

private theorem fiberDist_mem_support {N C d k : Nat}
    {φ : (Fin C → Bool) → (Fin d → Bool)} {hres : IsResilient φ k} {hCd : d + k ≤ C}
    {y : Fin N → Fin d → Bool} {rev : Fin N → Option (Fin C → Bool)} {cached : Fin N → Finset (Fin C)}
    {vals : Fin N → Fin C → Bool} {hcap : ∀ p, (cached p).card ≤ k}
    {ex : ℝ × (Fin N → Fin C → Bool)} (hex : ex ∈ (fiberDist φ hres hCd y rev cached vals hcap).entries)
    (p : Fin N) : ∃ w, (w, ex.2 p) ∈ (fiberEntry (fiberSet φ (cached p) (vals p) (y p))
      (fiberSet_nonempty hres (hcap p) hCd (vals p) (y p)) (rev p)).entries :=
  finDistPi_mem_support _ ex hex p

private theorem fiberDist_step_split {N C d k : Nat}
    (φ : (Fin C → Bool) → (Fin d → Bool)) (hres : IsResilient φ k) (hCd : d + k ≤ C)
    (y : Fin N → Fin d → Bool) (rev : Fin N → Option (Fin C → Bool)) (cached : Fin N → Finset (Fin C))
    (vals : Fin N → Fin C → Bool) (hcap : ∀ q, (cached q).card ≤ k) {p : Fin N} {j : Fin C}
    (hrv : rev p = none) (hj : j ∉ cached p) (hlt : (cached p).card < k)
    (hcap' : ∀ q, (simUpdCached p j cached q).card ≤ k) (g : (Fin N → Fin C → Bool) → ℝ) :
    (fiberDist φ hres hCd y rev cached vals hcap).expect g =
      (1 / 2 : ℝ) * (fiberDist φ hres hCd y rev (simUpdCached p j cached) (simUpdVals p j false vals) hcap').expect g +
      (1 / 2 : ℝ) *
        (fiberDist φ hres hCd y rev (simUpdCached p j cached) (simUpdVals p j true vals) hcap').expect g := by
  dsimp only [fiberDist]; rw [finDistPi_split_at _ p g]; simp only [fiberEntry, hrv, Option.elim_none]
  rw [fiberSet_split_expect hres hlt hCd (vals p) hj (y p) _]
  have hbranch : ∀ b : Bool,
      (finDistUniformFinset (fiberSet φ (insert j (cached p)) (fun j_1 => if j_1 = j then b else vals p j_1) (y p))
        (fiberSet_nonempty hres (by rw [Finset.card_insert_of_notMem hj]; omega) hCd _ (y p))).expect
          (fun u => (finDistPi fun q => if q = p then FinDist.pure u else fiberEntry
            (fiberSet φ (cached q) (vals q) (y q))
            (fiberSet_nonempty hres (hcap q) hCd (vals q) (y q)) (rev q)).expect g) =
      (finDistPi fun q => fiberEntry (fiberSet φ (simUpdCached p j cached q) (simUpdVals p j b vals q) (y q))
        (fiberSet_nonempty hres (hcap' q) hCd _ (y q)) (rev q)).expect g := fun b => by
    rw [finDistPi_split_at _ p g]
    have hs : fiberSet φ (insert j (cached p)) (fun j_1 => if j_1 = j then b else vals p j_1) (y p) =
        fiberSet φ (simUpdCached p j cached p) (simUpdVals p j b vals p) (y p) := Finset.ext fun u => by
      simp only [fiberSet, simUpdCached, simUpdVals, ↓reduceIte, Finset.mem_filter, Finset.mem_univ, true_and,
        Finset.mem_insert]
    have hfib_p : fiberEntry (fiberSet φ (simUpdCached p j cached p) (simUpdVals p j b vals p) (y p))
          (fiberSet_nonempty hres (hcap' p) hCd (simUpdVals p j b vals p) (y p)) (rev p) =
        finDistUniformFinset (fiberSet φ (simUpdCached p j cached p) (simUpdVals p j b vals p) (y p))
          (fiberSet_nonempty hres (hcap' p) hCd (simUpdVals p j b vals p) (y p)) := by
      simp only [fiberEntry, hrv, Option.elim_none]
    have hD : ∀ u : Fin C → Bool,
        (finDistPi fun q => if q = p then FinDist.pure u else fiberEntry
          (fiberSet φ (cached q) (vals q) (y q))
          (fiberSet_nonempty hres (hcap q) hCd (vals q) (y q)) (rev q)) =
        finDistPi fun q => if q = p then FinDist.pure u else fiberEntry
          (fiberSet φ (simUpdCached p j cached q) (simUpdVals p j b vals q) (y q))
          (fiberSet_nonempty hres (hcap' q) hCd _ (y q)) (rev q) := fun u =>
      congrArg finDistPi (funext fun q => by
        by_cases hqp : q = p
        · simp [hqp]
        · have hc : simUpdCached p j cached q = cached q := by simp [simUpdCached, hqp]
          have hv : simUpdVals p j b vals q = vals q := funext fun i => by simp [simUpdVals, hqp]
          have hs_q : fiberSet φ (cached q) (vals q) (y q) =
              fiberSet φ (simUpdCached p j cached q) (simUpdVals p j b vals q) (y q) := by rw [hc, hv]
          simp only [hqp, ↓reduceIte, fiberEntry]
          cases rev q with
          | none => simp only [Option.elim_none]; exact finDistUniformFinset_congr hs_q
          | some _ => rfl)
    rw [hfib_p]
    exact congrArg₂ FinDist.expect (finDistUniformFinset_congr hs)
      (funext fun u => congrArg (fun D => FinDist.expect D g) (hD u))
  dsimp only [fiberEntry] at hbranch; rw [hbranch false, hbranch true]

private theorem fiberDist_reveal_split {N C d k : Nat}
    (φ : (Fin C → Bool) → (Fin d → Bool)) (hres : IsResilient φ k) (hCd : d + k ≤ C)
    (y : Fin N → Fin d → Bool) (rev : Fin N → Option (Fin C → Bool)) (cached : Fin N → Finset (Fin C))
    (vals : Fin N → Fin C → Bool) (hcap : ∀ q, (cached q).card ≤ k) {p : Fin N} (hrv : rev p = none)
    (g : (Fin N → Fin C → Bool) → ℝ) :
    (fiberDist φ hres hCd y rev cached vals hcap).expect g =
      (finDistUniformFinset (fiberSet φ (cached p) (vals p) (y p))
        (fiberSet_nonempty hres (hcap p) hCd (vals p) (y p))).expect fun u =>
        (fiberDist φ hres hCd y (simUpdRev p u rev) cached vals hcap).expect g := by
  dsimp only [fiberDist]; rw [finDistPi_split_at _ p g]; simp only [fiberEntry, hrv, Option.elim_none]
  refine (finDistUniformFinset _ _).expect_congr fun eu _ => ?_
  rw [finDistPi_split_at _ p g]; simp only [↓reduceIte, FinDist.expect_pure]
  exact congrArg (fun D => FinDist.expect D g) (congrArg finDistPi (funext fun q => by
    by_cases hqp : q = p <;> simp [hqp, simUpdRev]))

private theorem fiberDist_mem_phi {N C d k : Nat}
    {φ : (Fin C → Bool) → (Fin d → Bool)} {hres : IsResilient φ k} {hCd : d + k ≤ C}
    {y : Fin N → Fin d → Bool} {ex : ℝ × (Fin N → Fin C → Bool)}
    (hex : ex ∈ (fiberDist φ hres hCd y (fun _ => none) (fun _ => ∅) (fun _ _ => false)
      (fun _ => Nat.zero_le k)).entries) (p : Fin N) : φ (ex.2 p) = y p := by
  obtain ⟨_, hw⟩ := fiberDist_mem_support hex p
  dsimp only [fiberEntry, Option.elim_none] at hw
  exact (Finset.mem_filter.mp (finDistUniformFinset_mem _ _ hw)).2.2

private theorem simTree_eval_and_avg {N C d k : Nat} {α : Type} [DecidableEq α] [Inhabited α]
    (φ : (Fin C → Bool) → (Fin d → Bool)) (hres : IsResilient φ k) (hCd : d + k ≤ C) (y : Fin N → Fin d → Bool) :
    ∀ (t : QueryDT (Fin N × Fin C) Bool α)
      (rev : Fin N → Option (Fin C → Bool)) (cached : Fin N → Finset (Fin C)) (vals : Fin N → Fin C → Bool)
      (hvalid : simValid k rev cached vals),
      (∀ o : α,
        (simTree φ hres hCd t rev cached vals).expect (fun t' => if t'.eval y = o then 0 else 1) =
          (fiberDist φ hres hCd y rev cached vals hvalid.1).expect
            (fun x => if t.eval (Function.uncurry x) = o then 0 else 1)) ∧
      ((k + 1 : ℝ) * (simTree φ hres hCd t rev cached vals).expect (fun t' => (genQueries t' y : ℝ)) ≤
        (simCredit rev cached : ℝ) +
          (fiberDist φ hres hCd y rev cached vals hvalid.1).expect
            (fun x => (genQueries t (Function.uncurry x) : ℝ)))
  | .leaf out, rev, cached, vals, hvalid => ⟨fun o => by
      simp only [simTree, FinDist.expect_pure, QueryDT.eval]
      exact ((fiberDist φ hres hCd y rev cached vals hvalid.1).expect_const _).symm, by
      dsimp only [simTree]; rw [FinDist.expect_pure]; simp only [genQueries, Nat.cast_zero, mul_zero]
      rw [(fiberDist φ hres hCd y rev cached vals hvalid.1).expect_const]
      exact add_nonneg (Nat.cast_nonneg _) le_rfl⟩
  | .branch (p, j) cont, rev, cached, vals, hvalid => by
      cases hrv : rev p with
      | some u =>
          rw [simTree, hrv]
          have hih := simTree_eval_and_avg φ hres hCd y (cont (u j)) rev cached vals hvalid
          have hsupp : ∀ ex ∈ (fiberDist φ hres hCd y rev cached vals hvalid.1).entries, ex.2 p = u := fun ex hex => by
            obtain ⟨_, hw⟩ := fiberDist_mem_support hex p
            dsimp only [fiberEntry] at hw; rw [hrv] at hw
            exact List.mem_singleton.mp hw |> congrArg Prod.snd
          have hq_le : (fiberDist φ hres hCd y rev cached vals hvalid.1).expect
                (fun x => (genQueries (cont (u j)) (Function.uncurry x) : ℝ)) ≤
              (fiberDist φ hres hCd y rev cached vals hvalid.1).expect
                (fun x => (genQueries (.branch (p, j) cont) (Function.uncurry x) : ℝ)) :=
            FinDist.expect_le_expect _ fun ex hex => by
              dsimp only [genQueries, Function.uncurry]; rw [hsupp ex hex]; push_cast; linarith
          refine ⟨fun o => ?_, by linarith [hih.2, hq_le]⟩
          rw [hih.1 o]; exact FinDist.expect_congr _ fun ex hex => by
            dsimp only [QueryDT.eval, Function.uncurry]; simp [hsupp ex hex]
      | none =>
          rw [simTree, hrv]; dsimp only
          by_cases hmem : j ∈ cached p
          · simp only [hmem, ↓reduceIte]
            have hih := simTree_eval_and_avg φ hres hCd y (cont (vals p j)) rev cached vals hvalid
            have hsupp : ∀ ex ∈ (fiberDist φ hres hCd y rev cached vals hvalid.1).entries,
                ex.2 p j = vals p j := fun ex hex => by
              obtain ⟨_, hw⟩ := fiberDist_mem_support hex p
              dsimp only [fiberEntry] at hw; rw [hrv, Option.elim_none] at hw
              exact (Finset.mem_filter.mp (finDistUniformFinset_mem _ _ hw)).2.1 j hmem
            have hq_le : (fiberDist φ hres hCd y rev cached vals hvalid.1).expect
                  (fun x => (genQueries (cont (vals p j)) (Function.uncurry x) : ℝ)) ≤
                (fiberDist φ hres hCd y rev cached vals hvalid.1).expect
                  (fun x => (genQueries (.branch (p, j) cont) (Function.uncurry x) : ℝ)) :=
              FinDist.expect_le_expect _ fun ex hex => by
                dsimp only [genQueries, Function.uncurry]; rw [hsupp ex hex]; push_cast; linarith
            refine ⟨fun o => ?_, by linarith [hih.2, hq_le]⟩
            rw [hih.1 o]; exact FinDist.expect_congr _ fun ex hex => by
              dsimp only [QueryDT.eval, Function.uncurry]; simp [hsupp ex hex]
          · simp only [hmem, ↓reduceIte]
            by_cases hlt : (cached p).card < k
            · simp only [hlt, ↓reduceDIte]
              let cF := simUpdCached p j cached
              let vF := simUpdVals p j false vals; let vT := simUpdVals p j true vals
              have hvalFT : ∀ b : Bool, simValid k rev cF (simUpdVals p j b vals) := fun b =>
                ⟨fun q => by
                  by_cases hqp : q = p <;> simp [cF, simUpdCached, hqp, Finset.card_insert_of_notMem hmem, hvalid.1 q]
                  omega,
                 fun q u hqu i hi => by
                  by_cases hqp : q = p
                  · subst hqp; rw [hrv] at hqu; cases hqu
                  · simp [cF, simUpdCached, simUpdVals, hqp] at hi ⊢; exact hvalid.2 q u hqu i hi⟩
              have hihF := simTree_eval_and_avg φ hres hCd y (cont false) rev cF vF (hvalFT false)
              have hihT := simTree_eval_and_avg φ hres hCd y (cont true) rev cF vT (hvalFT true)
              have hxB : ∀ (b : Bool) (ex), ex ∈ (fiberDist φ hres hCd y rev cF (simUpdVals p j b vals)
                  (hvalFT b).1).entries → ex.2 p j = b := fun b ex hex => by
                obtain ⟨_, hw⟩ := fiberDist_mem_support hex p; dsimp only [fiberEntry] at hw
                rw [hrv, Option.elim_none] at hw
                simpa [simUpdVals] using (Finset.mem_filter.mp (finDistUniformFinset_mem _ _ hw)).2.1 j
                  (by simp [cF, simUpdCached])
              have hsplit := fiberDist_step_split φ hres hCd y rev cached vals hvalid.1 hrv hmem hlt (hvalFT false).1
              refine ⟨fun o => ?_, ?_⟩
              · rw [FinDist.expect_mix]; simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
                rw [hihF.1 o, hihT.1 o, hsplit]
                congr 1 <;> congr 1 <;> refine FinDist.expect_congr _ fun ex hex => ?_
                · dsimp only [QueryDT.eval, Function.uncurry]; simp [hxB false ex hex]
                · dsimp only [QueryDT.eval, Function.uncurry]; simp [hxB true ex hex]
              · rw [FinDist.expect_mix]; simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
                have hcred := simCredit_inc rev cached hrv hmem
                have hbF := hihF.2; have hbT := hihT.2; rw [hcred] at hbF hbT; push_cast at hbF hbT
                have hqB : ∀ b : Bool, (fiberDist φ hres hCd y rev cF (simUpdVals p j b vals) (hvalFT b).1).expect
                      (fun x => (genQueries (cont b) (Function.uncurry x) : ℝ)) + 1 =
                    (fiberDist φ hres hCd y rev cF (simUpdVals p j b vals) (hvalFT b).1).expect
                      (fun x => (genQueries (.branch (p, j) cont) (Function.uncurry x) : ℝ)) := fun b => by
                  rw [← (fiberDist φ hres hCd y rev cF _ (hvalFT b).1).expect_const 1, ← finDist_expect_add]
                  exact FinDist.expect_congr _ fun ex hex => by
                    dsimp only [genQueries, Function.uncurry]; rw [hxB b ex hex]; push_cast; ring
                rw [hsplit, ← hqB false, ← hqB true]; linarith
            · have heq : (cached p).card = k := by have := hvalid.1 p; omega
              simp only [hlt, ↓reduceDIte]; simp only [heq, ↓reduceDIte]
              let S := fiberSet φ (cached p) (vals p) (y p)
              have hS : S.Nonempty := fiberSet_nonempty hres (le_of_eq heq) hCd (vals p) (y p)
              let D_branch : (Fin d → Bool) → FinDist (QueryDT (Fin N) (Fin d → Bool) α) := fun yp =>
                finDistBind (finDistUniformFinset (fiberSet φ (cached p) (vals p) yp)
                    (fiberSet_nonempty hres (le_of_eq heq) hCd (vals p) yp))
                  fun u => simTree φ hres hCd (cont (u j)) (simUpdRev p u rev) cached vals
              have hv_u : ∀ u ∈ S, simValid k (simUpdRev p u rev) cached vals := fun u hu =>
                ⟨hvalid.1, fun q u' hqu i hi => by
                  by_cases hqp : q = p
                  · subst hqp; simp only [simUpdRev, ↓reduceIte, Option.some.injEq] at hqu; subst hqu
                    exact (Finset.mem_filter.mp hu).2.1 i hi
                  · simp only [simUpdRev, hqp, ↓reduceIte] at hqu; exact hvalid.2 q u' hqu i hi⟩
              have hsupp_u : ∀ u ∈ S, ∀ ex ∈ (fiberDist φ hres hCd y (simUpdRev p u rev) cached vals
                  hvalid.1).entries, ex.2 p = u := fun u _ ex hex => by
                obtain ⟨_, hw⟩ := fiberDist_mem_support hex p
                dsimp only [fiberEntry, simUpdRev] at hw; simp only [↓reduceIte] at hw
                exact List.mem_singleton.mp hw |> congrArg Prod.snd
              have hfib_split := fiberDist_reveal_split φ hres hCd y rev cached vals hvalid.1 hrv
              refine ⟨fun o => ?_, ?_⟩
              · have hev : (fun f_trees : (Fin d → Bool) → QueryDT (Fin N) (Fin d → Bool) α =>
                      if (QueryDT.branch p f_trees).eval y = o then (0 : ℝ) else 1) =
                    fun f_trees => if (f_trees (y p)).eval y = o then (0 : ℝ) else 1 := rfl
                rw [FinDist.expect_map, hev,
                  finDistPi_expect_apply D_branch (y p) (fun t' => if t'.eval y = o then 0 else 1),
                  expect_finDistBind, hfib_split]
                refine (finDistUniformFinset S hS).expect_congr fun eu heu => ?_
                have hmem_u : eu.2 ∈ S := finDistUniformFinset_mem S hS heu
                rw [(simTree_eval_and_avg φ hres hCd y (cont (eu.2 j)) (simUpdRev p eu.2 rev) cached vals
                  (hv_u eu.2 hmem_u)).1 o]
                exact FinDist.expect_congr _ fun ex hex => by
                  dsimp only [QueryDT.eval, Function.uncurry]; simp [hsupp_u eu.2 hmem_u ex hex]
              · rw [FinDist.expect_map]
                have hq_rew : (finDistPi D_branch).expect (fun f_trees =>
                      (genQueries (QueryDT.branch p f_trees) y : ℝ)) =
                    (1 : ℝ) + (D_branch (y p)).expect (fun t' => (genQueries t' y : ℝ)) := by
                  have h1 : (fun f_trees : (Fin d → Bool) → QueryDT (Fin N) (Fin d → Bool) α =>
                        (genQueries (.branch p f_trees) y : ℝ)) =
                      fun f_trees => (1 : ℝ) + (genQueries (f_trees (y p)) y : ℝ) :=
                    funext fun _ => by dsimp only [genQueries]; push_cast; ring
                  rw [h1, finDist_expect_add, (finDistPi D_branch).expect_const,
                    finDistPi_expect_apply D_branch (y p) (fun t' => (genQueries t' y : ℝ))]
                rw [hq_rew, expect_finDistBind, mul_add, mul_one, ← FinDist.expect_const_mul]
                have hle_u : ((finDistUniformFinset S hS).expect fun u =>
                      (k + 1 : ℝ) * (simTree φ hres hCd (cont (u j)) (simUpdRev p u rev) cached vals).expect
                        (fun t' => (genQueries t' y : ℝ))) ≤
                    (finDistUniformFinset S hS).expect fun u =>
                      (simCredit rev cached : ℝ) - (k + 1 : ℝ) +
                        (fiberDist φ hres hCd y (simUpdRev p u rev) cached vals hvalid.1).expect
                          (fun x => (genQueries (.branch (p, j) cont) (Function.uncurry x) : ℝ)) := by
                  refine FinDist.expect_le_expect _ fun eu heu => ?_
                  have hmem_u := finDistUniformFinset_mem S hS heu
                  have hih := (simTree_eval_and_avg φ hres hCd y (cont (eu.2 j)) (simUpdRev p eu.2 rev)
                    cached vals (hv_u eu.2 hmem_u)).2
                  have hcred := simCredit_reveal rev cached eu.2 hrv; rw [heq] at hcred
                  have hcred_r : (simCredit (simUpdRev p eu.2 rev) cached : ℝ) + k = simCredit rev cached := by
                    exact_mod_cast hcred
                  have hq1 : (fiberDist φ hres hCd y (simUpdRev p eu.2 rev) cached vals hvalid.1).expect
                        (fun x => (genQueries (cont (eu.2 j)) (Function.uncurry x) : ℝ)) + 1 =
                      (fiberDist φ hres hCd y (simUpdRev p eu.2 rev) cached vals hvalid.1).expect
                        (fun x => (genQueries (.branch (p, j) cont) (Function.uncurry x) : ℝ)) := by
                    rw [← (fiberDist φ hres hCd y (simUpdRev p eu.2 rev) cached vals hvalid.1).expect_const 1,
                      ← finDist_expect_add]
                    exact FinDist.expect_congr _ fun ex hex => by
                      dsimp only [genQueries, Function.uncurry]; rw [hsupp_u eu.2 hmem_u ex hex]; push_cast; ring
                  linarith
                rw [finDist_expect_add, (finDistUniformFinset S hS).expect_const, ← hfib_split] at hle_u; linarith

private def liftBlock {N C d : Nat} {α : Type} (φ : (Fin C → Bool) → (Fin d → Bool)) :
    QueryDT (Fin N) (Fin d → Bool) α → QueryDT (Fin N × Fin C) Bool α
  | .leaf a => .leaf a
  | .branch p cont => genSeqDT (queryBlockDT p (List.finRange C) (fun _ => false)) fun blk =>
      liftBlock φ (cont (φ blk))

/-- **Lemma 13 (Resilient Composition Lifting — Upper & Lower Bounds, Worst-Case & Average-Case):**
For any `φ : (Fin C → Bool) → (Fin d → Bool)` with `IsResilient φ k` (`d + k ≤ C`):
1. `HasGenRandDepth f ε q → HasGenRandDepth (f ∘ φ^N) ε (C * q)`.
2. `HasGenRandDepth (f ∘ φ^N) ε q → HasGenRandDepth f ε (q / (k + 1))`.
3. `HasGenAvgRandQueries (f ∘ φ^N) ε q → HasGenAvgRandQueries f ε (q / (k + 1))`. -/
theorem lemma13_resilient_comp_ub {N C d : Nat} {α : Type}
    (φ : (Fin C → Bool) → (Fin d → Bool)) (f : (Fin N → Fin d → Bool) → Option α) {ε : ℝ} {q : Nat}
    (h : HasGenRandDepth f ε q) :
    HasGenRandDepth (fun x : Fin N × Fin C → Bool => f fun p => φ fun j => x (p, j)) ε (C * q) := by
  obtain ⟨T, hdep, herr⟩ := h
  have hlift_spec : ∀ (t : QueryDT (Fin N) (Fin d → Bool) α) (x : Fin N × Fin C → Bool),
      (liftBlock φ t).eval x = t.eval (fun p => φ fun j => x (p, j)) ∧
      genDepth (liftBlock φ t) ≤ C * genDepth t := by
    intro t x; induction t with
    | leaf a => exact ⟨rfl, by simp [liftBlock, genDepth]⟩
    | branch p cont ih =>
        dsimp only [liftBlock]
        have hq := genSeqDT_spec x (queryBlockDT p (List.finRange C) (fun _ => false))
          (fun blk => liftBlock φ (cont (φ blk)))
        have hblk : (queryBlockDT p (List.finRange C) (fun _ => false)).eval x = fun j => x (p, j) :=
          funext fun j => by rw [queryBlockDT_eval]; simp [List.mem_finRange]
        rw [hq.1, hblk]
        have hqb := queryBlockDT_depth_le p (List.finRange C) (fun _ => false); rw [List.length_finRange] at hqb
        have h1 := hq.2.2 _ fun blk => Nat.le_trans (ih (φ blk)).2
          (Nat.mul_le_mul_left C (Finset.le_sup (f := fun y => genDepth (cont y)) (Finset.mem_univ (φ blk))))
        refine ⟨(ih _).1, ?_⟩; dsimp only [genDepth]; rw [Nat.mul_add, Nat.mul_one]; omega
  refine ⟨T.map (liftBlock φ), GenRandDT.depth_le_of_all _ _ fun e he => ?_, fun x v hx => ?_⟩
  · obtain ⟨e₀, he₀, rfl⟩ := List.mem_map.mp he
    exact Nat.le_trans (hlift_spec e₀.2 (fun _ => false)).2
      (Nat.mul_le_mul_left C (Nat.le_trans (T.genDepth_le_depth e₀ he₀) hdep))
  · dsimp only [GenRandDT.errAt]; rw [FinDist.expect_map]
    refine le_trans (le_of_eq ?_) (herr _ v hx)
    refine T.expect_congr fun e _ => ?_; rw [(hlift_spec e.2 x).1]

private theorem lemma13_lb_err {N C d k : Nat} {α : Type} [Inhabited α]
    (φ : (Fin C → Bool) → (Fin d → Bool)) (hres : IsResilient φ k) (hCd : d + k ≤ C)
    (f : (Fin N → Fin d → Bool) → Option α) {ε : ℝ}
    (T : GenRandDT (Fin N × Fin C) Bool α)
    (herr : ∀ x v, f (fun p => φ fun j => x (p, j)) = some v → T.errAt x v ≤ ε) :
    let T' : GenRandDT (Fin N) (Fin d → Bool) α :=
      finDistBind T fun t => simTree φ hres hCd t (fun _ => none) (fun _ => ∅) (fun _ _ => false)
    ∀ y v, f y = some v → T'.errAt y v ≤ ε := by
  classical
  let _ := Classical.decEq α
  intro T' y v hy
  have hval0 : simValid k (fun _ : Fin N => (none : Option (Fin C → Bool))) (fun _ => ∅)
      (fun _ _ => false) := ⟨fun _ => Nat.zero_le k, fun _ _ h => by cases h⟩
  dsimp only [GenRandDT.errAt, T']; rw [expect_finDistBind]
  have hrew : (T.expect fun t => (simTree φ hres hCd t (fun _ => none) (fun _ => ∅)
        (fun _ _ => false)).expect fun t' => if t'.eval y = v then (0 : ℝ) else 1) =
      (fiberDist φ hres hCd y (fun _ => none) (fun _ => ∅) (fun _ _ => false) hval0.1).expect
        fun x => T.errAt (Function.uncurry x) v := by
    calc (T.expect fun t => (simTree φ hres hCd t (fun _ => none) (fun _ => ∅)
            (fun _ _ => false)).expect fun t' => if t'.eval y = v then (0 : ℝ) else 1)
        = T.expect fun t => (fiberDist φ hres hCd y (fun _ => none) (fun _ => ∅)
            (fun _ _ => false) hval0.1).expect fun x => if t.eval (Function.uncurry x) = v then 0 else 1 :=
          T.expect_congr fun et _ => (simTree_eval_and_avg φ hres hCd y et.2 (fun _ => none) (fun _ => ∅)
            (fun _ _ => false) hval0).1 v
      _ = _ := finDist_expect_swap T _ _
  rw [hrew, ← (fiberDist φ hres hCd y (fun _ => none) (fun _ => ∅) (fun _ _ => false) hval0.1).expect_const ε]
  refine FinDist.expect_le_expect _ fun ex hex => herr (Function.uncurry ex.2) v ?_
  have hphi : (fun p : Fin N => φ fun j => Function.uncurry ex.2 (p, j)) = y := funext (fiberDist_mem_phi hex)
  exact by show f (fun p => φ fun j => Function.uncurry ex.2 (p, j)) = some v; rw [hphi]; exact hy

/-- Worst-case resilient composition lower bound (`Lemma 13`):
`HasGenRandDepth (f ∘ φ^N) ε q → HasGenRandDepth f ε (q / (k + 1))`. -/
theorem lemma13_resilient_comp_lb {N C d k : Nat} {α : Type} [Inhabited α]
    (φ : (Fin C → Bool) → (Fin d → Bool)) (hres : IsResilient φ k) (hCd : d + k ≤ C)
    (f : (Fin N → Fin d → Bool) → Option α) {ε : ℝ} {q : Nat}
    (h : HasGenRandDepth (fun x : Fin N × Fin C → Bool => f fun p => φ fun j => x (p, j)) ε q) :
    HasGenRandDepth f ε (q / (k + 1)) := by
  classical
  obtain ⟨T, hdep, herr⟩ := h
  let T' : GenRandDT (Fin N) (Fin d → Bool) α :=
    finDistBind T fun t => simTree φ hres hCd t (fun _ => none) (fun _ => ∅) (fun _ _ => false)
  refine ⟨T', GenRandDT.depth_le_of_all _ _ fun e' he' => ?_, lemma13_lb_err φ hres hCd f T herr⟩
  obtain ⟨e₀, he₀, hm⟩ := List.mem_flatMap.mp he'; obtain ⟨e₁, he₁, heq⟩ := List.mem_map.mp hm
  rw [← congrArg Prod.snd heq]
  have h1 := simTree_depth_le φ hres hCd e₀.2 (fun _ => none) (fun _ => ∅) (fun _ _ => false)
    (fun _ => Nat.zero_le k) e₁ he₁
  have hcred : simCredit (fun _ : Fin N => (none : Option (Fin C → Bool))) (fun _ => ∅) = 0 := by
    simp [simCredit]
  rw [hcred, zero_add] at h1
  exact (Nat.le_div_iff_mul_le (Nat.succ_pos k)).mpr
    (Nat.le_trans (by rw [Nat.mul_comm]; exact h1) (Nat.le_trans (T.genDepth_le_depth e₀ he₀) hdep))

/-- Average-case resilient composition lower bound (`Lemma 13`):
`HasGenAvgRandQueries (f ∘ φ^N) ε q → HasGenAvgRandQueries f ε (q / (k + 1))`. -/
theorem lemma13_resilient_comp_lb_avg {N C d k : Nat} {α : Type} [Inhabited α]
    (φ : (Fin C → Bool) → (Fin d → Bool)) (hres : IsResilient φ k) (hCd : d + k ≤ C)
    (f : (Fin N → Fin d → Bool) → Option α) {ε q : ℝ}
    (h : HasGenAvgRandQueries (fun x : Fin N × Fin C → Bool => f fun p => φ fun j => x (p, j)) ε q) :
    HasGenAvgRandQueries f ε (q / ((k + 1 : Nat) : ℝ)) := by
  classical
  let _ := Classical.decEq α
  obtain ⟨T, herr, havg⟩ := h
  let T' : GenRandDT (Fin N) (Fin d → Bool) α :=
    finDistBind T fun t => simTree φ hres hCd t (fun _ => none) (fun _ => ∅) (fun _ _ => false)
  have hval0 : simValid k (fun _ : Fin N => (none : Option (Fin C → Bool))) (fun _ => ∅)
      (fun _ _ => false) := ⟨fun _ => Nat.zero_le k, fun _ _ h => by cases h⟩
  refine ⟨T', lemma13_lb_err φ hres hCd f T herr, fun y v hy => ?_⟩
  rw [le_div_iff₀ (Nat.cast_pos.mpr (Nat.succ_pos k)), mul_comm]
  dsimp only [GenRandDT.avgQueries, T']
  rw [Nat.cast_add_one, expect_finDistBind, ← FinDist.expect_const_mul]
  have hcred : (simCredit (fun _ : Fin N => (none : Option (Fin C → Bool))) (fun _ => ∅) : ℝ) = 0 := by
    simp [simCredit]
  have h1 : (T.expect fun t => (k + 1 : ℝ) * (simTree φ hres hCd t (fun _ => none) (fun _ => ∅)
        (fun _ _ => false)).expect fun t' => (genQueries t' y : ℝ)) ≤
      T.expect fun t => (fiberDist φ hres hCd y (fun _ => none) (fun _ => ∅)
        (fun _ _ => false) hval0.1).expect fun x => (genQueries t (Function.uncurry x) : ℝ) := by
    refine T.expect_le_expect fun et _ => ?_
    have h2 := (simTree_eval_and_avg φ hres hCd y et.2 (fun _ => none) (fun _ => ∅)
      (fun _ _ => false) hval0).2
    rwa [hcred, zero_add] at h2
  refine le_trans h1 ?_
  rw [finDist_expect_swap T (fiberDist φ hres hCd y (fun _ => none) (fun _ => ∅)
    (fun _ _ => false) hval0.1)]
  rw [← (fiberDist φ hres hCd y (fun _ => none) (fun _ => ∅) (fun _ _ => false) hval0.1).expect_const q]
  refine FinDist.expect_le_expect _ fun ex hex => havg (Function.uncurry ex.2) v ?_
  have hphi : (fun p : Fin N => φ fun j => Function.uncurry ex.2 (p, j)) = y := funext (fiberDist_mem_phi hex)
  exact by show f (fun p => φ fun j => Function.uncurry ex.2 (p, j)) = some v; rw [hphi]; exact hy

private def mapQueryDTQ {Q₁ Q₂ Ans α : Type} (e : Q₁ ≃ Q₂) : QueryDT Q₁ Ans α → QueryDT Q₂ Ans α
  | .leaf a => .leaf a
  | .branch q k => .branch (e q) fun a => mapQueryDTQ e (k a)

private theorem mapQueryDTQ_eval {Q₁ Q₂ Ans α : Type} (e : Q₁ ≃ Q₂) :
    ∀ (t : QueryDT Q₁ Ans α) (x : Q₂ → Ans),
      (mapQueryDTQ e t).eval x = t.eval (x ∘ e) ∧ genQueries (mapQueryDTQ e t) x = genQueries t (x ∘ e)
  | .leaf _, _ => ⟨rfl, rfl⟩
  | .branch q k, x => by
      obtain ⟨hev, hq⟩ := mapQueryDTQ_eval e (k (x (e q))) x
      exact ⟨hev, by dsimp only [mapQueryDTQ, genQueries, QueryDT.eval, Function.comp_apply]; omega⟩

private theorem mapQueryDTQ_depth {Q₁ Q₂ Ans α : Type} [Fintype Ans] [Nonempty Ans] (e : Q₁ ≃ Q₂) :
    ∀ t : QueryDT Q₁ Ans α, genDepth (mapQueryDTQ e t) ≤ genDepth t
  | .leaf _ => Nat.le_refl 0
  | .branch _ k => by
      dsimp only [mapQueryDTQ, genDepth]
      exact Nat.add_le_add_right (Finset.sup_le fun a _ =>
        Nat.le_trans (mapQueryDTQ_depth e (k a))
          (Finset.le_sup (f := fun b => genDepth (k b)) (Finset.mem_univ a))) 1

private def mapQueryDTAns {Q Ans₁ Ans₂ α : Type} (e : Ans₁ ≃ Ans₂) : QueryDT Q Ans₁ α → QueryDT Q Ans₂ α
  | .leaf a => .leaf a
  | .branch q k => .branch q fun a => mapQueryDTAns e (k (e.symm a))

private theorem mapQueryDTAns_eval {Q Ans₁ Ans₂ α : Type} (e : Ans₁ ≃ Ans₂) :
    ∀ (t : QueryDT Q Ans₁ α) (x : Q → Ans₂),
      (mapQueryDTAns e t).eval x = t.eval (e.symm ∘ x) ∧ genQueries (mapQueryDTAns e t) x = genQueries t (e.symm ∘ x)
  | .leaf _, _ => ⟨rfl, rfl⟩
  | .branch q k, x => by
      obtain ⟨hev, hq⟩ := mapQueryDTAns_eval e (k (e.symm (x q))) x
      exact ⟨hev, by dsimp only [mapQueryDTAns, genQueries, QueryDT.eval, Function.comp_apply]; omega⟩

private theorem dtDepth_eq_genDepth {n : Nat} {α : Type} : ∀ t : QueryDT (Fin n) Bool α, dtDepth t = genDepth t
  | .leaf _ => rfl
  | .branch _ k => by
      dsimp only [dtDepth, genDepth]; rw [dtDepth_eq_genDepth (k false), dtDepth_eq_genDepth (k true)]
      have h1 := max_le (Finset.le_sup (f := fun b : Bool => genDepth (k b)) (Finset.mem_univ false))
        (Finset.le_sup (f := fun b : Bool => genDepth (k b)) (Finset.mem_univ true))
      have h2 : (Finset.univ.sup fun b : Bool => genDepth (k b)) ≤ max (genDepth (k false)) (genDepth (k true)) :=
        Finset.sup_le fun b _ => by cases b <;> simp
      omega

private theorem hasGenAvg_relabelQ {Q₁ Q₂ Ans α : Type} (e : Q₁ ≃ Q₂) (f : (Q₂ → Ans) → Option α) {ε q : ℝ}
    (h : HasGenAvgRandQueries f ε q) : HasGenAvgRandQueries (fun x => f (x ∘ e.symm)) ε q := by
  classical
  obtain ⟨T, herr, havg⟩ := h
  refine ⟨T.map (mapQueryDTQ e.symm), fun x v hv => ?_, fun x v hv => ?_⟩
  · dsimp only [GenRandDT.errAt]; rw [FinDist.expect_map]
    exact le_trans (le_of_eq (T.expect_congr fun et _ => by simp [(mapQueryDTQ_eval e.symm et.2 x).1]))
      (herr (x ∘ e.symm) v hv)
  · dsimp only [GenRandDT.avgQueries]; rw [FinDist.expect_map]
    exact le_trans (le_of_eq (T.expect_congr fun et _ => by exact_mod_cast (mapQueryDTQ_eval e.symm et.2 x).2))
      (havg (x ∘ e.symm) v hv)

private theorem hasGenAvg_relabelAns {Q Ans₁ Ans₂ α : Type} (e : Ans₁ ≃ Ans₂) (f : (Q → Ans₁) → Option α) {ε q : ℝ}
    (h : HasGenAvgRandQueries f ε q) : HasGenAvgRandQueries (fun x => f (e.symm ∘ x)) ε q := by
  classical
  obtain ⟨T, herr, havg⟩ := h
  refine ⟨T.map (mapQueryDTAns e), fun x v hv => ?_, fun x v hv => ?_⟩
  · dsimp only [GenRandDT.errAt]; rw [FinDist.expect_map]
    exact le_trans (le_of_eq (T.expect_congr fun et _ => by simp [(mapQueryDTAns_eval e et.2 x).1]))
      (herr (e.symm ∘ x) v hv)
  · dsimp only [GenRandDT.avgQueries]; rw [FinDist.expect_map]
    exact le_trans (le_of_eq (T.expect_congr fun et _ => by exact_mod_cast (mapQueryDTAns_eval e et.2 x).2))
      (havg (e.symm ∘ x) v hv)

private theorem hasGenDepth_relabelQ {Q₁ Q₂ Ans α : Type} [Fintype Ans] [Nonempty Ans]
    (e : Q₁ ≃ Q₂) (f : (Q₁ → Ans) → Option α) {ε : ℝ} {d : Nat} (h : HasGenRandDepth f ε d) :
    HasGenRandDepth (fun x => f (x ∘ e)) ε d := by
  classical
  obtain ⟨T, hdep, herr⟩ := h
  refine ⟨T.map (mapQueryDTQ e), GenRandDT.depth_le_of_all _ _ fun et het => ?_, fun x v hv => ?_⟩
  · obtain ⟨e₀, he₀, rfl⟩ := List.mem_map.mp het
    exact Nat.le_trans (mapQueryDTQ_depth e e₀.2) (Nat.le_trans (T.genDepth_le_depth e₀ he₀) hdep)
  · dsimp only [GenRandDT.errAt]; rw [FinDist.expect_map]
    exact le_trans (le_of_eq (T.expect_congr fun et _ => by simp [(mapQueryDTQ_eval e et.2 x).1])) (herr (x ∘ e) v hv)

private theorem hasGenDepth_relabelAns {Q Ans₁ Ans₂ α : Type} [Fintype Ans₁] [Nonempty Ans₁]
    [Fintype Ans₂] [Nonempty Ans₂] (e : Ans₁ ≃ Ans₂) (f : (Q → Ans₁) → Option α) {ε : ℝ} {d : Nat}
    (h : HasGenRandDepth f ε d) : HasGenRandDepth (fun x => f (e.symm ∘ x)) ε d := by
  classical
  obtain ⟨T, hdep, herr⟩ := h
  have hdp : ∀ t : QueryDT Q Ans₁ α, genDepth (mapQueryDTAns e t) ≤ genDepth t := fun t => by
    induction t with
    | leaf _ => exact Nat.le_refl 0
    | branch _ k ih =>
        exact Nat.add_le_add_right (Finset.sup_le fun a _ =>
          Nat.le_trans (ih (e.symm a)) (Finset.le_sup (f := fun b : Ans₁ => genDepth (k b))
            (Finset.mem_univ (e.symm a)))) 1
  refine ⟨T.map (mapQueryDTAns e), GenRandDT.depth_le_of_all _ _ fun et het => ?_, fun x v hv => ?_⟩
  · obtain ⟨e₀, he₀, rfl⟩ := List.mem_map.mp het
    exact Nat.le_trans (hdp e₀.2) (Nat.le_trans (T.genDepth_le_depth e₀ he₀) hdep)
  · dsimp only [GenRandDT.errAt]; rw [FinDist.expect_map]
    exact le_trans (le_of_eq (T.expect_congr fun et _ => by simp [(mapQueryDTAns_eval e et.2 x).1]))
      (herr (e.symm ∘ x) v hv)

private def fin2EquivBool : Fin 2 ≃ Bool where
  toFun i := i.val == 1
  invFun b := if b then 1 else 0
  left_inv i := by fin_cases i <;> rfl
  right_inv b := by cases b <;> rfl

private def boolProdBitsEquiv (ℓ : Nat) : Bool × (Fin ℓ → Bool) ≃ (Fin (ℓ + 1) → Bool) where
  toFun p := Fin.cases p.1 p.2
  invFun f := (f 0, fun j => f j.succ)
  left_inv p := by ext <;> simp
  right_inv f := funext (Fin.cases rfl (fun _ => rfl))

private def finPow2EquivBits : (ℓ : Nat) → Fin (2 ^ ℓ) ≃ (Fin ℓ → Bool)
  | 0 => { toFun := fun _ => Fin.elim0, invFun := fun _ => 0, left_inv := fun i => Fin.ext (by omega),
           right_inv := fun _ => funext fun j => Fin.elim0 j }
  | ℓ + 1 => (finCongr (pow_succ' 2 ℓ)).trans
      (finProdFinEquiv.symm.trans ((Equiv.prodCongr fin2EquivBool (finPow2EquivBits ℓ)).trans (boolProdBitsEquiv ℓ)))

private def finAddBitsEquiv (a b : Nat) : (Fin a → Bool) × (Fin b → Bool) ≃ (Fin (a + b) → Bool) :=
  (Equiv.sumArrowEquivProdArrow (Fin a) (Fin b) Bool).symm.trans (Equiv.arrowCongr finSumFinEquiv (Equiv.refl Bool))

/-- Bit-level encoding of `PtrCell (2 ^ ℓ - 1) (2 ^ ℓ - 1)` into `ℓ * (2 ^ ℓ - 1) + ℓ + 1` bits. -/
noncomputable def ptrCellEquivBits (ℓ : Nat) :
    PtrCell (2 ^ ℓ - 1) (2 ^ ℓ - 1) ≃ (Fin (ℓ * (2 ^ ℓ - 1) + ℓ + 1) → Bool) := by
  classical
  let m := 2 ^ ℓ - 1
  let optEquiv : Option (Fin m) ≃ Fin (2 ^ ℓ) :=
    { toFun := fun | none => ⟨m, Nat.sub_lt (Nat.pow_pos (by decide)) Nat.zero_lt_one⟩
                   | some i => ⟨i.val, lt_of_lt_of_le i.isLt (Nat.sub_le _ _)⟩
      invFun := fun j => if h : j.val < m then some ⟨j.val, h⟩ else none
      left_inv := fun o => by cases o <;> simp [m]
      right_inv := fun j => by
        by_cases h : j.val < m
        · simp [h]
        · have hj : j.val = m := by omega
          simp [Fin.ext_iff, hj] }
  let eOpt : Option (Fin m) ≃ (Fin ℓ → Bool) := optEquiv.trans (finPow2EquivBits ℓ)
  let eRows : (Fin m → Option (Fin m)) ≃ (Fin (m * ℓ) → Bool) :=
    (Equiv.piCongrRight fun _ => eOpt).trans
      ((Equiv.curry (Fin m) (Fin ℓ) Bool).symm.trans (Equiv.arrowCongr finProdFinEquiv (Equiv.refl Bool)))
  let eVal : Bool ≃ (Fin 1 → Bool) :=
    { toFun := fun b _ => b, invFun := fun f => f 0, left_inv := fun _ => rfl,
      right_inv := fun f => funext fun i => by fin_cases i; rfl }
  exact (ptrCellEquivProd m m).trans
    (((Equiv.prodCongr eVal (Equiv.prodCongr eRows eOpt)).trans
      ((Equiv.prodComm (Fin 1 → Bool) _).trans
        (((finAddBitsEquiv (m * ℓ) ℓ).prodCongr (Equiv.refl _)).trans
          (finAddBitsEquiv (m * ℓ + ℓ) 1)))).trans
      (Equiv.arrowCongr (finCongr (by rw [Nat.mul_comm])) (Equiv.refl Bool)))

/-- Grid side length `m = n = 2 ^ ℓ - 1` (`m ≥ 3`, odd for `ℓ ≥ 2`). -/
def bb19SideLen (ℓ : Nat) : Nat := 2 ^ ℓ - 1

/-- Encoded pointer-cell bit width `dCell = ℓ * (2 ^ ℓ - 1) + ℓ + 1`. -/
def bb19CellBits (ℓ : Nat) : Nat := ℓ * bb19SideLen ℓ + ℓ + 1

/-- Block length `C = 15 * dCell` of the inline Gilbert–Varshamov resilient gadget. -/
def bb19CodeBits (ℓ : Nat) : Nat := 15 * bb19CellBits ℓ

/-- Total Boolean input length `N = m ^ 2 * C` of `encFcn`. -/
def bb19InputLen (ℓ : Nat) : Nat := bb19SideLen ℓ * bb19SideLen ℓ * bb19CodeBits ℓ

/-- Canonical `(5 * bb19CellBits ℓ)`-resilient map witnessing Blais–Brody `EncFcn` for `ℓ ≥ 2`. -/
noncomputable def bb19ResilientMap (ℓ : Nat) (hℓ : 2 ≤ ℓ) :
    (Fin (bb19CodeBits ℓ) → Bool) → (Fin (bb19CellBits ℓ) → Bool) :=
  Classical.choose (theorem12_gv_resilient_code (bb19CellBits ℓ) (by dsimp only [bb19CellBits]; omega))

/-- Explicit Blais–Brody separation function `EncFcn = PtrFcn ◦ φ` on `bb19InputLen ℓ` Boolean bits. -/
noncomputable def encFcn (ℓ : Nat) (hℓ : 2 ≤ ℓ) (z : Assignment (bb19InputLen ℓ)) : Bool :=
  ptrFcn (bb19SideLen ℓ) (bb19SideLen ℓ) fun p =>
    (ptrCellEquivBits ℓ).symm (bb19ResilientMap ℓ hℓ fun j => z (finProdFinEquiv (finProdFinEquiv p, j)))

private theorem bb19SideLen_ge_three {ℓ : Nat} (hℓ : 2 ≤ ℓ) : 3 ≤ bb19SideLen ℓ := by
  dsimp only [bb19SideLen]; have h4 : 4 ≤ 2 ^ ℓ := le_trans (by decide) (Nat.pow_le_pow_right (by decide) hℓ); omega

private theorem bb19SideLen_odd {ℓ : Nat} (hℓ : 2 ≤ ℓ) : bb19SideLen ℓ % 2 = 1 := by
  dsimp only [bb19SideLen]
  have h2 : 2 ^ ℓ = 2 * 2 ^ (ℓ - 1) := by conv_lhs => rw [show ℓ = (ℓ - 1) + 1 by omega, pow_succ']
  have hp : 1 ≤ 2 ^ (ℓ - 1) := Nat.pow_pos (by decide)
  omega

private theorem bb19InputLen_le_pow_cube {ℓ : Nat} (hℓ : 2 ≤ ℓ) : bb19InputLen ℓ ≤ 2 ^ (bb19SideLen ℓ ^ 3) := by
  have h_ell_le : ∀ n : Nat, 2 ≤ n → 4 * n + 5 ≤ (2 ^ n - 1) ^ 3 := fun n hn => by
    induction n with
    | zero => omega
    | succ k ih =>
        by_cases hk2 : k < 2
        · have hk1 : k = 1 := by omega
          subst hk1; decide
        · have ihk := ih (by omega); have h3 := bb19SideLen_ge_three (show 2 ≤ k by omega)
          have hstep : 2 ^ (k + 1) - 1 = 2 * (2 ^ k - 1) + 1 := by
            have hkpos : 1 ≤ 2 ^ k := Nat.pow_pos (by decide); rw [pow_succ']; omega
          rw [hstep]; nlinarith
  have h1 : bb19CellBits ℓ ≤ 2 ^ (2 * ℓ + 1) := by
    have hℓ_pow : ℓ + 1 ≤ 2 ^ ℓ := by
      have : ∀ n : Nat, n + 1 ≤ 2 ^ n := fun n => by
        induction n with | zero => simp | succ _ ihk => rw [pow_succ']; omega
      exact this ℓ
    have hc1 : bb19CellBits ℓ ≤ 2 ^ ℓ * 2 ^ ℓ + 2 ^ ℓ := by
      have hm_le : bb19SideLen ℓ ≤ 2 ^ ℓ := Nat.sub_le _ _; dsimp only [bb19CellBits]; nlinarith
    have hc2 : 2 ^ ℓ * 2 ^ ℓ + 2 ^ ℓ ≤ 2 ^ (2 * ℓ + 1) := by
      rw [← pow_add, show ℓ + ℓ = 2 * ℓ by omega, pow_succ']
      have : 2 ^ ℓ ≤ 2 ^ (2 * ℓ) := Nat.pow_le_pow_right (by decide) (by omega); omega
    exact le_trans hc1 hc2
  have hN : bb19InputLen ℓ ≤ 2 ^ (4 * ℓ + 5) := by
    calc bb19InputLen ℓ = bb19SideLen ℓ * bb19SideLen ℓ * (15 * bb19CellBits ℓ) := rfl
      _ ≤ 2 ^ ℓ * 2 ^ ℓ * (16 * 2 ^ (2 * ℓ + 1)) :=
          Nat.mul_le_mul (Nat.mul_le_mul (Nat.sub_le _ _) (Nat.sub_le _ _)) (by omega)
      _ = 2 ^ (4 * ℓ + 5) := by rw [show (16 : Nat) = 2 ^ 4 by decide]; simp only [← pow_add]; congr 1; omega
  exact le_trans hN (Nat.pow_le_pow_right (by decide) (h_ell_le ℓ hℓ))

/-- **Theorem 1 (Optimal Bounded-Error Query Separation for Total `EncFcn`, `[BB19-F1,F2,GV-INLINE]`):**
For every `ℓ ≥ 2` (with `m = 2^ℓ - 1`, `C = 15 * (ℓ * m + ℓ + 1)`, input length `N = m^2 * C`):
1. **Constant-error upper bound (`ε = 1/3`):** `R_{1/3}(encFcn ℓ) ≤ 12 * C * m`.
2. **Small-error upper bound:** For all `0 < ε ≤ 1/3`, `encFcn ℓ` has worst-case randomized query
   complexity `≤ C * (3 * m * ⌈log_{3/2}(1 / ε)⌉ + 3 * m)` and average query complexity `≤ 12 * C * m * log₂(1 / ε)`.
3. **Optimal lower bound across `2^{-(log₂ N)^{1/3}} < ε ≤ 1/3`:** Both `R̄_ε(encFcn ℓ)` and `R_ε(encFcn ℓ)`
   are at least `(1 / 5328) * C * m * log₂(1 / ε) = Ω(R_{1/3}(encFcn ℓ) · log₂(1 / ε))`. -/
theorem theorem1_bounded_error_separation (ℓ : Nat) (hℓ : 2 ≤ ℓ) :
    HasRandDTDepth (encFcn ℓ hℓ) (1 / 3) (12 * bb19CodeBits ℓ * bb19SideLen ℓ) ∧
    (∀ {ε : ℝ}, 0 < ε → ε ≤ 1 / 3 →
      HasRandDTDepth (encFcn ℓ hℓ) ε
        (bb19CodeBits ℓ * (3 * bb19SideLen ℓ * Nat.ceil (Real.logb (3 / 2) (1 / ε)) + 3 * bb19SideLen ℓ)) ∧
      HasAvgRandDT (encFcn ℓ hℓ) ε
        (12 * ((bb19CodeBits ℓ * bb19SideLen ℓ : Nat) : ℝ) * Real.logb 2 (1 / ε))) ∧
    (∀ {ε q : ℝ}, (2 : ℝ) ^ (-(Real.logb 2 (bb19InputLen ℓ : ℝ)) ^ (1 / 3 : ℝ)) < ε → ε ≤ 1 / 3 →
      HasAvgRandDT (encFcn ℓ hℓ) ε q →
      ((bb19CodeBits ℓ * bb19SideLen ℓ : Nat) : ℝ) * Real.logb 2 (1 / ε) ≤ 5328 * q) := by
  classical
  let m := bb19SideLen ℓ; let dCell := bb19CellBits ℓ; let C := bb19CodeBits ℓ; let φ := bb19ResilientMap ℓ hℓ
  have hm3 : 3 ≤ m := bb19SideLen_ge_three hℓ; have hmod : m % 2 = 1 := bb19SideLen_odd hℓ; have h1m : 1 ≤ m := by omega
  let eIdx : Fin m × Fin m ≃ Fin (m * m) := finProdFinEquiv
  let eFlat : Fin (m * m) × Fin C ≃ Fin (bb19InputLen ℓ) := finProdFinEquiv
  have h_ub_fn : ∀ {ε : ℝ}, 0 < ε →
      HasRandDTDepth (encFcn ℓ hℓ) ε (C * (3 * m * Nat.ceil (Real.logb (3 / 2) (1 / ε)) + 3 * m)) := by
    intro ε hεpos
    have hptr := hasGenDepth_relabelQ eIdx _ (lemma10_ptrFcn_ub (n := m) (m := m) h1m hm3 hmod hεpos)
    rw [show 3 * m * Nat.ceil (Real.logb (3 / 2) (1 / ε)) + m + 2 * m =
      3 * m * Nat.ceil (Real.logb (3 / 2) (1 / ε)) + 3 * m by omega] at hptr
    have hbits := hasGenDepth_relabelAns (ptrCellEquivBits ℓ) _ hptr
    have hfinal := hasGenDepth_relabelQ eFlat _ (lemma13_resilient_comp_ub φ _ hbits)
    obtain ⟨T, hdep, herr⟩ := hfinal
    refine ⟨T, RandDT.depth_le_of_all T _ fun e he => ?_, fun z => ?_⟩
    · rw [dtDepth_eq_genDepth]; exact Nat.le_trans (T.genDepth_le_depth e he) hdep
    · have herr0 := herr z (encFcn ℓ hℓ z) (by dsimp only [encFcn]; rfl)
      exact herr0
  refine ⟨?_, ?_, ?_⟩
  · have h3 := h_ub_fn (ε := 1 / 3) (by norm_num)
    have hceil : Nat.ceil (Real.logb (3 / 2) (1 / (1 / 3 : ℝ))) = 3 := by
      have hl2 : (2 : ℝ) < Real.logb (3 / 2) 3 := by rw [Real.lt_logb_iff_rpow_lt (by norm_num) (by norm_num)]; norm_num
      have hl3 : Real.logb (3 / 2) 3 ≤ 3 := by rw [Real.logb_le_iff_le_rpow (by norm_num) (by norm_num)]; norm_num
      rw [one_div_one_div]
      have hle : Nat.ceil (Real.logb (3 / 2) (3 : ℝ)) ≤ 3 := Nat.ceil_le.mpr (by exact_mod_cast hl3)
      have hgt : 2 < Nat.ceil (Real.logb (3 / 2) (3 : ℝ)) := Nat.lt_ceil.mpr (by exact_mod_cast hl2)
      omega
    rw [hceil] at h3; convert h3 using 1; dsimp only [C, m]; ring
  · intro ε hεpos hεle; refine ⟨h_ub_fn hεpos, ?_⟩
    obtain ⟨T, herr, hTavg⟩ := hasRandDTDepth_to_avg (h_ub_fn hεpos)
    refine ⟨T, herr, fun z => le_trans (hTavg z) ?_⟩
    have hlog_ge : 1 ≤ Real.logb 2 (1 / ε) := by
      rw [Real.le_logb_iff_rpow_le (by norm_num) (one_div_pos.mpr hεpos), Real.rpow_one, le_div_iff₀ hεpos]; linarith
    have hlog_ratio : Real.logb (3 / 2) (1 / ε) ≤ 2 * Real.logb 2 (1 / ε) := by
      rw [Real.logb_le_iff_le_rpow (by norm_num) (one_div_pos.mpr hεpos)]
      calc 1 / ε = (2 : ℝ) ^ Real.logb 2 (1 / ε) :=
            (Real.rpow_logb (by norm_num) (by norm_num) (one_div_pos.mpr hεpos)).symm
        _ ≤ ((3 / 2 : ℝ) ^ (2 : Nat)) ^ Real.logb 2 (1 / ε) :=
            Real.rpow_le_rpow (by norm_num) (by norm_num) (by linarith)
        _ = (3 / 2 : ℝ) ^ (2 * Real.logb 2 (1 / ε)) := by
            rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; ring_nf
    have hceil_r : (Nat.ceil (Real.logb (3 / 2) (1 / ε)) : ℝ) ≤ 3 * Real.logb 2 (1 / ε) := by
      have hlt := Nat.ceil_lt_add_one (Real.logb_nonneg (by norm_num) (by rw [le_div_iff₀ hεpos]; linarith) :
        0 ≤ Real.logb (3 / 2) (1 / ε))
      linarith
    have hcast : ((C * (3 * m * Nat.ceil (Real.logb (3 / 2) (1 / ε)) + 3 * m) : Nat) : ℝ) =
        (C : ℝ) * (3 * (m : ℝ) * (Nat.ceil (Real.logb (3 / 2) (1 / ε)) : ℝ) + 3 * (m : ℝ)) := by push_cast; ring
    have h1 : (3 : ℝ) * (m : ℝ) * (Nat.ceil (Real.logb (3 / 2) (1 / ε)) : ℝ) + 3 * (m : ℝ) ≤
        12 * (m : ℝ) * Real.logb 2 (1 / ε) := by nlinarith [show (0 : ℝ) ≤ m from Nat.cast_nonneg m]
    have hcm : ((C * m : Nat) : ℝ) = (C : ℝ) * (m : ℝ) := by push_cast; rfl
    rw [hcast]; nlinarith [show (0 : ℝ) ≤ C from Nat.cast_nonneg C]
  · intro ε q hεlb hεle havg
    have hεpos : 0 < ε := lt_trans (Real.rpow_pos_of_pos (by norm_num) _) hεlb
    have hres : IsResilient φ (5 * dCell) :=
      Classical.choose_spec (theorem12_gv_resilient_code dCell (by dsimp only [dCell, bb19CellBits]; omega))
    have h_step : ∀ {δ q₀ : ℝ}, 0 < δ → δ ≤ 1 / 8 → HasAvgRandDT (encFcn ℓ hℓ) δ q₀ →
        (1 / 48 : ℝ) * (m : ℝ) * min (Real.logb 2 (1 / (2 * δ))) (m : ℝ) ≤ q₀ / ((5 * dCell + 1 : Nat) : ℝ) := by
      intro δ q₀ hδ0 hδ8 havg_δ
      let g0 : (Fin (bb19InputLen ℓ) → Bool) → Option Bool := fun x => some (encFcn ℓ hℓ x)
      let g1 : (Fin (m * m) × Fin C → Bool) → Option Bool := fun x =>
        some (ptrFcn m m fun p => (ptrCellEquivBits ℓ).symm (φ fun j => x (eIdx p, j)))
      have hg1 : g1 = fun x => g0 (x ∘ eFlat.symm) := funext fun x => by
        dsimp only [g1, g0, encFcn, φ, C, m]; congr 1; congr 1; funext p
        exact congrArg (ptrCellEquivBits ℓ).symm (congrArg φ (funext fun j => by
          change x (eIdx p, j) = x (eFlat.symm (eFlat (eIdx p, j)))
          rw [Equiv.symm_apply_apply]))
      have hgen1 : HasGenAvgRandQueries g1 δ q₀ := by
        rw [hg1]; exact hasGenAvg_relabelQ eFlat g0 ((hasAvgRandDT_iff_gen (encFcn ℓ hℓ) δ q₀).mp havg_δ)
      have hgen2 := lemma13_resilient_comp_lb_avg φ hres (by dsimp only [C, bb19CodeBits]; omega)
        (fun y : Fin (m * m) → Fin dCell → Bool => some (ptrFcn m m fun p => (ptrCellEquivBits ℓ).symm (y (eIdx p))))
        hgen1
      let g2 : (Fin (m * m) → Fin dCell → Bool) → Option Bool :=
        fun y => some (ptrFcn m m fun p => (ptrCellEquivBits ℓ).symm (y (eIdx p)))
      let g3 : (Fin (m * m) → PtrCell m m) → Option Bool := fun z => some (ptrFcn m m (z ∘ eIdx))
      have hg3 : g3 = fun z => g2 (fun q => ptrCellEquivBits ℓ (z q)) := funext fun z => by
        dsimp only [g3, g2, m, dCell, bb19SideLen, bb19CellBits]; congr 1; congr 1; funext p
        exact (Equiv.symm_apply_apply (ptrCellEquivBits ℓ) (z (eIdx p))).symm
      have hgen3 : HasGenAvgRandQueries g3 δ (q₀ / ((5 * dCell + 1 : Nat) : ℝ)) := by
        rw [hg3]; exact hasGenAvg_relabelAns (ptrCellEquivBits ℓ).symm g2 hgen2
      have hg4 : (fun z : Fin m × Fin m → PtrCell m m => some (ptrFcn m m z)) = fun z => g3 (z ∘ eIdx.symm) :=
        funext fun z => by dsimp only [g3]; congr 1; congr 1; funext p; simp [eIdx]
      have hgen4 : HasGenAvgRandQueries (fun z : Fin m × Fin m → PtrCell m m => some (ptrFcn m m z)) δ
          (q₀ / ((5 * dCell + 1 : Nat) : ℝ)) := by
        rw [hg4]; exact hasGenAvg_relabelQ eIdx g3 hgen3
      have hbr := lemma9_ptrFcn_ge_blueRed h1m hm3 (le_of_lt hδ0) hgen4
      have hgid := lemma8_blueRed_ge_gapID h1m (by omega : 1 ≤ (m + 1) / 2) hbr
      have hlb := lemma7_gapID_lb hm3 (by omega : 1 ≤ (m + 1) / 2) (le_refl _) (by positivity) (by linarith) hgid
      have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr h1m
      have hm_mul := mul_le_mul_of_nonneg_left hlb (le_of_lt hm_pos)
      have hmin_eq : (m : ℝ) * ((4 / (m : ℝ)) * (q₀ / ((5 * dCell + 1 : Nat) : ℝ))) =
          4 * (q₀ / ((5 * dCell + 1 : Nat) : ℝ)) := by field_simp
      have hlog2δ_nn : 0 ≤ Real.logb 2 (1 / (2 * δ)) :=
        Real.logb_nonneg (by norm_num) (by rw [le_div_iff₀ (by positivity)]; linarith)
      have hmin_nn : 0 ≤ (m : ℝ) * min (Real.logb 2 (1 / (2 * δ))) (m : ℝ) :=
        mul_nonneg (Nat.cast_nonneg m) (le_min hlog2δ_nn (Nat.cast_nonneg m))
      rw [hmin_eq] at hm_mul; linarith
    have hCk : (C : ℝ) / 3 ≤ ((5 * dCell + 1 : Nat) : ℝ) := by
      have : C = 3 * (5 * dCell) := by dsimp only [C, bb19CodeBits]; omega
      rw [this]; push_cast; linarith
    have hpos_k : (0 : ℝ) < ((5 * dCell + 1 : Nat) : ℝ) := Nat.cast_pos.mpr (Nat.succ_pos _)
    have hm_nn : 0 ≤ (m : ℝ) := Nat.cast_nonneg m
    have hcm : ((C * m : Nat) : ℝ) = (C : ℝ) * (m : ℝ) := by push_cast; rfl
    by_cases hε8 : ε ≤ 1 / 8
    · have hbase := h_step hεpos hε8 havg
      have hN_pos : 1 ≤ bb19InputLen ℓ := by
        have h_d1 : 1 ≤ bb19CellBits ℓ := by dsimp only [bb19CellBits]; omega
        have h_c1 : 1 ≤ bb19CodeBits ℓ := by dsimp only [bb19CodeBits]; omega
        exact Nat.mul_pos (Nat.mul_pos h1m h1m) h_c1
      have hN_le : Real.logb 2 (bb19InputLen ℓ : ℝ) ≤ (m : ℝ) ^ 3 := by
        rw [Real.logb_le_iff_le_rpow (by norm_num) (Nat.cast_pos.mpr hN_pos)]
        calc (bb19InputLen ℓ : ℝ) ≤ ((2 ^ (m ^ 3) : Nat) : ℝ) := by exact_mod_cast bb19InputLen_le_pow_cube hℓ
          _ = (2 : ℝ) ^ ((m : ℝ) ^ 3) := by rw [Nat.cast_pow, ← Real.rpow_natCast]; push_cast; rfl
      have hrpow_le : (Real.logb 2 (bb19InputLen ℓ : ℝ)) ^ (1 / 3 : ℝ) ≤ (m : ℝ) := by
        have hnn : 0 ≤ Real.logb 2 (bb19InputLen ℓ : ℝ) :=
          Real.logb_nonneg (by norm_num) (by exact_mod_cast hN_pos)
        calc (Real.logb 2 (bb19InputLen ℓ : ℝ)) ^ (1 / 3 : ℝ)
            ≤ ((m : ℝ) ^ (3 : Nat)) ^ (1 / 3 : ℝ) := Real.rpow_le_rpow hnn hN_le (by norm_num)
          _ = (m : ℝ) := by rw [← Real.rpow_natCast, ← Real.rpow_mul hm_nn]; norm_num
      have hlog_inv : Real.logb 2 (1 / ε) < (Real.logb 2 (bb19InputLen ℓ : ℝ)) ^ (1 / 3 : ℝ) := by
        rw [Real.logb_lt_iff_lt_rpow (by norm_num) (one_div_pos.mpr hεpos), div_lt_iff₀ hεpos]
        rw [Real.rpow_neg (by norm_num)] at hεlb
        have hpos_p : (0 : ℝ) < (2 : ℝ) ^ ((Real.logb 2 (bb19InputLen ℓ : ℝ)) ^ (1 / 3 : ℝ)) := by positivity
        have hmul := mul_lt_mul_of_pos_left hεlb hpos_p
        rw [mul_inv_cancel₀ (ne_of_gt hpos_p)] at hmul; linarith
      have h2ε_m : Real.logb 2 (1 / (2 * ε)) ≤ (m : ℝ) := by
        have hle1 : Real.logb 2 (1 / (2 * ε)) ≤ Real.logb 2 (1 / ε) :=
          (Real.logb_le_logb (by norm_num : (1 : ℝ) < 2) (one_div_pos.mpr (by positivity))
            (one_div_pos.mpr hεpos)).mpr (by rw [div_le_div_iff₀ (by positivity) hεpos]; linarith)
        linarith
      have h3 : (3 : ℝ) ≤ Real.logb 2 (1 / ε) := by
        rw [show (3 : ℝ) = Real.logb 2 ((2 : ℝ) ^ (3 : Nat)) by rw [Real.logb_pow]; norm_num]
        exact (Real.logb_le_logb (by norm_num : (1 : ℝ) < 2) (by positivity) (one_div_pos.mpr hεpos)).mpr
          (by rw [le_div_iff₀ hεpos]; norm_num; linarith)
      have h2ε_ge : (2 / 3 : ℝ) * Real.logb 2 (1 / ε) ≤ Real.logb 2 (1 / (2 * ε)) := by
        rw [show 1 / (2 * ε) = (1 / ε) / 2 by ring,
          Real.logb_div (ne_of_gt (one_div_pos.mpr hεpos)) (by norm_num), Real.logb_self_eq_one (by norm_num)]
        linarith
      rw [min_eq_left h2ε_m] at hbase
      have hdiv : (1 / 72 : ℝ) * (m : ℝ) * Real.logb 2 (1 / ε) ≤ q / ((5 * dCell + 1 : Nat) : ℝ) := by
        nlinarith [mul_le_mul_of_nonneg_left h2ε_ge (by positivity : (0 : ℝ) ≤ (1 / 48 : ℝ) * (m : ℝ))]
      rw [le_div_iff₀ hpos_k] at hdiv
      have hlog_nn : 0 ≤ Real.logb 2 (1 / ε) := by linarith
      have h_rhs : 0 ≤ ((5 * dCell + 1 : Nat) : ℝ) * ((m : ℝ) * Real.logb 2 (1 / ε)) :=
        mul_nonneg (Nat.cast_nonneg _) (mul_nonneg hm_nn hlog_nn)
      have h72 : ((5 * dCell + 1 : Nat) : ℝ) * ((m : ℝ) * Real.logb 2 (1 / ε)) ≤ 72 * q := by linarith
      have hmul := mul_le_mul_of_nonneg_right (by linarith : (C : ℝ) ≤ 3 * ((5 * dCell + 1 : Nat) : ℝ))
        (mul_nonneg hm_nn hlog_nn)
      rw [hcm]; linarith
    · have h_amp_step : ∀ (k₀ : Nat), 0 < (4 * ε * (1 - ε)) ^ k₀ → (4 * ε * (1 - ε)) ^ k₀ ≤ 1 / 8 →
          ((bb19CodeBits ℓ * bb19SideLen ℓ : Nat) : ℝ) ≤
            72 * ((((2 * k₀ + 1 : Nat) : ℝ)) * q) := fun k₀ hε'_pos hε'_8 => by
        have hbase := h_step hε'_pos hε'_8 (hasAvgRandDT_majority_amplify (le_of_lt hεpos) (by linarith) havg k₀)
        let ε' := (4 * ε * (1 - ε)) ^ k₀
        have h2ε'_ge : 2 ≤ Real.logb 2 (1 / (2 * ε')) := by
          rw [Real.le_logb_iff_rpow_le (by norm_num) (one_div_pos.mpr (by positivity : (0 : ℝ) < 2 * ε')),
            Real.rpow_two, le_div_iff₀ (by positivity : (0 : ℝ) < 2 * ε')]; norm_num; linarith
        have hmin_ge : (2 : ℝ) ≤ min (Real.logb 2 (1 / (2 * ε'))) (m : ℝ) :=
          le_min h2ε'_ge (by exact_mod_cast (by omega : 2 ≤ m))
        have hdiv : (1 / 24 : ℝ) * (m : ℝ) ≤ (((2 * k₀ + 1 : Nat) : ℝ) * q) / ((5 * dCell + 1 : Nat) : ℝ) :=
          le_trans (by nlinarith [hm_nn]) hbase
        rw [le_div_iff₀ hpos_k] at hdiv
        have hCm := mul_le_mul_of_nonneg_right hCk hm_nn; rw [hcm]; linarith
      by_cases hε4 : ε ≤ 1 / 4
      · have hquad : 4 * ε * (1 - ε) ≤ 3 / 4 := by
          nlinarith [mul_nonneg_of_nonpos_of_nonpos (by linarith : 4 * ε - 1 ≤ 0) (by linarith : 4 * ε - 3 ≤ 0)]
        have hcm_le := h_amp_step 8 (pow_pos (by nlinarith) 8)
          (le_trans (pow_le_pow_left₀ (by nlinarith) hquad 8) (by norm_num))
        have hlt3 : Real.logb 2 (1 / ε) < 3 := by
          rw [Real.logb_lt_iff_lt_rpow (by norm_num) (one_div_pos.mpr hεpos), div_lt_iff₀ hεpos]; norm_num; linarith
        have := mul_le_mul_of_nonneg_left (le_of_lt hlt3) (Nat.cast_nonneg (bb19CodeBits ℓ * bb19SideLen ℓ))
        norm_num at hcm_le; linarith
      · have hquad : 4 * ε * (1 - ε) ≤ 8 / 9 := by
          nlinarith [mul_nonneg_of_nonpos_of_nonpos (by linarith : 3 * ε - 1 ≤ 0) (by linarith : 3 * ε - 2 ≤ 0)]
        have hcm_le := h_amp_step 18 (pow_pos (by nlinarith) 18)
          (le_trans (pow_le_pow_left₀ (by nlinarith) hquad 18) (by norm_num))
        have hlt2 : Real.logb 2 (1 / ε) < 2 := by
          rw [Real.logb_lt_iff_lt_rpow (by norm_num) (one_div_pos.mpr hεpos), div_lt_iff₀ hεpos]; norm_num; linarith
        have := mul_le_mul_of_nonneg_left (le_of_lt hlt2) (Nat.cast_nonneg (bb19CodeBits ℓ * bb19SideLen ℓ))
        norm_num at hcm_le; linarith

end PNP.BB19ResilientPtrSeparationCore
