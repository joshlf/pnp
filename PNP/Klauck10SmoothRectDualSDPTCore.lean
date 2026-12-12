/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import Mathlib.GroupTheory.Perm.Fin
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Tactic
import PNP.Klauck10IntersectionSamplingCore
import PNP.FractionalRectangleCoverCore
import PNP.RandomizedQueryAndCommCore
import PNP.CommunicationComplexityClassesCore
/-!
# Smooth Rectangle Dual, Limited-Ambiguity `AM`, & Strong Direct Product Theorem (`Klauck10` §§3, 5)
Formalizes the Smooth Rectangle Bound linear-programming weak duality (`§§3.3–3.4`, `§5`),
one-sided limited-ambiguity Arthur–Merlin protocols (`UAM` and `AM_t`), `Lemma 1` (`SEARCH_k^{(N)}`),
`Theorem 2` (`SEARCH_n^{(k)}` SDPT), rescoped `§5` low-ambiguity `AM_{2^{ε k}}(SEARCH_n^{(k)})`
SDPT, and `Theorem 3` (`NDISJ_n^{(k)}` public-coin `BPP` Strong Direct Product Theorem via
`36`-round simultaneous binary search) for Hartmut Klauck, *"A Strong Direct Product Theorem for
Disjointness"*, *STOC 2010* (`https://doi.org/10.1145/1806689.1806702` /
`https://doi.org/10.48550/arXiv.0908.2940`).
-/
set_option autoImplicit false
namespace PNP.Klauck10SmoothRectDualSDPTCore
open scoped BigOperators
open PNP.FiniteSearch (Assignment)
open PNP.DeterministicQueryLiftingCore (DetCommProtocol MonoRect)
open PNP.RandomizedQueryAndCommCore (FinDist RandCommProtocol detCommLeafRects detCommLeafRects_length)
open PNP.FractionalRectangleCoverCore (CommRel IsFracCover IsFracDual lp_weak_duality)
open PNP.Klauck10IntersectionSamplingCore
/-! ## Section 1: Smooth Rectangle Bound LP Weak Duality & Limited-Ambiguity `AM` Protocols -/
/-- Sum of dual weights `f : SetPair (Fin N) → ℝ` over all subset pairs `(A, B)` accepted by `R : SetRect (Fin N)`.
-/
noncomputable def rectPairSum {N : ℕ} (R : SetRect (Fin N)) (f : SetPair (Fin N) → ℝ) : ℝ :=
  ∑ p : SetPair (Fin N), if R.mem p.1 p.2 = true then f p else 0
/-- Weighted primal coverage multiplicity `∑_{(w, R)} w · 1_{(A, B) ∈ R}` at `p : SetPair (Fin N)`. -/
def weightedCoverAt {N : ℕ} (ws : List (ℝ × SetRect (Fin N))) (p : SetPair (Fin N)) : ℝ :=
  (ws.map fun e => if e.2.mem p.1 p.2 = true then e.1 else 0).sum
/-- Total primal weight `∑_{(w, R)} w` of a weighted list of rectangles. -/
def totalRectWeight {N : ℕ} (ws : List (ℝ × SetRect (Fin N))) : ℝ := (ws.map Prod.fst).sum
private theorem list_sum_pair_swap {N : ℕ} (ws : List (ℝ × SetRect (Fin N))) (g : SetPair (Fin N) → ℝ) :
    ∑ p : SetPair (Fin N), g p * weightedCoverAt ws p = (ws.map fun e => e.1 * rectPairSum e.2 g).sum := by
  induction ws with
  | nil => simp [weightedCoverAt]
  | cons e rest ih =>
      have hstep : ∀ p, weightedCoverAt (e :: rest) p =
          (if e.2.mem p.1 p.2 = true then e.1 else 0) + weightedCoverAt rest p :=
        fun p => by simp [weightedCoverAt]
      simp only [hstep, mul_add, Finset.sum_add_distrib, List.map_cons, List.sum_cons, ih]
      congr 1; dsimp only [rectPairSum]; rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun p _ => ?_
      cases e.2.mem p.1 p.2 <;> simp [mul_comm]
/-- **Smooth Rectangle Bound LP Weak Duality (`smooth_rect_lp_weak_duality`, `Klauck10` §§3.3, 5):** For any
nonnegative weighted rectangle collection `ws`, dual positive weights `φ ≥ 0`, dual negative weights `ψ ≤ 0`, primal
coverage lower bound `σ` on `supp(φ)`, primal ambiguity/partition upper bound `t` on `supp(ψ)` (`t = 1` for
deterministic leaf partitions and `UAM`), and dual rectangle feasibility `rectPairSum R (φ + ψ) ≤ 1` across `ws`, `∑
p, (σ * φ p + t * ψ p) ≤ totalRectWeight ws`. -/
theorem smooth_rect_lp_weak_duality {N : ℕ} (ws : List (ℝ × SetRect (Fin N))) {φ ψ : SetPair (Fin N) → ℝ} {σ t : ℝ}
    (hw_nn : ∀ e ∈ ws, 0 ≤ e.1)
    (hφ_nn : ∀ p, 0 ≤ φ p) (hψ_np : ∀ p, ψ p ≤ 0)
    (hcov_lo : ∀ p, 0 < φ p → σ ≤ weightedCoverAt ws p)
    (hcov_hi : ∀ p, ψ p < 0 → weightedCoverAt ws p ≤ t)
    (hdual_rect : ∀ e ∈ ws, rectPairSum e.2 (fun p => φ p + ψ p) ≤ 1) :
    ∑ p : SetPair (Fin N), (σ * φ p + t * ψ p) ≤ totalRectWeight ws := by
  have hpt : ∀ p : SetPair (Fin N), σ * φ p + t * ψ p ≤ (φ p + ψ p) * weightedCoverAt ws p := by
    intro p
    have h1 : σ * φ p ≤ φ p * weightedCoverAt ws p := by
      by_cases hpos : 0 < φ p
      · have := mul_le_mul_of_nonneg_left (hcov_lo p hpos) (le_of_lt hpos); linarith
      · have hz : φ p = 0 := le_antisymm (not_lt.mp hpos) (hφ_nn p); simp [hz]
    have h2 : t * ψ p ≤ ψ p * weightedCoverAt ws p := by
      by_cases hneg : ψ p < 0
      · have hle := hcov_hi p hneg; have : (-ψ p) * weightedCoverAt ws p ≤ (-ψ p) * t :=
          mul_le_mul_of_nonneg_left hle (by linarith)
        linarith
      · have hz : ψ p = 0 := le_antisymm (hψ_np p) (not_lt.mp hneg); simp [hz]
    linarith
  calc ∑ p : SetPair (Fin N), (σ * φ p + t * ψ p)
      ≤ ∑ p : SetPair (Fin N), (φ p + ψ p) * weightedCoverAt ws p := Finset.sum_le_sum fun p _ => hpt p
    _ = (ws.map fun e => e.1 * rectPairSum e.2 (fun p => φ p + ψ p)).sum := list_sum_pair_swap ws (fun p => φ p + ψ p)
    _ ≤ (ws.map Prod.fst).sum := by
        have haux : ∀ L : List (ℝ × SetRect (Fin N)),
            (∀ e ∈ L, 0 ≤ e.1) → (∀ e ∈ L, rectPairSum e.2 (fun p => φ p + ψ p) ≤ 1) →
            (L.map fun e => e.1 * rectPairSum e.2 (fun p => φ p + ψ p)).sum ≤ (L.map Prod.fst).sum := by
          intro L
          induction L with
          | nil => intros; simp
          | cons e rest ih =>
              intro h1 h2; simp only [List.map_cons, List.sum_cons]
              have he := mul_le_mul_of_nonneg_left (h2 e List.mem_cons_self) (h1 e List.mem_cons_self)
              have hr := ih (fun x hx => h1 x (List.mem_cons_of_mem e hx))
                (fun x hx => h2 x (List.mem_cons_of_mem e hx))
              linarith
        exact haux ws hw_nn hdual_rect
/-- Bridge to `FractionalRectangleCoverCore.lp_weak_duality`: when negative partition weights vanish (`ψ = 0`), the
standard Lovász fractional-cover / packing duality holds directly. -/
theorem lovasz_cover_lp_special_case {U Q : Type} [Fintype U] [Fintype Q]
    [DecidableEq U] [DecidableEq Q] {mem : U → Q → Prop} [∀ u q, Decidable (mem u q)]
    {w : Q → ℝ} {μ : U → ℝ} (hw : IsFracCover mem w) (hμ : IsFracDual mem μ) :
    ∑ u : U, μ u ≤ ∑ q : Q, w q :=
  lp_weak_duality hw hμ
/-- A one-sided nondeterministic communication rectangle collection (`Klauck10` §2.1): a list of `MonoRect X Y Out`
rectangles labeled by non-rejecting outputs `Out`. -/
structure NondetRectFamily (X Y Out : Type) where
  rects : List (MonoRect X Y Out)
/-- Pointwise coverage count (ambiguity) of `F : NondetRectFamily X Y Out` at input `(x, y)`. -/
def NondetRectFamily.ambiguityAt {X Y Out : Type} (F : NondetRectFamily X Y Out) (x : X) (y : Y) : ℕ :=
  (F.rects.filter fun rc => rc.mem x y).length
/-- Pointwise one-sided soundness and success of `F` for a relation `Rel : X → Y → Option Out → Prop`: every
rectangle containing `(x, y)` carries a valid `some rc.val` witness, and `F.succeedsOn` holds when at least one
rectangle in `F` covers `(x, y)` (or `Rel x y none` holds on `0`-inputs with zero covering rectangles). -/
def NondetRectFamily.soundAt {X Y Out : Type} (F : NondetRectFamily X Y Out)
    (Rel : X → Y → Option Out → Prop) (x : X) (y : Y) : Prop :=
  ∀ rc ∈ F.rects, rc.mem x y = true → Rel x y (some rc.val)
/-- Boolean success event of `F` on `(x, y)` for decidable `Rel`: either some rectangle in `F` covers `(x, y)` with
a valid `some rc.val`, or no rectangle covers `(x, y)` and `Rel x y none`. -/
def NondetRectFamily.succeedsBool {X Y Out : Type} (F : NondetRectFamily X Y Out)
    (relB : X → Y → Option Out → Bool) (x : X) (y : Y) : Bool :=
  (F.rects.all fun rc => !rc.mem x y || relB x y (some rc.val)) &&
  match F.rects.find? (fun rc => rc.mem x y) with
  | some rc => relB x y (some rc.val)
  | none => relB x y none
/-- An Arthur–Merlin communication protocol (`Klauck10` §2.1): a finite public-coin distribution over
`NondetRectFamily X Y Out`. -/
abbrev AMAmbigProtocol (X Y Out : Type) := FinDist (NondetRectFamily X Y Out)
/-- Communication cost bound `≤ c` (at most `2^c` rectangles per coin) and ambiguity bound `≤ t` (at most `t`
covering rectangles per input per coin) for `P : AMAmbigProtocol X Y Out`. -/
def AMAmbigProtocol.HasCostAndAmbig {X Y Out : Type} (P : AMAmbigProtocol X Y Out) (c : ℕ) (t : ℝ) : Prop :=
  (∀ e ∈ P.entries, e.2.rects.length ≤ 2 ^ c) ∧
  (∀ e ∈ P.entries, ∀ x y, (e.2.ambiguityAt x y : ℝ) ≤ t)
/-- Success probability of `P : AMAmbigProtocol X Y Out` on `(x, y)` wrt `relB`. -/
noncomputable def AMAmbigProtocol.succProb {X Y Out : Type} (P : AMAmbigProtocol X Y Out)
    (relB : X → Y → Option Out → Bool) (x : X) (y : Y) : ℝ :=
  P.expect fun F => if F.succeedsBool relB x y then 1 else 0
/-- Every deterministic protocol `π : DetCommProtocol X Y α` partitions `X × Y` into leaf rectangles with exact
pointwise coverage count `1` matching `π.eval x y`. -/
theorem detCommLeafRects_partition_exact {X Y α : Type} (π : DetCommProtocol X Y α) (x : X) (y : Y) :
    ((detCommLeafRects π).filter fun rc => rc.mem x y).length = 1 ∧
    ∀ rc ∈ detCommLeafRects π, rc.mem x y = true → rc.val = π.eval x y := by
  induction π with
  | leaf a => simp [detCommLeafRects, MonoRect.mem, DetCommProtocol.eval]
  | alice f l r ihL ihR =>
      dsimp only [detCommLeafRects, DetCommProtocol.eval]
      rw [List.filter_append, List.length_append, List.filter_map, List.filter_map, List.length_map, List.length_map]
      cases hfx : f x
      · have hR0 : List.filter ((fun rc : MonoRect X Y α => rc.mem x y) ∘
            fun rc : MonoRect X Y α => ⟨fun x' => rc.A x' && f x', rc.B, rc.val⟩) (detCommLeafRects r) = [] :=
          List.filter_eq_nil_iff.mpr fun _ _ => by simp [MonoRect.mem, hfx]
        have hLeq : List.filter ((fun rc : MonoRect X Y α => rc.mem x y) ∘
            fun rc : MonoRect X Y α => ⟨fun x' => rc.A x' && !f x', rc.B, rc.val⟩) (detCommLeafRects l) =
            (detCommLeafRects l).filter (fun rc => rc.mem x y) :=
          List.filter_congr fun _ _ => by simp [MonoRect.mem, hfx]
        rw [hLeq, hR0, List.length_nil, Nat.add_zero]; refine ⟨ihL.1, fun rc hrc hmem => ?_⟩
        rcases List.mem_append.mp hrc with hL | hR
        · obtain ⟨rc₀, hrc₀, rfl⟩ := List.mem_map.mp hL
          simp only [MonoRect.mem, hfx, Bool.not_false, Bool.and_true] at hmem; exact ihL.2 rc₀ hrc₀ hmem
        · obtain ⟨_, _, rfl⟩ := List.mem_map.mp hR; simp [MonoRect.mem, hfx] at hmem
      · have hL0 : List.filter ((fun rc : MonoRect X Y α => rc.mem x y) ∘
            fun rc : MonoRect X Y α => ⟨fun x' => rc.A x' && !f x', rc.B, rc.val⟩) (detCommLeafRects l) = [] :=
          List.filter_eq_nil_iff.mpr fun _ _ => by simp [MonoRect.mem, hfx]
        have hReq : List.filter ((fun rc : MonoRect X Y α => rc.mem x y) ∘
            fun rc : MonoRect X Y α => ⟨fun x' => rc.A x' && f x', rc.B, rc.val⟩) (detCommLeafRects r) =
            (detCommLeafRects r).filter (fun rc => rc.mem x y) :=
          List.filter_congr fun _ _ => by simp [MonoRect.mem, hfx]
        rw [hL0, hReq, List.length_nil, Nat.zero_add]; refine ⟨ihR.1, fun rc hrc hmem => ?_⟩
        rcases List.mem_append.mp hrc with hL | hR
        · obtain ⟨_, _, rfl⟩ := List.mem_map.mp hL; simp [MonoRect.mem, hfx] at hmem
        · obtain ⟨rc₀, hrc₀, rfl⟩ := List.mem_map.mp hR
          simp only [MonoRect.mem, hfx, Bool.and_true] at hmem; exact ihR.2 rc₀ hrc₀ hmem
  | bob g l r ihL ihR =>
      dsimp only [detCommLeafRects, DetCommProtocol.eval]
      rw [List.filter_append, List.length_append, List.filter_map, List.filter_map, List.length_map, List.length_map]
      cases hgy : g y
      · have hR0 : List.filter ((fun rc : MonoRect X Y α => rc.mem x y) ∘
            fun rc : MonoRect X Y α => ⟨rc.A, fun y' => rc.B y' && g y', rc.val⟩) (detCommLeafRects r) = [] :=
          List.filter_eq_nil_iff.mpr fun _ _ => by simp [MonoRect.mem, hgy]
        have hLeq : List.filter ((fun rc : MonoRect X Y α => rc.mem x y) ∘
            fun rc : MonoRect X Y α => ⟨rc.A, fun y' => rc.B y' && !g y', rc.val⟩) (detCommLeafRects l) =
            (detCommLeafRects l).filter (fun rc => rc.mem x y) :=
          List.filter_congr fun _ _ => by simp [MonoRect.mem, hgy]
        rw [hLeq, hR0, List.length_nil, Nat.add_zero]; refine ⟨ihL.1, fun rc hrc hmem => ?_⟩
        rcases List.mem_append.mp hrc with hL | hR
        · obtain ⟨rc₀, hrc₀, rfl⟩ := List.mem_map.mp hL
          simp only [MonoRect.mem, hgy, Bool.not_false, Bool.and_true] at hmem; exact ihL.2 rc₀ hrc₀ hmem
        · obtain ⟨_, _, rfl⟩ := List.mem_map.mp hR; simp [MonoRect.mem, hgy] at hmem
      · have hL0 : List.filter ((fun rc : MonoRect X Y α => rc.mem x y) ∘
            fun rc : MonoRect X Y α => ⟨rc.A, fun y' => rc.B y' && !g y', rc.val⟩) (detCommLeafRects l) = [] :=
          List.filter_eq_nil_iff.mpr fun _ _ => by simp [MonoRect.mem, hgy]
        have hReq : List.filter ((fun rc : MonoRect X Y α => rc.mem x y) ∘
            fun rc : MonoRect X Y α => ⟨rc.A, fun y' => rc.B y' && g y', rc.val⟩) (detCommLeafRects r) =
            (detCommLeafRects r).filter (fun rc => rc.mem x y) :=
          List.filter_congr fun _ _ => by simp [MonoRect.mem, hgy]
        rw [hL0, hReq, List.length_nil, Nat.zero_add]; refine ⟨ihR.1, fun rc hrc hmem => ?_⟩
        rcases List.mem_append.mp hrc with hL | hR
        · obtain ⟨_, _, rfl⟩ := List.mem_map.mp hL; simp [MonoRect.mem, hgy] at hmem
        · obtain ⟨rc₀, hrc₀, rfl⟩ := List.mem_map.mp hR
          simp only [MonoRect.mem, hgy, Bool.and_true] at hmem; exact ihR.2 rc₀ hrc₀ hmem
/-- Convert a deterministic protocol `π : DetCommProtocol X Y (Option Out)` into an unambiguous (`t ≤ 1`)
`NondetRectFamily X Y Out` by keeping its non-`none` leaf rectangles. -/
def detCommToUnambigFamily {X Y Out : Type} (π : DetCommProtocol X Y (Option Out)) : NondetRectFamily X Y Out where
  rects := (detCommLeafRects π).filterMap fun rc =>
    match rc.val with
    | some v => some ⟨rc.A, rc.B, v⟩
    | none => none
/-- `detCommToUnambigFamily π` has `≤ 2 ^ π.ccCost` rectangles, ambiguity `≤ 1` everywhere, and `succeedsBool` at
least as large as `relB x y (π.eval x y)`. -/
theorem detCommToUnambigFamily_spec {X Y Out : Type} (π : DetCommProtocol X Y (Option Out))
    (relB : X → Y → Option Out → Bool) :
    (detCommToUnambigFamily π).rects.length ≤ 2 ^ π.ccCost ∧
    (∀ x y, (detCommToUnambigFamily π).ambiguityAt x y ≤ 1) ∧
    (∀ x y, relB x y (π.eval x y) = true → (detCommToUnambigFamily π).succeedsBool relB x y = true) := by
  have hlen : (detCommToUnambigFamily π).rects.length ≤ 2 ^ π.ccCost :=
    (List.length_filterMap_le _ _).trans (detCommLeafRects_length π).2
  have hpart : ∀ x y, ∀ rc ∈ (detCommToUnambigFamily π).rects, rc.mem x y = true → π.eval x y = some rc.val := by
    intro x y rc hrc hmem; obtain ⟨rc₀, hrc₀, hfm⟩ := List.mem_filterMap.mp hrc
    cases hv : rc₀.val <;> simp [hv] at hfm
    subst hfm; have hm₀ : rc₀.mem x y = true := hmem
    have hev := (detCommLeafRects_partition_exact π x y).2 rc₀ hrc₀ hm₀; exact hev.symm.trans hv
  have hamb : ∀ x y, (detCommToUnambigFamily π).ambiguityAt x y ≤ 1 := by
    intro x y; dsimp only [NondetRectFamily.ambiguityAt, detCommToUnambigFamily]
    have haux : ∀ L : List (MonoRect X Y (Option Out)), ((L.filterMap fun rc => match rc.val with
          | some v => some (⟨rc.A, rc.B, v⟩ : MonoRect X Y Out)
          | none => none).filter fun rc => rc.mem x y).length ≤
        (L.filter fun rc => rc.mem x y).length := by
      intro L
      induction L with
      | nil => simp
      | cons rc rest ih =>
          cases hv : rc.val with
          | none =>
              simp only [List.filterMap_cons, hv, List.filter_cons]
              rcases Bool.eq_false_or_eq_true (rc.mem x y) with hm | hm <;> simp [hm] <;> omega
          | some v =>
              simp only [List.filterMap_cons, hv, List.filter_cons]; dsimp only [MonoRect.mem] at ih ⊢
              rcases Bool.eq_false_or_eq_true (rc.A x && rc.B y) with hm | hm <;> simp [hm, ih]
    exact (haux (detCommLeafRects π)).trans (le_of_eq (detCommLeafRects_partition_exact π x y).1)
  refine ⟨hlen, hamb, fun x y hrel => ?_⟩
  dsimp only [NondetRectFamily.succeedsBool]; have hall : ((detCommToUnambigFamily π).rects.all fun rc =>
      !rc.mem x y || relB x y (some rc.val)) = true := by
    refine List.all_eq_true.mpr fun rc hrc => ?_
    cases hm : rc.mem x y
    · rfl
    · simp only [Bool.not_true, Bool.false_or]; have hev := hpart x y rc hrc hm; rwa [← hev]
  rw [hall, Bool.true_and]
  cases hf : (detCommToUnambigFamily π).rects.find? (fun rc => rc.mem x y) with
  | some rc =>
      dsimp only; have hrc := List.mem_of_find?_eq_some hf; have hm := List.find?_some hf
      rw [← hpart x y rc hrc hm]; exact hrel
  | none =>
      dsimp only; have hnone : ∀ rc ∈ (detCommToUnambigFamily π).rects, rc.mem x y = false := fun rc hrc =>
        Bool.eq_false_iff.mpr fun hm => (List.find?_eq_none.mp hf rc hrc) hm
      obtain ⟨h1, h2⟩ := detCommLeafRects_partition_exact π x y
      have hne : ((detCommLeafRects π).filter fun rc => rc.mem x y) ≠ [] := by
        intro he; rw [he] at h1; cases h1
      obtain ⟨rc₀, hrc₀_f⟩ := List.exists_mem_of_ne_nil _ hne; obtain ⟨hrc₀, hm₀⟩ := List.mem_filter.mp hrc₀_f
      have hev := h2 rc₀ hrc₀ hm₀
      cases hv : rc₀.val with
      | none => rw [← hev, hv] at hrel; exact hrel
      | some v =>
          have hmem_fm : (⟨rc₀.A, rc₀.B, v⟩ : MonoRect X Y Out) ∈ (detCommToUnambigFamily π).rects := by
            dsimp only [detCommToUnambigFamily]; exact List.mem_filterMap.mpr ⟨rc₀, hrc₀, by simp [hv]⟩
          have hfalse := hnone _ hmem_fm; have htrue : (⟨rc₀.A, rc₀.B, v⟩ : MonoRect X Y Out).mem x y = true := hm₀
          rw [htrue] at hfalse; cases hfalse
private theorem one_sub_expect_ite {α : Type} (D : FinDist α) (P : α → Prop) [DecidablePred P] :
    1 - (D.expect fun a => @ite ℝ (P a) (Classical.propDecidable _) 0 1) =
      D.expect fun a => if P a then (1 : ℝ) else 0 := by
  dsimp only [FinDist.expect]
  have haux : ∀ L : List (ℝ × α), (L.map Prod.fst).sum -
      (L.map fun e => e.1 * @ite ℝ (P e.2) (Classical.propDecidable _) 0 1).sum =
      (L.map fun e => e.1 * if P e.2 then (1 : ℝ) else 0).sum := by
    intro L; induction L with
    | nil => simp
    | cons e rest ih =>
        simp only [List.map_cons, List.sum_cons, ← ih]
        by_cases h : P e.2
        · simp [h]; ring
        · simp [h]
  rw [← haux D.entries, D.sum_one]
/-- Canonical embedding of any public-coin `RandCommProtocol X Y (Option Out)` into an unambiguous (`t = 1`)
`AMAmbigProtocol X Y Out` preserving cost and non-decreasing success probability. -/
def randCommToUAM {X Y Out : Type} (P : RandCommProtocol X Y (Option Out)) : AMAmbigProtocol X Y Out :=
  P.map detCommToUnambigFamily
/-- `randCommToUAM P` has cost `≤ P.cost`, ambiguity `≤ 1`, and success probability at least `1 - P.relErrProb`. -/
theorem randCommToUAM_spec {X Y Out : Type} (P : RandCommProtocol X Y (Option Out))
    (relB : X → Y → Option Out → Bool) :
    (randCommToUAM P).HasCostAndAmbig P.cost 1 ∧
    ∀ x y, 1 - P.relErrProb (fun x' y' o => relB x' y' o = true) x y ≤ (randCommToUAM P).succProb relB x y := by
  refine ⟨⟨fun e he => ?_, fun e he x y => ?_⟩, fun x y => ?_⟩
  · obtain ⟨e₀, he₀, rfl⟩ := List.mem_map.mp he; exact (detCommToUnambigFamily_spec e₀.2 relB).1.trans
      (Nat.pow_le_pow_right (by decide) (P.ccCost_le_cost e₀ he₀))
  · obtain ⟨e₀, _, rfl⟩ := List.mem_map.mp he; exact_mod_cast (detCommToUnambigFamily_spec e₀.2 relB).2.1 x y
  · dsimp only [AMAmbigProtocol.succProb, randCommToUAM, RandCommProtocol.relErrProb]
    rw [FinDist.expect_map, one_sub_expect_ite P (fun π => relB x y (π.eval x y) = true)]
    refine FinDist.expect_le_expect P fun e _ => ?_
    by_cases hr : relB x y (e.2.eval x y) = true
    · simp [hr, (detCommToUnambigFamily_spec e.2 relB).2.2 x y hr]
    · simp [hr]; split_ifs <;> norm_num
/-! ## Section 2: `Definition 1` Problems & `Lemma 1` Smooth Rectangle Dual on `SEARCH_k^{(N)}` -/
/-- Single-instance Boolean Non-Disjointness `NDISJ_n(x, y) = ⋁_{j ∈ Fin n} (x_j ∧ y_j)`. -/
def ndisjFn (n : ℕ) (x y : Assignment n) : Bool := decide (∃ j : Fin n, x j = true ∧ y j = true)
/-- `k`-fold Boolean Non-Disjointness `NDISJ_n^{(k)}` (`Klauck10 Definition 1(1)`). -/
def ndisjKFn (k n : ℕ) (x y : Fin k → Assignment n) : Fin k → Bool := fun i => ndisjFn n (x i) (y i)
/-- Single-instance intersection search verifier `SEARCH_1^{(n)}` (`Klauck10 Definition 1(2)` at `k = 1`): outputs
`some j` with `x j ∧ y j` when non-disjoint, and `none` when disjoint. -/
def searchSingleBool (n : ℕ) (x y : Assignment n) (out : Option (Fin n)) : Bool := match out with
  | some j => x j && y j
  | none => !ndisjFn n x y
/-- `k`-fold direct-product search verifier `SEARCH_n^{(k)}` (`Klauck10 Definition 1(2)`). -/
def searchProdBool (k n : ℕ) (x y : Fin k → Assignment n) (out : Fin k → Option (Fin n)) : Bool :=
  decide (∀ i : Fin k, searchSingleBool n (x i) (y i) (out i) = true)
/-- `k`-element intersection search verifier `SEARCH_k^{(N)}` (`Klauck10 Definition 1(3)`): when `|x ∩ y| ≥ k`,
outputs `some I` with `|I| = k` and `I ⊆ x ∩ y`; when `|x ∩ y| < k`, outputs `none`. -/
def searchSubBool (k N : ℕ) (x y : Assignment N) (out : Option (Finset (Fin N))) : Bool := match out with
  | some I => decide (I.card = k ∧ ∀ j ∈ I, x j = true ∧ y j = true)
  | none => decide (interCardAssign x y < k)
/-- Total `CommRel` packaging of `SEARCH_k^{(N)}` anchoring on `FractionalRectangleCoverCore`. -/
def searchSubCommRel (k N : ℕ) : CommRel (Assignment N) (Assignment N) (Option (Finset (Fin N))) :=
  CommRel.ofTotal (fun x y o => searchSubBool k N x y o = true) fun x y => by
    by_cases hlt : interCardAssign x y < k
    · exact ⟨none, by simp [searchSubBool, hlt]⟩
    · have hge : k ≤ (assignToFinset x ∩ assignToFinset y).card := by
        rw [← interCardAssign_eq_card_inter]; omega
      obtain ⟨I, hIsub, hIk⟩ := Finset.exists_subset_card_eq hge; refine ⟨some I, ?_⟩
      simp only [searchSubBool, decide_eq_true_eq]; refine ⟨hIk, fun j hj => ?_⟩
      have hjAB := Finset.mem_inter.mp (hIsub hj)
      exact ⟨(Finset.mem_filter.mp hjAB.1).2, (Finset.mem_filter.mp hjAB.2).2⟩
/-- Verified `k`-witness rectangle predicate `R_v` (`Klauck10` §3.3): every `(A, B)` in `R` contains a fixed
`k`-element subset `I ⊆ A ∩ B`. -/
def IsVerifiedKRect (k N : ℕ) (R : SetRect (Fin N)) : Prop :=
  ∃ I : Finset (Fin N), I.card = k ∧ ∀ A B, R.mem A B = true → I ⊆ A ∧ I ⊆ B
/-- Zero-overhead witness-pruning map converting any `MonoRect (Assignment N) (Assignment N) (Finset (Fin N))` with
`|rc.val| = k` into a verified `SetRect (Fin N)` in `R_v`. -/
def pruneMonoRectToVerified {N : ℕ}
    (rc : MonoRect (Assignment N) (Assignment N) (Finset (Fin N))) : SetRect (Fin N) :=
  ({ PA := fun A => rc.A (finsetToAssign A)
     PB := fun B => rc.B (finsetToAssign B) } : SetRect (Fin N)).restrictTo rc.val
/-- Every pruned rectangle `pruneMonoRectToVerified rc` with `rc.val.card = k` satisfies `IsVerifiedKRect k N`. -/
theorem pruneMonoRectToVerified_isVerified {k N : ℕ}
    (rc : MonoRect (Assignment N) (Assignment N) (Finset (Fin N))) (hcard : rc.val.card = k) :
    IsVerifiedKRect k N (pruneMonoRectToVerified rc) := by
  refine ⟨rc.val, hcard, fun A B hmem => ?_⟩
  dsimp only [pruneMonoRectToVerified, SetRect.restrictTo, SetRect.mem] at hmem
  obtain ⟨h1, h2⟩ := Bool.and_eq_true_iff.mp hmem
  exact ⟨of_decide_eq_true (Bool.and_eq_true_iff.mp h1).1, of_decide_eq_true (Bool.and_eq_true_iff.mp h2).1⟩
/-- Pointwise dual positive weight `φ_{A, B} = 2^B · μ_{k, n+k, m+k}(A, B)` (`Klauck10` §3.4). -/
noncomputable def dualPhi (k n m : ℕ) (p : SetPair (Fin (n + k))) : ℝ :=
  (2 : ℝ) ^ (n / 2 ^ 22) * muOn (Finset.univ : Finset (Fin (n + k))) k (m + k) p
/-- Pointwise dual negative weight `ψ_{A, B} = -2^B · (5 / 6)^k · μ_{2k, n+k, m+k}(A, B)` (`Klauck10` §3.4 with
Stirling-free `(5 / 6)^k` factor valid for all `k ≥ 1`). -/
noncomputable def dualPsi (k n m : ℕ) (p : SetPair (Fin (n + k))) : ℝ :=
  -(2 : ℝ) ^ (n / 2 ^ 22) * (5 / 6 : ℝ) ^ k * muOn (Finset.univ : Finset (Fin (n + k))) (2 * k) (m + k) p
/-- Identity equating `rectPairSum R (c * muOn ...)` with `c * muRectOn ...`. -/
theorem rectPairSum_muOn_eq_muRectOn {N k M : ℕ} (R : SetRect (Fin N)) (c : ℝ) :
    rectPairSum R (fun p => c * muOn (Finset.univ : Finset (Fin N)) k M p) =
      c * muRectOn (Finset.univ : Finset (Fin N)) k M R := by
  dsimp only [rectPairSum]; rw [muRectOn_eq_sum_muOn, Finset.mul_sum]
  have hsub : ∑ p ∈ interSupportOn (Finset.univ : Finset (Fin N)) k M,
      c * (if R.mem p.1 p.2 = true then muOn (Finset.univ : Finset (Fin N)) k M p else 0) =
      ∑ p : SetPair (Fin N), if R.mem p.1 p.2 = true then c * muOn (Finset.univ : Finset (Fin N)) k M p else 0 := by
    rw [← Finset.sum_subset (s₁ := interSupportOn (Finset.univ : Finset (Fin N)) k M)
      (s₂ := Finset.univ) (Finset.subset_univ _) fun p _ hp => by simp [muOn, hp]]
    refine Finset.sum_congr rfl fun p _ => ?_
    cases R.mem p.1 p.2 <;> simp
  exact hsub.symm
/-- **Dual Rectangle Feasibility (`dual_witness_rect_feasible`, `Klauck10` §3.4):** For every `k ≥ 1`, `m ≥ 2 ^ 24`,
`4 * m - 1 ≤ n ≤ 4 * m + 3`, `k ≤ n / 2 ^ 22`, and every verified rectangle `R` (`IsVerifiedKRect k (n + k) R`),
`rectPairSum R (dualPhi + dualPsi) ≤ 1` (and `≤ 0` whenever `R` has `μ_{k, n+k, m+k}`-measure `> 2^{-(n / 2 ^
22)}`). -/
theorem dual_witness_rect_feasible {k n m : ℕ} (hk1 : 1 ≤ k) (hm : 2 ^ 24 ≤ m)
    (hn_lo : 4 * m - 1 ≤ n) (hn_hi : n ≤ 4 * m + 3) (hk_hi : k ≤ n / 2 ^ 22)
    {R : SetRect (Fin (n + k))} (hR : IsVerifiedKRect k (n + k) R) :
    rectPairSum R (fun p => dualPhi k n m p + dualPsi k n m p) ≤ 1 := by
  let U : Finset (Fin (n + k)) := Finset.univ
  have hUc : U.card = n + k := (by dsimp only [U]; rw [Finset.card_univ, Fintype.card_fin])
  have hsplit : rectPairSum R (fun p => dualPhi k n m p + dualPsi k n m p) =
      (2 : ℝ) ^ (n / 2 ^ 22) * muRectOn U k (m + k) R -
      (2 : ℝ) ^ (n / 2 ^ 22) * (5 / 6 : ℝ) ^ k * muRectOn U (2 * k) (m + k) R := by
    dsimp only [rectPairSum, dualPhi, dualPsi]; have hadd : ∑ p : SetPair (Fin (n + k)), (if R.mem p.1 p.2 = true then
          (2 : ℝ) ^ (n / 2 ^ 22) * muOn U k (m + k) p +
          (-(2 : ℝ) ^ (n / 2 ^ 22) * (5 / 6 : ℝ) ^ k * muOn U (2 * k) (m + k) p) else 0) =
        rectPairSum R (fun p => (2 : ℝ) ^ (n / 2 ^ 22) * muOn U k (m + k) p) +
        rectPairSum R (fun p =>
          (-(2 : ℝ) ^ (n / 2 ^ 22) * (5 / 6 : ℝ) ^ k) * muOn U (2 * k) (m + k) p) := by
      dsimp only [rectPairSum]; rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun p _ => ?_; cases R.mem p.1 p.2 <;> simp
    rw [hadd, rectPairSum_muOn_eq_muRectOn, rectPairSum_muOn_eq_muRectOn]; ring
  rw [hsplit]
  let B := n / 2 ^ 22
  by_cases hsmall : muRectOn U k (m + k) R ≤ (1 / 2 : ℝ) ^ B
  · have h1 : (2 : ℝ) ^ B * muRectOn U k (m + k) R ≤ 1 := by
      calc (2 : ℝ) ^ B * muRectOn U k (m + k) R
          ≤ (2 : ℝ) ^ B * (1 / 2 : ℝ) ^ B := mul_le_mul_of_nonneg_left hsmall (by positivity)
        _ = ((2 : ℝ) * (1 / 2 : ℝ)) ^ B := (mul_pow _ _ _).symm
        _ = 1 := by norm_num
    have h2 : 0 ≤ (2 : ℝ) ^ B * (5 / 6 : ℝ) ^ k * muRectOn U (2 * k) (m + k) R :=
      mul_nonneg (by positivity) (muRectOn_nonneg U (2 * k) (m + k) R)
    dsimp only [B] at h1 h2; linarith
  · replace hsmall : (1 / 2 : ℝ) ^ B < muRectOn U k (m + k) R := lt_of_not_ge hsmall
    obtain ⟨I, hIk, hIsub⟩ := hR; have hIU : I ⊆ U := Finset.subset_univ I
    have hUIc : (U \ I).card = n := by rw [Finset.card_sdiff_of_subset hIU, hUc, hIk]; omega
    have hrest_eq : ∀ r M : ℕ, muRectOn U r M (R.restrictTo I) = muRectOn U r M R := by
      intro r M; dsimp only [muRectOn]
      refine congrArg (fun s : Finset (SetPair (Fin (n + k))) => (s.card : ℝ) / _) ?_
      ext ⟨A, B⟩; simp only [Finset.mem_filter, and_congr_right_iff]; intro _
      dsimp only [SetRect.restrictTo, SetRect.mem]
      by_cases hmR : R.mem A B = true
      · obtain ⟨hIA, hIB⟩ := hIsub A B hmR
        obtain ⟨hPA, hPB⟩ := Bool.and_eq_true_iff.mp hmR; simp [decide_eq_true hIA, decide_eq_true hIB, hPA, hPB]
      · constructor
        · intro htr; obtain ⟨h1, h2⟩ := Bool.and_eq_true_iff.mp htr; exact False.elim (hmR (by
            dsimp only [SetRect.mem]; rw [(Bool.and_eq_true_iff.mp h1).2, (Bool.and_eq_true_iff.mp h2).2]; rfl))
        · intro h; exact False.elim (hmR h)
    have hp2 := lemma4_part2_k_to_zero (m := m) hUc hIU hIk (by omega) R; rw [hrest_eq] at hp2
    have hch_ge1 : (1 : ℝ) ≤ (Nat.choose (n + k) k : ℝ) := by
      exact_mod_cast Nat.succ_le_of_lt (Nat.choose_pos (by omega))
    have hch_pos : (0 : ℝ) < (Nat.choose (n + k) k : ℝ) := (by linarith)
    have hmu0_eq : muRectOn (U \ I) 0 m (R.projectOut I) = (Nat.choose (n + k) k : ℝ) * muRectOn U k (m + k) R := by
      rw [hp2, ← mul_assoc, mul_one_div_cancel (ne_of_gt hch_pos), one_mul]
    have hR'_large : muRectOn (U \ I) 0 m (R.projectOut I) ≥ (1 / 2 : ℝ) ^ ((U \ I).card / 2 ^ 22) := by
      rw [hUIc, hmu0_eq]
      calc (1 / 2 : ℝ) ^ B = 1 * (1 / 2 : ℝ) ^ B := (one_mul _).symm
        _ ≤ (Nat.choose (n + k) k : ℝ) * muRectOn U k (m + k) R :=
            mul_le_mul hch_ge1 (le_of_lt hsmall) (by positivity) (by positivity)
    have hlem5 := (lem_5_intersection_sampling (U \ I) hm (by rw [hUIc]; exact hn_lo)
      (by rw [hUIc]; exact hn_hi) hk1 (by rw [hUIc]; exact hk_hi) (R.projectOut I) hR'_large).1
    have hp1 := lemma4_part1_two_k (m := m) hUc hIU hIk (by omega) (by omega) R; rw [hrest_eq] at hp1
    have h2k_pos : (0 : ℝ) < (Nat.choose (n + k) (2 * k) : ℝ) := Nat.cast_pos.mpr (Nat.choose_pos (by omega))
    have hratio : ((Nat.choose n k : ℝ) / (Nat.choose (n + k) (2 * k) : ℝ)) *
        (Nat.choose (n + k) k : ℝ) = (Nat.choose (2 * k) k : ℝ) := by
      have hid : (Nat.choose n k : ℝ) * (Nat.choose (n + k) k : ℝ) =
          (Nat.choose (n + k) (2 * k) : ℝ) * (Nat.choose (2 * k) k : ℝ) := by
        exact_mod_cast choose_two_k_ratio n k (by omega)
      rw [div_mul_eq_mul_div, hid, mul_div_cancel_left₀ _ (ne_of_gt h2k_pos)]
    have hmu2k_ge : muRectOn U (2 * k) (m + k) R ≥ (6 / 5 : ℝ) ^ k * muRectOn U k (m + k) R := by
      have h1 : muRectOn U (2 * k) (m + k) R ≥ ((9 / 10 : ℝ) * dualRatioSeq k) * muRectOn U k (m + k) R := by
        have hm1 := mul_le_mul_of_nonneg_left hlem5
          (div_nonneg (Nat.cast_nonneg (Nat.choose n k)) (le_of_lt h2k_pos))
        rw [hmu0_eq] at hm1; dsimp only [dualRatioSeq]
        calc muRectOn U (2 * k) (m + k) R
            = ((Nat.choose n k : ℝ) / (Nat.choose (n + k) (2 * k) : ℝ)) *
                muRectOn (U \ I) k m (R.projectOut I) := hp1
          _ ≥ ((Nat.choose n k : ℝ) / (Nat.choose (n + k) (2 * k) : ℝ)) *
                ((9 / 10 : ℝ) * (2 / 3 : ℝ) ^ k * ((Nat.choose (n + k) k : ℝ) * muRectOn U k (m + k) R)) := hm1
          _ = (9 / 10 : ℝ) * ((((Nat.choose n k : ℝ) / (Nat.choose (n + k) (2 * k) : ℝ)) *
                (Nat.choose (n + k) k : ℝ)) * (2 / 3 : ℝ) ^ k) * muRectOn U k (m + k) R := by ring
          _ = ((9 / 10 : ℝ) * ((Nat.choose (2 * k) k : ℝ) * (2 / 3 : ℝ) ^ k)) *
                muRectOn U k (m + k) R := by rw [hratio]
      exact le_trans (mul_le_mul_of_nonneg_right (nine_tenths_dualRatioSeq_ge k hk1).2
        (muRectOn_nonneg U k (m + k) R)) h1
    have hcancel : (5 / 6 : ℝ) ^ k * (6 / 5 : ℝ) ^ k = 1 := by
      rw [← mul_pow]; norm_num
    have hneg : (2 : ℝ) ^ B * muRectOn U k (m + k) R -
        (2 : ℝ) ^ B * (5 / 6 : ℝ) ^ k * muRectOn U (2 * k) (m + k) R ≤ 0 := by
      have hm2 := mul_le_mul_of_nonneg_left hmu2k_ge (show 0 ≤ (2 : ℝ) ^ B * (5 / 6 : ℝ) ^ k by positivity)
      have heq : ((2 : ℝ) ^ B * (5 / 6 : ℝ) ^ k) * ((6 / 5 : ℝ) ^ k * muRectOn U k (m + k) R) =
          (2 : ℝ) ^ B * ((5 / 6 : ℝ) ^ k * (6 / 5 : ℝ) ^ k) * muRectOn U k (m + k) R := by ring
      rw [heq, hcancel, mul_one] at hm2; linarith
    dsimp only [B] at hneg; linarith
/-- Extract weighted verified `k`-witness rectangles from an `AMAmbigProtocol` solving `SEARCH_k^{(N)}` by pruning
each `rc.val.card = k` rectangle to `pruneMonoRectToVerified rc`. -/
def amToWeightedVerifiedRects {k N : ℕ} (P : AMAmbigProtocol (Assignment N) (Assignment N) (Finset (Fin N))) :
    List (ℝ × SetRect (Fin N)) :=
  P.entries.flatMap fun e =>
    (e.2.rects.filter fun rc => decide (rc.val.card = k)).map fun rc => (e.1, pruneMonoRectToVerified rc)
private theorem scale_pruned_sum {N : ℕ} (p : SetPair (Fin N)) (w : ℝ)
    (M : List (MonoRect (Assignment N) (Assignment N) (Finset (Fin N)))) :
    ((M.map fun rc => (w, pruneMonoRectToVerified rc)).map fun q => if q.2.mem p.1 p.2 = true then q.1 else 0).sum =
    w * (M.map fun rc =>
      if (pruneMonoRectToVerified rc).mem p.1 p.2 = true then (1 : ℝ) else 0).sum := by
  induction M with
  | nil => simp
  | cons _ _ ihr => simp only [List.map_cons, List.sum_cons, ihr, mul_add]; split_ifs <;> ring
/-- Primal nonnegativity, `IsVerifiedKRect` membership, `2^c` total weight, `T_{k, N}` coverage, and `≤ t` pointwise
ambiguity for `amToWeightedVerifiedRects P`. -/
theorem amToWeightedVerifiedRects_props {k N c : ℕ} {t σ : ℝ}
    (P : AMAmbigProtocol (Assignment N) (Assignment N) (Finset (Fin N)))
    (hca : P.HasCostAndAmbig c t)
    (hsucc : ∀ x y, interCardAssign x y = k → σ ≤ P.succProb (searchSubBool k N) x y) :
    (∀ w ∈ amToWeightedVerifiedRects (k := k) P, 0 ≤ w.1) ∧
    (∀ w ∈ amToWeightedVerifiedRects (k := k) P, IsVerifiedKRect k N w.2) ∧
    totalRectWeight (amToWeightedVerifiedRects (k := k) P) ≤ (2 : ℝ) ^ c ∧
    (∀ p : SetPair (Fin N), (p.1 ∩ p.2).card = k → σ ≤ weightedCoverAt (amToWeightedVerifiedRects (k := k) P) p) ∧
    (∀ p : SetPair (Fin N), weightedCoverAt (amToWeightedVerifiedRects (k := k) P) p ≤ t) := by
  refine ⟨fun w hw => ?_, fun w hw => ?_, ?_, fun p hp_card => ?_, fun p => ?_⟩
  · obtain ⟨e, he, hmap⟩ := List.mem_flatMap.mp hw; obtain ⟨_, _, rfl⟩ := List.mem_map.mp hmap; exact P.nonneg e he
  · obtain ⟨_, _, hmap⟩ := List.mem_flatMap.mp hw; obtain ⟨rc, hrcf, rfl⟩ := List.mem_map.mp hmap
    exact pruneMonoRectToVerified_isVerified rc (of_decide_eq_true (List.mem_filter.mp hrcf).2)
  · dsimp only [totalRectWeight, amToWeightedVerifiedRects]
    have haux : ∀ L : List (ℝ × NondetRectFamily (Assignment N) (Assignment N) (Finset (Fin N))),
        (∀ e ∈ L, 0 ≤ e.1) → (∀ e ∈ L, e.2.rects.length ≤ 2 ^ c) →
        ((L.flatMap fun e => (e.2.rects.filter fun rc => decide (rc.val.card = k)).map fun rc =>
          (e.1, pruneMonoRectToVerified rc)).map Prod.fst).sum ≤
        (L.map Prod.fst).sum * (2 : ℝ) ^ c := by
      intro L; induction L with
      | nil => intros; simp
      | cons e rest ih =>
          intro hnn hlen
          rw [List.flatMap_cons, List.map_append, List.sum_append, List.map_cons, List.sum_cons, add_mul]
          have hr := ih (fun x hx => hnn x (List.mem_cons_of_mem e hx))
            (fun x hx => hlen x (List.mem_cons_of_mem e hx))
          have hfl : ((e.2.rects.filter fun rc => decide (rc.val.card = k)).map fun rc =>
              (e.1, pruneMonoRectToVerified rc)).map Prod.fst =
              List.replicate (e.2.rects.filter fun rc => decide (rc.val.card = k)).length e.1 := by
            rw [List.map_map]; induction (e.2.rects.filter fun rc => decide (rc.val.card = k)) with
            | nil => rfl
            | cons _ _ ihr => simp [List.replicate, ihr]
          rw [hfl, List.sum_replicate, nsmul_eq_mul, mul_comm _ e.1]
          have hllen : (((e.2.rects.filter fun rc => decide (rc.val.card = k)).length : ℕ) : ℝ) ≤ (2 : ℝ) ^ c := by
            have hle := (List.length_filter_le (fun rc => decide (rc.val.card = k)) e.2.rects).trans
              (hlen e List.mem_cons_self)
            exact_mod_cast hle
          have he := mul_le_mul_of_nonneg_left hllen (hnn e List.mem_cons_self); linarith
    simpa [P.sum_one] using haux P.entries P.nonneg hca.1
  · let x := finsetToAssign p.1; let y := finsetToAssign p.2
    have hxy_inter : interCardAssign x y = k := by
      rw [interCardAssign_eq_card_inter, assignToFinset_finsetToAssign, assignToFinset_finsetToAssign, hp_card]
    have hnn_map : ∀ M : List (MonoRect (Assignment N) (Assignment N) (Finset (Fin N))), 0 ≤ (M.map fun rc =>
          if (pruneMonoRectToVerified rc).mem p.1 p.2 = true then (1 : ℝ) else 0).sum := by
      intro M; induction M with
      | nil => simp
      | cons _ _ ihr => simp only [List.map_cons, List.sum_cons]; split_ifs <;> linarith
    have hF_cov : ∀ F : NondetRectFamily (Assignment N) (Assignment N) (Finset (Fin N)),
        (if F.succeedsBool (searchSubBool k N) x y then (1 : ℝ) else 0) ≤
        (((F.rects.filter fun rc => decide (rc.val.card = k)).map fun rc =>
          if (pruneMonoRectToVerified rc).mem p.1 p.2 = true then (1 : ℝ) else 0).sum) := by
      intro F
      by_cases hs : F.succeedsBool (searchSubBool k N) x y = true
      · simp only [hs, ↓reduceIte]; dsimp only [NondetRectFamily.succeedsBool] at hs
        obtain ⟨_, hfind⟩ := Bool.and_eq_true_iff.mp hs
        cases hf : F.rects.find? (fun rc => rc.mem x y) with
        | none => rw [hf] at hfind; simp [searchSubBool, hxy_inter] at hfind
        | some rc₀ =>
            rw [hf] at hfind; simp only [searchSubBool, decide_eq_true_eq] at hfind
            have hrc₀_filt : rc₀ ∈ F.rects.filter (fun rc => decide (rc.val.card = k)) :=
              List.mem_filter.mpr ⟨List.mem_of_find?_eq_some hf, decide_eq_true hfind.1⟩
            have hp_mem : (pruneMonoRectToVerified rc₀).mem p.1 p.2 = true := by
              dsimp only [pruneMonoRectToVerified, SetRect.restrictTo, SetRect.mem]
              have hrc₀_xy : rc₀.mem x y = true :=
                @List.find?_some _ (fun rc : MonoRect (Assignment N) (Assignment N) (Finset (Fin N)) => rc.mem x y)
                  _ _ hf
              obtain ⟨hA, hB⟩ := Bool.and_eq_true_iff.mp hrc₀_xy; dsimp only [x, y] at hA hB
              have hIA : rc₀.val ⊆ p.1 := fun j hj => by
                simpa [x, finsetToAssign] using (hfind.2 j hj).1
              have hIB : rc₀.val ⊆ p.2 := fun j hj => by
                simpa [y, finsetToAssign] using (hfind.2 j hj).2
              simp [decide_eq_true hIA, decide_eq_true hIB, hA, hB]
            have h1_le : ∀ L : List (MonoRect (Assignment N) (Assignment N) (Finset (Fin N))),
                rc₀ ∈ L → (1 : ℝ) ≤ (L.map fun rc =>
                  if (pruneMonoRectToVerified rc).mem p.1 p.2 = true then (1 : ℝ) else 0).sum := by
              intro L; induction L with
              | nil => intro h; cases h
              | cons a rest ih =>
                  intro hm; simp only [List.map_cons, List.sum_cons]; have hrnn := hnn_map rest
                  rcases List.mem_cons.mp hm with rfl | hmr
                  · simp [hp_mem]; linarith
                  · have := ih hmr; split_ifs <;> linarith
            exact h1_le _ hrc₀_filt
      · simp only [hs, Bool.false_eq_true, ↓reduceIte]; exact hnn_map _
    refine le_trans (hsucc x y hxy_inter) ?_
    dsimp only [AMAmbigProtocol.succProb, FinDist.expect, weightedCoverAt, amToWeightedVerifiedRects]
    have haux : ∀ L : List (ℝ × NondetRectFamily (Assignment N) (Assignment N) (Finset (Fin N))),
        (∀ e ∈ L, 0 ≤ e.1) →
        (L.map fun e => e.1 * if e.2.succeedsBool (searchSubBool k N) x y then (1 : ℝ) else 0).sum ≤
        ((L.flatMap fun e => (e.2.rects.filter fun rc => decide (rc.val.card = k)).map fun rc =>
          (e.1, pruneMonoRectToVerified rc)).map fun w =>
          if w.2.mem p.1 p.2 = true then w.1 else 0).sum := by
      intro L; induction L with
      | nil => intros; simp
      | cons e rest ih =>
          intro hnn
          rw [List.map_cons, List.sum_cons, List.flatMap_cons, List.map_append, List.sum_append, scale_pruned_sum]
          have hr := ih fun q hq => hnn q (List.mem_cons_of_mem e hq)
          have he := mul_le_mul_of_nonneg_left (hF_cov e.2) (hnn e List.mem_cons_self); linarith
    exact haux P.entries P.nonneg
  · let x := finsetToAssign p.1; let y := finsetToAssign p.2
    have hF_amb : ∀ F : NondetRectFamily (Assignment N) (Assignment N) (Finset (Fin N)),
        (((F.rects.filter fun rc => decide (rc.val.card = k)).map fun rc =>
          if (pruneMonoRectToVerified rc).mem p.1 p.2 = true then (1 : ℝ) else 0).sum) ≤
        (F.ambiguityAt x y : ℝ) := by
      intro F; dsimp only [NondetRectFamily.ambiguityAt]
      have haux : ∀ M : List (MonoRect (Assignment N) (Assignment N) (Finset (Fin N))),
          ((M.filter fun rc => decide (rc.val.card = k)).map fun rc =>
            if (pruneMonoRectToVerified rc).mem p.1 p.2 = true then (1 : ℝ) else 0).sum ≤
          ((M.filter fun rc => rc.mem x y).length : ℝ) := by
        intro M; induction M with
        | nil => simp
        | cons a rest ih =>
            by_cases hk : decide (a.val.card = k) = true
            · simp only [List.filter_cons, hk, ↓reduceIte, List.map_cons, List.sum_cons]
              by_cases hm : (pruneMonoRectToVerified a).mem p.1 p.2 = true
              · have hxy : a.mem x y = true := by
                  dsimp only [pruneMonoRectToVerified, SetRect.restrictTo, SetRect.mem] at hm
                  obtain ⟨h1, h2⟩ := Bool.and_eq_true_iff.mp hm; dsimp only [MonoRect.mem]
                  rw [(Bool.and_eq_true_iff.mp h1).2, (Bool.and_eq_true_iff.mp h2).2]; rfl
                simp only [hm, hxy, ↓reduceIte, List.length_cons]; push_cast; linarith
              · simp only [hm, Bool.false_eq_true, ↓reduceIte, zero_add]
                rcases Bool.eq_false_or_eq_true (a.mem x y) with hxy | hxy <;>
                  simp [hxy] <;> linarith
            · simp only [List.filter_cons, Bool.eq_false_iff.mpr hk, Bool.false_eq_true, ↓reduceIte]
              rcases Bool.eq_false_or_eq_true (a.mem x y) with hxy | hxy <;>
                simp [hxy] <;> linarith
      exact haux F.rects
    dsimp only [weightedCoverAt, amToWeightedVerifiedRects]; rw [← mul_one t, ← P.sum_one, mul_comm t]
    have haux : ∀ L : List (ℝ × NondetRectFamily (Assignment N) (Assignment N) (Finset (Fin N))),
        (∀ e ∈ L, 0 ≤ e.1) → (∀ e ∈ L, (e.2.ambiguityAt x y : ℝ) ≤ t) →
        ((L.flatMap fun e => (e.2.rects.filter fun rc => decide (rc.val.card = k)).map fun rc =>
          (e.1, pruneMonoRectToVerified rc)).map fun w =>
          if w.2.mem p.1 p.2 = true then w.1 else 0).sum ≤
        (L.map Prod.fst).sum * t := by
      intro L; induction L with
      | nil => intros; simp
      | cons e rest ih =>
          intro hnn hamb; rw [List.flatMap_cons, List.map_append, List.sum_append, List.map_cons, List.sum_cons,
            add_mul, scale_pruned_sum]
          have hr := ih (fun q hq => hnn q (List.mem_cons_of_mem e hq))
            (fun q hq => hamb q (List.mem_cons_of_mem e hq))
          have he := mul_le_mul_of_nonneg_left
            ((hF_amb e.2).trans (hamb e List.mem_cons_self)) (hnn e List.mem_cons_self); linarith
    exact haux P.entries P.nonneg fun e he => hca.2 e he x y
private theorem lem_1_weighted_verified_rects {k N c : ℕ} {t σ : ℝ} (hk1 : 1 ≤ k)
    (hkN : 2 ^ 26 * k ≤ N) (hc : c ≤ N / 2 ^ 26) (ws : List (ℝ × SetRect (Fin N)))
    (hwnn : ∀ w ∈ ws, 0 ≤ w.1) (hwver : ∀ w ∈ ws, IsVerifiedKRect k N w.2)
    (hwtot : totalRectWeight ws ≤ (2 : ℝ) ^ c)
    (hcov_lo : ∀ p : SetPair (Fin N), (p.1 ∩ p.2).card = k → σ ≤ weightedCoverAt ws p)
    (hcov_hi : ∀ p : SetPair (Fin N), weightedCoverAt ws p ≤ t) :
    σ ≤ t * (5 / 6 : ℝ) ^ k + (1 / 4096 : ℝ) ^ k := by
  obtain ⟨n, rfl⟩ : ∃ n, N = n + k := ⟨N - k, (Nat.sub_add_cancel (by omega : k ≤ N)).symm⟩
  let m := (n + 1) / 4
  have hm : 2 ^ 24 ≤ m := (by dsimp only [m]; omega); have hn_lo : 4 * m - 1 ≤ n := (by dsimp only [m]; omega)
  have hn_hi : n ≤ 4 * m + 3 := (by dsimp only [m]; omega); have hk_hi : k ≤ n / 2 ^ 22 := (by omega)
  let B := n / 2 ^ 22
  have hφ_nn : ∀ p, 0 ≤ dualPhi k n m p := fun p => by
    dsimp only [dualPhi, muOn]; split_ifs <;> positivity
  have hψ_np : ∀ p, dualPsi k n m p ≤ 0 := fun p => by
    dsimp only [dualPsi, muOn]
    split_ifs
    · have : 0 ≤ (2 : ℝ) ^ B * (5 / 6 : ℝ) ^ k *
          ((interSupportOn (Finset.univ : Finset (Fin (n + k))) (2 * k) (m + k)).card : ℝ)⁻¹ := by
        positivity
      dsimp only [B] at this; linarith
    · norm_num
  have hdual := smooth_rect_lp_weak_duality ws (φ := dualPhi k n m) (ψ := dualPsi k n m)
    (σ := σ) (t := t) hwnn hφ_nn hψ_np
    (fun p hpos => by
      dsimp only [dualPhi, muOn] at hpos
      split_ifs at hpos with hp
      · exact hcov_lo p (Finset.mem_filter.mp hp).2
      · simp at hpos)
    (fun p _ => hcov_hi p)
    (fun e he => dual_witness_rect_feasible hk1 hm hn_lo hn_hi hk_hi (hwver e he))
  have hU : (Finset.univ : Finset (Fin (n + k))).card = n + k := by
    rw [Finset.card_univ, Fintype.card_fin]
  have hsum_phi : ∑ p : SetPair (Fin (n + k)), dualPhi k n m p = (2 : ℝ) ^ B := by
    dsimp only [dualPhi]; rw [← Finset.mul_sum]
    have hsub : ∑ p : SetPair (Fin (n + k)), muOn (Finset.univ : Finset (Fin (n + k))) k (m + k) p =
        ∑ p ∈ interSupportOn (Finset.univ : Finset (Fin (n + k))) k (m + k),
          muOn (Finset.univ : Finset (Fin (n + k))) k (m + k) p :=
      (Finset.sum_subset (Finset.subset_univ _) fun p _ hp => by simp [muOn, hp]).symm
    rw [hsub, sum_muOn_eq_one _ (by omega) (by rw [hU]; omega), mul_one]
  have hsum_psi : ∑ p : SetPair (Fin (n + k)), dualPsi k n m p = -(2 : ℝ) ^ B * (5 / 6 : ℝ) ^ k := by
    dsimp only [dualPsi]; rw [← Finset.mul_sum]
    have hsub : ∑ p : SetPair (Fin (n + k)), muOn (Finset.univ : Finset (Fin (n + k))) (2 * k) (m + k) p =
        ∑ p ∈ interSupportOn (Finset.univ : Finset (Fin (n + k))) (2 * k) (m + k),
          muOn (Finset.univ : Finset (Fin (n + k))) (2 * k) (m + k) p :=
      (Finset.sum_subset (Finset.subset_univ _) fun p _ hp => by simp [muOn, hp]).symm
    rw [hsub, sum_muOn_eq_one _ (by omega) (by rw [hU]; omega), mul_one]
  have hobj : ∑ p : SetPair (Fin (n + k)), (σ * dualPhi k n m p + t * dualPsi k n m p) =
      (2 : ℝ) ^ B * (σ - t * (5 / 6 : ℝ) ^ k) := by
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hsum_phi, hsum_psi]; ring
  rw [hobj] at hdual; have htot := hdual.trans hwtot; have hBc : 12 * k + c ≤ B := (by dsimp only [B]; omega)
  have hratio : (2 : ℝ) ^ c / (2 : ℝ) ^ B ≤ (1 / 4096 : ℝ) ^ k := by
    have hBpos : (0 : ℝ) < (2 : ℝ) ^ B := (by positivity); rw [div_le_iff₀ hBpos]
    have h4096 : (1 / 4096 : ℝ) ^ k = (1 / 2 : ℝ) ^ (12 * k) := by
      have : (1 / 4096 : ℝ) = (1 / 2 : ℝ) ^ 12 := (by norm_num); rw [this, ← pow_mul]
    rw [h4096]
    calc (2 : ℝ) ^ c = 1 * (2 : ℝ) ^ c := (one_mul _).symm
      _ = ((1 / 2 : ℝ) ^ (12 * k) * (2 : ℝ) ^ (12 * k)) * (2 : ℝ) ^ c := by
          have : (1 / 2 : ℝ) ^ (12 * k) * (2 : ℝ) ^ (12 * k) = 1 := by
            rw [← mul_pow]; norm_num
          rw [this]
      _ = (1 / 2 : ℝ) ^ (12 * k) * (2 : ℝ) ^ (12 * k + c) := by rw [pow_add]; ring
      _ ≤ (1 / 2 : ℝ) ^ (12 * k) * (2 : ℝ) ^ B :=
          mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by norm_num) hBc) (by positivity)
  have hBpos : (0 : ℝ) < (2 : ℝ) ^ B := (by positivity)
  have hdiv : σ - t * (5 / 6 : ℝ) ^ k ≤ (2 : ℝ) ^ c / (2 : ℝ) ^ B := by
    rw [le_div_iff₀ hBpos]; linarith
  linarith
/-- **`Lemma 1` for Limited-Ambiguity `AM_t` on `SEARCH_k^{(N)}` (`lem_1_am_search_k_N`):** For every `1 ≤ k`, `2 ^
26 * k ≤ N`, communication `c ≤ N / 2 ^ 26`, and ambiguity `t ≥ 0`, any `P : AMAmbigProtocol` solving
`SEARCH_k^{(N)}` with worst-case success probability `≥ σ` satisfies `σ ≤ t * (5 / 6)^k + (1 / 4096)^k`. -/
theorem lem_1_am_search_k_N {k N c : ℕ} {t σ : ℝ} (hk1 : 1 ≤ k) (hkN : 2 ^ 26 * k ≤ N) (hc : c ≤ N / 2 ^ 26)
    (P : AMAmbigProtocol (Assignment N) (Assignment N) (Finset (Fin N)))
    (hca : P.HasCostAndAmbig c t)
    (hsucc : ∀ x y, σ ≤ P.succProb (searchSubBool k N) x y) :
    σ ≤ t * (5 / 6 : ℝ) ^ k + (1 / 4096 : ℝ) ^ k := by
  obtain ⟨hwnn, hwver, hwtot, hcov_lo, hcov_hi⟩ :=
    amToWeightedVerifiedRects_props (k := k) P hca (fun x y _ => hsucc x y)
  exact lem_1_weighted_verified_rects hk1 hkN hc _ hwnn hwver hwtot hcov_lo hcov_hi
/-- **`Lemma 1` (Main Lemma for Randomized Protocols on `SEARCH_k^{(N)}`, `Klauck10` §3.1):** With explicit
constants `β = γ = 1 / 2 ^ 26` and base `11 / 12 < 1` (`α = log₂(12 / 11) > 0`), every public-coin randomized
protocol `P : RandCommProtocol` for `SEARCH_k^{(N)}` with `1 ≤ k`, `2 ^ 26 * k ≤ N`, and `P.cost ≤ N / 2 ^ 26` has
worst-case success probability at most `(11 / 12)^k`. -/
theorem lem_1_rand_search_k_N {k N : ℕ} {σ : ℝ} (hk1 : 1 ≤ k) (hkN : 2 ^ 26 * k ≤ N)
    (P : RandCommProtocol (Assignment N) (Assignment N) (Option (Finset (Fin N))))
    (hcost : P.cost ≤ N / 2 ^ 26)
    (hsucc : ∀ x y, P.relErrProb (fun x' y' o => searchSubBool k N x' y' o = true) x y ≤ 1 - σ) :
    σ ≤ (11 / 12 : ℝ) ^ k := by
  obtain ⟨hca, hsp⟩ := randCommToUAM_spec P (searchSubBool k N)
  have ham := lem_1_am_search_k_N hk1 hkN hcost (randCommToUAM P) hca fun x y => by
    have := hsucc x y; have := hsp x y; linarith
  have hsum_le : (1 : ℝ) * (5 / 6 : ℝ) ^ k + (1 / 4096 : ℝ) ^ k ≤ (11 / 12 : ℝ) ^ k := by
    obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, (Nat.sub_add_cancel hk1).symm⟩; rw [one_mul]
    calc (5 / 6 : ℝ) ^ (m + 1) + (1 / 4096 : ℝ) ^ (m + 1)
        ≤ (5 / 6 : ℝ) * (11 / 12 : ℝ) ^ m + (1 / 4096 : ℝ) * (11 / 12 : ℝ) ^ m := by
          rw [pow_succ, mul_comm ((5 / 6 : ℝ) ^ m), pow_succ, mul_comm ((1 / 4096 : ℝ) ^ m)]
          exact add_le_add (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by norm_num) (by norm_num) m)
              (by norm_num))
            (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by norm_num) (by norm_num) m) (by norm_num))
      _ ≤ (11 / 12 : ℝ) * (11 / 12 : ℝ) ^ m := by
          have hnn : 0 ≤ (11 / 12 : ℝ) ^ m := (by positivity); nlinarith
      _ = (11 / 12 : ℝ) ^ (m + 1) := by rw [pow_succ, mul_comm]
  linarith
/-- Deterministic coordinate-scanning protocol finding the first intersecting coordinate in `coords` using at most
`2 * coords.length` bits of communication. -/
def detScanCoords {M : ℕ} : List (Fin M) → DetCommProtocol (Assignment M) (Assignment M) (Option (Fin M))
  | [] => .leaf none
  | i :: rest =>
      .alice (fun x => x i) (detScanCoords rest) (.bob (fun y => y i) (detScanCoords rest) (.leaf (some i)))
/-- `detScanCoords coords` uses `≤ 2 * coords.length` bits and returns `coords.find? (fun j => x j && y j)`. -/
theorem detScanCoords_spec {M : ℕ} (coords : List (Fin M)) : (detScanCoords coords).ccCost ≤ 2 * coords.length ∧
    ∀ x y : Assignment M, (detScanCoords coords).eval x y = coords.find? (fun j => x j && y j) := by
  induction coords with
  | nil => simp [detScanCoords, DetCommProtocol.ccCost, DetCommProtocol.eval]
  | cons i rest ih =>
      refine ⟨?_, fun x y => ?_⟩
      · dsimp only [detScanCoords, DetCommProtocol.ccCost, List.length_cons]; have := ih.1; omega
      · dsimp only [detScanCoords, DetCommProtocol.eval, List.find?]
        rcases Bool.eq_false_or_eq_true (x i) with hx | hx <;>
          rcases Bool.eq_false_or_eq_true (y i) with hy | hy <;> simp [hx, hy, ih.2]
/-! ## Section 3: `Theorem 2` & Low-Ambiguity `AM_{2^{ε k}}(SEARCH_n^{(k)})` SDPT -/
/-- One-sided coordinatewise soundness + completeness of `F` on `(x, y)` for `SEARCH_n^{(k)}` (`Klauck10` §2.1):
every covering rectangle witnesses valid intersections on its `some` coordinates (`o_i ≤ f(x_i, y_i)`), and at least
one covering rectangle witnesses all intersecting coordinates (`searchProdBool k n x y rc.val = true`). -/
def NondetRectFamily.succeedsSearchProd {k n : ℕ}
    (F : NondetRectFamily (Fin k → Assignment n) (Fin k → Assignment n) (Fin k → Option (Fin n)))
    (x y : Fin k → Assignment n) : Bool :=
  (F.rects.all fun rc => !rc.mem x y || (List.finRange k).all fun i => match rc.val i with
      | some j => x i j && y i j
      | none => true) &&
  (F.rects.any fun rc => rc.mem x y && searchProdBool k n x y rc.val)
/-- Success probability of `P : AMAmbigProtocol` on `SEARCH_n^{(k)}` (`Klauck10` §§2.1, 5). -/
noncomputable def AMAmbigProtocol.succProbSearchProd {k n : ℕ}
    (P : AMAmbigProtocol (Fin k → Assignment n) (Fin k → Assignment n) (Fin k → Option (Fin n)))
    (x y : Fin k → Assignment n) : ℝ :=
  P.expect fun F => if F.succeedsSearchProd x y then 1 else 0
/-- Embed any `RandCommProtocol` for `SEARCH_n^{(k)}` into an unambiguous (`t = 1`) `AMAmbigProtocol` via
deterministic leaf partitions. -/
def randCommToSearchProdUAM {k n : ℕ} (P : RandCommProtocol (Fin k → Assignment n) (Fin k → Assignment n)
      (Fin k → Option (Fin n))) :
    AMAmbigProtocol (Fin k → Assignment n) (Fin k → Assignment n) (Fin k → Option (Fin n)) :=
  P.map fun π => ⟨detCommLeafRects π⟩
/-- `randCommToSearchProdUAM P` has cost `≤ P.cost`, ambiguity `≤ 1`, and success probability at least `1 -
P.relErrProb`. -/
theorem randCommToSearchProdUAM_spec {k n : ℕ} (P : RandCommProtocol (Fin k → Assignment n) (Fin k → Assignment n)
      (Fin k → Option (Fin n))) :
    (randCommToSearchProdUAM P).HasCostAndAmbig P.cost 1 ∧
    ∀ x y, 1 - P.relErrProb (fun x' y' o => searchProdBool k n x' y' o = true) x y ≤
      (randCommToSearchProdUAM P).succProbSearchProd x y := by
  refine ⟨⟨fun e he => ?_, fun e he x y => ?_⟩, fun x y => ?_⟩
  · obtain ⟨e₀, he₀, rfl⟩ := List.mem_map.mp he
    exact (detCommLeafRects_length e₀.2).2.trans (Nat.pow_le_pow_right (by decide) (P.ccCost_le_cost e₀ he₀))
  · obtain ⟨e₀, _, rfl⟩ := List.mem_map.mp he
    dsimp only [NondetRectFamily.ambiguityAt]; exact_mod_cast le_of_eq (detCommLeafRects_partition_exact e₀.2 x y).1
  · dsimp only [AMAmbigProtocol.succProbSearchProd, randCommToSearchProdUAM, RandCommProtocol.relErrProb]
    rw [FinDist.expect_map, one_sub_expect_ite P (fun π => searchProdBool k n x y (π.eval x y) = true)]
    refine FinDist.expect_le_expect P fun e _ => ?_
    by_cases hr : searchProdBool k n x y (e.2.eval x y) = true
    · obtain ⟨h1p, h2p⟩ := detCommLeafRects_partition_exact e.2 x y
      have hok : (⟨detCommLeafRects e.2⟩ : NondetRectFamily _ _ _).succeedsSearchProd x y = true := by
        dsimp only [NondetRectFamily.succeedsSearchProd]; rw [Bool.and_eq_true]
        refine ⟨List.all_eq_true.mpr fun rc hrc => ?_, List.any_eq_true.mpr ?_⟩
        · by_cases hm : rc.mem x y = true
          · rw [hm, Bool.not_true, Bool.false_or]; refine List.all_eq_true.mpr fun i _ => ?_
            have hi : searchSingleBool n (x i) (y i) (rc.val i) = true := by
              rw [h2p rc hrc hm]; exact (of_decide_eq_true hr) i
            cases ho : rc.val i with
            | none => rfl
            | some j => rw [ho] at hi; exact hi
          · simp [Bool.eq_false_iff.mpr hm]
        · have hne : ((detCommLeafRects e.2).filter fun rc => rc.mem x y) ≠ [] := by
            intro hc; rw [hc] at h1p; cases h1p
          obtain ⟨rc₀, hrc₀⟩ := List.exists_mem_of_ne_nil _ hne; obtain ⟨hm₀, hxy₀⟩ := List.mem_filter.mp hrc₀
          exact ⟨rc₀, hm₀, Bool.and_eq_true_iff.mpr ⟨hxy₀, by rw [h2p rc₀ hm₀ hxy₀]; exact hr⟩⟩
      simp [hr, hok]
    · simp [hr]; split_ifs <;> norm_num
private theorem finDist_expect_sum {α ι : Type} [Fintype ι] (D : FinDist α) (g : ι → α → ℝ) :
    ∑ u : ι, D.expect (g u) = D.expect (fun a => ∑ u : ι, g u a) := by
  dsimp only [FinDist.expect]
  induction D.entries with
  | nil => simp
  | cons e rest ih => simp only [List.map_cons, List.sum_cons, Finset.sum_add_distrib, ih, Finset.mul_sum]
private theorem finDist_expect_const {α : Type} (D : FinDist α) (c : ℝ) : D.expect (fun _ => c) = c := by
  dsimp only [FinDist.expect]
  have haux : ∀ L : List (ℝ × α), (L.map fun e => e.1 * c).sum = (L.map Prod.fst).sum * c := by
    intro L; induction L with
    | nil => simp
    | cons e rest ih => simp only [List.map_cons, List.sum_cons, ih]; ring
  rw [haux D.entries, D.sum_one, one_mul]
/-- **Small-`n` Rectangle-Counting Bound on `SEARCH_n^{(k)}` (`small_n_search_am_bound`):** For every `k ≥ 1`, `n ≥
1`, and `AMAmbigProtocol` `P` of cost `c` (regardless of ambiguity `t`) achieving worst-case success `≥ σ` on
`SEARCH_n^{(k)}`, `σ ≤ 2^c / 2^k` (closing the `n ≤ 2^30` regime by evaluating on `x_0` and the `2^k`
single-bit-per-block vectors `y(u)`). -/
theorem small_n_search_am_bound {k n c : ℕ} {t σ : ℝ} (hn : 1 ≤ n)
    (P : AMAmbigProtocol (Fin k → Assignment n) (Fin k → Assignment n) (Fin k → Option (Fin n)))
    (hca : P.HasCostAndAmbig c t)
    (hsucc : ∀ x y, σ ≤ P.succProbSearchProd x y) :
    σ ≤ (2 : ℝ) ^ c / (2 : ℝ) ^ k := by
  let x₀ : Fin k → Assignment n := fun _ j => decide (j.1 = 0)
  let yVec : (Fin k → Bool) → Fin k → Assignment n := fun u i j => u i && decide (j.1 = 0)
  have huniq : ∀ (u : Fin k → Bool) (out : Fin k → Option (Fin n)),
      searchProdBool k n x₀ (yVec u) out = true → u = fun i => (out i).isSome := by
    intro u out hout; funext i
    have hi : searchSingleBool n (x₀ i) (yVec u i) (out i) = true := (of_decide_eq_true hout) i
    cases ho : out i with
    | none =>
        rw [ho] at hi
        simp only [searchSingleBool, Bool.not_eq_true', ndisjFn, decide_eq_false_iff_not, not_exists, not_and] at hi
        by_cases hu : u i = true
        · exact False.elim (hi ⟨0, hn⟩ (by simp [x₀]) (by simp [yVec, hu]))
        · exact Bool.eq_false_iff.mpr hu
    | some j => rw [ho] at hi; exact (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp hi).2).1
  have hF_sum : ∀ e ∈ P.entries, ∑ u : Fin k → Bool, (if e.2.succeedsSearchProd x₀ (yVec u) then (1 : ℝ) else 0) ≤
        (2 : ℝ) ^ c := by
    intro e he; have hsub : (Finset.univ.filter fun u : Fin k → Bool =>
        e.2.succeedsSearchProd x₀ (yVec u) = true) ⊆
        (e.2.rects.map fun rc (i : Fin k) => (rc.val i).isSome).toFinset := by
      intro u hu; have hs := (Finset.mem_filter.mp hu).2; obtain ⟨_, hany⟩ := Bool.and_eq_true_iff.mp hs
      obtain ⟨rc, hrc, hm_sp⟩ := List.any_eq_true.mp hany; rw [List.mem_toFinset]
      exact List.mem_map.mpr ⟨rc, hrc, (huniq u rc.val (Bool.and_eq_true_iff.mp hm_sp).2).symm⟩
    have hcard : (Finset.univ.filter fun u : Fin k → Bool =>
        e.2.succeedsSearchProd x₀ (yVec u) = true).card ≤ 2 ^ c :=
      (Finset.card_le_card hsub).trans ((List.toFinset_card_le _).trans (by rw [List.length_map]; exact hca.1 e he))
    rw [Finset.sum_boole]; exact_mod_cast hcard
  have h2k_pos : (0 : ℝ) < (2 : ℝ) ^ k := (by positivity); rw [le_div_iff₀ h2k_pos, mul_comm]
  have hcard_u : ((Finset.univ : Finset (Fin k → Bool)).card : ℝ) = (2 : ℝ) ^ k := by
    rw [Finset.card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]; push_cast; rfl
  calc (2 : ℝ) ^ k * σ
      = ∑ _u : Fin k → Bool, σ := by rw [Finset.sum_const, nsmul_eq_mul, hcard_u]
    _ ≤ ∑ u : Fin k → Bool, P.succProbSearchProd x₀ (yVec u) := Finset.sum_le_sum fun u _ => hsucc x₀ (yVec u)
    _ = P.expect (fun F => ∑ u : Fin k → Bool,
          if F.succeedsSearchProd x₀ (yVec u) then (1 : ℝ) else 0) := finDist_expect_sum P _
    _ ≤ P.expect (fun _ => (2 : ℝ) ^ c) := FinDist.expect_le_expect P hF_sum
    _ = (2 : ℝ) ^ c := finDist_expect_const P _
/-- Block index `⌊x / n⌋ ∈ Fin k` of `x ∈ Fin (k * n)` (`1 ≤ n`). -/
def blockOf (k n : ℕ) (x : Fin (k * n)) : Fin k := ⟨x.1 / n, Nat.div_lt_of_lt_mul (by linarith [x.2])⟩
/-- Intra-block offset `x % n ∈ Fin n` of `x ∈ Fin (k * n)` (`1 ≤ n`). -/
def offsetOf (k n : ℕ) (hn : 1 ≤ n) (x : Fin (k * n)) : Fin n := ⟨x.1 % n, Nat.mod_lt _ (by omega)⟩
/-- Inverse block-offset index `b * n + j ∈ Fin (k * n)`. -/
def mkBlockIdx (k n : ℕ) (b : Fin k) (j : Fin n) : Fin (k * n) := ⟨b.1 * n + j.1, by nlinarith [b.2, j.2]⟩
private theorem blockOf_mkBlockIdx {k n : ℕ} (b : Fin k) (j : Fin n) : blockOf k n (mkBlockIdx k n b j) = b := by
  have hn : 0 < n := Nat.pos_of_ne_zero fun h0 => by subst h0; exact Fin.elim0 j
  ext; dsimp only [blockOf, mkBlockIdx]
  rw [Nat.add_comm, Nat.add_mul_div_right _ _ hn, Nat.div_eq_of_lt j.2, Nat.zero_add]
private theorem offsetOf_mkBlockIdx {k n : ℕ} (hn : 1 ≤ n) (b : Fin k) (j : Fin n) :
    offsetOf k n hn (mkBlockIdx k n b j) = j := by
  ext; dsimp only [offsetOf, mkBlockIdx]; rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt j.2]
private theorem mkBlockIdx_block_offset {k n : ℕ} (hn : 1 ≤ n) (x : Fin (k * n)) :
    mkBlockIdx k n (blockOf k n x) (offsetOf k n hn x) = x := by
  ext; dsimp only [mkBlockIdx, blockOf, offsetOf]; rw [Nat.mul_comm, Nat.div_add_mod]
private theorem card_avoiding_blocks {k n : ℕ} (hn : 1 ≤ n) (B : Finset (Fin k)) :
    (Finset.univ.filter fun x : Fin (k * n) => blockOf k n x ∉ B).card = (k - B.card) * n := by
  have hbij : ((Finset.univ \ B) ×ˢ (Finset.univ : Finset (Fin n))).card =
      (Finset.univ.filter fun x : Fin (k * n) => blockOf k n x ∉ B).card := by
    refine Finset.card_bij' (fun p _ => mkBlockIdx k n p.1 p.2)
      (fun x _ => (blockOf k n x, offsetOf k n hn x)) ?_ ?_ ?_ ?_
    · rintro ⟨b, j⟩ hp; have hb := (Finset.mem_sdiff.mp (Finset.mem_product.mp hp).1).2; simp [blockOf_mkBlockIdx, hb]
    · intro x hx; exact Finset.mem_product.mpr ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,
        (Finset.mem_filter.mp hx).2⟩, Finset.mem_univ _⟩
    · rintro ⟨b, j⟩ _; exact Prod.ext (blockOf_mkBlockIdx b j) (offsetOf_mkBlockIdx hn b j)
    · intro x _; exact mkBlockIdx_block_offset hn x
  rw [← hbij, Finset.card_product, Finset.card_sdiff_of_subset (Finset.subset_univ B),
    Finset.card_univ, Fintype.card_fin, Finset.card_univ, Fintype.card_fin]
/-- **Exact Collision-Free Permutation Step Identity (`perm_collision_free_card_step`):** For any duplicate-free
list `(s :: rest)` in `Fin (k * n)` (`1 ≤ n`, `rest.length ≤ k`), `|Good(s :: rest)| · (k n - |rest|) = |Good(rest)|
· ((k - |rest|) n)` (fixing the `∏ ((k - r) n / (k n - r))` denominator in `Klauck10` §3.2 p. 7). -/
theorem perm_collision_free_card_step {k n : ℕ} (hn : 1 ≤ n) (s : Fin (k * n)) (rest : List (Fin (k * n)))
    (hnodup : (s :: rest).Nodup) (_hlen : rest.length ≤ k) :
    (Finset.univ.filter fun π : Equiv.Perm (Fin (k * n)) =>
      decide (((s :: rest).map fun t => blockOf k n (π t)).Nodup)).card *
      (k * n - rest.length) =
    (Finset.univ.filter fun π : Equiv.Perm (Fin (k * n)) =>
      decide ((rest.map fun t => blockOf k n (π t)).Nodup)).card *
      ((k - rest.length) * n) := by
  obtain ⟨hs_not_mem, hrest_nd⟩ := List.nodup_cons.mp hnodup
  let G1 := Finset.univ.filter fun π : Equiv.Perm (Fin (k * n)) =>
    decide (((s :: rest).map fun t => blockOf k n (π t)).Nodup)
  let G0 := Finset.univ.filter fun π : Equiv.Perm (Fin (k * n)) =>
    decide ((rest.map fun t => blockOf k n (π t)).Nodup)
  let S1 := G1.sigma fun π' => Finset.univ \ (rest.map π').toFinset
  let S2 := G0.sigma fun π => Finset.univ.filter fun x : Fin (k * n) =>
    blockOf k n x ∉ (rest.map fun t => blockOf k n (π t)).toFinset
  have hS1 : S1.card = G1.card * (k * n - rest.length) := by
    dsimp only [S1]; rw [Finset.card_sigma]
    have hfib : ∀ π' ∈ G1, (Finset.univ \ (rest.map π').toFinset).card = k * n - rest.length := by
      intro π' _
      rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin,
        List.toFinset_card_of_nodup (hrest_nd.map π'.injective), List.length_map]
    rw [Finset.sum_congr rfl hfib, Finset.sum_const, smul_eq_mul]
  have hS2 : S2.card = G0.card * ((k - rest.length) * n) := by
    dsimp only [S2]; rw [Finset.card_sigma]; have hfib : ∀ π ∈ G0, (Finset.univ.filter fun x : Fin (k * n) =>
          blockOf k n x ∉ (rest.map fun t => blockOf k n (π t)).toFinset).card =
        (k - rest.length) * n := by
      intro π hπ; have hnd : (rest.map fun t => blockOf k n (π t)).Nodup :=
        of_decide_eq_true (Finset.mem_filter.mp hπ).2
      rw [card_avoiding_blocks hn, List.toFinset_card_of_nodup hnd, List.length_map]
    rw [Finset.sum_congr rfl hfib, Finset.sum_const, smul_eq_mul]
  rw [← hS1, ← hS2]; refine Finset.card_bij' (fun p _ => ⟨Equiv.swap (p.1 s) p.2 * p.1, p.1 s⟩)
    (fun q _ => ⟨Equiv.swap (q.1 s) q.2 * q.1, q.1 s⟩) ?_ ?_ ?_ ?_
  · rintro ⟨π', y⟩ hp; obtain ⟨hπ'G1, hy⟩ := Finset.mem_sigma.mp hp; have hy_not : y ∉ rest.map π' := fun hm =>
      (Finset.mem_sdiff.mp hy).2 (List.mem_toFinset.mpr hm)
    have hnd1 : ((s :: rest).map fun t => blockOf k n (π' t)).Nodup :=
      of_decide_eq_true (Finset.mem_filter.mp hπ'G1).2
    rw [List.map_cons] at hnd1; obtain ⟨hbs_not, hbrest_nd⟩ := List.nodup_cons.mp hnd1
    let π := Equiv.swap (π' s) y * π'
    have hagree : ∀ t ∈ rest, π t = π' t := fun t ht => by
      dsimp only [π, Equiv.Perm.mul_apply]
      exact Equiv.swap_apply_of_ne_of_ne (fun he => hs_not_mem (π'.injective he ▸ ht))
        (fun he => hy_not (he ▸ List.mem_map_of_mem ht))
    have hmap_eq : (rest.map fun t => blockOf k n (π t)) = (rest.map fun t => blockOf k n (π' t)) :=
      List.map_congr_left fun t ht => by rw [hagree t ht]
    refine Finset.mem_sigma.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩
    · rw [decide_eq_true_eq, hmap_eq]; exact hbrest_nd
    · rw [hmap_eq, List.mem_toFinset]; exact hbs_not
  · rintro ⟨π, x⟩ hq; obtain ⟨hπG0, hx⟩ := Finset.mem_sigma.mp hq
    have hx_not_blk : blockOf k n x ∉ rest.map (fun t => blockOf k n (π t)) := fun hm =>
      (Finset.mem_filter.mp hx).2 (List.mem_toFinset.mpr hm)
    have hx_not_img : x ∉ rest.map π := fun hm => by
      obtain ⟨t, ht, htx⟩ := List.mem_map.mp hm
      exact hx_not_blk (htx ▸ List.mem_map_of_mem (f := fun t => blockOf k n (π t)) ht)
    have hbrest_nd : (rest.map fun t => blockOf k n (π t)).Nodup := of_decide_eq_true (Finset.mem_filter.mp hπG0).2
    let π' := Equiv.swap (π s) x * π
    have hagree : ∀ t ∈ rest, π' t = π t := fun t ht => by
      dsimp only [π', Equiv.Perm.mul_apply]
      exact Equiv.swap_apply_of_ne_of_ne (fun he => hs_not_mem (π.injective he ▸ ht))
        (fun he => hx_not_img (he ▸ List.mem_map_of_mem ht))
    have hmap_eq : (rest.map fun t => blockOf k n (π' t)) = (rest.map fun t => blockOf k n (π t)) :=
      List.map_congr_left fun t ht => by rw [hagree t ht]
    have hπ's : π' s = x := (by dsimp only [π', Equiv.Perm.mul_apply]; exact Equiv.swap_apply_left _ _)
    refine Finset.mem_sigma.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩,
      Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, ?_⟩⟩
    · rw [decide_eq_true_eq, List.map_cons, hπ's, hmap_eq]; exact List.nodup_cons.mpr ⟨hx_not_blk, hbrest_nd⟩
    · rw [List.map_congr_left hagree, List.mem_toFinset]
      intro hm; obtain ⟨t, ht, hts⟩ := List.mem_map.mp hm; exact hs_not_mem (π.injective hts ▸ ht)
  · rintro ⟨π', y⟩ _
    have hs_apply : (Equiv.swap (π' s) y * π') s = y := (by simp [Equiv.Perm.mul_apply])
    refine Sigma.ext ?_ (heq_of_eq hs_apply)
    dsimp only; rw [hs_apply, Equiv.swap_comm y (π' s), ← mul_assoc, Equiv.swap_mul_self, one_mul]
  · rintro ⟨π, x⟩ _
    have hs_apply : (Equiv.swap (π s) x * π) s = x := (by simp [Equiv.Perm.mul_apply])
    refine Sigma.ext ?_ (heq_of_eq hs_apply)
    dsimp only; rw [hs_apply, Equiv.swap_comm x (π s), ← mul_assoc, Equiv.swap_mul_self, one_mul]
private theorem perm_collision_free_card_ge_63_64 {k n : ℕ} (_hk1 : 1 ≤ k) (hn : 1 ≤ n)
    (S : Finset (Fin (k * n))) (hSK : S.card = max 1 (k / 64)) :
    64 ^ (max 1 (k / 64)) * (Finset.univ.filter fun π : Equiv.Perm (Fin (k * n)) =>
        decide ((S.toList.map fun t => blockOf k n (π t)).Nodup)).card ≥
    63 ^ (max 1 (k / 64)) * Fintype.card (Equiv.Perm (Fin (k * n))) := by
  let K := max 1 (k / 64)
  have haux : ∀ L : List (Fin (k * n)), L.Nodup → L.length ≤ K → 64 ^ L.length *
        (Finset.univ.filter fun π : Equiv.Perm (Fin (k * n)) =>
          decide ((L.map fun t => blockOf k n (π t)).Nodup)).card ≥
      63 ^ L.length * Fintype.card (Equiv.Perm (Fin (k * n))) := by
    intro L; induction L with
    | nil => intros; simp [Finset.card_univ]
    | cons s rest ih =>
        intro hnd hlen; simp only [List.length_cons] at hlen ⊢
        have hstep := perm_collision_free_card_step hn s rest hnd (by dsimp only [K] at hlen; omega)
        have hih := ih (List.nodup_cons.mp hnd).2 (by omega); have hr_lt : rest.length < K := (by omega)
        have h63 : 63 * k ≤ 64 * (k - rest.length) := (by dsimp only [K] at hr_lt; omega)
        have hden_pos : 0 < k * n - rest.length := by
          have : K ≤ k := (by dsimp only [K]; omega); have : k ≤ k * n := Nat.le_mul_of_pos_right k (by omega); omega
        have hmul_step : 64 * (Finset.univ.filter fun π : Equiv.Perm (Fin (k * n)) =>
            decide (((s :: rest).map fun t => blockOf k n (π t)).Nodup)).card *
            (k * n - rest.length) ≥
            63 * (Finset.univ.filter fun π : Equiv.Perm (Fin (k * n)) =>
            decide ((rest.map fun t => blockOf k n (π t)).Nodup)).card *
            (k * n - rest.length) := by
          have h1 : 64 * ((Finset.univ.filter fun π : Equiv.Perm (Fin (k * n)) =>
              decide (((s :: rest).map fun t => blockOf k n (π t)).Nodup)).card *
              (k * n - rest.length)) =
              (Finset.univ.filter fun π : Equiv.Perm (Fin (k * n)) =>
              decide ((rest.map fun t => blockOf k n (π t)).Nodup)).card *
              (64 * (k - rest.length) * n) := by rw [hstep]; ring
          have h2 : 63 * (k * n - rest.length) ≤ 64 * (k - rest.length) * n := by
            calc 63 * (k * n - rest.length) ≤ 63 * (k * n) := Nat.mul_le_mul_left 63 (Nat.sub_le _ _)
              _ = (63 * k) * n := (Nat.mul_assoc 63 k n).symm
              _ ≤ (64 * (k - rest.length)) * n := Nat.mul_le_mul_right n h63
          have h3 := Nat.mul_le_mul_left (Finset.univ.filter fun π : Equiv.Perm (Fin (k * n)) =>
            decide ((rest.map fun t => blockOf k n (π t)).Nodup)).card h2
          linarith
        have hstep63 := Nat.le_of_mul_le_mul_right hmul_step hden_pos
        calc 64 ^ (rest.length + 1) * _ = 64 ^ rest.length * (64 * _) := by rw [pow_succ]; ring
          _ ≥ 64 ^ rest.length * (63 * _) := Nat.mul_le_mul_left _ hstep63
          _ = 63 * (64 ^ rest.length * _) := by ring
          _ ≥ 63 * (63 ^ rest.length * Fintype.card (Equiv.Perm (Fin (k * n)))) := Nat.mul_le_mul_left 63 hih
          _ = 63 ^ (rest.length + 1) * Fintype.card (Equiv.Perm (Fin (k * n))) := by
              rw [pow_succ]; ring
  have hres := haux S.toList (Finset.nodup_toList S) (by rw [Finset.length_toList, hSK])
  simpa [Finset.length_toList, hSK] using hres
private theorem finDist_expect_mix {α : Type} (ws : List (ℝ × FinDist α))
    (hnn : ∀ e ∈ ws, 0 ≤ e.1) (hsum : (ws.map Prod.fst).sum = 1) (g : α → ℝ) :
    (FinDist.mix ws hnn hsum).expect g = (ws.map fun e => e.1 * e.2.expect g).sum := by
  dsimp only [FinDist.mix, FinDist.expect]
  induction ws with
  | nil => simp
  | cons w rest ih =>
      clear hnn hsum ih
      have haux : ∀ L : List (ℝ × FinDist α), ((L.flatMap fun e => e.2.entries.map fun e' => (e.1 * e'.1, e'.2)).map
            fun p => p.1 * g p.2).sum =
          (L.map fun e => e.1 * (e.2.entries.map fun e' => e'.1 * g e'.2).sum).sum := by
        intro L; induction L with
        | nil => simp
        | cons u r₂ ihr =>
            rw [List.flatMap_cons, List.map_append, List.sum_append, ihr, List.map_cons, List.sum_cons]
            congr 1; rw [List.map_map]
            induction u.2.entries with
            | nil => simp
            | cons v r₃ ihr₃ => simp only [List.map_cons, Function.comp_apply, List.sum_cons, ihr₃]; ring
      exact haux (w :: rest)
/-- **Rescoped `§5` Low-Ambiguity `AM_{2^{ε k}}(SEARCH_n^{(k)})` Strong Direct Product Theorem
(`thm_2_am_low_ambiguity_search_sdpt`):** For every `k ≥ 1`, `n ≥ 1`, communication `c ≤ (k * n) / 2 ^ 32`,
ambiguity `0 ≤ t` with `t ^ 4096 ≤ 2 ^ k` (`t ≤ 2^{k / 4096}`), and `0 ≤ σ`, any `P : AMAmbigProtocol` achieving
worst-case success `≥ σ` on `SEARCH_n^{(k)}` satisfies `σ ^ 768 ≤ (1 / 2)^k`. -/
theorem thm_2_am_low_ambiguity_search_sdpt {k n c : ℕ} {t σ : ℝ}
    (hk1 : 1 ≤ k) (hn1 : 1 ≤ n) (hc : c ≤ (k * n) / 2 ^ 32)
    (_ht0 : 0 ≤ t) (ht_hi : t ^ 4096 ≤ (2 : ℝ) ^ k) (hσ0 : 0 ≤ σ)
    (P : AMAmbigProtocol (Fin k → Assignment n) (Fin k → Assignment n) (Fin k → Option (Fin n)))
    (hca : P.HasCostAndAmbig c t)
    (hsucc : ∀ x y, σ ≤ P.succProbSearchProd x y) :
    σ ^ 768 ≤ (1 / 2 : ℝ) ^ k := by
  by_cases hn_small : n ≤ 2 ^ 30
  · have hleaf := small_n_search_am_bound hn1 P hca hsucc
    have h4c : 4 * c ≤ k := by
      have : k * n ≤ k * 2 ^ 30 := Nat.mul_le_mul_left k hn_small; omega
    have hσ4 : σ ^ 4 ≤ (1 / 2 : ℝ) ^ k := by
      calc σ ^ 4 ≤ ((2 : ℝ) ^ c / (2 : ℝ) ^ k) ^ 4 := pow_le_pow_left₀ hσ0 hleaf 4
        _ = (2 : ℝ) ^ (4 * c) / (2 : ℝ) ^ (4 * k) := by
            rw [div_pow, ← pow_mul, ← pow_mul, mul_comm c 4, mul_comm k 4]
        _ ≤ (2 : ℝ) ^ k / (2 : ℝ) ^ (4 * k) :=
            div_le_div_of_nonneg_right (pow_le_pow_right₀ (by norm_num) h4c) (by positivity)
        _ = (1 / 2 : ℝ) ^ (3 * k) := by
            have h4k : (2 : ℝ) ^ (4 * k) = (2 : ℝ) ^ k * (2 : ℝ) ^ (3 * k) := by
              rw [← pow_add]; congr 1; omega
            rw [h4k, div_mul_eq_div_div, div_self (by positivity), one_div_pow]
        _ ≤ (1 / 2 : ℝ) ^ k := pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
    calc σ ^ 768 = (σ ^ 4) ^ 192 := by ring
      _ ≤ ((1 / 2 : ℝ) ^ k) ^ 192 := pow_le_pow_left₀ (by positivity) hσ4 192
      _ = (1 / 2 : ℝ) ^ (k * 192) := (pow_mul _ _ _).symm
      _ ≤ (1 / 2 : ℝ) ^ k := pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
  · replace hn_small : 2 ^ 30 < n := lt_of_not_ge hn_small
    set K := max 1 (k / 64) with hK_def
    have hK1 : 1 ≤ K := le_max_left 1 (k / 64); have hKk : K ≤ k := max_le hk1 (Nat.div_le_self k 64)
    have hKN : 2 ^ 26 * K ≤ k * n := by
      calc 2 ^ 26 * K ≤ 2 ^ 30 * k := Nat.mul_le_mul (by decide) hKk
        _ ≤ n * k := Nat.mul_le_mul_right k (le_of_lt hn_small)
        _ = k * n := Nat.mul_comm n k
    have hcN : c ≤ (k * n) / 2 ^ 26 := hc.trans (Nat.div_le_div_left (by decide) (by decide))
    let permAssign (π : Equiv.Perm (Fin (k * n))) (z : Assignment (k * n)) :
        Fin k → Assignment n := fun b j => z (π.symm (mkBlockIdx k n b j))
    let pullbackSet (π : Equiv.Perm (Fin (k * n))) (out : Fin k → Option (Fin n)) : Finset (Fin (k * n)) :=
      Finset.univ.biUnion fun b : Fin k => match out b with
        | some j => {π.symm (mkBlockIdx k n b j)}
        | none => ∅
    let pullbackMono (π : Equiv.Perm (Fin (k * n))) (rc : MonoRect (Fin k → Assignment n) (Fin k → Assignment n)
          (Fin k → Option (Fin n))) :
        MonoRect (Assignment (k * n)) (Assignment (k * n)) (Finset (Fin (k * n))) :=
      ⟨fun x => rc.A (permAssign π x), fun y => rc.B (permAssign π y), pullbackSet π rc.val⟩
    let pullbackFam (π : Equiv.Perm (Fin (k * n)))
        (F : NondetRectFamily (Fin k → Assignment n) (Fin k → Assignment n) (Fin k → Option (Fin n))) :
        NondetRectFamily (Assignment (k * n)) (Assignment (k * n)) (Finset (Fin (k * n))) :=
      ⟨(F.rects.filter fun rc => decide ((pullbackSet π rc.val).card = K)).map (pullbackMono π)⟩
    let perms := (Finset.univ : Finset (Equiv.Perm (Fin (k * n)))).toList
    let wp : ℝ := (Fintype.card (Equiv.Perm (Fin (k * n))) : ℝ)⁻¹
    have hwp_nn : 0 ≤ wp := inv_nonneg.mpr (Nat.cast_nonneg _)
    have hmix_nn : ∀ e ∈ perms.map (fun π => (wp, P.map (pullbackFam π))), 0 ≤ e.1 := by
      intro e he; obtain ⟨_, _, rfl⟩ := List.mem_map.mp he; exact hwp_nn
    have hmix_sum : ((perms.map fun π => (wp, P.map (pullbackFam π))).map Prod.fst).sum = 1 := by
      rw [List.map_map]; have hrep : (perms.map (Prod.fst ∘ fun π => (wp, P.map (pullbackFam π)))) =
          List.replicate perms.length wp := by
        induction perms with
        | nil => rfl
        | cons _ _ ih => simp [List.replicate, ih]
      rw [hrep, List.sum_replicate, nsmul_eq_mul]; dsimp only [perms, wp]; rw [Finset.length_toList, Finset.card_univ]
      exact mul_inv_cancel₀ (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)
    let P_perm : AMAmbigProtocol (Assignment (k * n)) (Assignment (k * n)) (Finset (Fin (k * n))) :=
      FinDist.mix (perms.map fun π => (wp, P.map (pullbackFam π))) hmix_nn hmix_sum
    have hca_perm : P_perm.HasCostAndAmbig c t := by
      refine ⟨fun e he => ?_, fun e he x y => ?_⟩
      · obtain ⟨w, hw, hm1⟩ := List.mem_flatMap.mp he
        obtain ⟨π, _, rfl⟩ := List.mem_map.mp hw; obtain ⟨e', he', rfl⟩ := List.mem_map.mp hm1
        obtain ⟨e₀, he₀, rfl⟩ := List.mem_map.mp he'; dsimp only [pullbackFam]; rw [List.length_map]
        exact (List.length_filter_le _ _).trans (hca.1 e₀ he₀)
      · obtain ⟨w, hw, hm1⟩ := List.mem_flatMap.mp he
        obtain ⟨π, _, rfl⟩ := List.mem_map.mp hw; obtain ⟨e', he', rfl⟩ := List.mem_map.mp hm1
        obtain ⟨e₀, he₀, rfl⟩ := List.mem_map.mp he'; have hle_amb : (pullbackFam π e₀.2).ambiguityAt x y ≤
            e₀.2.ambiguityAt (permAssign π x) (permAssign π y) := by
          dsimp only [NondetRectFamily.ambiguityAt, pullbackFam]
          rw [List.filter_map, List.length_map, List.filter_filter]
          have hfeq : List.filter (fun a => ((fun rc => rc.mem x y) ∘ pullbackMono π) a &&
              decide ((pullbackSet π a.val).card = K)) e₀.2.rects =
            List.filter (fun a => a.mem (permAssign π x) (permAssign π y) &&
              decide ((pullbackSet π a.val).card = K)) e₀.2.rects :=
            List.filter_congr fun _ _ => rfl
          rw [hfeq]
          have hsub : ∀ M : List (MonoRect (Fin k → Assignment n) (Fin k → Assignment n) (Fin k → Option (Fin n))),
              (M.filter fun a => a.mem (permAssign π x) (permAssign π y) &&
                decide ((pullbackSet π a.val).card = K)).length ≤
              (M.filter fun rc => rc.mem (permAssign π x) (permAssign π y)).length := by
            intro M; induction M with
            | nil => simp
            | cons a rest ih =>
                by_cases hm : a.mem (permAssign π x) (permAssign π y) = true
                · by_cases hk : decide ((pullbackSet π a.val).card = K) = true
                  · simp [hm, hk, ih]
                  · simp [hm, Bool.eq_false_iff.mpr hk]; omega
                · simp [Bool.eq_false_iff.mpr hm]; exact ih
          exact hsub e₀.2.rects
        exact (Nat.cast_le.mpr hle_amb).trans (hca.2 e₀ he₀ _ _)
    have hsucc_perm : ∀ x y, interCardAssign x y = K →
        (63 / 64 : ℝ) ^ K * σ ≤ P_perm.succProb (searchSubBool K (k * n)) x y := by
      intro x y hxyK
      let S := assignToFinset x ∩ assignToFinset y
      have hSK : S.card = K := (by rw [← interCardAssign_eq_card_inter, hxyK])
      have hmemS : ∀ u : Fin (k * n), u ∈ S ↔ x u = true ∧ y u = true := fun u => by
        simp [S, assignToFinset]
      have hπ_nn : ∀ π : Equiv.Perm (Fin (k * n)), 0 ≤ wp * (P.map (pullbackFam π)).expect
            (fun F => if F.succeedsBool (searchSubBool K (k * n)) x y then (1 : ℝ) else 0) := by
        intro π; refine mul_nonneg hwp_nn ?_
        have : (P.map (pullbackFam π)).expect (fun _ => (0 : ℝ)) ≤ (P.map (pullbackFam π)).expect
              (fun F => if F.succeedsBool (searchSubBool K (k * n)) x y then (1 : ℝ) else 0) :=
          FinDist.expect_le_expect _ fun e _ => by split_ifs <;> norm_num
        simpa [finDist_expect_const] using this
      have hπ_good : ∀ π : Equiv.Perm (Fin (k * n)), ((S.toList.map fun t => blockOf k n (π t)).Nodup) →
          wp * σ ≤ wp * (P.map (pullbackFam π)).expect
            (fun F => if F.succeedsBool (searchSubBool K (k * n)) x y then (1 : ℝ) else 0) := by
        intro π hnd
        have hinj : Set.InjOn (fun t => blockOf k n (π t)) (↑S : Set (Fin (k * n))) := by
          have h1 := (List.nodup_map_iff_inj_on (Finset.nodup_toList S)).mp hnd; intro a ha b hb hab
          exact h1 a (Finset.mem_toList.mpr ha) b (Finset.mem_toList.mpr hb) hab
        refine mul_le_mul_of_nonneg_left ?_ hwp_nn
        rw [FinDist.expect_map]
        refine le_trans (hsucc (permAssign π x) (permAssign π y)) (FinDist.expect_le_expect P fun e _ => ?_)
        by_cases hs : e.2.succeedsSearchProd (permAssign π x) (permAssign π y) = true
        · have hs' : (pullbackFam π e.2).succeedsBool (searchSubBool K (k * n)) x y = true := by
            dsimp only [NondetRectFamily.succeedsSearchProd] at hs
            obtain ⟨hall, hany⟩ := Bool.and_eq_true_iff.mp hs; dsimp only [NondetRectFamily.succeedsBool]
            have hall' : ((pullbackFam π e.2).rects.all fun rc =>
                !rc.mem x y || searchSubBool K (k * n) x y (some rc.val)) = true := by
              refine List.all_eq_true.mpr fun rc' hrc' => ?_
              obtain ⟨rc, hrcf, rfl⟩ := List.mem_map.mp hrc'; obtain ⟨hrc_mem, hrc_card⟩ := List.mem_filter.mp hrcf
              have h₀ := List.all_eq_true.mp hall rc hrc_mem
              have hm_eq : (pullbackMono π rc).mem x y = rc.mem (permAssign π x) (permAssign π y) := rfl; rw [hm_eq]
              by_cases hm : rc.mem (permAssign π x) (permAssign π y) = true
              · rw [hm, Bool.not_true, Bool.false_or] at h₀ ⊢
                dsimp only [pullbackMono, searchSubBool]; rw [decide_eq_true_eq]
                refine ⟨of_decide_eq_true hrc_card, fun u hu => ?_⟩
                obtain ⟨b, _, hbu⟩ := Finset.mem_biUnion.mp hu
                have hb := List.all_eq_true.mp h₀ b (List.mem_finRange b)
                cases ho : rc.val b with
                | none => simp [ho] at hbu
                | some j =>
                    rw [ho, Finset.mem_singleton] at hbu; rw [ho] at hb; subst hbu; exact Bool.and_eq_true_iff.mp hb
              · simp [Bool.eq_false_iff.mpr hm]
            rw [hall', Bool.true_and]; obtain ⟨rc₀, hrc₀_mem, hm_sp⟩ := List.any_eq_true.mp hany
            obtain ⟨hrc₀_xy, hsp⟩ := Bool.and_eq_true_iff.mp hm_sp
            have hpb_eq : pullbackSet π rc₀.val = S := by
              ext u; constructor
              · intro hu; obtain ⟨b, _, hbu⟩ := Finset.mem_biUnion.mp hu
                cases ho : rc₀.val b with
                | none => simp [ho] at hbu
                | some j =>
                    rw [ho, Finset.mem_singleton] at hbu; subst hbu
                    have hsb : searchSingleBool n (permAssign π x b) (permAssign π y b)
                        (some j) = true := by rw [← ho]; exact (of_decide_eq_true hsp) b
                    exact (hmemS _).mpr (Bool.and_eq_true_iff.mp hsb)
              · intro huS
                let b := blockOf k n (π u)
                let j₀ := offsetOf k n hn1 (π u)
                have hmk : π.symm (mkBlockIdx k n b j₀) = u := by
                  rw [mkBlockIdx_block_offset hn1 (π u), π.symm_apply_apply]
                have hnd_b : ndisjFn n (permAssign π x b) (permAssign π y b) = true := by
                  rw [ndisjFn, decide_eq_true_eq]
                  exact ⟨j₀, by dsimp only [permAssign]; rw [hmk]; exact ((hmemS u).mp huS).1,
                    by dsimp only [permAssign]; rw [hmk]; exact ((hmemS u).mp huS).2⟩
                have hsb : searchSingleBool n (permAssign π x b) (permAssign π y b)
                    (rc₀.val b) = true := (of_decide_eq_true hsp) b
                cases ho : rc₀.val b with
                | none => rw [ho] at hsb; simp [searchSingleBool, hnd_b] at hsb
                | some j =>
                    rw [ho] at hsb
                    let u' := π.symm (mkBlockIdx k n b j)
                    have hu'S : u' ∈ S := (hmemS u').mpr (Bool.and_eq_true_iff.mp hsb)
                    have hblk : blockOf k n (π u') = blockOf k n (π u) := by
                      dsimp only [u', b]; rw [π.apply_symm_apply, blockOf_mkBlockIdx]
                    rw [← hinj hu'S huS hblk]; exact Finset.mem_biUnion.mpr ⟨b, Finset.mem_univ b, by simp [ho, u']⟩
            have hm_pb : pullbackMono π rc₀ ∈ (pullbackFam π e.2).rects :=
              List.mem_map.mpr ⟨rc₀, List.mem_filter.mpr ⟨hrc₀_mem, decide_eq_true (by rw [hpb_eq, hSK])⟩, rfl⟩
            cases hf₁ : (pullbackFam π e.2).rects.find? (fun rc => rc.mem x y) with
            | none => exact False.elim ((List.find?_eq_none.mp hf₁ _ hm_pb) hrc₀_xy)
            | some rc₁ =>
                dsimp only; have h₁ := List.all_eq_true.mp hall' rc₁ (List.mem_of_find?_eq_some hf₁)
                have hm₁ : rc₁.mem x y = true :=
                  @List.find?_some _ (fun rc : MonoRect (Assignment (k * n)) (Assignment (k * n))
                      (Finset (Fin (k * n))) => rc.mem x y) _ _ hf₁
                simpa [hm₁] using h₁
          simp [hs, hs']
        · simp [hs]; split_ifs <;> norm_num
      dsimp only [AMAmbigProtocol.succProb, P_perm]; rw [finDist_expect_mix, List.map_map]
      have hto_sum : (perms.map ((fun e : ℝ × AMAmbigProtocol _ _ _ =>
            e.1 * e.2.expect fun F =>
              if F.succeedsBool (searchSubBool K (k * n)) x y then (1 : ℝ) else 0) ∘
            fun π => (wp, P.map (pullbackFam π)))).sum =
          ∑ π : Equiv.Perm (Fin (k * n)), wp * (P.map (pullbackFam π)).expect
            (fun F => if F.succeedsBool (searchSubBool K (k * n)) x y then (1 : ℝ) else 0) := by
        dsimp only [perms, Function.comp_def]; rw [← Finset.sum_map_toList]
      rw [hto_sum]
      let G := Finset.univ.filter fun π : Equiv.Perm (Fin (k * n)) =>
        decide ((S.toList.map fun t => blockOf k n (π t)).Nodup)
      have hperm_ge : (63 / 64 : ℝ) ^ K ≤ (G.card : ℝ) * wp := by
        have hnat := perm_collision_free_card_ge_63_64 hk1 hn1 S hSK
        have hR : (63 : ℝ) ^ K * (Fintype.card (Equiv.Perm (Fin (k * n))) : ℝ) ≤
            (64 : ℝ) ^ K * (G.card : ℝ) := by rw [← hK_def] at hnat; exact_mod_cast hnat
        dsimp only [wp]; have hfc : (0 : ℝ) < (Fintype.card (Equiv.Perm (Fin (k * n))) : ℝ) :=
          Nat.cast_pos.mpr Fintype.card_pos
        rw [div_pow, div_le_iff₀ (by positivity : (0 : ℝ) < (64 : ℝ) ^ K), mul_right_comm, le_mul_inv_iff₀ hfc]
        linarith
      calc (63 / 64 : ℝ) ^ K * σ ≤ ((G.card : ℝ) * wp) * σ := mul_le_mul_of_nonneg_right hperm_ge hσ0
        _ = ∑ _π ∈ G, (wp * σ) := by rw [Finset.sum_const, nsmul_eq_mul]; ring
        _ ≤ ∑ π ∈ G, wp * (P.map (pullbackFam π)).expect
              (fun F => if F.succeedsBool (searchSubBool K (k * n)) x y then (1 : ℝ) else 0) :=
            Finset.sum_le_sum fun π hπ => hπ_good π (of_decide_eq_true (Finset.mem_filter.mp hπ).2)
        _ ≤ ∑ π : Equiv.Perm (Fin (k * n)), wp * (P.map (pullbackFam π)).expect
              (fun F => if F.succeedsBool (searchSubBool K (k * n)) x y then (1 : ℝ) else 0) :=
            Finset.sum_le_univ_sum_of_nonneg hπ_nn
    obtain ⟨hwnn, hwver, hwtot, hcov_lo, hcov_hi⟩ :=
      amToWeightedVerifiedRects_props (k := K) P_perm hca_perm hsucc_perm
    have hlem1 := lem_1_weighted_verified_rects hK1 hKN hcN _ hwnn hwver hwtot hcov_lo hcov_hi
    have hk_le_128K : k ≤ 128 * K := (by dsimp only [K]; omega)
    have ht_le : t ≤ (33 / 32 : ℝ) ^ K := by
      by_contra hgt
      replace hgt : (33 / 32 : ℝ) ^ K < t := lt_of_not_ge hgt; have hpow_lt : ((33 / 32 : ℝ) ^ K) ^ 4096 < t ^ 4096 :=
        pow_lt_pow_left₀ hgt (by positivity) (by decide)
      have hpow_ge : (2 : ℝ) ^ k ≤ ((33 / 32 : ℝ) ^ K) ^ 4096 := by
        calc (2 : ℝ) ^ k ≤ (2 : ℝ) ^ (128 * K) := pow_le_pow_right₀ (by norm_num) hk_le_128K
          _ ≤ ((33 / 32 : ℝ) ^ 32) ^ (128 * K) :=
              pow_le_pow_left₀ (by norm_num) (by norm_num : (2 : ℝ) ≤ (33 / 32 : ℝ) ^ 32) _
          _ = ((33 / 32 : ℝ) ^ K) ^ 4096 := by rw [← pow_mul, ← pow_mul]; congr 1; omega
      linarith
    have hσ_89 : σ ≤ (8 / 9 : ℝ) ^ K := by
      have h63_pos : (0 : ℝ) < (63 / 64 : ℝ) ^ K := (by positivity)
      have ht_term : t * (5 / 6 : ℝ) ^ K ≤ (33 / 32 : ℝ) ^ K * (5 / 6 : ℝ) ^ K :=
        mul_le_mul_of_nonneg_right ht_le (by positivity)
      have hsum_rhs : (33 / 32 : ℝ) ^ K * (5 / 6 : ℝ) ^ K + (1 / 4096 : ℝ) ^ K ≤
          (63 / 64 : ℝ) ^ K * (8 / 9 : ℝ) ^ K := by
        have h1 : (33 / 32 : ℝ) ^ K * (5 / 6 : ℝ) ^ K = (55 / 64 : ℝ) ^ K := by
          rw [← mul_pow]; norm_num
        have h2 : (63 / 64 : ℝ) ^ K * (8 / 9 : ℝ) ^ K = (56 / 64 : ℝ) ^ K := by
          rw [← mul_pow]; norm_num
        rw [h1, h2]; obtain ⟨m, hm⟩ : ∃ m, K = m + 1 := ⟨K - 1, (Nat.sub_add_cancel hK1).symm⟩; rw [hm]
        calc (55 / 64 : ℝ) ^ (m + 1) + (1 / 4096 : ℝ) ^ (m + 1)
            ≤ (55 / 64 : ℝ) * (56 / 64 : ℝ) ^ m + (1 / 4096 : ℝ) * (56 / 64 : ℝ) ^ m := by
              rw [pow_succ, mul_comm ((55 / 64 : ℝ) ^ m), pow_succ, mul_comm ((1 / 4096 : ℝ) ^ m)]
              exact add_le_add (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by norm_num) (by norm_num) m)
                  (by norm_num))
                (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by norm_num) (by norm_num) m) (by norm_num))
          _ ≤ (56 / 64 : ℝ) * (56 / 64 : ℝ) ^ m := by
              have : (0 : ℝ) ≤ (56 / 64 : ℝ) ^ m := (by positivity); nlinarith
          _ = (56 / 64 : ℝ) ^ (m + 1) := by rw [pow_succ, mul_comm]
      exact le_of_mul_le_mul_left (hlem1.trans (by linarith)) h63_pos
    calc σ ^ 768 ≤ ((8 / 9 : ℝ) ^ K) ^ 768 := pow_le_pow_left₀ hσ0 hσ_89 768
      _ = ((8 / 9 : ℝ) ^ 6) ^ (128 * K) := by rw [← pow_mul, ← pow_mul]; congr 1; omega
      _ ≤ (1 / 2 : ℝ) ^ (128 * K) := pow_le_pow_left₀ (by positivity) (by norm_num : (8 / 9 : ℝ) ^ 6 ≤ 1 / 2) _
      _ ≤ (1 / 2 : ℝ) ^ k := pow_le_pow_of_le_one (by norm_num) (by norm_num) hk_le_128K
/-- **`Theorem 2` (Randomized Strong Direct Product Theorem for `SEARCH_n^{(k)}`, `Klauck10` §3.1):** For every `k ≥
1`, `n ≥ 1`, `0 ≤ σ`, and public-coin randomized protocol `P` for `SEARCH_n^{(k)}` of cost `P.cost ≤ (k * n) / 2 ^
32` achieving worst-case success `≥ σ`, `σ ^ 768 ≤ (1 / 2)^k`. -/
theorem thm_2_rand_search_sdpt {k n : ℕ} {σ : ℝ} (hk1 : 1 ≤ k) (hn1 : 1 ≤ n) (hσ0 : 0 ≤ σ)
    (P : RandCommProtocol (Fin k → Assignment n) (Fin k → Assignment n) (Fin k → Option (Fin n)))
    (hcost : P.cost ≤ (k * n) / 2 ^ 32)
    (hsucc : ∀ x y, P.relErrProb (fun x' y' o => searchProdBool k n x' y' o = true) x y ≤ 1 - σ) :
    σ ^ 768 ≤ (1 / 2 : ℝ) ^ k := by
  obtain ⟨hca, hsp⟩ := randCommToSearchProdUAM_spec P
  exact thm_2_am_low_ambiguity_search_sdpt hk1 hn1 hcost (by norm_num)
    (by rw [one_pow]; exact one_le_pow₀ (by norm_num)) hσ0 (randCommToSearchProdUAM P) hca
    fun x y => by linarith [hsucc x y, hsp x y]
/-! ## Section 4: `Theorem 3` (`NDISJ_n^{(k)}` Public-Coin `BPP` Strong Direct Product Theorem) -/
/-- Sequential composition of deterministic communication protocols (`π` followed by `next`). -/
def detCommBind {X Y α β : Type} : DetCommProtocol X Y α → (α → DetCommProtocol X Y β) → DetCommProtocol X Y β
  | .leaf a, next => next a
  | .alice f l r, next => .alice f (detCommBind l next) (detCommBind r next)
  | .bob g l r, next => .bob g (detCommBind l next) (detCommBind r next)
private theorem detCommBind_eval {X Y α β : Type} (π : DetCommProtocol X Y α)
    (next : α → DetCommProtocol X Y β) (x : X) (y : Y) :
    (detCommBind π next).eval x y = (next (π.eval x y)).eval x y := by
  induction π with
  | leaf _ => rfl
  | alice f l r ihL ihR =>
      dsimp only [detCommBind, DetCommProtocol.eval]
      by_cases hf : f x = true <;> simp [hf, ihL, ihR]
  | bob g l r ihL ihR =>
      dsimp only [detCommBind, DetCommProtocol.eval]
      by_cases hg : g y = true <;> simp [hg, ihL, ihR]
private theorem detCommBind_spec {X Y α β : Type} (π : DetCommProtocol X Y α)
    (next : α → DetCommProtocol X Y β) (c₂ : ℕ) (hc₂ : ∀ a, (next a).ccCost ≤ c₂) :
    (detCommBind π next).ccCost ≤ π.ccCost + c₂ ∧
    ∀ x y, (detCommBind π next).eval x y = (next (π.eval x y)).eval x y := by
  refine ⟨?_, detCommBind_eval π next⟩
  induction π with
  | leaf a => simpa [detCommBind, DetCommProtocol.ccCost] using hc₂ a
  | alice _ _ _ ihL ihR => dsimp only [detCommBind, DetCommProtocol.ccCost]; omega
  | bob _ _ _ ihL ihR => dsimp only [detCommBind, DetCommProtocol.ccCost]; omega
/-- Local Alice/Bob input pullback of a deterministic communication protocol `π`. -/
def detCommPullback {X' Y' X Y α : Type} (fX : X' → X) (fY : Y' → Y) : DetCommProtocol X Y α → DetCommProtocol X' Y' α
  | .leaf a => .leaf a
  | .alice f l r => .alice (f ∘ fX) (detCommPullback fX fY l) (detCommPullback fX fY r)
  | .bob g l r => .bob (g ∘ fY) (detCommPullback fX fY l) (detCommPullback fX fY r)
private theorem detCommPullback_spec {X' Y' X Y α : Type} (fX : X' → X) (fY : Y' → Y) (π : DetCommProtocol X Y α) :
    (detCommPullback fX fY π).ccCost = π.ccCost ∧
    ∀ x' y', (detCommPullback fX fY π).eval x' y' = π.eval (fX x') (fY y') := by
  induction π with
  | leaf _ => exact ⟨rfl, fun _ _ => rfl⟩
  | alice f l r ihL ihR =>
      refine ⟨by simp [detCommPullback, DetCommProtocol.ccCost, ihL.1, ihR.1], fun x' y' => ?_⟩
      dsimp only [detCommPullback, DetCommProtocol.eval, Function.comp_apply]
      by_cases hf : f (fX x') = true <;> simp [hf, ihL.2, ihR.2]
  | bob g l r ihL ihR =>
      refine ⟨by simp [detCommPullback, DetCommProtocol.ccCost, ihL.1, ihR.1], fun x' y' => ?_⟩
      dsimp only [detCommPullback, DetCommProtocol.eval, Function.comp_apply]
      by_cases hg : g (fY y') = true <;> simp [hg, ihL.2, ihR.2]
private def detScanBlockList {k n : ℕ} (coords : Fin k → List (Fin n)) : List (Fin k) → (Fin k → Option (Fin n)) →
    DetCommProtocol (Fin k → Assignment n) (Fin k → Assignment n) (Fin k → Option (Fin n))
  | [], acc => .leaf acc
  | b :: rest, acc =>
      detCommBind (detCommPullback (fun x => x b) (fun y => y b) (detScanCoords (coords b)))
        (fun res => detScanBlockList coords rest (fun i => if i = b then res else acc i))
private theorem detScanBlockList_spec {k n L : ℕ} (coords : Fin k → List (Fin n)) (hL : ∀ b, (coords b).length ≤ L) :
    ∀ (bs : List (Fin k)) (acc : Fin k → Option (Fin n)), bs.Nodup →
      (detScanBlockList coords bs acc).ccCost ≤ 2 * bs.length * L ∧
      ∀ x y i, (detScanBlockList coords bs acc).eval x y i =
        if i ∈ bs then (coords i).find? (fun j => x i j && y i j) else acc i
  | [], acc, _ => ⟨by simp [detScanBlockList, DetCommProtocol.ccCost], fun _ _ _ => rfl⟩
  | b :: rest, acc, hnd => by
      obtain ⟨hb_not, hrest_nd⟩ := List.nodup_cons.mp hnd
      have hpb := detCommPullback_spec (fun x : Fin k → Assignment n => x b)
        (fun y : Fin k → Assignment n => y b) (detScanCoords (coords b))
      have hsc := detScanCoords_spec (coords b)
      have hbind := detCommBind_spec (detCommPullback (fun x => x b) (fun y => y b) (detScanCoords (coords b)))
        (fun res => detScanBlockList coords rest (fun i => if i = b then res else acc i))
        (2 * rest.length * L)
        (fun res => (detScanBlockList_spec coords hL rest _ hrest_nd).1)
      refine ⟨?_, fun x y i => ?_⟩
      · have hc1 : (detCommPullback (fun x : Fin k → Assignment n => x b)
            (fun y : Fin k → Assignment n => y b) (detScanCoords (coords b))).ccCost ≤ 2 * L := by
          rw [hpb.1]; exact hsc.1.trans (Nat.mul_le_mul_left 2 (hL b))
        have hlen_eq : 2 * (b :: rest).length * L = 2 * L + 2 * rest.length * L := by
          simp only [List.length_cons]; ring
        dsimp only [detScanBlockList]; rw [hlen_eq]; exact hbind.1.trans (Nat.add_le_add_right hc1 _)
      · dsimp only [detScanBlockList]; rw [hbind.2, (detScanBlockList_spec coords hL rest _ hrest_nd).2, hpb.2, hsc.2]
        by_cases hib : i = b
        · subst hib; simp [hb_not]
        · simp [List.mem_cons, hib]
private def halveBound : ℕ → ℕ → ℕ
  | 0, L => L
  | s + 1, L => halveBound s ((L + 1) / 2)
private theorem halveBound_pos_and_shrink : ∀ (s L : ℕ), 1 ≤ L → 1 ≤ halveBound s L ∧ 2 ^ s * (halveBound s L - 1) < L
  | 0, L, hL => ⟨hL, by dsimp only [halveBound]; omega⟩
  | s + 1, L, hL => by
      obtain ⟨h1, hlt⟩ := halveBound_pos_and_shrink s ((L + 1) / 2) (by omega); refine ⟨h1, ?_⟩
      dsimp only [halveBound]
      have hmul : 2 * (2 ^ s * (halveBound s ((L + 1) / 2) - 1) + 1) ≤ L + 1 := by
        have hle : 2 ^ s * (halveBound s ((L + 1) / 2) - 1) + 1 ≤ (L + 1) / 2 := hlt
        calc 2 * (2 ^ s * (halveBound s ((L + 1) / 2) - 1) + 1)
            ≤ 2 * ((L + 1) / 2) := Nat.mul_le_mul_left 2 hle
          _ ≤ L + 1 := Nat.mul_div_le (L + 1) 2
      have hpow : 2 ^ (s + 1) * (halveBound s ((L + 1) / 2) - 1) =
          2 * (2 ^ s * (halveBound s ((L + 1) / 2) - 1)) := by rw [pow_succ]; ring
      omega
private def maskLeft {k n : ℕ} (st : Fin k → Option (ℕ × ℕ)) (z : Fin k → Assignment n) : Fin k → Assignment n :=
  fun i j => match st i with
    | none => false
    | some (lo, len) => decide (lo ≤ j.1 ∧ j.1 < lo + len / 2) && z i j
private def stepState {k : ℕ} (st : Fin k → Option (ℕ × ℕ)) (b : Fin k → Bool) (i : Fin k) : Option (ℕ × ℕ) :=
  match st i with
  | none => none
  | some (lo, len) =>
      if len ≤ 1 then some (lo, len)
      else if b i then some (lo, len / 2) else some (lo + len / 2, len - len / 2)
private def stateCoords {k : ℕ} (n L : ℕ) (st : Fin k → Option (ℕ × ℕ)) (i : Fin k) : List (Fin n) := match st i with
  | none => []
  | some (lo, len) => (List.range (min L len)).filterMap fun d => if h : lo + d < n then some ⟨lo + d, h⟩ else none
private theorem stateCoords_length_le {k : ℕ} (n L : ℕ) (st : Fin k → Option (ℕ × ℕ))
    (b : Fin k) : (stateCoords n L st b).length ≤ L := by
  dsimp only [stateCoords]
  cases h : st b with
  | none => exact Nat.zero_le L
  | some p =>
      rcases p with ⟨lo, len⟩
      exact Nat.le_trans (List.length_filterMap_le _ _) (by rw [List.length_range]; exact Nat.min_le_left L len)
private def ValidSearchState {k n : ℕ} (x y : Fin k → Assignment n) (L : ℕ) (st : Fin k → Option (ℕ × ℕ)) : Prop :=
  ∀ i : Fin k, match st i with
    | none => ndisjFn n (x i) (y i) = false
    | some (lo, len) => len ≤ L ∧ lo + len ≤ n ∧
        ∃ j : Fin n, lo ≤ j.1 ∧ j.1 < lo + len ∧ x i j = true ∧ y i j = true
private theorem stepState_valid {k n L : ℕ} (hL1 : 1 ≤ L) (x y : Fin k → Assignment n)
    {st : Fin k → Option (ℕ × ℕ)} (hv : ValidSearchState x y L st) :
    ValidSearchState x y ((L + 1) / 2) (stepState st (ndisjKFn k n (maskLeft st x) (maskLeft st y))) := by
  intro i; have hi := hv i; dsimp only [stepState]
  cases hst : st i with
  | none => rw [hst] at hi; exact hi
  | some p =>
      rcases p with ⟨lo, len⟩; rw [hst] at hi
      obtain ⟨hlenL, hlon, j, hjlo, hjhi, hxj, hyj⟩ := hi
      by_cases h1 : len ≤ 1
      · simp only [h1, ↓reduceIte]
        exact ⟨by omega, hlon, j, hjlo, hjhi, hxj, hyj⟩
      · simp only [h1, ↓reduceIte]
        by_cases hb : ndisjFn n (maskLeft st x i) (maskLeft st y i) = true
        · dsimp only [ndisjKFn]; simp only [hb, ↓reduceIte]
          obtain ⟨j', hj'x, hj'y⟩ := of_decide_eq_true hb; dsimp only [maskLeft] at hj'x hj'y; rw [hst] at hj'x hj'y
          obtain ⟨hwin, hxj'⟩ := Bool.and_eq_true_iff.mp hj'x; have hyj' := (Bool.and_eq_true_iff.mp hj'y).2
          obtain ⟨h1w, h2w⟩ := of_decide_eq_true hwin; exact ⟨by omega, by omega, j', h1w, h2w, hxj', hyj'⟩
        · have hbf : ndisjFn n (maskLeft st x i) (maskLeft st y i) = false := Bool.eq_false_iff.mpr hb
          simp only [ndisjKFn, hbf, Bool.false_eq_true, ↓reduceIte]
          have hnot_left : ¬(j.1 < lo + len / 2) := by
            intro hlt
            have htrue : ndisjFn n (maskLeft st x i) (maskLeft st y i) = true := by
              rw [ndisjFn, decide_eq_true_eq]; refine ⟨j, ?_, ?_⟩ <;> (dsimp only [maskLeft]; rw [hst])
              · exact Bool.and_eq_true_iff.mpr ⟨decide_eq_true ⟨hjlo, hlt⟩, hxj⟩
              · exact Bool.and_eq_true_iff.mpr ⟨decide_eq_true ⟨hjlo, hlt⟩, hyj⟩
            rw [htrue] at hbf; cases hbf
          exact ⟨by omega, by omega, j, by omega, by omega, hxj, hyj⟩
private def runHalvingList {k n : ℕ} :
    List (DetCommProtocol (Fin k → Assignment n) (Fin k → Assignment n) (Fin k → Bool)) →
    ℕ → (Fin k → Option (ℕ × ℕ)) →
    DetCommProtocol (Fin k → Assignment n) (Fin k → Assignment n) (Fin k → Option (Fin n))
  | [], L, st => detScanBlockList (stateCoords n L st) (List.finRange k) (fun _ => none)
  | π :: rest, L, st =>
      detCommBind (detCommPullback (maskLeft st) (maskLeft st) π)
        (fun b => runHalvingList rest ((L + 1) / 2) (stepState st b))
private theorem runHalvingList_cost {k n c : ℕ} :
    ∀ (πs : List (DetCommProtocol (Fin k → Assignment n) (Fin k → Assignment n) (Fin k → Bool)))
      (L : ℕ) (st : Fin k → Option (ℕ × ℕ)),
      (∀ π ∈ πs, π.ccCost ≤ c) →
      (runHalvingList πs L st).ccCost ≤ πs.length * c + 2 * k * halveBound πs.length L
  | [], L, st, _ => by
      dsimp only [runHalvingList, halveBound, List.length_nil]
      have h := (detScanBlockList_spec (stateCoords n L st) (stateCoords_length_le n L st)
        (List.finRange k) (fun _ => none) (List.nodup_finRange k)).1
      rw [List.length_finRange] at h; omega
  | π :: rest, L, st, hπs => by
      dsimp only [runHalvingList, halveBound, List.length_cons]
      have hpb := detCommPullback_spec (maskLeft st) (maskLeft st) π
      have hbind := detCommBind_spec (detCommPullback (maskLeft st) (maskLeft st) π)
        (fun b => runHalvingList rest ((L + 1) / 2) (stepState st b))
        (rest.length * c + 2 * k * halveBound rest.length ((L + 1) / 2))
        (fun b => runHalvingList_cost rest ((L + 1) / 2) (stepState st b)
          fun q hq => hπs q (List.mem_cons_of_mem π hq))
      have hc0 : (detCommPullback (maskLeft st) (maskLeft st) π).ccCost ≤ c := by
        rw [hpb.1]; exact hπs π List.mem_cons_self
      calc (detCommBind _ _).ccCost
          ≤ _ + (rest.length * c + 2 * k * halveBound rest.length ((L + 1) / 2)) := hbind.1
        _ ≤ c + (rest.length * c + 2 * k * halveBound rest.length ((L + 1) / 2)) := Nat.add_le_add_right hc0 _
        _ = (rest.length + 1) * c + 2 * k * halveBound rest.length ((L + 1) / 2) := by ring
private theorem stateCoords_scan_correct {k n L : ℕ} (x y : Fin k → Assignment n)
    {st : Fin k → Option (ℕ × ℕ)} (hv : ValidSearchState x y L st) :
    searchProdBool k n x y ((detScanBlockList (stateCoords n L st) (List.finRange k) (fun _ => none)).eval x y) =
      true := by
  have hev := (detScanBlockList_spec (stateCoords n L st) (stateCoords_length_le n L st)
    (List.finRange k) (fun _ => none) (List.nodup_finRange k)).2 x y
  rw [searchProdBool, decide_eq_true_eq]; intro i; rw [hev i]; simp only [List.mem_finRange, ↓reduceIte]
  have hi := hv i
  cases hst : st i with
  | none => rw [hst] at hi; dsimp only [stateCoords]; rw [hst]; simp [searchSingleBool, hi]
  | some p =>
      rcases p with ⟨lo, len⟩; rw [hst] at hi
      obtain ⟨hlenL, hlon, j, hjlo, hjhi, hxj, hyj⟩ := hi
      have hj_mem : j ∈ stateCoords n L st i := by
        dsimp only [stateCoords]; rw [hst]; dsimp only; rw [Nat.min_eq_right hlenL]
        refine List.mem_filterMap.mpr ⟨j.1 - lo, List.mem_range.mpr (by omega), ?_⟩
        have hadd : lo + (j.1 - lo) = j.1 := (by omega); have hlt : lo + (j.1 - lo) < n := (by omega)
        simp only [hlt, ↓reduceDIte]; congr 1; ext; exact hadd
      cases hf : (stateCoords n L st i).find? (fun j' => x i j' && y i j') with
      | none => have hfalse := List.find?_eq_none.mp hf j hj_mem; simp [hxj, hyj] at hfalse
      | some j' =>
          have hok : (x i j' && y i j') = true := @List.find?_some _ (fun j' : Fin n => x i j' && y i j') _ _ hf
          simpa [searchSingleBool] using hok
private theorem finDist_expect_const_mul {α : Type} (D : FinDist α) (c : ℝ) (g : α → ℝ) :
    D.expect (fun a => c * g a) = c * D.expect g := by
  dsimp only [FinDist.expect]
  induction D.entries with
  | nil => simp
  | cons e rest ih => simp only [List.map_cons, List.sum_cons, ih]; ring
private theorem runHalvingList_succ {k n : ℕ} {σ : ℝ} (hσ0 : 0 ≤ σ)
    (P : RandCommProtocol (Fin k → Assignment n) (Fin k → Assignment n) (Fin k → Bool))
    (hP : ∀ x y, σ ≤ P.expect fun π => if π.eval x y = ndisjKFn k n x y then (1 : ℝ) else 0)
    (x y : Fin k → Assignment n) :
    ∀ (s L : ℕ) (st : Fin k → Option (ℕ × ℕ)), 1 ≤ L → ValidSearchState x y L st →
      σ ^ s ≤ (FinDist.iidList s P).expect fun πs =>
        if searchProdBool k n x y ((runHalvingList πs L st).eval x y) then (1 : ℝ) else 0
  | 0, L, st, _, hv => by
      simp [FinDist.iidList, runHalvingList, stateCoords_scan_correct x y hv]
  | s + 1, L, st, hL1, hv => by
      dsimp only [FinDist.iidList]; rw [FinDist.expect_map, FinDist.expect_prod]
      have hinner : ∀ e ∈ P.entries, (if e.2.eval (maskLeft st x) (maskLeft st y) =
              ndisjKFn k n (maskLeft st x) (maskLeft st y) then (1 : ℝ) else 0) * σ ^ s ≤
          (FinDist.iidList s P).expect fun rest =>
            if searchProdBool k n x y ((runHalvingList (e.2 :: rest) L st).eval x y) then (1 : ℝ) else 0 := by
        intro e _
        have hev_step : ∀ rest, (runHalvingList (e.2 :: rest) L st).eval x y = (runHalvingList rest ((L + 1) / 2)
              (stepState st (e.2.eval (maskLeft st x) (maskLeft st y)))).eval x y := fun rest => by
          dsimp only [runHalvingList]; rw [detCommBind_eval, (detCommPullback_spec (maskLeft st) (maskLeft st) e.2).2]
        by_cases hok : e.2.eval (maskLeft st x) (maskLeft st y) = ndisjKFn k n (maskLeft st x) (maskLeft st y)
        · simp only [hok, ↓reduceIte, one_mul]; have hv' := stepState_valid hL1 x y hv
          have hih := runHalvingList_succ hσ0 P hP x y s ((L + 1) / 2) _ (by omega) hv'
          refine le_trans hih (FinDist.expect_le_expect _ fun r _ => ?_)
          rw [hev_step r.2, hok]
        · simp only [hok, ↓reduceIte, zero_mul]
          have h0 : (FinDist.iidList s P).expect (fun _ => (0 : ℝ)) ≤ (FinDist.iidList s P).expect fun rest =>
                if searchProdBool k n x y ((runHalvingList (e.2 :: rest) L st).eval x y) then 1 else 0 :=
            FinDist.expect_le_expect _ fun _ _ => by split_ifs <;> norm_num
          simpa [finDist_expect_const] using h0
      calc σ ^ (s + 1) = σ ^ s * σ := by rw [pow_succ, mul_comm]
        _ ≤ σ ^ s * (P.expect fun π =>
              if π.eval (maskLeft st x) (maskLeft st y) =
                ndisjKFn k n (maskLeft st x) (maskLeft st y) then (1 : ℝ) else 0) :=
            mul_le_mul_of_nonneg_left (hP _ _) (pow_nonneg hσ0 s)
        _ = P.expect (fun π =>
              (if π.eval (maskLeft st x) (maskLeft st y) =
                ndisjKFn k n (maskLeft st x) (maskLeft st y) then (1 : ℝ) else 0) * σ ^ s) := by
            rw [← finDist_expect_const_mul]; exact congrArg List.sum (List.map_congr_left fun _ _ => by ring)
        _ ≤ P.expect (fun a => (FinDist.iidList s P).expect fun b =>
              if searchProdBool k n x y ((runHalvingList (a :: b) L st).eval x y) then 1 else 0) :=
            FinDist.expect_le_expect P hinner
/-- **`Theorem 3` (Randomized Strong Direct Product Theorem for `NDISJ_n^{(k)}`, `Klauck10` §1.1):** For every `k ≥
1`, `n ≥ 1`, `0 ≤ σ`, and public-coin randomized protocol `P` for `NDISJ_n^{(k)}` of communication cost `P.cost ≤ (k
* n) / 2 ^ 39` achieving worst-case success probability `≥ σ` (`P.fnErrProb (ndisjKFn k n) x y ≤ 1 - σ`), `σ ^ 27648
≤ (1 / 2)^k`. -/
theorem thm_3_ndisj_rand_sdpt {k n : ℕ} {σ : ℝ} (hk1 : 1 ≤ k) (hn1 : 1 ≤ n) (hσ0 : 0 ≤ σ)
    (P : RandCommProtocol (Fin k → Assignment n) (Fin k → Assignment n) (Fin k → Bool))
    (hcost : P.cost ≤ (k * n) / 2 ^ 39)
    (hsucc : ∀ x y, P.fnErrProb (ndisjKFn k n) x y ≤ 1 - σ) :
    σ ^ 27648 ≤ (1 / 2 : ℝ) ^ k := by
  have hP_succ : ∀ x y, σ ≤ P.expect fun π => if π.eval x y = ndisjKFn k n x y then (1 : ℝ) else 0 := fun x y => by
    have herr := hsucc x y
    have h1 := one_sub_expect_ite P (fun π => π.eval x y = ndisjKFn k n x y)
    dsimp only [RandCommProtocol.fnErrProb] at herr; linarith
  by_cases hn_small : n ≤ 2 ^ 35
  · let x₀ : Fin k → Assignment n := fun _ j => decide (j.1 = 0)
    let yVec : (Fin k → Bool) → Fin k → Assignment n := fun u i j => u i && decide (j.1 = 0)
    have hnd_eq : ∀ u : Fin k → Bool, ndisjKFn k n x₀ (yVec u) = u := by
      intro u; funext i; dsimp only [ndisjKFn]
      by_cases hu : u i = true
      · rw [hu]; exact decide_eq_true ⟨⟨0, hn1⟩, by simp [x₀], by simp [yVec, hu]⟩
      · have huf := Bool.eq_false_iff.mpr hu; rw [huf]
        simp only [ndisjFn, decide_eq_false_iff_not, not_exists, not_and]; intro j _; simp [yVec, huf]
    have hπ_cnt : ∀ e ∈ P.entries, ∑ u : Fin k → Bool,
          (if e.2.eval x₀ (yVec u) = ndisjKFn k n x₀ (yVec u) then (1 : ℝ) else 0) ≤
        (2 : ℝ) ^ P.cost := by
      intro e he; have hsub : (Finset.univ.filter fun u : Fin k → Bool =>
          e.2.eval x₀ (yVec u) = ndisjKFn k n x₀ (yVec u)) ⊆
          ((detCommLeafRects e.2).map MonoRect.val).toFinset := by
        intro u hu; have heq : e.2.eval x₀ (yVec u) = u := (Finset.mem_filter.mp hu).2.trans (hnd_eq u)
        obtain ⟨h1p, h2p⟩ := detCommLeafRects_partition_exact e.2 x₀ (yVec u)
        have hne : ((detCommLeafRects e.2).filter fun rc => rc.mem x₀ (yVec u)) ≠ [] := by
          intro hc; rw [hc] at h1p; cases h1p
        obtain ⟨rc, hrc⟩ := List.exists_mem_of_ne_nil _ hne; obtain ⟨hm, hxy⟩ := List.mem_filter.mp hrc
        rw [List.mem_toFinset]; exact List.mem_map.mpr ⟨rc, hm, (h2p rc hm hxy).trans heq⟩
      have hlen_le : ((detCommLeafRects e.2).map MonoRect.val).length ≤ 2 ^ P.cost := by
        rw [List.length_map]; exact Nat.le_trans (detCommLeafRects_length e.2).2
          (Nat.pow_le_pow_right (by decide) (P.ccCost_le_cost e he))
      have hcard : (Finset.univ.filter fun u : Fin k → Bool =>
          e.2.eval x₀ (yVec u) = ndisjKFn k n x₀ (yVec u)).card ≤ 2 ^ P.cost :=
        Nat.le_trans (Finset.card_le_card hsub) (Nat.le_trans (List.toFinset_card_le _) hlen_le)
      rw [Finset.sum_boole]; exact_mod_cast hcard
    have hcard_u : ((Finset.univ : Finset (Fin k → Bool)).card : ℝ) = (2 : ℝ) ^ k := by
      rw [Finset.card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]; push_cast; rfl
    have h2k_pos : (0 : ℝ) < (2 : ℝ) ^ k := (by positivity)
    have hleaf : σ ≤ (2 : ℝ) ^ P.cost / (2 : ℝ) ^ k := by
      rw [le_div_iff₀ h2k_pos, mul_comm]
      calc (2 : ℝ) ^ k * σ
          = ∑ _u : Fin k → Bool, σ := by rw [Finset.sum_const, nsmul_eq_mul, hcard_u]
        _ ≤ ∑ u : Fin k → Bool,
              P.expect (fun π => if π.eval x₀ (yVec u) = ndisjKFn k n x₀ (yVec u) then 1 else 0) :=
            Finset.sum_le_sum fun u _ => hP_succ x₀ (yVec u)
        _ = P.expect (fun π => ∑ u : Fin k → Bool,
              if π.eval x₀ (yVec u) = ndisjKFn k n x₀ (yVec u) then (1 : ℝ) else 0) :=
            finDist_expect_sum P _
        _ ≤ P.expect (fun _ => (2 : ℝ) ^ P.cost) := FinDist.expect_le_expect P hπ_cnt
        _ = (2 : ℝ) ^ P.cost := finDist_expect_const P _
    have h2c : 2 * P.cost ≤ k := by
      have : k * n ≤ k * 2 ^ 35 := Nat.mul_le_mul_left k hn_small; omega
    have hσ2 : σ ^ 2 ≤ (1 / 2 : ℝ) ^ k := by
      calc σ ^ 2 ≤ ((2 : ℝ) ^ P.cost / (2 : ℝ) ^ k) ^ 2 := pow_le_pow_left₀ hσ0 hleaf 2
        _ = (2 : ℝ) ^ (2 * P.cost) / (2 : ℝ) ^ (2 * k) := by
            rw [div_pow, ← pow_mul, ← pow_mul, mul_comm P.cost 2, mul_comm k 2]
        _ ≤ (2 : ℝ) ^ k / (2 : ℝ) ^ (2 * k) :=
            div_le_div_of_nonneg_right (pow_le_pow_right₀ (by norm_num) h2c) (by positivity)
        _ = (1 / 2 : ℝ) ^ k := by
            have h2k_eq : (2 : ℝ) ^ (2 * k) = (2 : ℝ) ^ k * (2 : ℝ) ^ k := by
              rw [← pow_add]; congr 1; omega
            rw [h2k_eq, div_mul_eq_div_div, div_self (by positivity), one_div_pow]
    calc σ ^ 27648 = (σ ^ 2) ^ 13824 := by ring
      _ ≤ ((1 / 2 : ℝ) ^ k) ^ 13824 := pow_le_pow_left₀ (by positivity) hσ2 13824
      _ = (1 / 2 : ℝ) ^ (k * 13824) := (pow_mul _ _ _).symm
      _ ≤ (1 / 2 : ℝ) ^ k := pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
  · replace hn_small : 2 ^ 35 < n := lt_of_not_ge hn_small
    let initSt (b₀ : Fin k → Bool) : Fin k → Option (ℕ × ℕ) :=
      fun i => if b₀ i then some (0, n) else none
    let Q : RandCommProtocol (Fin k → Assignment n) (Fin k → Assignment n) (Fin k → Option (Fin n)) :=
      (P.prod (FinDist.iidList 35 P)).map fun q => detCommBind q.1 (fun b₀ => runHalvingList q.2 n (initSt b₀))
    have hQ_cost : Q.cost ≤ (k * n) / 2 ^ 32 := by
      have hiid_mem : ∀ (s : ℕ) (e : ℝ × List (DetCommProtocol (Fin k → Assignment n)
          (Fin k → Assignment n) (Fin k → Bool))),
          e ∈ (FinDist.iidList s P).entries → e.2.length = s ∧ ∀ π ∈ e.2, π.ccCost ≤ P.cost := by
        intro s; induction s with
        | zero =>
            intro e he; simp only [FinDist.iidList, FinDist.pure, List.mem_singleton] at he
            rw [he]; exact ⟨rfl, fun _ h => by cases h⟩
        | succ s ih =>
            intro e he; obtain ⟨e₀, he₀, rfl⟩ := List.mem_map.mp he
            obtain ⟨e₁, he₁, hmap⟩ := List.mem_flatMap.mp he₀; obtain ⟨e₂, he₂, rfl⟩ := List.mem_map.mp hmap
            obtain ⟨hlen, hmem⟩ := ih e₂ he₂; refine ⟨by simp [hlen], fun π hπ => ?_⟩
            rcases List.mem_cons.mp hπ with rfl | hr
            · exact P.ccCost_le_cost e₁ he₁
            · exact hmem π hr
      have hH35 : halveBound 35 n ≤ n / 2 ^ 34 := by
        have hlt := (halveBound_pos_and_shrink 35 n hn1).2; omega
      refine RandCommProtocol.cost_le_of_all Q _ fun e he => ?_
      obtain ⟨e₀, he₀, rfl⟩ := List.mem_map.mp he; obtain ⟨e₁, he₁, hmap⟩ := List.mem_flatMap.mp he₀
      obtain ⟨e₂, he₂, rfl⟩ := List.mem_map.mp hmap; obtain ⟨hlen35, hmem35⟩ := hiid_mem 35 e₂ he₂
      have hbind := detCommBind_spec e₁.2 (fun b₀ => runHalvingList e₂.2 n (initSt b₀))
        (35 * P.cost + 2 * k * halveBound 35 n) fun b₀ => by
          have hc := runHalvingList_cost e₂.2 n (initSt b₀) hmem35; simpa [hlen35] using hc
      have hc1 := P.ccCost_le_cost e₁ he₁; have h2kH : 2 * k * halveBound 35 n ≤ 2 * k * (n / 2 ^ 34) :=
        Nat.mul_le_mul_left (2 * k) hH35
      have hdiv_le : 2 * k * (n / 2 ^ 34) ≤ (k * n) / 2 ^ 33 := by
        refine (Nat.le_div_iff_mul_le (by decide)).mpr ?_
        calc (2 * k * (n / 2 ^ 34)) * 2 ^ 33
            = k * (2 ^ 34 * (n / 2 ^ 34)) := by ring
          _ ≤ k * n := Nat.mul_le_mul_left k (Nat.mul_div_le n (2 ^ 34))
      dsimp only; have := hbind.1; omega
    have hQ_succ : ∀ x y, Q.relErrProb (fun x' y' o => searchProdBool k n x' y' o = true) x y ≤ 1 - σ ^ 36 := by
      intro x y
      have h1 := one_sub_expect_ite Q (fun π => searchProdBool k n x y (π.eval x y) = true)
      dsimp only [RandCommProtocol.relErrProb]
      suffices hge : σ ^ 36 ≤ Q.expect fun π =>
          if searchProdBool k n x y (π.eval x y) = true then (1 : ℝ) else 0 by linarith
      dsimp only [Q]; rw [FinDist.expect_map, FinDist.expect_prod]
      have hinit_valid : ValidSearchState x y n (initSt (ndisjKFn k n x y)) := by
        intro i; dsimp only [initSt, ndisjKFn]
        by_cases hnd : ndisjFn n (x i) (y i) = true
        · simp only [hnd, ↓reduceIte]; obtain ⟨j, hxj, hyj⟩ := of_decide_eq_true hnd
          exact ⟨le_refl n, by omega, j, Nat.zero_le _, by omega, hxj, hyj⟩
        · have hf := Bool.eq_false_iff.mpr hnd; simp [hf]
      have hinner : ∀ e ∈ P.entries, (if e.2.eval x y = ndisjKFn k n x y then (1 : ℝ) else 0) * σ ^ 35 ≤
          (FinDist.iidList 35 P).expect fun rest => if searchProdBool k n x y
              ((detCommBind e.2 (fun b₀ => runHalvingList rest n (initSt b₀))).eval x y) = true
            then (1 : ℝ) else 0 := by
        intro e _
        by_cases hok : e.2.eval x y = ndisjKFn k n x y
        · simp only [hok, ↓reduceIte, one_mul]
          have h35 := runHalvingList_succ hσ0 P hP_succ x y 35 n (initSt (ndisjKFn k n x y)) hn1 hinit_valid
          refine le_trans h35 (FinDist.expect_le_expect _ fun r _ => ?_)
          rw [detCommBind_eval, hok]
        · simp only [hok, ↓reduceIte, zero_mul]
          have h0 : (FinDist.iidList 35 P).expect (fun _ => (0 : ℝ)) ≤ (FinDist.iidList 35 P).expect fun rest =>
                if searchProdBool k n x y
                  ((detCommBind e.2 (fun b₀ => runHalvingList rest n (initSt b₀))).eval x y) = true
                then (1 : ℝ) else 0 :=
            FinDist.expect_le_expect _ fun _ _ => by split_ifs <;> norm_num
          simpa [finDist_expect_const] using h0
      calc σ ^ 36 = σ ^ 35 * σ := by ring
        _ ≤ σ ^ 35 * (P.expect fun π =>
              if π.eval x y = ndisjKFn k n x y then (1 : ℝ) else 0) :=
            mul_le_mul_of_nonneg_left (hP_succ x y) (pow_nonneg hσ0 35)
        _ = P.expect (fun π =>
              (if π.eval x y = ndisjKFn k n x y then (1 : ℝ) else 0) * σ ^ 35) := by
            rw [← finDist_expect_const_mul]; exact congrArg List.sum (List.map_congr_left fun _ _ => by ring)
        _ ≤ P.expect (fun a => (FinDist.iidList 35 P).expect fun b =>
              if searchProdBool k n x y ((detCommBind a (fun b₀ => runHalvingList b n (initSt b₀))).eval x y) = true
              then (1 : ℝ) else 0) := FinDist.expect_le_expect P hinner
    have hthm2 := thm_2_rand_search_sdpt hk1 hn1 (pow_nonneg hσ0 36) Q hQ_cost hQ_succ
    have hexp : (σ ^ 36) ^ 768 = σ ^ 27648 := (by ring); rwa [← hexp]
end PNP.Klauck10SmoothRectDualSDPTCore
