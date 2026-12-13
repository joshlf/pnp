/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.DecDNNFToOneNBPTheorem
import PNP.BoundedTreewidthNROBPLowerBoundTheorem
import PNP.PartialMatchingWidthNROBPAtlas
import PNP.HeytingFPBinaryBridge
import PNP.GrandBarrierSynthesis
import PNP.AlgebrizationBarrier
import PNP.PichVTC0AndVNC1Unprovability

/-!
# Monotone `k`-DNF Compression (`Thm 3.4`) & Unrestricted `DecDNNF` Lower Bounds (`BLRS13`)

Formalizes the monotone `k`-DNF specialization (`§5`), unrestricted `DecDNNF` lower-bound
lifting (`Razgon '17 -> BLRS13`), clocked `Type 0` anchors, Peano-free complexity barriers,
and the isolated Peano-consistent capstone with zero direct `Mathlib` imports:

1. **Monotone `k`-DNF Bounds (`[BLRS13-E3]`, `Prop 5.1`, `Lemma 5.2`, `Lemma 3.3`, `Thm 3.4`):**
   - Defines `IsMonotoneFn`, `MonotoneDNF`, `IsMonotoneKDNF`, `IsNonRedundantDecDNNF` (every
     `.conj` child computes a non-constant Boolean function), and `maxAndDepth` (`A_u`).
   - Proves `IsNonRedundantDecDNNF D → NoVarFreeConjChild D = true`, `Prop 5.1` (monotone
     closure of reachable sub-DAGs), `Lemma 5.2` (critical sensitive subset of size `≥ A_u + 1`),
     `Lemma 3.3` (`A_{root} ≤ k - 1` and `maxLightDepth D ≤ k - 1`), and repaired `Thm 3.4`
     (`size ≤ N * (M + 1) ^ (k - 1)`, and `≤ N ^ k` for `1 ≤ k`).
   - Exhibits `redundant1DNFDAG`, verifying that forbidding variable-free `.conj` children
     (`NoVarFreeConjChild = true`) alone is insufficient without `IsNonRedundantDecDNNF`.
2. **Unrestricted `DecDNNF` Lower Bounds on Bounded-Treewidth `Razgon` Instances:**
   - Lifts `theorem3_bounded_tw_nrobp_lower_bound`, `theorem3_bounded_tw_nrobp_real_lower_bound`,
     and `exists_bounded_tw_class_hard_for_nrobp` via `Corollary 3.2` to general unrestricted
     `WellFormedDecDNNF`s (`n^{k / C} ≤ N^{floor(log2 N) + 1}`).
3. **Suite Synthesis, Clocked `Type 0` Witnesses, & Peano-Free Barriers:**
   - Bundles the full `BLRS13DecDNNFToOneNBPSuite`, concrete round-trip `phi40DecDNNF`
     compression into deterministic `OneNBP`, `BMPolyTimeFn` / `BMDecidableInP` anchors, and
     the Four-Barrier / `V⁰ / VTC⁰ / VNC¹` synthesis without Peano consistency.
4. **Isolated `Peano`-Consistent Grand Capstone (`blrs13_decdnnf_to_onenbp_grand_atlas`):**
   - Single capstone isolating `[FFL.Entailment.Consistent FFL.FirstOrder.Arithmetic.Peano]`.
-/

set_option autoImplicit false

namespace PNP.DecDNNFToOneNBPLowerBound

open PNP.FiniteSearch
open PNP.GraphBranchWidthAndTreeWidthCore
open PNP.PartialMatchingWidthCore
open PNP.SolutionCountingDecisionTreeCore
open PNP.ReadOnceNBPProofCore
open PNP.BoundedTreewidthNROBPLowerBoundTheorem
open PNP.PartialMatchingWidthNROBPAtlas
open PNP.Razgon25MainstreamDNNFCore
open PNP.DecDNNFToOneNBPCore
open PNP.DecDNNFToOneNBPCompression
open PNP.DecDNNFToOneNBPTheorem

/-! ## Section 1: Monotone `k`-DNF Specialization (`[BLRS13-E3]`, `Lemma 3.3`, & `Thm 3.4`) -/

/-- Monotonicity predicate for a Boolean function `Assignment n → Bool`. -/
def IsMonotoneFn {n : Nat} (f : Assignment n → Bool) : Prop :=
  ∀ x y : Assignment n, (∀ v : Fin n, x v = true → y v = true) → f x = true → f y = true

/-- Finite monotone DNF represented as a list of positive variable-term `Finset`s. -/
abbrev MonotoneDNF (n : Nat) := List (Finset (Fin n))

/-- Boolean evaluation of a monotone DNF `Φ` on assignment `x`. -/
def MonotoneDNF.eval {n : Nat} (Φ : MonotoneDNF n) (x : Assignment n) : Bool :=
  Φ.any fun t => decide (∀ v ∈ t, x v = true)

/-- Term-width bound asserting `Φ` is a monotone `k`-DNF (each term has at most `k` vars). -/
def IsMonotoneKDNF {n : Nat} (k : Nat) (Φ : MonotoneDNF n) : Prop :=
  ∀ t ∈ Φ, t.card ≤ k

/-- Every `MonotoneDNF.eval Φ` is monotone (`IsMonotoneFn`). -/
theorem monotoneDNF_isMonotone {n : Nat} (Φ : MonotoneDNF n) :
    IsMonotoneFn Φ.eval := by
  intro x y hle hx
  simp only [MonotoneDNF.eval, List.any_eq_true, decide_eq_true_eq] at hx ⊢
  obtain ⟨t, ht, hxt⟩ := hx
  exact ⟨t, ht, fun v hv => hle v (hxt v hv)⟩

/-- `[BLRS13-E3]` Non-redundancy guard: every `.conj` gate child computes a non-constant
Boolean function (`∃ x y, evalAt D c x = true ∧ evalAt D c y = false`). -/
def IsNonRedundantDecDNNF {n : Nat} (D : DecDNNF n) : Prop :=
  ∀ u < D.nodes.length, ∀ c₀ c₁ : Nat,
    D.nodes.getD u .falseSink = .conj c₀ c₁ →
      (∃ x y : Assignment n, evalAt D c₀ x = true ∧ evalAt D c₀ y = false) ∧
      (∃ x y : Assignment n, evalAt D c₁ x = true ∧ evalAt D c₁ y = false)

/-- Non-redundancy (`[BLRS13-E3]`) strictly implies `[BLRS13-E2]` (`NoVarFreeConjChild`). -/
theorem noVarFreeConjChild_of_nonRedundant {n : Nat} {D : DecDNNF n}
    (hwf : WellFormedDecDNNF D = true) (hnr : IsNonRedundantDecDNNF D) :
    NoVarFreeConjChild D = true := by
  rw [noVarFreeConjChild_iff]
  intro i hi
  rcases hnd : D.nodes.getD i .falseSink with _ | _ | ⟨_, _, _⟩ | ⟨c₀, c₁⟩
  · trivial
  · trivial
  · trivial
  · have ha := (wellFormedDecDNNF_iff.mp hwf).2 i hi
    rw [hnd] at ha
    obtain ⟨⟨x₀, y₀, hx0, hy0⟩, ⟨x₁, y₁, hx1, hy1⟩⟩ := hnr i hi c₀ c₁ hnd
    refine ⟨?_, ?_⟩
    · by_contra hemt
      have hsub : varsAt D c₀ = ∅ := by simpa using hemt
      have heq := evalAt_depends_only_on_varsAt hwf c₀ (lt_trans ha.1 hi) x₀ y₀
        (fun v hv => by rw [hsub] at hv; cases hv)
      rw [hx0, hy0] at heq; cases heq
    · by_contra hemt
      have hsub : varsAt D c₁ = ∅ := by simpa using hemt
      have heq := evalAt_depends_only_on_varsAt hwf c₁ (lt_trans ha.2.1 hi) x₁ y₁
        (fun v hv => by rw [hsub] at hv; cases hv)
      rw [hx1, hy1] at heq; cases heq

/-- Maximum number of `.conj` (AND) gates `A_u` along any path from `u` to a leaf in `D`. -/
def maxAndDepth {n : Nat} (D : DecDNNF n) : Nat → Nat
  | u =>
      if _ : u < D.nodes.length then
        match D.nodes.getD u .falseSink with
        | .falseSink => 0
        | .trueSink => 0
        | .branch _ lo hi =>
            if _ : lo < u ∧ hi < u then max (maxAndDepth D lo) (maxAndDepth D hi) else 0
        | .conj c₀ c₁ =>
            if _ : c₀ < u ∧ c₁ < u then 1 + max (maxAndDepth D c₀) (maxAndDepth D c₁) else 0
      else 0
termination_by u => u

/-- Single-step unfolding equation for `maxAndDepth D u` on a `WellFormedDecDNNF`. -/
theorem maxAndDepth_step {n : Nat} {D : DecDNNF n} (hwf : WellFormedDecDNNF D = true)
    {u : Nat} (hu : u < D.nodes.length) :
    maxAndDepth D u =
      match D.nodes.getD u .falseSink with
      | .falseSink => 0
      | .trueSink => 0
      | .branch _ lo hi => max (maxAndDepth D lo) (maxAndDepth D hi)
      | .conj c₀ c₁ => 1 + max (maxAndDepth D c₀) (maxAndDepth D c₁) := by
  have ha := (wellFormedDecDNNF_iff.mp hwf).2 u hu
  conv_lhs => unfold maxAndDepth
  simp only [hu, ↓reduceDIte]
  rcases hnd : D.nodes.getD u .falseSink with _ | _ | ⟨_, lo, hi⟩ | ⟨c₀, c₁⟩
  · rfl
  · rfl
  · rw [hnd] at ha; simp only [ha.1, ha.2.1, and_self, ↓reduceDIte]
  · rw [hnd] at ha; simp only [ha.1, ha.2.1, and_self, ↓reduceDIte]

/-- Light depth is always bounded by AND-depth (`lightDepth D u ≤ maxAndDepth D u`). -/
theorem lightDepth_le_maxAndDepth {n : Nat} {D : DecDNNF n} (hwf : WellFormedDecDNNF D = true) :
    ∀ u : Nat, u < D.nodes.length → lightDepth D u ≤ maxAndDepth D u := by
  intro u
  induction u using Nat.strongRecOn with
  | ind u ih =>
      intro hu
      have ha := (wellFormedDecDNNF_iff.mp hwf).2 u hu
      rw [lightDepth_step hwf hu, maxAndDepth_step hwf hu]
      rcases hnd : D.nodes.getD u .falseSink with _ | _ | ⟨_, lo, hi⟩ | ⟨c₀, c₁⟩
      · exact le_rfl
      · exact le_rfl
      · rw [hnd] at ha
        exact Nat.max_le.mpr
          ⟨le_trans (ih lo ha.1 (lt_trans ha.1 hu)) (le_max_left _ _),
           le_trans (ih hi ha.2.1 (lt_trans ha.2.1 hu)) (le_max_right _ _)⟩
      · rw [hnd] at ha
        dsimp only [lightChildOf, heavyChildOf]
        rw [hnd]
        dsimp only
        rw [Nat.add_comm 1 _]
        split_ifs
        · have i0 := ih c₀ ha.1 (lt_trans ha.1 hu)
          have i1 := ih c₁ ha.2.1 (lt_trans ha.2.1 hu)
          exact Nat.max_le.mpr
            ⟨Nat.add_le_add_right (le_trans i0 (le_max_left _ _)) 1,
             le_trans i1 (le_trans (le_max_right _ _) (Nat.le_succ _))⟩
        · have i0 := ih c₀ ha.1 (lt_trans ha.1 hu)
          have i1 := ih c₁ ha.2.1 (lt_trans ha.2.1 hu)
          exact Nat.max_le.mpr
            ⟨Nat.add_le_add_right (le_trans i1 (le_max_right _ _)) 1,
             le_trans i0 (le_trans (le_max_left _ _) (Nat.le_succ _))⟩

/-- **`Prop 5.1` (`[BLRS13-E3]`):** Under `WellFormedDecDNNF` and `IsNonRedundantDecDNNF`,
monotonicity propagates downward from `u` to both children of every `.branch` and `.conj` gate. -/
theorem prop5_1_monotone_subdags {n : Nat} {D : DecDNNF n}
    (hwf : WellFormedDecDNNF D = true) (hnr : IsNonRedundantDecDNNF D)
    {u : Nat} (hu : u < D.nodes.length) (hmono : IsMonotoneFn (evalAt D u)) :
    match D.nodes.getD u .falseSink with
    | .falseSink => True
    | .trueSink => True
    | .branch _ lo hi => IsMonotoneFn (evalAt D lo) ∧ IsMonotoneFn (evalAt D hi)
    | .conj c₀ c₁ => IsMonotoneFn (evalAt D c₀) ∧ IsMonotoneFn (evalAt D c₁) := by
  have ha := (wellFormedDecDNNF_iff.mp hwf).2 u hu
  rcases hnd : D.nodes.getD u .falseSink with _ | _ | ⟨v, lo, hi⟩ | ⟨c₀, c₁⟩
  · trivial
  · trivial
  · rw [hnd] at ha
    refine ⟨?_, ?_⟩
    · intro x y hle hx
      let x' : Assignment n := fun w => if w = v then false else x w
      let y' : Assignment n := fun w => if w = v then false else y w
      have hle' : ∀ w : Fin n, x' w = true → y' w = true := by
        intro w hw
        dsimp only [x', y'] at hw ⊢
        by_cases hwv : w = v
        · simp [hwv] at hw ⊢
        · simp only [hwv, ↓reduceIte] at hw ⊢; exact hle w hw
      have hx' : evalAt D lo x' = evalAt D lo x :=
        evalAt_depends_only_on_varsAt hwf lo (lt_trans ha.1 hu) x' x fun w hw => by
          have hne : w ≠ v := fun he => ha.2.2.1 (he ▸ hw)
          simp [x', hne]
      have hy' : evalAt D lo y' = evalAt D lo y :=
        evalAt_depends_only_on_varsAt hwf lo (lt_trans ha.1 hu) y' y fun w hw => by
          have hne : w ≠ v := fun he => ha.2.2.1 (he ▸ hw)
          simp [y', hne]
      have huv_x : evalAt D u x' = true := by
        rw [evalAt_step x' hwf hu, hnd]
        dsimp only
        have hxv : x' v = false := by simp [x']
        rw [hxv]
        simp only [Bool.false_eq_true, ↓reduceIte]
        exact hx'.trans hx
      have huv_y := hmono x' y' hle' huv_x
      rw [evalAt_step y' hwf hu, hnd] at huv_y
      dsimp only at huv_y
      have hyv : y' v = false := by simp [y']
      rw [hyv] at huv_y
      simp only [Bool.false_eq_true, ↓reduceIte] at huv_y
      exact hy'.symm.trans huv_y
    · intro x y hle hx
      let x' : Assignment n := fun w => if w = v then true else x w
      let y' : Assignment n := fun w => if w = v then true else y w
      have hle' : ∀ w : Fin n, x' w = true → y' w = true := by
        intro w hw
        dsimp only [x', y'] at hw ⊢
        by_cases hwv : w = v
        · simp [hwv] at hw ⊢
        · simp only [hwv, ↓reduceIte] at hw ⊢; exact hle w hw
      have hx' : evalAt D hi x' = evalAt D hi x :=
        evalAt_depends_only_on_varsAt hwf hi (lt_trans ha.2.1 hu) x' x fun w hw => by
          have hne : w ≠ v := fun he => ha.2.2.2 (he ▸ hw)
          simp [x', hne]
      have hy' : evalAt D hi y' = evalAt D hi y :=
        evalAt_depends_only_on_varsAt hwf hi (lt_trans ha.2.1 hu) y' y fun w hw => by
          have hne : w ≠ v := fun he => ha.2.2.2 (he ▸ hw)
          simp [y', hne]
      have huv_x : evalAt D u x' = true := by
        rw [evalAt_step x' hwf hu, hnd]
        dsimp only
        have hxv : x' v = true := by simp [x']
        rw [hxv]
        simp only [↓reduceIte]
        exact hx'.trans hx
      have huv_y := hmono x' y' hle' huv_x
      rw [evalAt_step y' hwf hu, hnd] at huv_y
      dsimp only at huv_y
      have hyv : y' v = true := by simp [y']
      rw [hyv] at huv_y
      simp only [↓reduceIte] at huv_y
      exact hy'.symm.trans huv_y
  · rw [hnd] at ha
    obtain ⟨⟨_, _, _, _⟩, ⟨z₁, _, hz1, _⟩⟩ := hnr u hu c₀ c₁ hnd
    obtain ⟨⟨z₀, _, hz0, _⟩, _⟩ := hnr u hu c₀ c₁ hnd
    refine ⟨?_, ?_⟩
    · intro x y hle hx
      let x' : Assignment n := fun w => if w ∈ varsAt D c₀ then x w else z₁ w
      let y' : Assignment n := fun w => if w ∈ varsAt D c₀ then y w else z₁ w
      have hle' : ∀ w : Fin n, x' w = true → y' w = true := by
        intro w hw
        dsimp only [x', y'] at hw ⊢
        by_cases hwm : w ∈ varsAt D c₀
        · simp only [hwm, ↓reduceIte] at hw ⊢; exact hle w hw
        · simp only [hwm, ↓reduceIte] at hw ⊢; exact hw
      have hx0 : evalAt D c₀ x' = evalAt D c₀ x :=
        evalAt_depends_only_on_varsAt hwf c₀ (lt_trans ha.1 hu) x' x fun w hw => by simp [x', hw]
      have hy0 : evalAt D c₀ y' = evalAt D c₀ y :=
        evalAt_depends_only_on_varsAt hwf c₀ (lt_trans ha.1 hu) y' y fun w hw => by simp [y', hw]
      have hx1 : evalAt D c₁ x' = evalAt D c₁ z₁ :=
        evalAt_depends_only_on_varsAt hwf c₁ (lt_trans ha.2.1 hu) x' z₁ fun w hw => by
          have hnot : w ∉ varsAt D c₀ := Finset.disjoint_right.mp ha.2.2 hw
          simp [x', hnot]
      have huv_x : evalAt D u x' = true := by
        rw [evalAt_step x' hwf hu, hnd]
        dsimp only
        rw [hx0, hx1, hx, hz1]; rfl
      have huv_y := hmono x' y' hle' huv_x
      rw [evalAt_step y' hwf hu, hnd] at huv_y
      dsimp only at huv_y
      rw [hy0] at huv_y
      exact (Bool.and_eq_true _ _ |>.mp huv_y).1
    · intro x y hle hx
      let x' : Assignment n := fun w => if w ∈ varsAt D c₁ then x w else z₀ w
      let y' : Assignment n := fun w => if w ∈ varsAt D c₁ then y w else z₀ w
      have hle' : ∀ w : Fin n, x' w = true → y' w = true := by
        intro w hw
        dsimp only [x', y'] at hw ⊢
        by_cases hwm : w ∈ varsAt D c₁
        · simp only [hwm, ↓reduceIte] at hw ⊢; exact hle w hw
        · simp only [hwm, ↓reduceIte] at hw ⊢; exact hw
      have hx1 : evalAt D c₁ x' = evalAt D c₁ x :=
        evalAt_depends_only_on_varsAt hwf c₁ (lt_trans ha.2.1 hu) x' x fun w hw => by simp [x', hw]
      have hy1 : evalAt D c₁ y' = evalAt D c₁ y :=
        evalAt_depends_only_on_varsAt hwf c₁ (lt_trans ha.2.1 hu) y' y fun w hw => by simp [y', hw]
      have hx0 : evalAt D c₀ x' = evalAt D c₀ z₀ :=
        evalAt_depends_only_on_varsAt hwf c₀ (lt_trans ha.1 hu) x' z₀ fun w hw => by
          have hnot : w ∉ varsAt D c₁ := Finset.disjoint_left.mp ha.2.2 hw
          simp [x', hnot]
      have huv_x : evalAt D u x' = true := by
        rw [evalAt_step x' hwf hu, hnd]
        dsimp only
        rw [hx0, hx1, hx, hz0]; rfl
      have huv_y := hmono x' y' hle' huv_x
      rw [evalAt_step y' hwf hu, hnd] at huv_y
      dsimp only at huv_y
      rw [hy1] at huv_y
      exact (Bool.and_eq_true _ _ |>.mp huv_y).2

private def flipAssign {n : Nat} (x : Assignment n) (w : Fin n) : Assignment n :=
  fun v => if v = w then !(x w) else x v

private theorem nonconstant_monotone_has_critical_var {n : Nat}
    {f : Assignment n → Bool} {V : Finset (Fin n)}
    (hmono : IsMonotoneFn f) (hdep : ∀ x y : Assignment n, (∀ v ∈ V, x v = y v) → f x = f y)
    {xt xf : Assignment n} (hxt : f xt = true) (hxf : f xf = false) :
    ∃ (x : Assignment n) (w : Fin n),
      w ∈ V ∧ f x = true ∧ x w = true ∧ f (flipAssign x w) = false := by
  let assignOf : Finset (Fin n) → Assignment n := fun T v => decide (v ∈ T)
  let cands := V.powerset.filter fun T => f (assignOf T)
  have hf_allFalse : f (fun _ => false) = false := by
    by_contra ht
    have htru : f (fun _ => false) = true := Bool.eq_true_of_not_eq_false ht
    have hy := hmono (fun _ => false) xf (fun _ h => by cases h) htru
    rw [hxf] at hy; cases hy
  have hf_allTrue : f (fun _ => true) = true :=
    hmono xt (fun _ => true) (fun _ _ => rfl) hxt
  have hf_V : f (assignOf V) = true := by
    have heq := hdep (assignOf V) (fun _ => true) fun v hv => by simp [assignOf, hv]
    rw [heq, hf_allTrue]
  have hf_empty : f (assignOf ∅) = false := by
    have heq := hdep (assignOf ∅) (fun _ => false) fun v _ => by simp [assignOf]
    rw [heq, hf_allFalse]
  have hne : cands.Nonempty := ⟨V, Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.Subset.refl _), hf_V⟩⟩
  obtain ⟨T, hT_mem, hT_min⟩ := cands.exists_min_image Finset.card hne
  have hT_sub : T ⊆ V := Finset.mem_powerset.mp (Finset.mem_filter.mp hT_mem).1
  have hT_sat : f (assignOf T) = true := (Finset.mem_filter.mp hT_mem).2
  have hT_ne : T.Nonempty := by
    by_contra hem
    have hTeq : T = ∅ := Finset.not_nonempty_iff_eq_empty.mp hem
    rw [hTeq, hf_empty] at hT_sat
    cases hT_sat
  obtain ⟨w, hwT⟩ := hT_ne
  refine ⟨assignOf T, w, hT_sub hwT, hT_sat, by simp [assignOf, hwT], ?_⟩
  have hflip_eq : flipAssign (assignOf T) w = assignOf (T.erase w) := by
    funext v
    dsimp only [flipAssign, assignOf]
    by_cases hwv : v = w
    · subst hwv; simp [hwT]
    · simp [hwv, Finset.mem_erase]
  rw [hflip_eq]
  by_contra ht
  have htru : f (assignOf (T.erase w)) = true := Bool.eq_true_of_not_eq_false ht
  have hT'_mem : T.erase w ∈ cands :=
    Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.Subset.trans (Finset.erase_subset _ _) hT_sub), htru⟩
  have hcard_lt := Finset.card_erase_lt_of_mem hwT
  have hle := hT_min (T.erase w) hT'_mem
  omega

/-- **`Lemma 5.2` (`[BLRS13-E3]`):** At every reachable monotone sub-DAG `u` with `1 ≤ maxAndDepth D u`,
non-redundancy yields a satisfying assignment `x` and a critical variable subset `S ⊆ varsAt D u`
of cardinality `≥ maxAndDepth D u + 1` where flipping any `v ∈ S` falsifies `evalAt D u`. -/
theorem lemma5_2_sensitivity_witness {n : Nat} {D : DecDNNF n}
    (hwf : WellFormedDecDNNF D = true) (hnr : IsNonRedundantDecDNNF D) :
    ∀ u : Nat, u < D.nodes.length →
      IsMonotoneFn (evalAt D u) → 1 ≤ maxAndDepth D u →
      ∃ (x : Assignment n) (S : Finset (Fin n)),
        S ⊆ varsAt D u ∧
        maxAndDepth D u + 1 ≤ S.card ∧
        evalAt D u x = true ∧
        (∀ v ∈ S, x v = true) ∧
        (∀ v ∈ S, evalAt D u (flipAssign x v) = false) := by
  intro u
  induction u using Nat.strongRecOn with
  | ind u ih =>
      intro hu hmono hpos
      have ha := (wellFormedDecDNNF_iff.mp hwf).2 u hu
      have hprop := prop5_1_monotone_subdags hwf hnr hu hmono
      have hand := maxAndDepth_step hwf hu
      rcases hnd : D.nodes.getD u .falseSink with _ | _ | ⟨v, lo, hi⟩ | ⟨c₀, c₁⟩
      · rw [hand, hnd] at hpos; cases hpos
      · rw [hand, hnd] at hpos; cases hpos
      · rw [hnd] at ha hprop hand
        dsimp only at hand
        have hpos' : 1 ≤ max (maxAndDepth D lo) (maxAndDepth D hi) := by simpa [hand] using hpos
        by_cases hmx : maxAndDepth D lo ≤ maxAndDepth D hi
        · have hhi_pos : 1 ≤ maxAndDepth D hi := by rwa [max_eq_right hmx] at hpos'
          obtain ⟨x₁, S, hS_sub, hS_card, hx1, hS_true, hS_flip⟩ :=
            ih hi ha.2.1 (lt_trans ha.2.1 hu) hprop.2 hhi_pos
          let x : Assignment n := fun w => if w = v then true else x₁ w
          have hS_sub_u : S ⊆ varsAt D u := by
            intro w hw
            rw [varsAt_step hwf hu, hnd]
            exact Finset.mem_insert_of_mem (Finset.mem_union_right _ (hS_sub hw))
          have hx_agree : ∀ w ∈ varsAt D hi, x w = x₁ w := fun w hw => by
            have hne : w ≠ v := fun he => ha.2.2.2 (he ▸ hw)
            simp [x, hne]
          have hv_not_S : v ∉ S := fun hv => ha.2.2.2 (hS_sub hv)
          refine ⟨x, S, hS_sub_u, ?_, ?_, ?_, ?_⟩
          · rw [hand, max_eq_right hmx]; exact hS_card
          · rw [evalAt_step x hwf hu, hnd]; dsimp only
            have hxv : x v = true := by simp [x]
            rw [hxv]; simp only [↓reduceIte]
            rw [evalAt_depends_only_on_varsAt hwf hi (lt_trans ha.2.1 hu) x x₁ hx_agree, hx1]
          · intro w hw
            have hne : w ≠ v := fun he => hv_not_S (he ▸ hw)
            simp [x, hne, hS_true w hw]
          · intro w hw
            have hne : w ≠ v := fun he => hv_not_S (he ▸ hw)
            have hfx_v : flipAssign x w v = true := by simp [flipAssign, x, hne.symm]
            rw [evalAt_step (flipAssign x w) hwf hu, hnd]; dsimp only
            rw [hfx_v]; simp only [↓reduceIte]
            have hagree : ∀ z ∈ varsAt D hi, flipAssign x w z = flipAssign x₁ w z := fun z hz => by
              have hzv : z ≠ v := fun he => ha.2.2.2 (he ▸ hz)
              dsimp only [flipAssign, x]
              by_cases hzw : z = w <;> simp [hzw, hzv, hne]
            rw [evalAt_depends_only_on_varsAt hwf hi (lt_trans ha.2.1 hu) _ _ hagree, hS_flip w hw]
        · have hmx' : maxAndDepth D hi ≤ maxAndDepth D lo := Nat.le_of_not_le hmx
          have hlo_pos : 1 ≤ maxAndDepth D lo := by rwa [max_eq_left hmx'] at hpos'
          obtain ⟨x₀, S, hS_sub, hS_card, hx0, hS_true, hS_flip⟩ :=
            ih lo ha.1 (lt_trans ha.1 hu) hprop.1 hlo_pos
          let x : Assignment n := fun w => if w = v then false else x₀ w
          have hS_sub_u : S ⊆ varsAt D u := by
            intro w hw
            rw [varsAt_step hwf hu, hnd]
            exact Finset.mem_insert_of_mem (Finset.mem_union_left _ (hS_sub hw))
          have hx_agree : ∀ w ∈ varsAt D lo, x w = x₀ w := fun w hw => by
            have hne : w ≠ v := fun he => ha.2.2.1 (he ▸ hw)
            simp [x, hne]
          have hv_not_S : v ∉ S := fun hv => ha.2.2.1 (hS_sub hv)
          refine ⟨x, S, hS_sub_u, ?_, ?_, ?_, ?_⟩
          · rw [hand, max_eq_left hmx']; exact hS_card
          · rw [evalAt_step x hwf hu, hnd]; dsimp only
            have hxv : x v = false := by simp [x]
            rw [hxv]; simp only [Bool.false_eq_true, ↓reduceIte]
            rw [evalAt_depends_only_on_varsAt hwf lo (lt_trans ha.1 hu) x x₀ hx_agree, hx0]
          · intro w hw
            have hne : w ≠ v := fun he => hv_not_S (he ▸ hw)
            simp [x, hne, hS_true w hw]
          · intro w hw
            have hne : w ≠ v := fun he => hv_not_S (he ▸ hw)
            have hfx_v : flipAssign x w v = false := by simp [flipAssign, x, hne.symm]
            rw [evalAt_step (flipAssign x w) hwf hu, hnd]; dsimp only
            rw [hfx_v]; simp only [Bool.false_eq_true, ↓reduceIte]
            have hagree : ∀ z ∈ varsAt D lo, flipAssign x w z = flipAssign x₀ w z := fun z hz => by
              have hzv : z ≠ v := fun he => ha.2.2.1 (he ▸ hz)
              dsimp only [flipAssign, x]
              by_cases hzw : z = w <;> simp [hzw, hzv, hne]
            rw [evalAt_depends_only_on_varsAt hwf lo (lt_trans ha.1 hu) _ _ hagree, hS_flip w hw]
      · rw [hnd] at ha hprop hand
        dsimp only at hand
        obtain ⟨⟨xt0, yf0, hxt0, hyf0⟩, ⟨xt1, yf1, hxt1, hyf1⟩⟩ := hnr u hu c₀ c₁ hnd
        have hcrit : ∀ (c : Nat) (hc : c < u), IsMonotoneFn (evalAt D c) →
            (∃ xt yf : Assignment n, evalAt D c xt = true ∧ evalAt D c yf = false) →
            ∃ (xc : Assignment n) (Sc : Finset (Fin n)),
              Sc ⊆ varsAt D c ∧ maxAndDepth D c + 1 ≤ Sc.card ∧
              evalAt D c xc = true ∧ (∀ w ∈ Sc, xc w = true) ∧
              (∀ w ∈ Sc, evalAt D c (flipAssign xc w) = false) := by
          intro c hc hmc ⟨xc_t, xc_f, hct, hcf⟩
          by_cases hc_pos : 1 ≤ maxAndDepth D c
          · exact ih c hc (lt_trans hc hu) hmc hc_pos
          · have hc0 : maxAndDepth D c = 0 := by omega
            have hdep : ∀ a b : Assignment n, (∀ w ∈ varsAt D c, a w = b w) →
                evalAt D c a = evalAt D c b :=
              evalAt_depends_only_on_varsAt hwf c (lt_trans hc hu)
            obtain ⟨xc, w, hwV, hxc_t, hxw, hflip⟩ :=
              nonconstant_monotone_has_critical_var hmc hdep hct hcf
            refine ⟨xc, {w}, Finset.singleton_subset_iff.mpr hwV, by rw [hc0]; simp,
              hxc_t, fun z hz => by simp only [Finset.mem_singleton] at hz; subst hz; exact hxw,
              fun z hz => by simp only [Finset.mem_singleton] at hz; subst hz; exact hflip⟩
        obtain ⟨x₀, S₀, hS0_sub, hS0_card, hx0_t, hS0_t, hS0_f⟩ :=
          hcrit c₀ ha.1 hprop.1 ⟨xt0, yf0, hxt0, hyf0⟩
        obtain ⟨x₁, S₁, hS1_sub, hS1_card, hx1_t, hS1_t, hS1_f⟩ :=
          hcrit c₁ ha.2.1 hprop.2 ⟨xt1, yf1, hxt1, hyf1⟩
        let x : Assignment n := fun w => if w ∈ varsAt D c₀ then x₀ w else x₁ w
        let S := S₀ ∪ S₁
        have hdisj_S : Disjoint S₀ S₁ := ha.2.2.mono hS0_sub hS1_sub
        have hS_sub : S ⊆ varsAt D u := by
          rw [varsAt_step hwf hu, hnd]
          exact Finset.union_subset (Finset.Subset.trans hS0_sub Finset.subset_union_left)
            (Finset.Subset.trans hS1_sub Finset.subset_union_right)
        have hS_card : maxAndDepth D u + 1 ≤ S.card := by
          rw [Finset.card_union_of_disjoint hdisj_S, hand]
          by_cases hmx : maxAndDepth D c₀ ≤ maxAndDepth D c₁
          · rw [max_eq_right hmx, Nat.add_assoc]
            exact Nat.add_le_add (le_trans (Nat.le_add_left 1 _) hS0_card) hS1_card
          · have hmx' : maxAndDepth D c₁ ≤ maxAndDepth D c₀ := Nat.le_of_not_le hmx
            rw [max_eq_left hmx', Nat.add_assoc, Nat.add_comm S₀.card S₁.card]
            exact Nat.add_le_add (le_trans (Nat.le_add_left 1 _) hS1_card) hS0_card
        have hx0_ag : ∀ w ∈ varsAt D c₀, x w = x₀ w := fun w hw => by simp [x, hw]
        have hx1_ag : ∀ w ∈ varsAt D c₁, x w = x₁ w := fun w hw => by
          have hnot : w ∉ varsAt D c₀ := Finset.disjoint_right.mp ha.2.2 hw
          simp [x, hnot]
        have hx_t : evalAt D u x = true := by
          rw [evalAt_step x hwf hu, hnd]; dsimp only
          rw [evalAt_depends_only_on_varsAt hwf c₀ (lt_trans ha.1 hu) x x₀ hx0_ag,
              evalAt_depends_only_on_varsAt hwf c₁ (lt_trans ha.2.1 hu) x x₁ hx1_ag,
              hx0_t, hx1_t]
          rfl
        refine ⟨x, S, hS_sub, hS_card, hx_t, ?_, ?_⟩
        · intro w hw
          rcases Finset.mem_union.mp hw with hw0 | hw1
          · rw [hx0_ag w (hS0_sub hw0)]; exact hS0_t w hw0
          · rw [hx1_ag w (hS1_sub hw1)]; exact hS1_t w hw1
        · intro w hw
          rw [evalAt_step (flipAssign x w) hwf hu, hnd]; dsimp only
          rcases Finset.mem_union.mp hw with hw0 | hw1
          · have hfc0 : ∀ z ∈ varsAt D c₀, flipAssign x w z = flipAssign x₀ w z := fun z hz => by
              dsimp only [flipAssign]
              by_cases hzw : z = w
              · subst hzw; simp [hx0_ag z hz]
              · simp [hzw, hx0_ag z hz]
            rw [evalAt_depends_only_on_varsAt hwf c₀ (lt_trans ha.1 hu) _ _ hfc0, hS0_f w hw0]
            rfl
          · have hfc1 : ∀ z ∈ varsAt D c₁, flipAssign x w z = flipAssign x₁ w z := fun z hz => by
              dsimp only [flipAssign]
              by_cases hzw : z = w
              · subst hzw; simp [hx1_ag z hz]
              · simp [hzw, hx1_ag z hz]
            rw [evalAt_depends_only_on_varsAt hwf c₁ (lt_trans ha.2.1 hu) _ _ hfc1, hS1_f w hw1]
            simp

/-- **`Lemma 3.3` (`[BLRS13-E3]`):** Any non-redundant `DecDNNF` representing a monotone `k`-DNF `Φ`
has maximum AND-depth `A_{root} ≤ k - 1` and therefore light depth `maxLightDepth D ≤ k - 1`. -/
theorem lemma3_3_monotone_kdnf_and_depth {n k : Nat} {D : DecDNNF n} {Φ : MonotoneDNF n}
    (hwf : WellFormedDecDNNF D = true) (hnr : IsNonRedundantDecDNNF D)
    (hkdnf : IsMonotoneKDNF k Φ) (hrep : ∀ x : Assignment n, evalDecDNNF D x = Φ.eval x) :
    maxAndDepth D D.root ≤ k - 1 ∧ maxLightDepth D ≤ k - 1 := by
  have hroot := (wellFormedDecDNNF_iff.mp hwf).1
  have hld_le : maxLightDepth D ≤ maxAndDepth D D.root :=
    lightDepth_le_maxAndDepth hwf D.root hroot
  suffices hA : maxAndDepth D D.root ≤ k - 1 from ⟨hA, le_trans hld_le hA⟩
  by_cases hpos : 1 ≤ maxAndDepth D D.root
  · have hmono : IsMonotoneFn (evalAt D D.root) := by
      intro x y hle hx
      have h1 := hrep x; dsimp only [evalDecDNNF] at h1
      have h2 := hrep y; dsimp only [evalDecDNNF] at h2
      rw [h1] at hx
      rw [h2]
      exact monotoneDNF_isMonotone Φ x y hle hx
    obtain ⟨x, S, _, hS_card, hx_t, _, hS_flip⟩ :=
      lemma5_2_sensitivity_witness hwf hnr D.root hroot hmono hpos
    have hphi_x : Φ.eval x = true := by rw [← hrep x]; exact hx_t
    simp only [MonotoneDNF.eval, List.any_eq_true, decide_eq_true_eq] at hphi_x
    obtain ⟨t, ht, hxt⟩ := hphi_x
    have hS_sub_t : S ⊆ t := by
      intro v hv
      by_contra hv_not_t
      have hphi_flip : Φ.eval (flipAssign x v) = true := by
        simp only [MonotoneDNF.eval, List.any_eq_true, decide_eq_true_eq]
        refine ⟨t, ht, fun w hw => ?_⟩
        have hne : w ≠ v := fun he => hv_not_t (he ▸ hw)
        simp [flipAssign, hne, hxt w hw]
      have hd_flip : evalDecDNNF D (flipAssign x v) = false := hS_flip v hv
      rw [hrep (flipAssign x v), hphi_flip] at hd_flip
      cases hd_flip
    have hcard_t : t.card ≤ k := hkdnf t ht
    have hle_k : maxAndDepth D D.root + 1 ≤ k :=
      le_trans hS_card (le_trans (Finset.card_le_card hS_sub_t) hcard_t)
    omega
  · omega

/-- **`Theorem 3.4` Repaired (`[BLRS13-E3]`):** Every non-redundant `DecDNNF D` computing a
monotone `k`-DNF compiles directly into a deterministic `WellFormedOneNBP` of size
`≤ D.size * (M + 1) ^ (k - 1)`, and `≤ D.size ^ k` whenever `1 ≤ k`. -/
theorem theorem3_4_monotone_kdnf_to_oneNBP {n k : Nat} {D : DecDNNF n} {Φ : MonotoneDNF n}
    (hwf : WellFormedDecDNNF D = true) (hnr : IsNonRedundantDecDNNF D)
    (hkdnf : IsMonotoneKDNF k Φ) (hrep : ∀ x : Assignment n, evalDecDNNF D x = Φ.eval x) :
    let N := compileDecDNNFToOneNBP D
    let M := andCountAt D D.root
    WellFormedOneNBP N = true ∧
    N.isDet = true ∧
    (∀ x : Assignment n, evalOneNBP N x = Φ.eval x) ∧
    N.size ≤ D.size * (M + 1) ^ (k - 1) ∧
    (1 ≤ k → N.size ≤ D.size ^ k) := by
  intro N M
  have hnvf := noVarFreeConjChild_of_nonRedundant hwf hnr
  obtain ⟨hwfN, hdetN⟩ := compileDecDNNFToOneNBP_wellFormed hwf hnvf
  have hevalN : ∀ x : Assignment n, evalOneNBP N x = Φ.eval x := fun x => by
    rw [compileDecDNNFToOneNBP_eval hwf hnvf x, hrep x]
  obtain ⟨_, _, _, hpow, _⟩ := compileDecDNNFToOneNBP_size_bound hwf hnvf
  have hL_le := (lemma3_3_monotone_kdnf_and_depth hwf hnr hkdnf hrep).2
  obtain ⟨_, hm_le, _⟩ := two_pow_maxLightDepth_le hwf hnvf
  have hpos_m : 1 ≤ M + 1 := Nat.succ_pos M
  have hbound1 : N.size ≤ D.size * (M + 1) ^ (k - 1) :=
    le_trans hpow (Nat.mul_le_mul_left D.size (Nat.pow_le_pow_right hpos_m hL_le))
  refine ⟨hwfN, hdetN, hevalN, hbound1, fun hk1 => ?_⟩
  have hk_eq : k = (k - 1) + 1 := (Nat.sub_add_cancel hk1).symm
  have h2 : N.size ≤ D.size * D.size ^ (k - 1) :=
    le_trans hbound1 (Nat.mul_le_mul_left D.size (Nat.pow_le_pow_left hm_le (k - 1)))
  calc N.size ≤ D.size * D.size ^ (k - 1) := h2
    _ = D.size ^ ((k - 1) + 1) := by rw [pow_succ']
    _ = D.size ^ k := by rw [← hk_eq]

/-- Explicit `[BLRS13-E3]` witness `AND(branch Y 1 1, AND(branch Z 1 1, X))`: satisfies BOTH
`WellFormedDecDNNF` AND `NoVarFreeConjChild`, computes the monotone `1`-DNF `x 0` (`k = 1`),
yet violates `maxAndDepth ≤ k - 1 = 0` (`2 > 0`) and `maxLightDepth ≤ 0` (`1 > 0`) because
node `2` (`branch Y 1 1`) is semantically redundant. -/
def redundant1DNFDAG : DecDNNF 3 where
  nodes :=
    [ .falseSink,
      .trueSink,
      .branch ⟨1, by decide⟩ 1 1,
      .branch ⟨2, by decide⟩ 1 1,
      .branch ⟨0, by decide⟩ 0 1,
      .conj 3 4,
      .conj 2 5 ]
  root := 6

/-- Kernel-checked proof refuting the unguarded `Lemma 3.3` claim (`maxAndDepth = 2 > 0`,
`maxLightDepth = 1 > 0`) on `redundant1DNFDAG` and verifying `¬ IsNonRedundantDecDNNF`. -/
theorem redundant1DNFDAG_refutes_unguarded_lemma3_3 :
    WellFormedDecDNNF redundant1DNFDAG = true ∧
    NoVarFreeConjChild redundant1DNFDAG = true ∧
    IsMonotoneKDNF 1 ([({⟨0, by decide⟩} : Finset (Fin 3))] : MonotoneDNF 3) ∧
    (∀ x : Assignment 3,
      evalDecDNNF redundant1DNFDAG x =
        MonotoneDNF.eval ([({⟨0, by decide⟩} : Finset (Fin 3))] : MonotoneDNF 3) x) ∧
    maxAndDepth redundant1DNFDAG redundant1DNFDAG.root = 2 ∧
    maxLightDepth redundant1DNFDAG = 1 ∧
    0 < maxLightDepth redundant1DNFDAG ∧
    ¬ IsNonRedundantDecDNNF redundant1DNFDAG := by
  have h1 : WellFormedDecDNNF redundant1DNFDAG = true := by decide
  have h2 : NoVarFreeConjChild redundant1DNFDAG = true := by decide
  have hkdnf : IsMonotoneKDNF 1 ([({⟨0, by decide⟩} : Finset (Fin 3))] : MonotoneDNF 3) := by
    intro t ht
    simp only [List.mem_singleton] at ht; subst ht; decide
  have hev : ∀ x : Assignment 3,
      evalDecDNNF redundant1DNFDAG x =
        MonotoneDNF.eval ([({⟨0, by decide⟩} : Finset (Fin 3))] : MonotoneDNF 3) x := by
    intro x
    have hc : ∀ (b : Bool), (evalAt redundant1DNFDAG 2 x = true) ∧
        (evalAt redundant1DNFDAG 3 x = true) := fun _ => by
      constructor
      · rw [evalAt_step x h1 (by decide),
          show redundant1DNFDAG.nodes.getD 2 .falseSink = .branch ⟨1, by decide⟩ 1 1 from rfl]
        dsimp only
        have ht : evalAt redundant1DNFDAG 1 x = true := by
          rw [evalAt_step x h1 (by decide)]; rfl
        rw [ht]; cases x ⟨1, by decide⟩ <;> rfl
      · rw [evalAt_step x h1 (by decide),
          show redundant1DNFDAG.nodes.getD 3 .falseSink = .branch ⟨2, by decide⟩ 1 1 from rfl]
        dsimp only
        have ht : evalAt redundant1DNFDAG 1 x = true := by
          rw [evalAt_step x h1 (by decide)]; rfl
        rw [ht]; cases x ⟨2, by decide⟩ <;> rfl
    have h4 : evalAt redundant1DNFDAG 4 x = x ⟨0, by decide⟩ := by
      rw [evalAt_step x h1 (by decide),
        show redundant1DNFDAG.nodes.getD 4 .falseSink = .branch ⟨0, by decide⟩ 0 1 from rfl]
      dsimp only
      have hf : evalAt redundant1DNFDAG 0 x = false := by
        rw [evalAt_step x h1 (by decide)]; rfl
      have ht : evalAt redundant1DNFDAG 1 x = true := by
        rw [evalAt_step x h1 (by decide)]; rfl
      rw [hf, ht]; cases x ⟨0, by decide⟩ <;> rfl
    have h5 : evalAt redundant1DNFDAG 5 x = x ⟨0, by decide⟩ := by
      rw [evalAt_step x h1 (by decide),
        show redundant1DNFDAG.nodes.getD 5 .falseSink = .conj 3 4 from rfl]
      dsimp only
      rw [(hc true).2, h4]; rfl
    have h6 : evalDecDNNF redundant1DNFDAG x = x ⟨0, by decide⟩ := by
      dsimp only [evalDecDNNF]
      rw [show redundant1DNFDAG.root = 6 from rfl, evalAt_step x h1 (by decide),
        show redundant1DNFDAG.nodes.getD 6 .falseSink = .conj 2 5 from rfl]
      dsimp only
      rw [(hc true).1, h5]; rfl
    rw [h6]
    simp only [MonotoneDNF.eval, List.any_cons, List.any_nil, Bool.or_false,
      Finset.mem_singleton, forall_eq]
    cases x ⟨0, by decide⟩ <;> simp
  have ha0 : maxAndDepth redundant1DNFDAG 0 = 0 := by rw [maxAndDepth_step h1 (by decide)]; rfl
  have ha1 : maxAndDepth redundant1DNFDAG 1 = 0 := by rw [maxAndDepth_step h1 (by decide)]; rfl
  have ha2 : maxAndDepth redundant1DNFDAG 2 = 0 := by
    rw [maxAndDepth_step h1 (by decide),
      show redundant1DNFDAG.nodes.getD 2 .falseSink = .branch ⟨1, by decide⟩ 1 1 from rfl]
    dsimp only; rw [ha1]; rfl
  have ha3 : maxAndDepth redundant1DNFDAG 3 = 0 := by
    rw [maxAndDepth_step h1 (by decide),
      show redundant1DNFDAG.nodes.getD 3 .falseSink = .branch ⟨2, by decide⟩ 1 1 from rfl]
    dsimp only; rw [ha1]; rfl
  have ha4 : maxAndDepth redundant1DNFDAG 4 = 0 := by
    rw [maxAndDepth_step h1 (by decide),
      show redundant1DNFDAG.nodes.getD 4 .falseSink = .branch ⟨0, by decide⟩ 0 1 from rfl]
    dsimp only; rw [ha0, ha1]; rfl
  have ha5 : maxAndDepth redundant1DNFDAG 5 = 1 := by
    rw [maxAndDepth_step h1 (by decide),
      show redundant1DNFDAG.nodes.getD 5 .falseSink = .conj 3 4 from rfl]
    dsimp only; rw [ha3, ha4]; rfl
  have ha6 : maxAndDepth redundant1DNFDAG redundant1DNFDAG.root = 2 := by
    rw [show redundant1DNFDAG.root = 6 from rfl, maxAndDepth_step h1 (by decide),
      show redundant1DNFDAG.nodes.getD 6 .falseSink = .conj 2 5 from rfl]
    dsimp only; rw [ha2, ha5]; rfl
  have hld1 : lightDepth redundant1DNFDAG 1 = 0 := by rw [lightDepth_step h1 (by decide)]; rfl
  have hld2 : lightDepth redundant1DNFDAG 2 = 0 := by
    rw [lightDepth_step h1 (by decide),
      show redundant1DNFDAG.nodes.getD 2 .falseSink = .branch ⟨1, by decide⟩ 1 1 from rfl]
    dsimp only; rw [hld1]; rfl
  have hm2 : andCountAt redundant1DNFDAG 2 = 0 := by decide
  have hm5 : andCountAt redundant1DNFDAG 5 = 1 := by decide
  have hl6 : lightChildOf redundant1DNFDAG 6 = 2 := by
    dsimp only [lightChildOf]
    rw [show redundant1DNFDAG.nodes.getD 6 .falseSink = .conj 2 5 from rfl]
    dsimp only; rw [hm2, hm5]; rfl
  have hld6 : maxLightDepth redundant1DNFDAG = 1 := by
    dsimp only [maxLightDepth]
    rw [lightDepth_step h1 (by decide),
      show redundant1DNFDAG.nodes.getD redundant1DNFDAG.root .falseSink = .conj 2 5 from rfl]
    dsimp only
    have hlt5 : lightDepth redundant1DNFDAG (heavyChildOf redundant1DNFDAG 6) ≤ 1 := by
      have hroot : redundant1DNFDAG.root < redundant1DNFDAG.nodes.length := by decide
      have hv2 := (lightHeavy_props h1 h2 (by decide)
        (show redundant1DNFDAG.nodes.getD 6 .falseSink = .conj 2 5 from rfl)).2.2.1
      have hle := lightDepth_le_maxAndDepth h1 (heavyChildOf redundant1DNFDAG 6) (lt_trans hv2 (by decide))
      have hh6 : heavyChildOf redundant1DNFDAG 6 = 5 := by
        dsimp only [heavyChildOf]
        rw [show redundant1DNFDAG.nodes.getD 6 .falseSink = .conj 2 5 from rfl]
        dsimp only; rw [hm2, hm5]; rfl
      rw [hh6, ha5] at hle; exact hle
    change max (lightDepth redundant1DNFDAG (lightChildOf redundant1DNFDAG 6) + 1)
      (lightDepth redundant1DNFDAG (heavyChildOf redundant1DNFDAG 6)) = 1
    rw [hl6, hld2]
    omega
  have hnot_nr : ¬ IsNonRedundantDecDNNF redundant1DNFDAG := by
    intro hnr
    obtain ⟨⟨_, y, _, hy⟩, _⟩ := hnr 6 (by decide) 2 5 rfl
    rw [evalAt_step y h1 (by decide),
      show redundant1DNFDAG.nodes.getD 2 .falseSink = .branch ⟨1, by decide⟩ 1 1 from rfl] at hy
    dsimp only at hy
    have ht : evalAt redundant1DNFDAG 1 y = true := by
      rw [evalAt_step y h1 (by decide)]; rfl
    rw [ht] at hy
    cases hyb : y ⟨1, by decide⟩ <;> rw [hyb] at hy <;> cases hy
  exact ⟨h1, h2, hkdnf, hev, ha6, hld6, by omega, hnot_nr⟩

/-! ## Section 2: Unrestricted `DecDNNF` Lower Bounds Lifting `Razgon '17` -/

/-- **Unrestricted `DecDNNF` Polynomial Lower Bound (`theorem_bounded_tw_decdnnf_nat_lower_bound`):**
For every `k ≥ theorem3MinK`, `G = razgonGraph k h` (`HasTreeWidth ≤ k - 1`) with `k ^ 10 ≤ n`,
any `WellFormedDecDNNF D` computing `F ⊆ ϕ(G)` within factor `2 ^ (2 * Nat.sqrt n)` satisfies
`n ^ (k / theorem3Divisor) ≤ D.size ^ (Nat.log 2 D.size + 1)` and the strict logarithmic
quasipolynomial lower bound `(Nat.log 2 n) * (k / theorem3Divisor) < (Nat.log 2 D.size + 1) ^ 2`. -/
theorem theorem_bounded_tw_decdnnf_nat_lower_bound {k h : Nat} (hk : theorem3MinK ≤ k)
    (hk10 : k ^ 10 ≤ (razgonGraph k h).numV)
    (F : Finset (Assignment (razgonGraph k h).numV))
    (D : DecDNNF (razgonGraph k h).numV) (hwf : WellFormedDecDNNF D = true)
    (hrep : ∀ x : Assignment (razgonGraph k h).numV, evalDecDNNF D x = true ↔ x ∈ F)
    (hsub : F ⊆ phiSet (razgonGraph k h))
    (hratio : (phiSet (razgonGraph k h)).card ≤ 2 ^ (2 * Nat.sqrt (razgonGraph k h).numV) * F.card) :
    (razgonGraph k h).numV ^ (k / theorem3Divisor) ≤ D.size ^ (Nat.log 2 D.size + 1) ∧
    (Nat.log 2 (razgonGraph k h).numV) * (k / theorem3Divisor) < (Nat.log 2 D.size + 1) ^ 2 := by
  let N := decDNNFToOneNBP D
  obtain ⟨hwfN, _, hevalN, _, hqpoly⟩ := corollary3_2_quasipolynomial_decDNNF_to_oneNBP hwf
  have hrepN : ∀ x : Assignment (razgonGraph k h).numV, evalOneNBP N x = true ↔ x ∈ F := by
    intro x
    rw [hevalN x]
    exact hrep x
  have hlb := theorem3_bounded_tw_nrobp_lower_bound hk hk10 F N hwfN hrepN hsub hratio
  have hcomb : (razgonGraph k h).numV ^ (k / theorem3Divisor) ≤ D.size ^ (Nat.log 2 D.size + 1) :=
    le_trans hlb hqpoly
  refine ⟨hcomb, ?_⟩
  have hn_pos : 0 < (razgonGraph k h).numV := by
    have hk_pos : 1 ≤ k := by
      dsimp [theorem3MinK, theorem3CoreDivisor] at hk
      have := scdtBoundDivisor_pos 6
      omega
    have hpow : 1 ≤ k ^ 10 := Nat.pow_pos hk_pos
    exact lt_of_lt_of_le hpow hk10
  have h2_n : 2 ^ Nat.log 2 (razgonGraph k h).numV ≤ (razgonGraph k h).numV :=
    Nat.pow_log_le_self 2 (Nat.ne_of_gt hn_pos)
  have hD_lt : D.size < 2 ^ (Nat.log 2 D.size + 1) :=
    Nat.lt_pow_succ_log_self (by decide) D.size
  have hleft : 2 ^ (Nat.log 2 (razgonGraph k h).numV * (k / theorem3Divisor)) ≤
      (razgonGraph k h).numV ^ (k / theorem3Divisor) := by
    rw [Nat.pow_mul]
    exact Nat.pow_le_pow_left h2_n _
  have hright : D.size ^ (Nat.log 2 D.size + 1) <
      2 ^ ((Nat.log 2 D.size + 1) ^ 2) := by
    rw [sq, Nat.pow_mul]
    exact Nat.pow_lt_pow_left hD_lt (Nat.succ_ne_zero _)
  have hpow_lt : 2 ^ (Nat.log 2 (razgonGraph k h).numV * (k / theorem3Divisor)) <
      2 ^ ((Nat.log 2 D.size + 1) ^ 2) :=
    lt_of_le_of_lt (le_trans hleft hcomb) hright
  exact (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp hpow_lt

/-- **Unrestricted `DecDNNF` Real `√n` and `rpow` Lower Bound:**
Under `|ϕ(G)| ≤ 2 ^ √n * |F|`, every `WellFormedDecDNNF D` satisfies
`n ^ ((k : ℝ) / theorem3RealDivisor) ≤ D.size ^ (Nat.log 2 D.size + 1)`. -/
theorem theorem_bounded_tw_decdnnf_real_lower_bound {k h : Nat} (hk : theorem3MinK ≤ k)
    (hk10 : k ^ 10 ≤ (razgonGraph k h).numV)
    (F : Finset (Assignment (razgonGraph k h).numV))
    (D : DecDNNF (razgonGraph k h).numV) (hwf : WellFormedDecDNNF D = true)
    (hrep : ∀ x : Assignment (razgonGraph k h).numV, evalDecDNNF D x = true ↔ x ∈ F)
    (hsub : F ⊆ phiSet (razgonGraph k h))
    (hratio : ((phiSet (razgonGraph k h)).card : ℝ) ≤
      (2 : ℝ) ^ Real.sqrt ((razgonGraph k h).numV : ℝ) * (F.card : ℝ)) :
    ((razgonGraph k h).numV : ℝ) ^ ((k : ℝ) / (theorem3RealDivisor : ℝ)) ≤
      ((D.size ^ (Nat.log 2 D.size + 1) : Nat) : ℝ) := by
  let N := decDNNFToOneNBP D
  obtain ⟨hwfN, _, hevalN, _, hqpoly⟩ := corollary3_2_quasipolynomial_decDNNF_to_oneNBP hwf
  have hrepN : ∀ x : Assignment (razgonGraph k h).numV, evalOneNBP N x = true ↔ x ∈ F := by
    intro x
    rw [hevalN x]
    exact hrep x
  have hlb := theorem3_bounded_tw_nrobp_real_lower_bound hk hk10 F N hwfN hrepN hsub hratio
  exact le_trans hlb (by exact_mod_cast hqpoly)

/-- **Quantified Class Existence (`exists_bounded_tw_class_hard_for_decdnnf`):**
For every `k ≥ theorem3MinK`, there is an infinite bounded-treewidth family `G = razgonGraph k h`
(`HasTreeWidth ≤ k - 1`, `HasMaxDeg 6`, `|V(G)| ≥ k ^ 10`) on which EVERY unrestricted
`WellFormedDecDNNF D` computing `F ⊆ ϕ(G)` within factor `2 ^ √n` satisfies
`n ^ (k / theorem3RealDivisor) ≤ D.size ^ (Nat.log 2 D.size + 1)`. -/
theorem exists_bounded_tw_class_hard_for_decdnnf {k : Nat} (hk : theorem3MinK ≤ k) :
    ∃ h₀ : Nat, ∀ h ≥ h₀,
      HasTreeWidth (razgonGraph k h).toHypergraph (k - 1) ∧
      (razgonGraph k h).HasMaxDeg 6 ∧
      k ^ 10 ≤ (razgonGraph k h).numV ∧
      ∀ (F : Finset (Assignment (razgonGraph k h).numV))
        (D : DecDNNF (razgonGraph k h).numV),
        WellFormedDecDNNF D = true →
        (∀ x : Assignment (razgonGraph k h).numV, evalDecDNNF D x = true ↔ x ∈ F) →
        F ⊆ phiSet (razgonGraph k h) →
        ((phiSet (razgonGraph k h)).card : ℝ) ≤
          (2 : ℝ) ^ Real.sqrt ((razgonGraph k h).numV : ℝ) * (F.card : ℝ) →
        ((razgonGraph k h).numV : ℝ) ^ ((k : ℝ) / (theorem3RealDivisor : ℝ)) ≤
          ((D.size ^ (Nat.log 2 D.size + 1) : Nat) : ℝ) := by
  obtain ⟨h₀, hh⟩ := exists_bounded_tw_class_hard_for_nrobp hk
  refine ⟨h₀, fun h hge => ?_⟩
  obtain ⟨htw, hdeg, hk10, hfun⟩ := hh h hge
  refine ⟨htw, hdeg, hk10, fun F D hwfD hrep hsub hrat => ?_⟩
  obtain ⟨hwfN, _, hevalN, _, hqpoly⟩ := corollary3_2_quasipolynomial_decDNNF_to_oneNBP hwfD
  have hrepN : ∀ x : Assignment (razgonGraph k h).numV,
      evalOneNBP (decDNNFToOneNBP D) x = true ↔ x ∈ F := fun x => by
    rw [hevalN x]; exact hrep x
  exact le_trans (hfun F (decDNNFToOneNBP D) hwfN hrepN hsub hrat) (by exact_mod_cast hqpoly)

/-! ## Section 3: Complete Suite, Clocked `Type 0` Anchors, & Peano-Free Barriers -/

/-- Complete constructive record bundling all `BLRS13` §4.1 (`§4.1–§4.3, §5`) theorems, repaired
errata `[BLRS13-E1..E3]`, refutation witnesses, and lifted unrestricted `DecDNNF` lower bounds. -/
structure BLRS13DecDNNFToOneNBPSuite : Prop where
  normalize_preserves : ∀ {n : Nat} {B : DecDNNF n}, WellFormedDecDNNF B = true →
    WellFormedDecDNNF (normalizeDecDNNF B) = true ∧
    NoVarFreeConjChild (normalizeDecDNNF B) = true ∧
    (normalizeDecDNNF B).size = B.size ∧
    (normalizeDecDNNF B).conjCount ≤ B.conjCount ∧
    (∀ x : Assignment n, evalDecDNNF (normalizeDecDNNF B) x = evalDecDNNF B x)
  and_additivity : ∀ {n : Nat} {B : DecDNNF n},
    WellFormedDecDNNF B = true → NoVarFreeConjChild B = true →
    ∀ {u : Nat}, u < B.nodes.length → ∀ {c₀ c₁ : Nat},
    B.nodes.getD u .falseSink = .conj c₀ c₁ →
    andCountAt B u = 1 + andCountAt B c₀ + andCountAt B c₁
  two_pow_light : ∀ {n : Nat} {B : DecDNNF n},
    WellFormedDecDNNF B = true → NoVarFreeConjChild B = true →
    2 ^ maxLightDepth B ≤ andCountAt B B.root + 1 ∧
    andCountAt B B.root + 1 ≤ B.size ∧
    maxLightDepth B ≤ Nat.log 2 B.size
  stack_uniqueness : ∀ {n : Nat} {D : DecDNNF n},
    WellFormedDecDNNF D = true → NoVarFreeConjChild D = true →
    ∀ {u₁ u₂ : Nat} {s₁ s₂ : List Nat},
    ValidStack D u₁ s₁ → ValidStack D u₂ s₂ → s₁.toFinset = s₂.toFinset → s₁ = s₂
  lemma4_2_compile : ∀ {n : Nat} {D : DecDNNF n},
    WellFormedDecDNNF D = true → NoVarFreeConjChild D = true →
    WellFormedOneNBP (compileDecDNNFToOneNBP D) = true ∧
    (compileDecDNNFToOneNBP D).isDet = true
  lemma4_3_eval : ∀ {n : Nat} {D : DecDNNF n},
    WellFormedDecDNNF D = true → NoVarFreeConjChild D = true →
    ∀ x : Assignment n, evalOneNBP (compileDecDNNFToOneNBP D) x = evalDecDNNF D x
  thm3_1_repaired : ∀ {n : Nat} {B : DecDNNF n}, WellFormedDecDNNF B = true →
    let D := normalizeDecDNNF B
    let N := decDNNFToOneNBP B
    WellFormedOneNBP N = true ∧ N.isDet = true ∧
    (∀ x : Assignment n, evalOneNBP N x = evalDecDNNF B x) ∧
    N.size ≤ B.size * (andCountAt D D.root + 1) ^ maxLightDepth D
  cor3_2_quasipoly : ∀ {n : Nat} {B : DecDNNF n}, WellFormedDecDNNF B = true →
    let N := decDNNFToOneNBP B
    WellFormedOneNBP N = true ∧ N.isDet = true ∧
    (∀ x : Assignment n, evalOneNBP N x = evalDecDNNF B x) ∧
    N.size ≤ B.size ^ (Nat.log 2 B.size + 1)
  thm3_4_monotone_kdnf : ∀ {n k : Nat} {D : DecDNNF n} {Φ : MonotoneDNF n},
    WellFormedDecDNNF D = true → IsNonRedundantDecDNNF D →
    IsMonotoneKDNF k Φ → (∀ x : Assignment n, evalDecDNNF D x = Φ.eval x) →
    let N := compileDecDNNFToOneNBP D
    WellFormedOneNBP N = true ∧ N.isDet = true ∧
    (∀ x : Assignment n, evalOneNBP N x = Φ.eval x) ∧
    N.size ≤ D.size * (andCountAt D D.root + 1) ^ (k - 1) ∧
    (1 ≤ k → N.size ≤ D.size ^ k)
  counterexamples_all :
    (WellFormedDecDNNF varFreeLadder = true ∧
      NoVarFreeConjChild varFreeLadder = false ∧
      andCountAt varFreeLadder varFreeLadder.root + 1 < 2 ^ maxLightDepth varFreeLadder) ∧
    (counterex7DecDNNF.size = 7 ∧
      (noopStates counterex7DecDNNF).length = 10 ∧
      (compileDecDNNFToOneNBP counterex7DecDNNF).size = 8) ∧
    (maxAndDepth redundant1DNFDAG redundant1DNFDAG.root = 2 ∧
      maxLightDepth redundant1DNFDAG = 1 ∧
      ¬ IsNonRedundantDecDNNF redundant1DNFDAG)
  unrestricted_decdnnf_lb : ∀ {k : Nat}, theorem3MinK ≤ k →
    ∃ h₀ : Nat, ∀ h ≥ h₀,
      HasTreeWidth (razgonGraph k h).toHypergraph (k - 1) ∧
      (razgonGraph k h).HasMaxDeg 6 ∧
      k ^ 10 ≤ (razgonGraph k h).numV ∧
      ∀ (F : Finset (Assignment (razgonGraph k h).numV))
        (D : DecDNNF (razgonGraph k h).numV),
        WellFormedDecDNNF D = true →
        (∀ x : Assignment (razgonGraph k h).numV, evalDecDNNF D x = true ↔ x ∈ F) →
        F ⊆ phiSet (razgonGraph k h) →
        ((phiSet (razgonGraph k h)).card : ℝ) ≤
          (2 : ℝ) ^ Real.sqrt ((razgonGraph k h).numV : ℝ) * (F.card : ℝ) →
        ((razgonGraph k h).numV : ℝ) ^ ((k : ℝ) / (theorem3RealDivisor : ℝ)) ≤
          ((D.size ^ (Nat.log 2 D.size + 1) : Nat) : ℝ)

/-- Constructive witness of `BLRS13DecDNNFToOneNBPSuite`. -/
theorem blrs13_decdnnf_to_onenbp_suite : BLRS13DecDNNFToOneNBPSuite where
  normalize_preserves hwf := normalizeDecDNNF_spec hwf
  and_additivity := andCountAt_conj_eq
  two_pow_light := two_pow_maxLightDepth_le
  stack_uniqueness := stack_eq_of_toFinset_eq
  lemma4_2_compile hwf hnvf := compileDecDNNFToOneNBP_wellFormed hwf hnvf
  lemma4_3_eval hwf hnvf x := compileDecDNNFToOneNBP_eval hwf hnvf x
  thm3_1_repaired hwf :=
    let h := theorem3_1_repaired_decDNNF_to_oneNBP hwf
    ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.2.1⟩
  cor3_2_quasipoly hwf :=
    let h := corollary3_2_quasipolynomial_decDNNF_to_oneNBP hwf
    ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.2⟩
  thm3_4_monotone_kdnf hwf hnr hkdnf hrep :=
    theorem3_4_monotone_kdnf_to_oneNBP hwf hnr hkdnf hrep
  counterexamples_all := by
    obtain ⟨hl1, hl2, _, _, _, _, _, hl8, _⟩ := varFreeLadder_refutation_and_repair
    obtain ⟨_, _, hc3, _, _, _, hc7, hc8, _⟩ := counterex7DecDNNF_refutes_N_mul_M_pow_L
    obtain ⟨_, _, _, _, hr5, hr6, _, hr8⟩ := redundant1DNFDAG_refutes_unguarded_lemma3_3
    exact ⟨⟨hl1, hl2, hl8⟩, ⟨hc3, hc7, hc8⟩, ⟨hr5, hr6, hr8⟩⟩
  unrestricted_decdnnf_lb hk := exists_bounded_tw_class_hard_for_decdnnf hk

/-- Concrete round-trip `DecDNNF -> 1-BP` compilation of `OneNBP.toDecDNNF phi40OneNBP`. -/
def phi40RoundTripOneNBP : OneNBP 2 :=
  decDNNFToOneNBP (OneNBP.toDecDNNF phi40OneNBP)

/-- Exact concrete witness bridging `phi40OneNBP.toDecDNNF` and its deterministic `1-BP`
compilation `phi40RoundTripOneNBP` directly to `phi40Word` and `BMDecidableInP phi40Word`. -/
theorem concrete_phi40_roundtrip_and_bm_bridge :
    WellFormedOneNBP phi40RoundTripOneNBP = true ∧
    phi40RoundTripOneNBP.isDet = true ∧
    (∀ w : PNP.SATCertificate.Word, 2 ≤ w.length →
      evalOneNBP phi40RoundTripOneNBP (fun i : Fin 2 => w.getD i.1 false) = phi40Word w) ∧
    PNP.HeytingFPBinaryBridge.BMDecidableInP phi40Word := by
  have hconc := concrete_razgon40_phi_and_onbp
  have hwf1 : WellFormedOneNBP phi40OneNBP = true := hconc.2.2.2.2.1
  have hdet1 : phi40OneNBP.isDet = true := by decide
  have hspec := oneNBP_toDecDNNF_spec hwf1 hdet1
  obtain ⟨hwf_rt, hdet_rt, hev_rt, _, _⟩ :=
    corollary3_2_quasipolynomial_decDNNF_to_oneNBP hspec.1
  refine ⟨hwf_rt, hdet_rt, fun w hw => ?_, phi40Word_bmDecidableInP⟩
  rw [phi40RoundTripOneNBP, hev_rt,
    show evalDecDNNF (OneNBP.toDecDNNF phi40OneNBP) _ =
      evalOneNBP phi40OneNBP (fun i : Fin 2 => w.getD i.1 false) from hspec.2.2.2 _,
    hconc.2.2.2.2.2.1]
  rcases w with _ | ⟨b0, _ | ⟨b1, rest⟩⟩
  · simp at hw
  · simp at hw
  · cases b0 <;> cases b1 <;> rfl

/-- **Unconditional `BLRS13` + `Type 0` + Peano-Free Barriers Synthesis:**
Combines `BLRS13DecDNNFToOneNBPSuite`, `Razgon17PartialMatchingWidthSuite`, concrete
`phi40RoundTripOneNBP` / `Type 0` clocked `BMDecidableInP` / `HeytingFPBinaryBridge` anchors,
`SATCertificate.{InP, InNP}`, `ConstructiveKarpLipton.InPPoly`, choice-free circuit separations,
Three-Barrier separation, and Pich's `V⁰ / VTC⁰ / VNC¹` witnessing contrast without requiring
`[FFL.Entailment.Consistent Peano]`. -/
theorem blrs13_unconditional_decdnnf_and_barriers_synthesis :
    BLRS13DecDNNFToOneNBPSuite ∧
    Razgon17PartialMatchingWidthSuite ∧
    (WellFormedOneNBP phi40RoundTripOneNBP = true ∧
      phi40RoundTripOneNBP.isDet = true ∧
      (∀ w : PNP.SATCertificate.Word, 2 ≤ w.length →
        evalOneNBP phi40RoundTripOneNBP (fun i : Fin 2 => w.getD i.1 false) = phi40Word w) ∧
      PNP.HeytingFPBinaryBridge.BMDecidableInP phi40Word) ∧
    (PNP.HeytingRefutationLattice.PolyTimeFn (fun x => [phi40Word x]) ∧
      (∀ f : PNP.SATCertificate.Word → PNP.SATCertificate.Word,
        PNP.HeytingFPBinaryBridge.CorePolyTimeFn f ↔
          PNP.HeytingFPBinaryBridge.BMPolyTimeFn f) ∧
      (∀ I J K : PNP.HeytingFPBinaryBridge.BMSearchIdeal, I ⊓ J ≤ K ↔ I ≤ J ⇨ K)) ∧
    ((PNP.SATCertificate.InP PNP.SATCertificate.satWord ↔
        PNP.SATCertificate.satExists.Evalb (M := Nat) ![]) ∧
      (∀ {L : PNP.SATCertificate.Word → Bool},
        PNP.SATCertificate.InNP L →
          PNP.SATCertificate.PolyPrimrecReduces L PNP.SATCertificate.satWord) ∧
      ¬ PNP.ConstructiveKarpLipton.InPPoly PNP.ConstructiveKarpLipton.diagonalHardLang) ∧
    ((∀ {n : Nat} (f : PNP.FiniteSearch.Formula n),
        PNP.WhiteBoxTableauDiagonal.satActiveVars f = PNP.FiniteSearch.sat f) ∧
      (∀ c k : Nat, ∀ n ≥ 2 ^ (c + k + 5),
        ¬ PNP.ConstructiveKarpLipton.HasCircuitOfBitSize
          (PNP.KannanTheorem.kannanHardLang c k) n (c * (n + 1) ^ k))) ∧
    (∀ L : List Bool → Bool,
      PNP.OracleComplexityClasses.InNPA PNP.CircuitClosureOracle.bstar L →
        PNP.OracleComplexityClasses.InPA PNP.CircuitClosureOracle.bstar L) ∧
    (PNP.OracleComplexityClasses.InNPA PNP.AlgebrizationBarrier.sepOracle
        (PNP.CircuitClosureOracle.satBool PNP.AlgebrizationBarrier.sepOracle) ∧
      ¬ PNP.OracleComplexityClasses.InPA
          (PNP.AlgebrizationBarrier.algExtOracle PNP.AlgebrizationBarrier.sepOracle)
          (PNP.CircuitClosureOracle.satBool PNP.AlgebrizationBarrier.sepOracle)) ∧
    (IsEmpty (PNP.SecondOrderBoundedArith.V0CalcProof [] []
      [.bExStr 1 (.len 0) PNP.ParisWilkieAC0FregeIndependence.isParityPrefixForm])) := by
  have hhey := PNP.HeytingFPBinaryBridge.bm_heyting_search_lattice_synthesis
  have hunc := PNP.GrandBarrierSynthesis.unconditional_constructive_separations_choice_free
  have hbar := PNP.AlgebrizationBarrier.three_barriers_p_vs_np_synthesis
  have hpich := PNP.PichVTC0AndVNC1Unprovability.v0_vtc0_vnc1_unconditional_witnessing_contrast
  refine ⟨blrs13_decdnnf_to_onenbp_suite, razgon17_partial_matching_width_suite,
    concrete_phi40_roundtrip_and_bm_bridge,
    ⟨PNP.HeytingFPBinaryBridge.bmDecider_to_wordExpr_polyTimeFn phi40Word_bmDecidableInP,
      hhey.1, hhey.2.1⟩,
    ⟨PNP.SATCertificate.inP_satWord_iff_satExists,
      fun hL => PNP.SATCertificate.inNP_polyPrimrecReduces_satWord hL,
      PNP.ConstructiveKarpLipton.diagonalHardLang_not_inPPoly⟩,
    ⟨hunc.1, fun c k => (hunc.2.2.1 c k).2⟩,
    hbar.1.1, hbar.2.2.2.2.2, hpich.1.2.2.2.2.2⟩

/-! ## Section 4: Grand Capstone (`[FFL.Entailment.Consistent Peano]` Isolated) -/

/-- **Grand Capstone (`blrs13_decdnnf_to_onenbp_grand_atlas`):**
Single capstone isolating `[FFL.Entailment.Consistent FFL.FirstOrder.Arithmetic.Peano]`,
uniting the complete `BLRS13` `DecDNNF -> deterministic 1-NBP` suite, repaired errata
`[BLRS13-E1..E3]`, unrestricted `DecDNNF` `n^{Ω(k / log N)}` lower bounds, concrete witnesses,
`HeytingFPBinaryBridge` polynomial search lattice, `V⁰ / VTC⁰ / VNC¹` unprovability barriers,
and all four complexity barriers (`Relativization`, `Natural Proofs`, `Algebrization`,
`Pich VTC⁰ / VNC¹`) with their white-box / non-extensional escape routes. -/
theorem blrs13_decdnnf_to_onenbp_grand_atlas
    [FFL.Entailment.Consistent FFL.FirstOrder.Arithmetic.Peano] :
    BLRS13DecDNNFToOneNBPSuite ∧
    Razgon17PartialMatchingWidthSuite ∧
    (PNP.HeytingFPBinaryBridge.BMDecidableInP phi40Word ∧
      ∀ (S : PNP.HeytingFPBinaryBridge.BMVerifiableSearchProblem) (d : Nat),
        PNP.HeytingFPBinaryBridge.InBMFPPolyIO S.toSearchProblem ∨
        PNP.HeytingFPBinaryBridge.InBMFPPolyAE
          (PNP.HeytingFPBinaryBridge.bmSearchNegDeg d S.toSearchProblem)) ∧
    (PNP.OracleComplexityClasses.InPA PNP.OracleCounterexample.counterexampleOracle
        (PNP.CircuitClosureOracle.satBool PNP.OracleCounterexample.counterexampleOracle) ∧
      (FFL.FirstOrder.Arithmetic.Peano ⊬
        PNP.OracleCounterexample.counterexampleWordwiseEqBstar)) ∧
    (∀ (p : PNP.BinaryMachine.Program) (x : PNP.SATCertificate.Word) (m T : Nat),
      200 * T ^ 4 ≤ (PNP.SATCertificate.compileTableauWord p x m T).length) ∧
    (∀ L : List Bool → Bool,
      PNP.OracleComplexityClasses.InNPA
        (PNP.AlgebrizationBarrier.algExtOracle PNP.AlgebrizationBarrier.algFixOracle) L →
        PNP.OracleComplexityClasses.InPA
          (PNP.AlgebrizationBarrier.algExtOracle PNP.AlgebrizationBarrier.algFixOracle) L) ∧
    (∀ {S invDenom : Nat → Nat} (F : PNP.NaturalProofsBarrier.PRFEnsemble S),
      PNP.NaturalProofsBarrier.PRFSecure F invDenom →
      ∀ P : PNP.NaturalProofsBarrier.TruthTableProperty,
        ¬ (PNP.NaturalProofsBarrier.ConstructiveProperty P ∧
          PNP.NaturalProofsBarrier.LargeDensity P invDenom ∧
          PNP.NaturalProofsBarrier.UsefulAgainstBitSize P S)) ∧
    (∀ lenTerm fBit,
      (∀ n : Nat,
        let N := n + (5 * n + 1) + 2 +
          PNP.SecondOrderBoundedArith.circuitEncLen n (5 * n + 1)
        n + (5 * n + 1) ≤ lenTerm.evalLen (fun _ => 0)
          (PNP.ParisWilkieAC0FregeIndependence.singleLen N)) →
      IsEmpty (PNP.SecondOrderBoundedArith.V0CalcProof [] []
        [.bExStr 1 lenTerm (PNP.PichVTC0AndVNC1Unprovability.witnessedCircuitLBMatrix fBit)])) := by
  have hhey := PNP.HeytingFPBinaryBridge.bm_heyting_search_lattice_synthesis
  have h4 := PNP.GrandBarrierSynthesis.four_barrier_and_escape_route_synthesis
  have h3p := PNP.AlgebrizationBarrier.three_barriers_with_nonextensional_counterexample
  have h3 := PNP.AlgebrizationBarrier.three_barriers_p_vs_np_synthesis
  have hpich := PNP.PichVTC0AndVNC1Unprovability.v0_vtc0_vnc1_unconditional_witnessing_contrast
  refine ⟨blrs13_decdnnf_to_onenbp_suite, razgon17_partial_matching_width_suite,
    ⟨phi40Word_bmDecidableInP, hhey.2.2.2.2.2.1⟩,
    ⟨h3p.2.1, h3p.2.2.2.1⟩,
    fun p x m T => (h4.2.2.1.1 p x m T).2,
    h3.2.2.2.2.1,
    h4.2.1.1,
    hpich.2.1⟩

end PNP.DecDNNFToOneNBPLowerBound
