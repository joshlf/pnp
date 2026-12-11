/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.Wu23FortificationCore
import PNP.Wu23MonochromaticCoverDirectSum
import PNP.DeterministicQueryLiftingCore
import PNP.CommunicationComplexityClassesCore
import PNP.HeytingFPBinaryBridgeCore
import PNP.HeytingFPBinaryBridge
import PNP.KRWMonotoneVsNonMonotoneBarrier
import PNP.AlgebrizationBarrier
import PNP.MachineAlgebrizationBarrier
import PNP.AlgebraicNaturalProofsBarrier
import PNP.HHL20SignRankVsDiscrepancyAtlas
import PNP.GrandBarrierSynthesis

/-!
# Atlas: Fortification Direct Sum Theorems & Complexity-Barrier Bridges (`Wu23`)

This synthesis atlas unifies the complete zero-black-box formalization of Hao Wu,
*"Direct Sum Theorems From Fortification"* (`arXiv:2208.07730v2`,
`doi:10.48550/arXiv.2208.07730`; proceedings version *LNCS*,
`doi:10.1007/978-981-96-1090-7_33`), imports zero `Mathlib` modules directly (`PNP.*` only),
keeps every direct-sum and complexity-barrier theorem Peano-free, and isolates
`[FFL.Entailment.Consistent FFL.FirstOrder.Arithmetic.Peano]` strictly to the single final
capstone theorem.

## Four-Section Architecture

1. **Section 1 — Universal `Cov(S) ≤ L(S)` Bound, Concrete `EQ₂` Direct-Sum Witness, & `v1` Refutation:**
   - Extracts leaf-rectangle partitions from `DetCommProtocol` (`protoToRectCover`), proving the
     universal bound `covProblem S hS ≤ leafSizeProblem S hS` (`Cov(S) ≤ L(S)`).
   - Verifies exact small-domain communication parameters for `EQ₂` (`HasN1Cost eq2Fn 1`,
     `HasN0Cost eq2Fn 1`, `HasCCCost eq2Fn 2`, `Cov(EQ₂) = 4`, `L(EQ₂) = 4`, `C(EQ₂) = 2`) and
     two-copy `EQ₂ × EQ₂` (`Cov(EQ₂ × EQ₂) = 16`, `L(EQ₂ × EQ₂) = 16`), matching `Cov(EQ₂ × EQ₂) =
     Cov(EQ₂) · Cov(EQ₂)` and `L(EQ₂ × EQ₂) = L(EQ₂) · L(EQ₂)`.
   - Packages concrete `TR22-114` `v1` §5 `agree` disjunction-vs.-projection counterexamples and all
     domain/guard negative controls (`[Wu23-E1, E3, E4, E5, E7]`).
2. **Section 2 — Master Theorem Package (`Wu23DirectSumPackage` & `wu23_direct_sum_grand_atlas`):**
   - Bundles every core theorem across `PNP.Wu23FortificationCore` and
     `PNP.Wu23MonochromaticCoverDirectSum`: weak/inverse/`Lemma 3.6` fortification, `v2` §5
     polymatroid joint-entropy fortification, `Theorem 4.1` cover-number direct sum (`MonoRectCover`
     + `Cov(S × T)`), `Theorem 4.2` protocol-size direct sum (`Fact 2.5`, `protoPhi`, `L(∅) = 0`),
     `Spira` balancing (`Fact 2.6`), Aho–Ullman–Yannakakis (`Fact 2.7`), and `Theorem 1.3` /
     `Corollary 4.7` two-copy protocol-size direct sum.
3. **Section 3 — `Type 0` Clocked `BinaryMachine` Witness & Peano-Free Barriers:**
   - Constructs clocked polynomial-time `CorePolyTimeFn` / `BMPolyTimeFn` / `PolyTimeFn` deciders
     `eq2ProdBitWord` and `agreeWitnessBitWord` on `HeytingRefutationLattice.Word` together with
     `HeytingFPBinaryBridge.bm_heyting_search_lattice_synthesis`.
   - Connects Peano-freely to `KRWMonotoneVsNonMonotoneBarrier`, Boolean & machine algebrization
     (`AlgebrizationBarrier`, `MachineAlgebrizationBarrier`), Boolean & algebraic natural proofs
     (`AlgebraicNaturalProofsBarrier`), `HHL20SignRankVsDiscrepancyAtlas`, and
     `GrandBarrierSynthesis.unconditional_constructive_separations_choice_free`.
4. **Section 4 — Isolated Peano-Consistent Grand Capstone (`wu23_grand_barrier_and_escape_capstone`):**
   - The **sole** theorem in this formalization assuming
     `[FFL.Entailment.Consistent FFL.FirstOrder.Arithmetic.Peano]`.
-/

set_option autoImplicit false

namespace PNP.Wu23DirectSumAtlas

open PNP.DeterministicQueryLiftingCore (DetCommProtocol HasCCCost)
open PNP.CommunicationComplexityClassesCore (BoolRect HasN1Cost HasN0Cost)
open PNP.Wu23FortificationCore
open PNP.Wu23MonochromaticCoverDirectSum

/-! ## Section 1: Universal `Cov(S) ≤ L(S)` Bound, Concrete `EQ₂` Witness, & Negative Controls -/

section ConcreteWitnesses

/-- Partition rectangle `R` along every internal decision of protocol `π`, collecting all
leaf rectangles paired with their output labels (`Fact 2.5` cover decomposition). -/
def protoToRectCover {X Y O : Type} :
    DetCommProtocol X Y O → BoolRect X Y → List (BoolRect X Y × O)
  | .leaf o, R => [(R, o)]
  | .alice f l r, R =>
      protoToRectCover l ⟨fun x => R.A x && !f x, R.B⟩ ++
      protoToRectCover r ⟨fun x => R.A x && f x, R.B⟩
  | .bob g l r, R =>
      protoToRectCover l ⟨R.A, fun y => R.B y && !g y⟩ ++
      protoToRectCover r ⟨R.A, fun y => R.B y && g y⟩

/-- `protoToRectCover π R` has exact length equal to `π.leafCount`. -/
theorem protoToRectCover_length {X Y O : Type} :
    ∀ (π : DetCommProtocol X Y O) (R : BoolRect X Y),
      (protoToRectCover π R).length = π.leafCount
  | .leaf _, _ => rfl
  | .alice _ l r, R => by
      simp only [protoToRectCover, List.length_append, DetCommProtocol.leafCount]
      rw [protoToRectCover_length l _, protoToRectCover_length r _]
  | .bob _ l r, R => by
      simp only [protoToRectCover, List.length_append, DetCommProtocol.leafCount]
      rw [protoToRectCover_length l _, protoToRectCover_length r _]

/-- If `π` solves `S` on rectangle `R`, every rectangle produced by `protoToRectCover π R` is
monochromatic for `S`. -/
theorem protoToRectCover_mono {X Y O : Type} {S : CommRel X Y O} :
    ∀ (π : DetCommProtocol X Y O) (R : BoolRect X Y),
      solvesRelOn π S R →
      ∀ p ∈ protoToRectCover π R, RelIsMonochromatic p.1 S p.2
  | .leaf _, _, hsol, _, hp => by
      rcases List.mem_singleton.mp hp with rfl
      exact hsol
  | .alice f l r, R, hsol, p, hp => by
      rcases List.mem_append.mp hp with hl | hr
      · refine protoToRectCover_mono l _ ?_ p hl
        intro a b hm
        simp only [BoolRect.mem, Bool.and_eq_true, Bool.not_eq_true'] at hm
        have hs := hsol a b ((Bool.and_eq_true _ _).mpr ⟨hm.1.1, hm.2⟩)
        dsimp only [DetCommProtocol.eval] at hs
        rw [hm.1.2] at hs
        exact hs
      · refine protoToRectCover_mono r _ ?_ p hr
        intro a b hm
        simp only [BoolRect.mem, Bool.and_eq_true] at hm
        have hs := hsol a b ((Bool.and_eq_true _ _).mpr ⟨hm.1.1, hm.2⟩)
        dsimp only [DetCommProtocol.eval] at hs
        rw [hm.1.2] at hs
        exact hs
  | .bob g l r, R, hsol, p, hp => by
      rcases List.mem_append.mp hp with hl | hr
      · refine protoToRectCover_mono l _ ?_ p hl
        intro a b hm
        simp only [BoolRect.mem, Bool.and_eq_true, Bool.not_eq_true'] at hm
        have hs := hsol a b ((Bool.and_eq_true _ _).mpr ⟨hm.1, hm.2.1⟩)
        dsimp only [DetCommProtocol.eval] at hs
        rw [hm.2.2] at hs
        exact hs
      · refine protoToRectCover_mono r _ ?_ p hr
        intro a b hm
        simp only [BoolRect.mem, Bool.and_eq_true] at hm
        have hs := hsol a b ((Bool.and_eq_true _ _).mpr ⟨hm.1, hm.2.1⟩)
        dsimp only [DetCommProtocol.eval] at hs
        rw [hm.2.2] at hs
        exact hs

/-- Every pair `(x, y) ∈ R` is covered by some leaf rectangle in `protoToRectCover π R`. -/
theorem protoToRectCover_covers {X Y O : Type} :
    ∀ (π : DetCommProtocol X Y O) (R : BoolRect X Y) (x : X) (y : Y),
      R.mem x y = true → ∃ p ∈ protoToRectCover π R, p.1.mem x y = true
  | .leaf o, R, _, _, hm => ⟨(R, o), List.mem_singleton_self _, hm⟩
  | .alice f l r, R, x, y, hm => by
      simp only [BoolRect.mem, Bool.and_eq_true] at hm
      by_cases hx : f x = true
      · obtain ⟨p, hp, hpm⟩ := protoToRectCover_covers r ⟨fun a => R.A a && f a, R.B⟩ x y
          (by simp [BoolRect.mem, hm.1, hm.2, hx])
        exact ⟨p, List.mem_append_right _ hp, hpm⟩
      · have hxf : f x = false := Bool.eq_false_iff.mpr hx
        obtain ⟨p, hp, hpm⟩ := protoToRectCover_covers l ⟨fun a => R.A a && !f a, R.B⟩ x y
          (by simp [BoolRect.mem, hm.1, hm.2, hxf])
        exact ⟨p, List.mem_append_left _ hp, hpm⟩
  | .bob g l r, R, x, y, hm => by
      simp only [BoolRect.mem, Bool.and_eq_true] at hm
      by_cases hy : g y = true
      · obtain ⟨p, hp, hpm⟩ := protoToRectCover_covers r ⟨R.A, fun b => R.B b && g b⟩ x y
          (by simp [BoolRect.mem, hm.1, hm.2, hy])
        exact ⟨p, List.mem_append_right _ hp, hpm⟩
      · have hyf : g y = false := Bool.eq_false_iff.mpr hy
        obtain ⟨p, hp, hpm⟩ := protoToRectCover_covers l ⟨R.A, fun b => R.B b && !g b⟩ x y
          (by simp [BoolRect.mem, hm.1, hm.2, hyf])
        exact ⟨p, List.mem_append_left _ hp, hpm⟩

/-- **Universal Cover-vs.-Leaf-Size Bound (`Cov(S) ≤ L(S)`):** On nonempty finite domains, the
monochromatic cover number of any total communication relation never exceeds its deterministic
protocol tree leaf size. -/
theorem covProblem_le_leafSizeProblem {X Y O : Type} [Fintype X] [Fintype Y]
    [DecidableEq X] [DecidableEq Y] (S : CommRel X Y O) (hS : S.IsTotal)
    (hX : Nonempty X) (hY : Nonempty Y) :
    covProblem S hS ≤ leafSizeProblem S hS := by
  obtain ⟨x₀⟩ := hX; obtain ⟨y₀⟩ := hY
  obtain ⟨π, hlen, hsol⟩ :=
    rectLeafSize_spec S hS (R := ⟨fun _ => true, fun _ => true⟩) ⟨x₀, y₀, rfl⟩
  let χ := protoToRectCover π ⟨fun _ => true, fun _ => true⟩
  have hcov : RelRectCovers χ S Finset.univ :=
    ⟨protoToRectCover_mono π _ hsol, fun xy _ => protoToRectCover_covers π _ xy.1 xy.2 rfl⟩
  have h1 := covNum_le hS hcov
  have h2 := protoToRectCover_length π ⟨fun _ => true, fun _ => true⟩
  dsimp only [covProblem, leafSizeProblem]
  exact le_trans h1 (h2 ▸ hlen)

/-- Every monochromatic rectangle for `fnRel eq2Fn` contains at most one element of `Bool × Bool`. -/
theorem eq2_mono_singleton {R : BoolRect Bool Bool} {b : Bool}
    (hmono : RelIsMonochromatic R (fnRel eq2Fn) b)
    {x₁ y₁ x₂ y₂ : Bool} (h1 : R.mem x₁ y₁ = true) (h2 : R.mem x₂ y₂ = true) :
    x₁ = x₂ ∧ y₁ = y₂ := by
  have h12 : R.mem x₁ y₂ = true := by
    simp only [BoolRect.mem, Bool.and_eq_true] at h1 h2 ⊢
    exact ⟨h1.1, h2.2⟩
  have h21 : R.mem x₂ y₁ = true := by
    simp only [BoolRect.mem, Bool.and_eq_true] at h1 h2 ⊢
    exact ⟨h2.1, h1.2⟩
  have e1 := hmono x₁ y₁ h1
  have e2 := hmono x₂ y₂ h2
  have e12 := hmono x₁ y₂ h12
  have e21 := hmono x₂ y₁ h21
  dsimp only [fnRel, eq2Fn] at e1 e2 e12 e21
  cases x₁ <;> cases y₁ <;> cases x₂ <;> cases y₂ <;> cases b <;> simp_all

/-- Every monochromatic rectangle for two-copy `EQ₂ × EQ₂` contains at most one pair
`((x₁, x₂), (y₁, y₂))`, derived directly from `Fact 2.8` (`prodRel_proj_monochromatic`). -/
theorem eq2Prod_mono_singleton {R : BoolRect (Bool × Bool) (Bool × Bool)} {b : Bool × Bool}
    (hmono : RelIsMonochromatic R (prodRel (fnRel eq2Fn) (fnRel eq2Fn)) b)
    {x₁ y₁ x₂ y₂ : Bool × Bool} (h1 : R.mem x₁ y₁ = true) (h2 : R.mem x₂ y₂ = true) :
    x₁ = x₂ ∧ y₁ = y₂ := by
  have hp := prodRel_proj_monochromatic hmono
  have hs1 : (rectProjS R).mem x₁.1 y₁.1 = true :=
    (rectProjS_mem_iff R x₁.1 y₁.1).mpr ⟨x₁.2, y₁.2, h1⟩
  have hs2 : (rectProjS R).mem x₂.1 y₂.1 = true :=
    (rectProjS_mem_iff R x₂.1 y₂.1).mpr ⟨x₂.2, y₂.2, h2⟩
  have ht1 : (rectProjT R).mem x₁.2 y₁.2 = true :=
    (rectProjT_mem_iff R x₁.2 y₁.2).mpr ⟨x₁.1, y₁.1, h1⟩
  have ht2 : (rectProjT R).mem x₂.2 y₂.2 = true :=
    (rectProjT_mem_iff R x₂.2 y₂.2).mpr ⟨x₂.1, y₂.1, h2⟩
  have hfs := eq2_mono_singleton hp.1 hs1 hs2
  have hft := eq2_mono_singleton hp.2 ht1 ht2
  exact ⟨Prod.ext hfs.1 hft.1, Prod.ext hfs.2 hft.2⟩

private theorem eraseIdx_len_add_one {α : Type} :
    ∀ (xs : List α) (i : Nat), i < xs.length → (xs.eraseIdx i).length + 1 = xs.length
  | _ :: _, 0, _ => rfl
  | x :: xs, i + 1, hi => by
      have ih := eraseIdx_len_add_one xs i (Nat.lt_of_succ_lt_succ hi)
      simp only [List.eraseIdx_cons_succ, List.length_cons] at ih ⊢
      omega

private theorem eraseIdx_mem_imp {α : Type} :
    ∀ (xs : List α) (i : Nat) (y : α), y ∈ xs.eraseIdx i → y ∈ xs
  | [], _, _, hy => by simp at hy
  | _ :: xs, 0, _, hy => List.mem_cons_of_mem _ hy
  | x :: xs, i + 1, y, hy => by
      simp only [List.eraseIdx_cons_succ] at hy
      rcases List.mem_cons.mp hy with rfl | hy'
      · exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ (eraseIdx_mem_imp xs i y hy')

private theorem list_mem_of_getElem_eraseIdx {α : Type} :
    ∀ (xs : List α) (i j : Nat) (hj : j < xs.length), j ≠ i →
      xs[j] ∈ xs.eraseIdx i
  | _ :: xs, 0, j, _, hne => by
      cases j with
      | zero => exact absurd rfl hne
      | succ j' => exact List.getElem_mem _
  | x :: xs, i + 1, j, hj, hne => by
      cases j with
      | zero =>
          simp only [List.eraseIdx_cons_succ, List.getElem_cons_zero]
          exact List.mem_cons_self
      | succ j' =>
          simp only [List.eraseIdx_cons_succ, List.getElem_cons_succ]
          exact List.mem_cons_of_mem _
            (list_mem_of_getElem_eraseIdx xs i j' (Nat.lt_of_succ_lt_succ hj) (by omega))

private theorem list_cover_len_ge {α β : Type} (mem : β → α → Bool) (valid : β → Prop)
    (uniq : ∀ b, valid b → ∀ x y, mem b x = true → mem b y = true → x = y) :
    ∀ (xs : List α) (bs : List β), xs.Nodup → (∀ b ∈ bs, valid b) →
      (∀ x ∈ xs, ∃ b ∈ bs, mem b x = true) → xs.length ≤ bs.length
  | [], _, _, _, _ => Nat.zero_le _
  | x :: xs, bs, hnd, hval, hcov => by
      obtain ⟨b, hb, hbx⟩ := hcov x List.mem_cons_self
      obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hb
      have hx_not : x ∉ xs := (List.nodup_cons.mp hnd).1
      have hnd' : xs.Nodup := (List.nodup_cons.mp hnd).2
      have hval' : ∀ b' ∈ bs.eraseIdx i, valid b' := fun b' hb' =>
        hval b' (eraseIdx_mem_imp bs i b' hb')
      have hcov' : ∀ y ∈ xs, ∃ b' ∈ bs.eraseIdx i, mem b' y = true := by
        intro y hy
        obtain ⟨b', hb', hby⟩ := hcov y (List.mem_cons_of_mem _ hy)
        obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hb'
        have hne : j ≠ i := by
          intro heq; subst heq
          have hyx : y = x := uniq bs[j] (hval _ (List.getElem_mem _)) y x hby hbx
          subst hyx
          exact hx_not hy
        exact ⟨bs[j], list_mem_of_getElem_eraseIdx bs i j hj hne, hby⟩
      have ih := list_cover_len_ge mem valid uniq xs (bs.eraseIdx i) hnd' hval' hcov'
      have hlen := eraseIdx_len_add_one bs i hi
      dsimp only [List.length_cons]
      omega

/-- Explicit `4`-leaf deterministic `2`-bit communication protocol computing `EQ₂`. -/
def eq2Proto : DetCommProtocol Bool Bool Bool :=
  .alice id
    (.bob id (.leaf true) (.leaf false))
    (.bob id (.leaf false) (.leaf true))

/-- Explicit `16`-leaf deterministic `4`-bit communication protocol computing `EQ₂ × EQ₂`. -/
def eq2ProdProto : DetCommProtocol (Bool × Bool) (Bool × Bool) (Bool × Bool) :=
  .alice Prod.fst
    (.alice Prod.snd
      (.bob Prod.fst
        (.bob Prod.snd (.leaf (true, true)) (.leaf (true, false)))
        (.bob Prod.snd (.leaf (false, true)) (.leaf (false, false))))
      (.bob Prod.fst
        (.bob Prod.snd (.leaf (true, false)) (.leaf (true, true)))
        (.bob Prod.snd (.leaf (false, false)) (.leaf (false, true)))))
    (.alice Prod.snd
      (.bob Prod.fst
        (.bob Prod.snd (.leaf (false, true)) (.leaf (false, false)))
        (.bob Prod.snd (.leaf (true, true)) (.leaf (true, false))))
      (.bob Prod.fst
        (.bob Prod.snd (.leaf (false, false)) (.leaf (false, true)))
        (.bob Prod.snd (.leaf (true, false)) (.leaf (true, true)))))

private def allBoolPairs : List (Bool × Bool) :=
  [(false, false), (false, true), (true, false), (true, true)]

private def allBoolQuadPairs : List ((Bool × Bool) × (Bool × Bool)) :=
  allBoolPairs.flatMap fun a => allBoolPairs.map fun b => (a, b)

/-- **Concrete `EQ₂` Direct-Sum Witness (`concrete_eq2_direct_sum_witness`):**
Verifies exact tight values for `EQ₂` and its two-copy product `EQ₂ × EQ₂`:
1. `HasN1Cost eq2Fn 1`, `HasN0Cost eq2Fn 1`, `HasCCCost eq2Fn 2`, and `C(EQ₂) = 2`;
2. `Cov(EQ₂) = 4` and `L(EQ₂) = 4`;
3. `Cov(EQ₂ × EQ₂) = 16` and `L(EQ₂ × EQ₂) = 16` (`Cov(EQ₂ × EQ₂) = Cov(EQ₂) · Cov(EQ₂)` and
   `L(EQ₂ × EQ₂) = L(EQ₂) · L(EQ₂)`). -/
theorem concrete_eq2_direct_sum_witness :
    HasN1Cost eq2Fn 1 ∧
    HasN0Cost eq2Fn 1 ∧
    HasCCCost eq2Fn 2 ∧
    covProblem (fnRel eq2Fn) (fnRel_isTotal eq2Fn) = 4 ∧
    leafSizeProblem (fnRel eq2Fn) (fnRel_isTotal eq2Fn) = 4 ∧
    commComplexity (fnRel eq2Fn) (fnRel_isTotal eq2Fn) ⟨false⟩ ⟨false⟩ = 2 ∧
    covProblem (prodRel (fnRel eq2Fn) (fnRel eq2Fn))
      (prodRel_isTotal (fnRel_isTotal eq2Fn) (fnRel_isTotal eq2Fn)) = 16 ∧
    leafSizeProblem (prodRel (fnRel eq2Fn) (fnRel eq2Fn))
      (prodRel_isTotal (fnRel_isTotal eq2Fn) (fnRel_isTotal eq2Fn)) = 16 := by
  have heq2_sol : eq2Proto.SolvesRel (fnRel eq2Fn) := by
    intro a b
    cases a <;> cases b <;> rfl
  have heq2_cost : HasCCCost eq2Fn 2 :=
    ⟨eq2Proto, le_rfl, fun a b => (heq2_sol a b).symm⟩
  have hn1 : HasN1Cost eq2Fn 1 := by
    refine ⟨{
      rects := [⟨fun x => decide (x = false), fun y => decide (y = false)⟩,
                ⟨fun x => decide (x = true), fun y => decide (y = true)⟩]
      mono := fun r hr x y hmem => by
        rcases List.mem_cons.mp hr with rfl | hr1
        · cases x <;> cases y <;> simp_all [BoolRect.mem, eq2Fn]
        · rcases List.mem_singleton.mp hr1 with rfl
          cases x <;> cases y <;> simp_all [BoolRect.mem, eq2Fn]
      covers := fun x y hxy => by
        cases x <;> cases y
        · exact ⟨_, List.mem_cons_self, by decide⟩
        · simp [eq2Fn] at hxy
        · simp [eq2Fn] at hxy
        · exact ⟨_, List.mem_cons_of_mem _ (List.mem_singleton_self _), by decide⟩
    }, by decide⟩
  have hn0 : HasN0Cost eq2Fn 1 := by
    refine ⟨{
      rects := [⟨fun x => decide (x = false), fun y => decide (y = true)⟩,
                ⟨fun x => decide (x = true), fun y => decide (y = false)⟩]
      mono := fun r hr x y hmem => by
        rcases List.mem_cons.mp hr with rfl | hr1
        · cases x <;> cases y <;> simp_all [BoolRect.mem, eq2Fn]
        · rcases List.mem_singleton.mp hr1 with rfl
          cases x <;> cases y <;> simp_all [BoolRect.mem, eq2Fn]
      covers := fun x y hxy => by
        cases x <;> cases y
        · simp [eq2Fn] at hxy
        · exact ⟨_, List.mem_cons_self, by decide⟩
        · exact ⟨_, List.mem_cons_of_mem _ (List.mem_singleton_self _), by decide⟩
        · simp [eq2Fn] at hxy
    }, by decide⟩
  have hL_le4 : leafSizeProblem (fnRel eq2Fn) (fnRel_isTotal eq2Fn) ≤ 4 :=
    rectLeafSize_le_of_solves (fnRel_isTotal eq2Fn) eq2Proto fun a b _ => heq2_sol a b
  have hCov_le_L : covProblem (fnRel eq2Fn) (fnRel_isTotal eq2Fn) ≤
      leafSizeProblem (fnRel eq2Fn) (fnRel_isTotal eq2Fn) :=
    covProblem_le_leafSizeProblem (fnRel eq2Fn) (fnRel_isTotal eq2Fn) ⟨false⟩ ⟨false⟩
  have hCov_ge4 : 4 ≤ covProblem (fnRel eq2Fn) (fnRel_isTotal eq2Fn) := by
    obtain ⟨χ, hlen, hm, hcov⟩ := covNum_spec (fnRel eq2Fn) (fnRel_isTotal eq2Fn) Finset.univ
    have h4 := list_cover_len_ge (fun p (xy : Bool × Bool) => p.1.mem xy.1 xy.2)
      (fun p => RelIsMonochromatic p.1 (fnRel eq2Fn) p.2)
      (fun _ hp x y hx hy =>
        Prod.ext (eq2_mono_singleton hp hx hy).1 (eq2_mono_singleton hp hx hy).2)
      allBoolPairs χ (by decide) hm fun xy _ => hcov xy (Finset.mem_univ xy)
    change 4 ≤ χ.length at h4
    dsimp only [covProblem] at *
    omega
  have hCov_eq4 : covProblem (fnRel eq2Fn) (fnRel_isTotal eq2Fn) = 4 := by omega
  have hL_eq4 : leafSizeProblem (fnRel eq2Fn) (fnRel_isTotal eq2Fn) = 4 := by omega
  have hC_eq2 : commComplexity (fnRel eq2Fn) (fnRel_isTotal eq2Fn) ⟨false⟩ ⟨false⟩ = 2 := by
    have hle : commComplexity (fnRel eq2Fn) (fnRel_isTotal eq2Fn) ⟨false⟩ ⟨false⟩ ≤ 2 :=
      commComplexity_le_of_solves (fnRel_isTotal eq2Fn) ⟨false⟩ ⟨false⟩ eq2Proto heq2_sol
    have h26 :=
      (fact_2_6_commComplexity_vs_leafSize (fnRel eq2Fn) (fnRel_isTotal eq2Fn) ⟨false⟩ ⟨false⟩).1
    rw [hL_eq4] at h26
    cases hc : commComplexity (fnRel eq2Fn) (fnRel_isTotal eq2Fn) ⟨false⟩ ⟨false⟩ with
    | zero => rw [hc] at h26; simp at h26
    | succ c' =>
        cases c' with
        | zero => rw [hc] at h26; simp at h26
        | succ c'' => rw [hc] at hle; omega
  have hprod_sol : eq2ProdProto.SolvesRel (prodRel (fnRel eq2Fn) (fnRel eq2Fn)) := by
    rintro ⟨a₁, a₂⟩ ⟨b₁, b₂⟩
    cases a₁ <;> cases a₂ <;> cases b₁ <;> cases b₂ <;> exact ⟨rfl, rfl⟩
  have hL2_le16 : leafSizeProblem (prodRel (fnRel eq2Fn) (fnRel eq2Fn))
      (prodRel_isTotal (fnRel_isTotal eq2Fn) (fnRel_isTotal eq2Fn)) ≤ 16 :=
    rectLeafSize_le_of_solves (prodRel_isTotal (fnRel_isTotal eq2Fn) (fnRel_isTotal eq2Fn))
      eq2ProdProto fun a b _ => hprod_sol a b
  have hCov2_le_L2 : covProblem (prodRel (fnRel eq2Fn) (fnRel eq2Fn))
      (prodRel_isTotal (fnRel_isTotal eq2Fn) (fnRel_isTotal eq2Fn)) ≤
      leafSizeProblem (prodRel (fnRel eq2Fn) (fnRel eq2Fn))
        (prodRel_isTotal (fnRel_isTotal eq2Fn) (fnRel_isTotal eq2Fn)) :=
    covProblem_le_leafSizeProblem (prodRel (fnRel eq2Fn) (fnRel eq2Fn))
      (prodRel_isTotal (fnRel_isTotal eq2Fn) (fnRel_isTotal eq2Fn)) ⟨(false, false)⟩ ⟨(false, false)⟩
  have hCov2_ge16 : 16 ≤ covProblem (prodRel (fnRel eq2Fn) (fnRel eq2Fn))
      (prodRel_isTotal (fnRel_isTotal eq2Fn) (fnRel_isTotal eq2Fn)) := by
    obtain ⟨χ, hlen, hm, hcov⟩ := covNum_spec (prodRel (fnRel eq2Fn) (fnRel eq2Fn))
      (prodRel_isTotal (fnRel_isTotal eq2Fn) (fnRel_isTotal eq2Fn)) Finset.univ
    have h16 := list_cover_len_ge
      (fun p (xy : (Bool × Bool) × (Bool × Bool)) => p.1.mem xy.1 xy.2)
      (fun p => RelIsMonochromatic p.1 (prodRel (fnRel eq2Fn) (fnRel eq2Fn)) p.2)
      (fun _ hp x y hx hy =>
        Prod.ext (eq2Prod_mono_singleton hp hx hy).1 (eq2Prod_mono_singleton hp hx hy).2)
      allBoolQuadPairs χ (by decide) hm fun xy _ => hcov xy (Finset.mem_univ xy)
    change 16 ≤ χ.length at h16
    dsimp only [covProblem] at *
    omega
  refine ⟨hn1, hn0, heq2_cost, hCov_eq4, hL_eq4, hC_eq2, by omega, by omega⟩

/-- **Concrete `TR22-114` `v1` `agree` Witness & Domain Negative Controls:**
Checks `agreeCounterexampleRect` evaluation across all `16` Boolean pairs by `decide`, packages
`tr22_114_v1_agree_refutation` (`[Wu23-E1]`), the `∪`-vs.-`∩` slice counterexample (`[Wu23-E3]`),
the `Proposition A.2` empty-subset witness (`[Wu23-E4]`), the `|Σ| = 1` logarithm boundary
(`[Wu23-E5]`), and the non-monotone `Fin 3` measure counterexample (`[Wu23-E7]`). -/
theorem concrete_agree_v1_witness :
    (∀ a₁ a₂ b₁ b₂ : Bool,
      agreeCounterexampleRect.mem (a₁, a₂) (b₁, b₂) = true →
      eq2Fn a₁ b₁ = true ∨ neq2Fn a₂ b₂ = true) ∧
    (agreeCounterexampleRect.mem (false, false) (false, false) = true ∧
      agreeCounterexampleRect.mem (true, true) (true, true) = true ∧
      eq2Fn false true = false ∧
      neq2Fn true true = false) ∧
    type_of% @tr22_114_v1_agree_refutation ∧
    type_of% @propA2_empty_counterexample ∧
    type_of% @lem36_singleton_counterexample ∧
    type_of% @lem36_nonmonotone_counterexample ∧
    type_of% @union_vs_inter_slice_counterexample :=
  ⟨by decide, by decide, tr22_114_v1_agree_refutation, propA2_empty_counterexample,
   lem36_singleton_counterexample, lem36_nonmonotone_counterexample,
   @union_vs_inter_slice_counterexample⟩

end ConcreteWitnesses

/-! ## Section 2: Master `Wu23` Direct-Sum Theorem Package & Grand Atlas -/

section MasterAtlas

/-- Master theorem bundle covering all fortification lemmas, conditional-entropy fortification,
cover-number direct sums (`Theorem 4.1`), protocol-size direct sums (`Theorem 4.2`), Spira balancing
(`Fact 2.6`), Aho–Ullman–Yannakakis (`Fact 2.7`), `[KRW95]` two-copy protocol-size direct sums
(`Theorem 1.3` / `Corollary 4.7`), and repaired boundary controls across `PNP.Wu23FortificationCore`
and `PNP.Wu23MonochromaticCoverDirectSum`. -/
structure Wu23DirectSumPackage : Prop where
  -- Proposition A.1 (Nat): weak fortification of semipositive monotone sub-additive measures.
  weak_fort_nat : type_of% @weak_fortification_nat
  -- Proposition A.1 (Real): real-valued weak fortification.
  weak_fort_real : type_of% @weak_fortification_real
  -- Proposition A.2 (Nat, [Wu23-E4]): nonempty minimal inverse fortification.
  inv_fort_nat : type_of% @inverse_fortification_nat
  -- Proposition A.2 (Real, [Wu23-E4]): real inverse fortification.
  inv_fort_real : type_of% @inverse_fortification_real
  -- Exact rational Bernoulli inequality (1 - 1 / (2c)) ^ c ≥ 1 / 2 ([Wu23-E5]).
  bern_rat : type_of% @bernoulli_exact_rat
  -- Cleared-denominator Nat Bernoulli inequality.
  bern_nat : type_of% @bernoulli_exact_nat
  -- Real rpow Bernoulli inequality.
  bern_real : type_of% @bernoulli_real_rpow
  -- Lemma 3.6 (Nat.clog 2): general fortification of any MonoSubMeasure with |U| ≥ 2.
  gen_fort_clog : type_of% @general_fortification_clog
  -- Lemma 3.6 (Real log₂): general fortification of any RealMonoSubMeasure with |U| ≥ 2.
  gen_fort_real : type_of% @general_fortification_real
  -- arXiv v2 §5 joint-entropy & conditional-entropy fortification over polymatroids.
  ent_fort : type_of% @entropy_fortification
  -- FiniteRVSystem specialization of joint-entropy fortification.
  rv_ent_fort : type_of% @finiteRVSystem_entropy_fortification
  -- Fact 3.4: monochromatic cover number Cov is a MonoSubMeasure.
  cov_mono_sub : type_of% @covNum_monoSubMeasure
  -- Fact 2.8: projections preserve monochromaticity of product rectangles.
  proj_mono : type_of% @prodRel_proj_monochromatic
  -- Repaired slice intersection ([Wu23-E3]) preserves monochromaticity.
  slice_mono : type_of% @prodRel_sliceS_monochromatic
  -- Slice nonemptiness iff projection membership ([Wu23-E6]).
  slice_nonempty_iff : type_of% @rectSliceS_nonempty_iff_mem_projT
  -- Proposition 3.2: δ-fooling set forces Cov(Λ) ≥ 1 / δ.
  fool_cov_ge : type_of% @deltaFoolingSet_cov_ge
  -- Boundary vacuity of δ-fooling sets when δ ≥ 1 ([Wu23-E6]).
  vacuous_fool : type_of% @vacuous_deltaFoolingSet_of_one_le
  -- Proposition 3.7 (Nat.clog 2): δ-fooling set for cover number.
  fort_cov_clog : type_of% @fortification_of_cover_number_clog
  -- Proposition 3.7 (Real log₂): δ-fooling set for cover number.
  fort_cov_real : type_of% @fortification_of_cover_number_real
  -- MonoRectCover conversion: Cov(F) yields HasN1Cost & HasN0Cost of cost Nat.clog 2 Cov(F).
  cov_to_n1_n0 : type_of% @covProblem_to_hasN1_hasN0
  -- Converse MonoRectCover bound: Cov(F) ≤ 2 ^ c₁ + 2 ^ c₀.
  n1_n0_to_cov : type_of% @hasN1_hasN0_to_covProblem
  -- Theorem 4.1 (δ-fooling): Cov(S × T) ≥ Cov(S) / δ.
  cov_ds_fool : type_of% @cov_direct_sum_of_deltaFoolingSet
  -- Boundary cover direct sum for δ ≥ 1 ([Wu23-E6]).
  cov_ds_one_le : type_of% @cov_direct_sum_one_le_delta
  -- Theorem 4.1 (Nat.clog 2): Cov(S) · Cov(T) ≤ 16 · Nat.clog 2 (|P| · |Q|) · Cov(S × T).
  cov_ds_clog : type_of% @cov_direct_sum_clog
  -- Theorem 4.1 / Theorem 1.6 (log₂): logarithmic cover direct sum.
  cov_ds_log : type_of% @cov_direct_sum_log
  -- Empty-rectangle leaf size L(∅) = 0 ([Wu23-E6]).
  leaf_empty : type_of% @rectLeafSize_empty
  -- Fact 2.5 (Alice split): protocol-size sub-additivity.
  leaf_subadd_a : type_of% @rectLeafSize_subadd_alice
  -- Fact 2.5 (Bob split): protocol-size sub-additivity.
  leaf_subadd_b : type_of% @rectLeafSize_subadd_bob
  -- Fact 4.5 (root): protoPhi S hS Λ univ = L(S).
  phi_root : type_of% @protoPhi_root
  -- Fact 4.5 (Alice & Bob tree splits): protoPhiSum sub-additivity.
  phi_subadd_a : type_of% @protoPhiSum_subadd_alice
  phi_subadd_b : type_of% @protoPhiSum_subadd_bob
  -- Fact 4.6 ([Wu23-E6]): leaf protoPhi ≤ δ.
  phi_leaf_le : type_of% @protoPhi_leaf_le_delta
  -- Theorem 4.2 (δ-fooling): L(S × T) ≥ L(S) / δ.
  leaf_ds_fool : type_of% @leafSize_direct_sum_of_deltaFoolingSet
  -- Boundary protocol-size direct sum for δ ≥ 1 ([Wu23-E6]).
  leaf_ds_one_le : type_of% @leafSize_direct_sum_one_le_delta
  -- Theorem 4.2 (Nat.clog 2): L(S) · Cov(T) ≤ 16 · Nat.clog 2 (|P| · |Q|) · L(S × T).
  leaf_ds_clog : type_of% @leafSize_direct_sum_clog
  -- Theorem 4.2 / Theorem 1.7 (log₂): logarithmic protocol-size direct sum.
  leaf_ds_log : type_of% @leafSize_direct_sum_log
  -- Constructive Spira balancing on DetCommProtocol.
  spira_bal : type_of% @spira_balance_protocol
  -- Fact 2.6: log₂ L(S) ≤ C(S) ≤ 3 · Nat.clog 2 L(S) ≤ 6 · log₂ L(S).
  fact_2_6 : type_of% @fact_2_6_commComplexity_vs_leafSize
  -- Fact 2.7 (aho_ullman_yannakakis_collapse): √(log₂ L(F)) - 3 ≤ log₂ Cov(F).
  fact_2_7 : type_of% @fact_2_7_auy_cov_lower_bound
  -- Theorem 1.3 / Corollary 4.7: unconditional & ≥ 36 two-copy KRW protocol-size direct sum.
  krw_two_copy : type_of% @krw_two_copy_leafSize_direct_sum
  -- Universal Cov(S) ≤ L(S) inequality.
  cov_le_leaf : type_of% @covProblem_le_leafSizeProblem
  -- Concrete EQ₂ and EQ₂ × EQ₂ direct-sum exact witness.
  eq2_witness : type_of% @concrete_eq2_direct_sum_witness
  -- TR22-114 v1 §5 agree refutation and domain/guard negative controls.
  v1_and_guards : type_of% @concrete_agree_v1_witness

/-- **Grand Unconditional `Wu23` Atlas (`wu23_direct_sum_grand_atlas`):**
Zero-black-box, Peano-free witness of `Wu23DirectSumPackage` across all three modules. -/
theorem wu23_direct_sum_grand_atlas : Wu23DirectSumPackage where
  weak_fort_nat := @weak_fortification_nat
  weak_fort_real := @weak_fortification_real
  inv_fort_nat := @inverse_fortification_nat
  inv_fort_real := @inverse_fortification_real
  bern_rat := @bernoulli_exact_rat
  bern_nat := @bernoulli_exact_nat
  bern_real := @bernoulli_real_rpow
  gen_fort_clog := @general_fortification_clog
  gen_fort_real := @general_fortification_real
  ent_fort := @entropy_fortification
  rv_ent_fort := @finiteRVSystem_entropy_fortification
  cov_mono_sub := @covNum_monoSubMeasure
  proj_mono := @prodRel_proj_monochromatic
  slice_mono := @prodRel_sliceS_monochromatic
  slice_nonempty_iff := @rectSliceS_nonempty_iff_mem_projT
  fool_cov_ge := @deltaFoolingSet_cov_ge
  vacuous_fool := @vacuous_deltaFoolingSet_of_one_le
  fort_cov_clog := @fortification_of_cover_number_clog
  fort_cov_real := @fortification_of_cover_number_real
  cov_to_n1_n0 := @covProblem_to_hasN1_hasN0
  n1_n0_to_cov := @hasN1_hasN0_to_covProblem
  cov_ds_fool := @cov_direct_sum_of_deltaFoolingSet
  cov_ds_one_le := @cov_direct_sum_one_le_delta
  cov_ds_clog := @cov_direct_sum_clog
  cov_ds_log := @cov_direct_sum_log
  leaf_empty := @rectLeafSize_empty
  leaf_subadd_a := @rectLeafSize_subadd_alice
  leaf_subadd_b := @rectLeafSize_subadd_bob
  phi_root := @protoPhi_root
  phi_subadd_a := @protoPhiSum_subadd_alice
  phi_subadd_b := @protoPhiSum_subadd_bob
  phi_leaf_le := @protoPhi_leaf_le_delta
  leaf_ds_fool := @leafSize_direct_sum_of_deltaFoolingSet
  leaf_ds_one_le := @leafSize_direct_sum_one_le_delta
  leaf_ds_clog := @leafSize_direct_sum_clog
  leaf_ds_log := @leafSize_direct_sum_log
  spira_bal := @spira_balance_protocol
  fact_2_6 := @fact_2_6_commComplexity_vs_leafSize
  fact_2_7 := @fact_2_7_auy_cov_lower_bound
  krw_two_copy := @krw_two_copy_leafSize_direct_sum
  cov_le_leaf := @covProblem_le_leafSizeProblem
  eq2_witness := @concrete_eq2_direct_sum_witness
  v1_and_guards := @concrete_agree_v1_witness

end MasterAtlas

/-! ## Section 3: `Type 0` Clocked `BinaryMachine` Witness & Peano-Free Barriers -/

section Type0AndBarriers

-- Extract the `i`-th bit window (`[]`, `[false]`, or `[true]`) using `core_headBit`/`core_tailW`.
private def wordBitWindow : Nat → PNP.HeytingRefutationLattice.Word → PNP.HeytingRefutationLattice.Word
  | 0, w => match w with | [] => [] | b :: _ => [b]
  | k + 1, w => wordBitWindow k w.tail

private theorem core_wordBitWindow (k : Nat) :
    PNP.HeytingFPBinaryBridge.CorePolyTimeFn (wordBitWindow k) := by
  induction k with
  | zero => exact PNP.HeytingFPBinaryBridge.core_headBit
  | succ j ih =>
      exact (PNP.HeytingFPBinaryBridge.core_comp ih PNP.HeytingFPBinaryBridge.core_tailW).of_eq
        fun _ => rfl

private def wordBitBool (k : Nat) (w : PNP.HeytingRefutationLattice.Word) : Bool :=
  wordBitWindow k w == [true]

private theorem core_wordBitBool (k : Nat) :
    PNP.HeytingFPBinaryBridge.CorePolyTimeFn (fun w => [wordBitBool k w]) :=
  (PNP.HeytingFPBinaryBridge.core_eq (core_wordBitWindow k)
    (PNP.HeytingFPBinaryBridge.core_const [true])).of_eq fun _ => rfl

private def eq2ProdLeafBool (acc : Nat) : Bool :=
  let a1 : Bool := decide ((acc / 8) % 2 = 1)
  let a2 : Bool := decide ((acc / 4) % 2 = 1)
  let b1 : Bool := decide ((acc / 2) % 2 = 1)
  let b2 : Bool := decide (acc % 2 = 1)
  eq2Fn a1 b1 && eq2Fn a2 b2

private def agreeLeafBool (acc : Nat) : Bool :=
  let a1 : Bool := decide ((acc / 8) % 2 = 1)
  let a2 : Bool := decide ((acc / 4) % 2 = 1)
  let b1 : Bool := decide ((acc / 2) % 2 = 1)
  let b2 : Bool := decide (acc % 2 = 1)
  eq2Fn a1 b1 || neq2Fn a2 b2

private def fourBitTree (leaf : Nat → Bool) (idx rem acc : Nat)
    (w : PNP.HeytingRefutationLattice.Word) : Bool :=
  match rem with
  | 0 => leaf acc
  | r + 1 =>
      if wordBitBool idx w then fourBitTree leaf (idx + 1) r (2 * acc + 1) w
      else fourBitTree leaf (idx + 1) r (2 * acc) w

private theorem core_fourBitTree (leaf : Nat → Bool) (idx rem acc : Nat) :
    PNP.HeytingFPBinaryBridge.CorePolyTimeFn (fun w => [fourBitTree leaf idx rem acc w]) := by
  induction rem generalizing idx acc with
  | zero => exact PNP.HeytingFPBinaryBridge.core_const [leaf acc]
  | succ r ih =>
      exact (PNP.HeytingFPBinaryBridge.core_iteBool (core_wordBitBool idx)
        (ih (idx + 1) (2 * acc + 1)) (ih (idx + 1) (2 * acc))).of_eq fun w => by
          dsimp only [fourBitTree]
          cases wordBitBool idx w <;> rfl

/-- Constructive `Type 0` Boolean decider on `Word` evaluating the two-copy acceptance
predicate `eq2Fn a₁ b₁ && eq2Fn a₂ b₂` on 4-bit binary words `[a₁, a₂, b₁, b₂]`. -/
def eq2ProdBitWord (w : PNP.HeytingRefutationLattice.Word) : Bool :=
  fourBitTree eq2ProdLeafBool 0 4 0 w

/-- Constructive `Type 0` Boolean decider on `Word` evaluating the `v1` §5 `agree` witness
`eq2Fn a₁ b₁ || neq2Fn a₂ b₂` on 4-bit binary words `[a₁, a₂, b₁, b₂]`. -/
def agreeWitnessBitWord (w : PNP.HeytingRefutationLattice.Word) : Bool :=
  fourBitTree agreeLeafBool 0 4 0 w

/-- Exact kernel-checked agreement of `eq2ProdBitWord` and `agreeWitnessBitWord` with
`EQ₂ × EQ₂` and `EQ₂ ∨ NEQ₂` across all `16` four-bit inputs. -/
theorem wu23_type0_words_exact (a₁ a₂ b₁ b₂ : Bool) :
    eq2ProdBitWord [a₁, a₂, b₁, b₂] = (eq2Fn a₁ b₁ && eq2Fn a₂ b₂) ∧
    agreeWitnessBitWord [a₁, a₂, b₁, b₂] = (eq2Fn a₁ b₁ || neq2Fn a₂ b₂) := by
  revert a₁ a₂ b₁ b₂
  decide

/-- Both `eq2ProdBitWord` and `agreeWitnessBitWord` belong constructively to `CorePolyTimeFn`,
`BMPolyTimeFn`, and `PolyTimeFn`. -/
theorem wu23_type0_words_clocked_polytime :
    (PNP.HeytingFPBinaryBridge.CorePolyTimeFn (fun w => [eq2ProdBitWord w]) ∧
      PNP.HeytingFPBinaryBridge.BMPolyTimeFn (fun w => [eq2ProdBitWord w]) ∧
      PNP.HeytingRefutationLattice.PolyTimeFn (fun w => [eq2ProdBitWord w])) ∧
    (PNP.HeytingFPBinaryBridge.CorePolyTimeFn (fun w => [agreeWitnessBitWord w]) ∧
      PNP.HeytingFPBinaryBridge.BMPolyTimeFn (fun w => [agreeWitnessBitWord w]) ∧
      PNP.HeytingRefutationLattice.PolyTimeFn (fun w => [agreeWitnessBitWord w])) := by
  have h1 : PNP.HeytingFPBinaryBridge.CorePolyTimeFn (fun w => [eq2ProdBitWord w]) :=
    core_fourBitTree eq2ProdLeafBool 0 4 0
  have h2 : PNP.HeytingFPBinaryBridge.CorePolyTimeFn (fun w => [agreeWitnessBitWord w]) :=
    core_fourBitTree agreeLeafBool 0 4 0
  exact ⟨⟨h1, (PNP.HeytingFPBinaryBridge.corePolyTimeFn_iff_bmPolyTimeFn _).mp h1, h1.toPolyTimeFn⟩,
   ⟨h2, (PNP.HeytingFPBinaryBridge.corePolyTimeFn_iff_bmPolyTimeFn _).mp h2, h2.toPolyTimeFn⟩⟩

/-- **Unconditional `Wu23` + `Type 0` + KRW + Peano-Free Four-Barrier Synthesis:**
Combines `Wu23DirectSumPackage`, clocked `Type 0` witnesses,
`HeytingFPBinaryBridge.bm_heyting_search_lattice_synthesis`, the KRW formula-depth &
universal-relation frontier (`KRWMonotoneVsNonMonotoneBarrier`), Boolean & machine
algebrization (`AlgebrizationBarrier`, `MachineAlgebrizationBarrier`), Boolean & algebraic
natural proofs (`AlgebraicNaturalProofsBarrier`), `HHL20` Peano-free barriers, and choice-free
constructive separations (`GrandBarrierSynthesis.unconditional_constructive_separations_choice_free`)
without requiring `[FFL.Entailment.Consistent FFL.FirstOrder.Arithmetic.Peano]`. -/
theorem wu23_type0_and_peano_free_barriers_bridge :
    Wu23DirectSumPackage ∧
    type_of% @wu23_type0_words_exact ∧
    type_of% @wu23_type0_words_clocked_polytime ∧
    type_of% @PNP.HeytingFPBinaryBridge.bm_heyting_search_lattice_synthesis ∧
    type_of% @PNP.KRWMonotoneVsNonMonotoneBarrier.krw_direct_sum_and_nc1_frontier_atlas ∧
    type_of% @PNP.AlgebrizationBarrier.three_barriers_p_vs_np_synthesis ∧
    type_of% @PNP.MachineAlgebrizationBarrier.machine_three_barriers_grand_synthesis ∧
    type_of% @PNP.AlgebraicNaturalProofs.five_barriers_p_vs_np_and_vp_synthesis ∧
    type_of% @PNP.HHL20SignRankVsDiscrepancyAtlas.hhl20_peano_free_four_barriers_and_bounded_arith_bridge ∧
    type_of% @PNP.GrandBarrierSynthesis.unconditional_constructive_separations_choice_free :=
  ⟨wu23_direct_sum_grand_atlas,
   @wu23_type0_words_exact,
   wu23_type0_words_clocked_polytime,
   @PNP.HeytingFPBinaryBridge.bm_heyting_search_lattice_synthesis,
   @PNP.KRWMonotoneVsNonMonotoneBarrier.krw_direct_sum_and_nc1_frontier_atlas,
   @PNP.AlgebrizationBarrier.three_barriers_p_vs_np_synthesis,
   @PNP.MachineAlgebrizationBarrier.machine_three_barriers_grand_synthesis,
   @PNP.AlgebraicNaturalProofs.five_barriers_p_vs_np_and_vp_synthesis,
   @PNP.HHL20SignRankVsDiscrepancyAtlas.hhl20_peano_free_four_barriers_and_bounded_arith_bridge,
   @PNP.GrandBarrierSynthesis.unconditional_constructive_separations_choice_free⟩

end Type0AndBarriers

/-! ## Section 4: Isolated Peano-Consistent Grand Barrier Synthesis Capstone -/

/-- **Isolated Peano-Consistent Capstone (`wu23_grand_barrier_and_escape_capstone`):**
The sole theorem in the `Wu23` formalization assuming
`[FFL.Entailment.Consistent FFL.FirstOrder.Arithmetic.Peano]`, uniting the unconditional
`Wu23` fortification & direct-sum atlas, `Type 0` clocked witness, KRW & Peano-free barrier
synthesis with `HHL20SignRankVsDiscrepancyAtlas.hhl20_grand_barrier_and_escape_capstone` and
`GrandBarrierSynthesis.four_barrier_and_escape_route_synthesis`. -/
theorem wu23_grand_barrier_and_escape_capstone
    [FFL.Entailment.Consistent FFL.FirstOrder.Arithmetic.Peano] :
    Wu23DirectSumPackage ∧
    type_of% @wu23_type0_and_peano_free_barriers_bridge ∧
    type_of% @PNP.HHL20SignRankVsDiscrepancyAtlas.hhl20_grand_barrier_and_escape_capstone ∧
    type_of% @PNP.GrandBarrierSynthesis.four_barrier_and_escape_route_synthesis :=
  ⟨wu23_direct_sum_grand_atlas,
   wu23_type0_and_peano_free_barriers_bridge,
   @PNP.HHL20SignRankVsDiscrepancyAtlas.hhl20_grand_barrier_and_escape_capstone,
   @PNP.GrandBarrierSynthesis.four_barrier_and_escape_route_synthesis⟩

end PNP.Wu23DirectSumAtlas
