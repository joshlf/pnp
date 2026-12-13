/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.DeterministicQueryLiftingCore
import PNP.Ang87ObservationTableCore
import PNP.GPWQueryToCommClassLiftingCore
import PNP.Cha07NOFRoundEliminationCore
import PNP.HankelDeterministicCCCore
import PNP.HankelPeriodicExpansionCore
import PNP.HankelDeterministicCCBounds

/-!
# Unified Atlas: One-Way Communication Complexity of Symmetric Boolean Functions (`AJL03` §§2–4)

This atlas unifies the Hankel periodicity theory, deterministic one-way communication bounds,
subword counting theorems, kernel-checked boundary witnesses, and anchor integrations across
`PNP.HankelDeterministicCCCore`, `PNP.HankelPeriodicExpansionCore`, and
`PNP.HankelDeterministicCCBounds` for Jan Arpe, Andreas Jakoby, and Maciej Liśkiewicz,
*"One-Way Communication Complexity of Symmetric Boolean Functions"* (ECCC Report 083, 2003,
`https://eccc.weizmann.ac.il/report/2003/083/`):

1. **Kernel-Checked Witnesses (`AJL03-E1`, `AJL03-E2`, `AJL03-E3`, Periodicity, Tightness, Subwords):**
   - `witnessE1_printed_counterexample` and `witnessE2_cor4_boundary` verify `[AJL03-E1]`
     (`λ ∈ [1..m]` vs. `λ ∈ [1..n]`) and `[AJL03-E2]` (`#col(H) = n + 1` at `m = 1, n = 0`).
   - `witnessE3_full_rows_and_tight` verifies `[AJL03-E3]` (empty coincidence set at full rank)
     together with exact `(x + y) mod 4` tightness (`#row = 3`, `#col = 4`).
   - `witnessPeriodicMod2_params` and `witnessSubwordCounts_decide` check concrete periodic Hankel
     matrices and binary subword complexity (`N_w(n) ≤ N_w(m)` and `< m` equality) by `decide`.
2. **Anchor Integrations:**
   - Bridges Hankel and symmetric Boolean one-way bounds directly into
     `PNP.Ang87ObservationTableCore` (`distinctRows`), `PNP.DeterministicQueryLiftingCore`
     (`HasCCCost`, `HasRectPartition`), `PNP.GPWQueryToCommClassLiftingCore` (`IsFoolingSet`), and
     `PNP.Cha07NOFRoundEliminationCore` (`OneWayNOFDet 0`).
3. **Master Package (`AJL03HankelSymmetricOneWayPackage`):**
   - Collects all theorems of `AJL03` §§2–4, all inline proofs (`Fact 1`, `Lemma 4`), and all
     mandatory errata repairs (`[AJL03-E1..E3]`) into `ajl03_hankel_symmetric_oneWay_atlas`.
-/

set_option autoImplicit false

namespace PNP.HankelSymmetricOneWayAtlas

open PNP.DeterministicQueryLiftingCore (HasCCCost HasRectPartition)
open PNP.Ang87ObservationTableCore (ObsTable distinctRows)
open PNP.GPWQueryToCommClassLiftingCore (IsFoolingSet)
open PNP.Cha07NOFRoundEliminationCore (MPJInput OneWayNOFDet)
open PNP.HankelDeterministicCCCore (Mat commMat rowEq numRows numCols matToObsTable
  distinctRows_matToObsTable distinctRows_matToObsTable_transpose OneWayAliceProto OneWayBobProto
  HasOneWayAliceSize HasOneWayBobSize oneWayAliceSize oneWayBobSize hasOneWayAliceSize_iff_le
  hasOneWayBobSize_iff_le hasOneWayBobSize_iff_swap fact1_oneWayAliceSize_eq_numRows
  fact1_oneWayBobSize_eq_numCols hasOneWayAliceSize_iff_numRows_le hasOneWayBobSize_iff_numCols_le
  hasOneWayAliceSize_implies_hasCCCost hasOneWayBobSize_implies_hasCCCost
  hasOneWayAliceSize_implies_hasRectPartition isFoolingSet_length_le_numRows_and_numCols
  isFoolingSet_length_le_oneWaySizes OneWayAliceProto.toOneWayNOFDet
  OneWayAliceProto.toOneWayNOFDet_eval oneWayNOFDetToAliceProto oneWayNOFDetToAliceProto_eval)
open PNP.HankelPeriodicExpansionCore (IsHankel hankelFn IsPeriodicOn hankelM0 hankelM1 hankelLam
  lemma1_periodic_iff_rowEq cor1_rowEq_iff_periodic cor2_numRows_le_and_eq_iff
  lemma2_periodic_left_extend lemma3_periodic_right_extend thm1_hankel_periodicity
  ajl03_e1_printed_thm1_counterexample cor3_numRows_eq cor4_numCols_le_numRows
  lemma4_hankel_expansion)
open PNP.HankelDeterministicCCBounds (thm2_numRows_eq_numCols_of_lt ajl03_e2_cor4_boundary_witness
  thm3_numCols_ge_of_full_rows ajl03_e3_full_rows_no_coincidences hankelModMat
  ajl03_mod_tightness_family thm4_hankel_oneWay IsSymmetricTwoParty
  isSymmetricTwoParty_of_perm_invariant symAssocFn cor5_symmetric_bool_oneWay numSubwords
  mem_subwordsOfLen_iff thm5_subword_count)

/-! ## Section 1: Kernel-Checked Witnesses (`AJL03-E1`, `AJL03-E2`, `AJL03-E3`, Periodicity, Subwords) -/

section Witnesses

/-- Concrete `2 × 1` Hankel witness matrix `(0, 0)ᵀ : Mat 1 0 Bool` witnessing both `[AJL03-E1]`
(`λ = 1 ∈ [1..m]`, `λ ∉ [1..n]`) and `[AJL03-E2]` (`#col(H) = 1 = n + 1`). -/
def witnessE1E2Mat : Mat 1 0 Bool :=
  fun _ _ => false

/-- Kernel check for `[AJL03-E1]` on `witnessE1E2Mat`: `#row = 1 < 2`, `m₀ = 0`, `m₁ = 1`, and
`λ = 1 = m > n = 0`. -/
theorem witnessE1_printed_counterexample :
    IsHankel witnessE1E2Mat ∧ numRows witnessE1E2Mat = 1 ∧
      hankelM0 witnessE1E2Mat = 0 ∧ hankelM1 witnessE1E2Mat = 1 ∧
      hankelLam witnessE1E2Mat = 1 :=
  ⟨fun _ _ _ _ _ => rfl, by decide, by decide, by decide, by decide⟩

/-- Kernel check for `[AJL03-E2]` on `witnessE1E2Mat`: `#col = 1 = n + 1` and `#row = #col`. -/
theorem witnessE2_cor4_boundary :
    numCols witnessE1E2Mat = 1 ∧ numRows witnessE1E2Mat = numCols witnessE1E2Mat :=
  ⟨by decide, by decide⟩

/-- Concrete `(x + y) mod 4` Hankel matrix on `[2] × [3]` witnessing full row rank and
non-trivial `Theorem 3` gap (`#row = 3 < #col = 4`). -/
def witnessE3TightMat : Mat 2 3 (Fin 4) :=
  hankelModMat 2 3 4 (by decide)

/-- Kernel check for `[AJL03-E3]` and `ajl03_mod_tightness_family` on `witnessE3TightMat`:
`#row = 3`, `#col = 4`, and no pair `i < j` of rows coincides. -/
theorem witnessE3_full_rows_and_tight :
    IsHankel witnessE3TightMat ∧ numRows witnessE3TightMat = 3 ∧
      numCols witnessE3TightMat = 4 ∧
      (∀ i j : Fin 3, i.val < j.val → ¬ rowEq witnessE3TightMat i j) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact (ajl03_mod_tightness_family (m := 2) (n := 3) (r := 4)
      (by decide) (by decide) (by decide)).1
  · exact (ajl03_mod_tightness_family (m := 2) (n := 3) (r := 4)
      (by decide) (by decide) (by decide)).2.1
  · exact (ajl03_mod_tightness_family (m := 2) (n := 3) (r := 4)
      (by decide) (by decide) (by decide)).2.2
  · exact ajl03_e3_full_rows_no_coincidences
      (ajl03_mod_tightness_family (m := 2) (n := 3) (r := 4)
        (by decide) (by decide) (by decide)).2.1

/-- Concrete `4 × 5` periodic Hankel witness over `Fin 2` (`(i + j) mod 2`), exercising
`Theorem 1` and `Corollary 3` with `m = 3, n = 4, m₀ = 0, m₁ = 3, λ = 2`. -/
def witnessPeriodicMod2 : Mat 3 4 (Fin 2) :=
  fun i j => ⟨(i.val + j.val) % 2, Nat.mod_lt _ (by decide)⟩

/-- Kernel verification of `Theorem 1` and `Corollary 3` parameters on `witnessPeriodicMod2`. -/
theorem witnessPeriodicMod2_params :
    IsHankel witnessPeriodicMod2 ∧ numRows witnessPeriodicMod2 = 2 ∧
      numCols witnessPeriodicMod2 = 2 ∧ hankelM0 witnessPeriodicMod2 = 0 ∧
      hankelM1 witnessPeriodicMod2 = 3 ∧ hankelLam witnessPeriodicMod2 = 2 := by
  refine ⟨fun i₁ i₂ j₁ j₂ h => ?_, by decide, by decide, by decide, by decide, by decide⟩
  simp only [witnessPeriodicMod2, h]

/-- Periodic binary word `[false, true, false, true]` of length `4` (`m = 2, n = 3`). -/
def witnessSubwordPeriodic : List Bool :=
  [false, true, false, true]

/-- Aperiodic binary word `[false, true, true, false]` of length `4` (`m = 2, n = 3`). -/
def witnessSubwordNonPeriodic : List Bool :=
  [false, true, true, false]

/-- Kernel-checked `Theorem 5` concrete binary subword counts covering equality (`2 = 2`),
strict `<` inequality (`2 < 3` when `N_w(n) = m`), and `< m` equality (`1 = 1`). -/
theorem witnessSubwordCounts_decide :
    numSubwords witnessSubwordPeriodic 3 = 2 ∧
      numSubwords witnessSubwordPeriodic 2 = 2 ∧
      numSubwords witnessSubwordNonPeriodic 3 = 2 ∧
      numSubwords witnessSubwordNonPeriodic 2 = 3 ∧
      numSubwords [false, false, false, false, false] 4 = 1 ∧
      numSubwords [false, false, false, false, false] 2 = 1 :=
  ⟨by decide, by decide, by decide, by decide, by decide, by decide⟩

end Witnesses

/-! ## Section 2: Specialized Anchor Bridges for Hankel & Symmetric One-Way Bounds -/

section AnchorBridges

/-- Anchor specialization to `Ang87ObservationTableCore.distinctRows`: for `m ≤ n` and
Hankel Boolean `f : Fin (m + 1) → Fin (n + 1) → Bool`, the observation-table row count
`distinctRows (matToObsTable (commMat f))` is bounded by `distinctRows (matToObsTable (commMat f).transpose)`,
with equality whenever it is strictly below `m + 1`. -/
theorem hankel_obsTable_sizes {m n : Nat} (hm : m ≤ n)
    {f : Fin (m + 1) → Fin (n + 1) → Bool} (hH : IsHankel (commMat f)) :
    distinctRows (matToObsTable (commMat f)) ≤
        distinctRows (matToObsTable (commMat f).transpose) ∧
      (distinctRows (matToObsTable (commMat f)) < m + 1 →
        distinctRows (matToObsTable (commMat f)) =
          distinctRows (matToObsTable (commMat f).transpose)) := by
  have hrow : distinctRows (matToObsTable (commMat f)) = oneWayAliceSize f := by
    rw [distinctRows_matToObsTable, fact1_oneWayAliceSize_eq_numRows]
  have hcol : distinctRows (matToObsTable (commMat f).transpose) = oneWayBobSize f := by
    rw [distinctRows_matToObsTable_transpose, fact1_oneWayBobSize_eq_numCols]
  rw [hrow, hcol]
  have hthm := thm4_hankel_oneWay hm hH
  exact ⟨hthm.1, fun hlt => (hthm.2.2 hlt).1⟩

/-- Anchor specialization to `DeterministicQueryLiftingCore` (`HasCCCost`, `HasRectPartition`):
for `m ≤ n` and Hankel `f : Fin (m + 1) → Fin (n + 1) → Bool`:
(a) every `B → A` bound `HasOneWayBobSize f S` induces `HasCCCost f (Nat.clog 2 S + 1)`,
    `HasOneWayAliceSize f S`, and `HasRectPartition f (2 * S)`;
(b) if `oneWayAliceSize f < m + 1`, every `HasOneWayAliceSize f S` transfers to `B → A`, yielding
    `HasCCCost (fun y x => f x y) (Nat.clog 2 S + 1)` and `HasRectPartition (fun y x => f x y) (2 * S)`. -/
theorem hankel_ccCost_and_rectPartition {m n : Nat} (hm : m ≤ n)
    {f : Fin (m + 1) → Fin (n + 1) → Bool} (hH : IsHankel (commMat f)) :
    (∀ S : Nat, HasOneWayBobSize f S →
      HasCCCost f (Nat.clog 2 S + 1) ∧ HasOneWayAliceSize f S ∧ HasRectPartition f (2 * S)) ∧
    (oneWayAliceSize f < m + 1 → ∀ S : Nat, HasOneWayAliceSize f S →
      HasCCCost (fun y x => f x y) (Nat.clog 2 S + 1) ∧
        HasRectPartition (fun y x => f x y) (2 * S)) := by
  have hthm := thm4_hankel_oneWay hm hH
  constructor
  · intro S hB
    have hBS : oneWayBobSize f ≤ S := (hasOneWayBobSize_iff_le f S).mp hB
    have hAS : oneWayAliceSize f ≤ S := Nat.le_trans hthm.1 hBS
    have hA : HasOneWayAliceSize f S := (hasOneWayAliceSize_iff_le f S).mpr hAS
    exact ⟨hasOneWayAliceSize_implies_hasCCCost hA, hA,
      hasOneWayAliceSize_implies_hasRectPartition hA⟩
  · intro hlt S hA
    have hAS : oneWayAliceSize f ≤ S := (hasOneWayAliceSize_iff_le f S).mp hA
    have hBS : oneWayBobSize f ≤ S := by
      rw [← (hthm.2.2 hlt).1]
      exact hAS
    have hB : HasOneWayBobSize f S := (hasOneWayBobSize_iff_le f S).mpr hBS
    have hA' : HasOneWayAliceSize (fun y x => f x y) S :=
      (hasOneWayBobSize_iff_swap f S).mp hB
    exact ⟨hasOneWayAliceSize_implies_hasCCCost hA',
      hasOneWayAliceSize_implies_hasRectPartition hA'⟩

/-- Anchor specialization of `Corollary 5` to `HasCCCost` and `HasRectPartition`: for `m ≤ n`
and any symmetric Boolean function `F : (Fin m → Bool) → (Fin n → Bool) → Bool`:
(a) `HasOneWayBobSize F S` yields `HasOneWayAliceSize F S`, `HasCCCost F (Nat.clog 2 S + 1)`, and
    `HasRectPartition F (2 * S)`;
(b) if `oneWayAliceSize F < m + 1`, `HasOneWayAliceSize F S` yields
    `HasCCCost (fun y x => F x y) (Nat.clog 2 S + 1)` and `HasRectPartition (fun y x => F x y) (2 * S)`. -/
theorem symBool_ccCost_and_rectPartition {m n : Nat} (hm : m ≤ n)
    {F : (Fin m → Bool) → (Fin n → Bool) → Bool} (hF : IsSymmetricTwoParty F) :
    (∀ S : Nat, HasOneWayBobSize F S →
      HasCCCost F (Nat.clog 2 S + 1) ∧ HasOneWayAliceSize F S ∧ HasRectPartition F (2 * S)) ∧
    (oneWayAliceSize F < m + 1 → ∀ S : Nat, HasOneWayAliceSize F S →
      HasCCCost (fun y x => F x y) (Nat.clog 2 S + 1) ∧
        HasRectPartition (fun y x => F x y) (2 * S)) := by
  have hcor := cor5_symmetric_bool_oneWay hm hF
  constructor
  · intro S hB
    have hBS : oneWayBobSize F ≤ S := (hasOneWayBobSize_iff_le F S).mp hB
    have hAS : oneWayAliceSize F ≤ S := Nat.le_trans hcor.1 hBS
    have hA : HasOneWayAliceSize F S := (hasOneWayAliceSize_iff_le F S).mpr hAS
    exact ⟨hasOneWayAliceSize_implies_hasCCCost hA, hA,
      hasOneWayAliceSize_implies_hasRectPartition hA⟩
  · intro hlt S hA
    have hAS : oneWayAliceSize F ≤ S := (hasOneWayAliceSize_iff_le F S).mp hA
    have hBS : oneWayBobSize F ≤ S := by
      rw [← (hcor.2.2 hlt).1]
      exact hAS
    have hB : HasOneWayBobSize F S := (hasOneWayBobSize_iff_le F S).mpr hBS
    have hA' : HasOneWayAliceSize (fun y x => F x y) S :=
      (hasOneWayBobSize_iff_swap F S).mp hB
    exact ⟨hasOneWayAliceSize_implies_hasCCCost hA',
      hasOneWayAliceSize_implies_hasRectPartition hA'⟩

/-- Anchor specialization to `GPWQueryToCommClassLiftingCore.IsFoolingSet`: for `m ≤ n` and
Hankel Boolean `f : Fin (m + 1) → Fin (n + 1) → Bool`, any `b`-fooling set `S` satisfies
`S.length ≤ oneWayAliceSize f ≤ oneWayBobSize f` and `S.length ≤ distinctRows (matToObsTable (commMat f))`. -/
theorem hankel_foolingSet_tight_bound {m n : Nat} (hm : m ≤ n)
    {f : Fin (m + 1) → Fin (n + 1) → Bool} (hH : IsHankel (commMat f)) {b : Bool}
    {S : List (Fin (m + 1) × Fin (n + 1))} (hS : IsFoolingSet f b S) :
    S.length ≤ oneWayAliceSize f ∧ oneWayAliceSize f ≤ oneWayBobSize f ∧
      S.length ≤ distinctRows (matToObsTable (commMat f)) := by
  have hfool := isFoolingSet_length_le_oneWaySizes hS
  have hthm := thm4_hankel_oneWay hm hH
  have hobs : distinctRows (matToObsTable (commMat f)) = oneWayAliceSize f := by
    rw [distinctRows_matToObsTable, fact1_oneWayAliceSize_eq_numRows]
  refine ⟨hfool.1, hthm.1, ?_⟩
  rw [hobs]
  exact hfool.1

/-- Anchor specialization to `Cha07NOFRoundEliminationCore.OneWayNOFDet`: every two-party
deterministic one-way NOF protocol `OneWayNOFDet 0 n Alph sig` induces an exact-evaluating
`OneWayAliceProto (Fin n → Alph) (Fin n) Alph` of size `2 ^ P.cost`, and conversely every
`OneWayAliceProto` of capacity `≤ 2 ^ c` compiles to `OneWayNOFDet 0 n Alph (fun _ => c)`. -/
theorem oneWayNOF_twoParty_exact_roundtrip :
    (∀ {n c : Nat} {Alph : Type} (P : OneWayAliceProto (Fin n → Alph) (Fin n) Alph)
        (hcap : P.msgCap ≤ 2 ^ c) (x : MPJInput 0 n Alph),
      (P.toOneWayNOFDet hcap).eval x = P.eval x.2.2 x.1) ∧
    (∀ {n : Nat} {Alph : Type} {sig : Fin 1 → Nat} (hn : 0 < n) (a₀ : Alph)
        (P : OneWayNOFDet 0 n Alph sig) (x : MPJInput 0 n Alph),
      (oneWayNOFDetToAliceProto hn a₀ P).eval x.2.2 x.1 = P.eval x) :=
  ⟨fun P hcap x => P.toOneWayNOFDet_eval hcap x,
   fun hn a₀ P x => oneWayNOFDetToAliceProto_eval hn a₀ P x⟩

end AnchorBridges

/-! ## Section 3: Master `AJL03` §§2–4 Formalization Package & Atlas Theorem -/

/-- Complete formalization package covering §§2–4 of `AJL03`, all inline proofs (`Fact 1`, `Lemma 4`),
all Cold-P2 errata repairs (`[AJL03-E1]`, `[AJL03-E2]`, `[AJL03-E3]`), concrete kernel-checked
witnesses, and integrations with all four `PNP` anchor modules. -/
structure AJL03HankelSymmetricOneWayPackage : Prop where
  -- 1. Inline Fact 1 exact matrix-rank characterization of one-way communication size
  fact1_alice_bob_eq :
    (∀ {m n : Nat} {Alph : Type} [DecidableEq Alph] (f : Fin (m + 1) → Fin (n + 1) → Alph),
      oneWayAliceSize f = numRows (commMat f)) ∧
    (∀ {m n : Nat} {Alph : Type} [DecidableEq Alph] (f : Fin (m + 1) → Fin (n + 1) → Alph),
      oneWayBobSize f = numCols (commMat f))
  -- 2. Ang87 observation-table exact row-count bridge
  obs_table_anchor :
    (∀ {m n : Nat} (M : Mat m n Bool),
      distinctRows (matToObsTable M) = numRows M) ∧
    (∀ {m n : Nat} (M : Mat m n Bool),
      distinctRows (matToObsTable M.transpose) = numCols M)
  -- 3. DeterministicQueryLiftingCore DetCommProtocol / HasCCCost / MonoRectPartition bridge
  comm_rect_anchor :
    (∀ {X Y : Type} {f : X → Y → Bool} {S : Nat},
      HasOneWayAliceSize f S → HasCCCost f (Nat.clog 2 S + 1)) ∧
    (∀ {X Y : Type} {f : X → Y → Bool} {S : Nat},
      HasOneWayBobSize f S → HasCCCost f (Nat.clog 2 S + 1)) ∧
    (∀ {X Y : Type} {f : X → Y → Bool} {S : Nat},
      HasOneWayAliceSize f S → HasRectPartition f (2 * S))
  -- 4. GPW fooling-set lower-bound bridge
  fooling_set_anchor :
    ∀ {m n : Nat} {f : Fin (m + 1) → Fin (n + 1) → Bool} {b : Bool}
      {S : List (Fin (m + 1) × Fin (n + 1))},
      IsFoolingSet f b S → S.length ≤ oneWayAliceSize f ∧ S.length ≤ oneWayBobSize f
  -- 5. Cha07 two-party OneWayNOFDet 0 exact round-trip correspondence
  nof_oneWay_anchor :
    (∀ {n c : Nat} {Alph : Type} (P : OneWayAliceProto (Fin n → Alph) (Fin n) Alph)
        (hcap : P.msgCap ≤ 2 ^ c) (x : MPJInput 0 n Alph),
      (P.toOneWayNOFDet hcap).eval x = P.eval x.2.2 x.1) ∧
    (∀ {n : Nat} {Alph : Type} {sig : Fin 1 → Nat} (hn : 0 < n) (a₀ : Alph)
        (P : OneWayNOFDet 0 n Alph sig) (x : MPJInput 0 n Alph),
      (oneWayNOFDetToAliceProto hn a₀ P).eval x.2.2 x.1 = P.eval x)
  -- 6. Lemma 1, Corollary 1, Corollary 2, Lemma 2, and Lemma 3 periodicity building blocks
  periodicity_lemmas :
    (∀ {m n : Nat} {Alph : Type} {H : Mat m n Alph} {m0 m1 lam : Nat},
      IsHankel H → m1 ≤ m → m0 < m1 → 1 ≤ lam → lam ≤ m1 - m0 →
      (IsPeriodicOn (hankelFn H) lam m0 (m1 + n) ↔
        ∀ x k : Nat, m0 ≤ x → x + k * lam ≤ m1 →
          ∀ (h1 : x < m + 1) (h2 : x + k * lam < m + 1), rowEq H ⟨x, h1⟩ ⟨x + k * lam, h2⟩)) ∧
    (∀ {m n : Nat} {Alph : Type} {H : Mat m n Alph} {i j : Fin (m + 1)},
      IsHankel H → i.val < j.val →
      (rowEq H i j ↔ IsPeriodicOn (hankelFn H) (j.val - i.val) i.val (j.val + n)))
  -- 7. Theorem 1 (with [AJL03-E1] repair lambda in [1..m]) and counterexample witness
  thm1_periodicity_e1 :
    (∀ {m n : Nat} {Alph : Type} [DecidableEq Alph] {H : Mat m n Alph},
      m ≤ n + 1 → IsHankel H → numRows H < m + 1 →
      let m0 := hankelM0 H;
      let m1 := hankelM1 H;
      let lam := hankelLam H;
      1 ≤ lam ∧ lam ≤ m ∧ m0 ≤ m ∧ m1 ≤ m ∧ m0 < m1 ∧ lam ≤ m1 - m0 ∧
        IsPeriodicOn (hankelFn H) lam m0 (m1 + n) ∧
        ∀ i j : Fin (m + 1), i.val < j.val → rowEq H i j →
          m0 ≤ i.val ∧ j.val ≤ m1 ∧ lam ∣ (j.val - i.val)) ∧
    (let H : Mat 1 0 Bool := fun _ _ => false;
      1 ≤ 0 + 1 ∧ IsHankel H ∧ numRows H < 1 + 1 ∧
        hankelLam H = 1 ∧ ¬ (hankelLam H ≤ 0) ∧ hankelLam H ≤ 1)
  -- 8. Corollaries 3 and 4
  cor3_cor4_bounds :
    (∀ {m n : Nat} {Alph : Type} [DecidableEq Alph] {H : Mat m n Alph},
      m ≤ n + 1 → IsHankel H → numRows H < m + 1 →
      numRows H = hankelM0 H + hankelLam H + (m - hankelM1 H)) ∧
    (∀ {m n : Nat} {Alph : Type} [DecidableEq Alph] {H : Mat m n Alph},
      m ≤ n + 1 → IsHankel H → numRows H < m + 1 → numCols H ≤ numRows H)
  -- 9. Inline Lemma 4 Hankel row-expansion construction
  lemma4_expansion :
    ∀ {m n : Nat} {Alph : Type} [DecidableEq Alph] {H : Mat m n Alph},
      IsHankel H → numRows H < m + 1 →
      ∃ (m' : Nat) (Htilde : Mat m' n Alph),
        n ≤ m' ∧ IsHankel Htilde ∧ numRows Htilde = numRows H ∧ numCols Htilde = numCols H
  -- 10. Theorem 2 (with [AJL03-E2] explicit #col(H) = n + 1 branch and boundary witness)
  thm2_equality_e2 :
    (∀ {m n : Nat} {Alph : Type} [DecidableEq Alph] {H : Mat m n Alph},
      m ≤ n + 1 → IsHankel H → numRows H < m + 1 → numRows H = numCols H) ∧
    (let H : Mat 1 0 Bool := fun _ _ => false;
      1 ≤ 0 + 1 ∧ IsHankel H ∧ numRows H < 1 + 1 ∧ numCols H = 0 + 1 ∧
        ¬ (numCols H < 0 + 1) ∧
        (∀ (m' : Nat) (Htilde : Mat m' 0 Bool),
          numCols Htilde = numCols H → ¬ (numRows Htilde.transpose < 0 + 1)) ∧
        numRows H = numCols H)
  -- 11. Theorem 3 (with [AJL03-E3] Case 2b direct periodicity contradiction and guard witness)
  thm3_full_rows_e3 :
    (∀ {m n : Nat} {Alph : Type} [DecidableEq Alph] {H : Mat m n Alph},
      m ≤ n → IsHankel H → numRows H = m + 1 → m + 1 ≤ numCols H) ∧
    (∀ {m n : Nat} {Alph : Type} [DecidableEq Alph] {H : Mat m n Alph},
      numRows H = m + 1 → ∀ i j : Fin (m + 1), i.val < j.val → ¬ rowEq H i j)
  -- 12. Exact (x + y) mod r tightness family
  mod_tightness_family :
    ∀ {m n r : Nat} (_hm : m ≤ n) (hr1 : m + 1 ≤ r), r ≤ n + 1 →
      let H := hankelModMat m n r (by omega);
      IsHankel H ∧ numRows H = m + 1 ∧ numCols H = r
  -- 13. Theorem 4 one-way complexity inequality and equality for Hankel matrices
  thm4_oneWay_hankel :
    ∀ {m n : Nat} {Alph : Type} [DecidableEq Alph]
      {f : Fin (m + 1) → Fin (n + 1) → Alph},
      m ≤ n → IsHankel (commMat f) →
      oneWayAliceSize f ≤ oneWayBobSize f ∧
        Nat.clog 2 (oneWayAliceSize f) ≤ Nat.clog 2 (oneWayBobSize f) ∧
        (oneWayAliceSize f < m + 1 →
          oneWayAliceSize f = oneWayBobSize f ∧
          Nat.clog 2 (oneWayAliceSize f) = Nat.clog 2 (oneWayBobSize f))
  -- 14. Corollary 5 for symmetric Boolean functions (and permutation-invariance criterion)
  cor5_symmetric_bool :
    (∀ {m n : Nat} {F : (Fin m → Bool) → (Fin n → Bool) → Bool},
      m ≤ n → IsSymmetricTwoParty F →
      oneWayAliceSize F ≤ oneWayBobSize F ∧
        Nat.clog 2 (oneWayAliceSize F) ≤ Nat.clog 2 (oneWayBobSize F) ∧
        (oneWayAliceSize F < m + 1 →
          oneWayAliceSize F = oneWayBobSize F ∧
          Nat.clog 2 (oneWayAliceSize F) = Nat.clog 2 (oneWayBobSize F))) ∧
    (∀ {m n : Nat} (G : (Fin (m + n) → Bool) → Bool),
      (∀ (σ : Equiv.Perm (Fin (m + n))) (z : Fin (m + n) → Bool), G (z ∘ σ) = G z) →
      IsSymmetricTwoParty (fun x y => G (Fin.append x y)))
  -- 15. Theorem 5 subword-count complexity
  thm5_subword_complexity :
    ∀ {Alph : Type} [DecidableEq Alph] (w : List Alph) (m : Nat),
      m ≤ (w.length + 1) / 2 →
      let n := w.length - m + 1;
      numSubwords w n ≤ m ∧ numSubwords w n ≤ numSubwords w m ∧
        (numSubwords w n < m → numSubwords w n = numSubwords w m)
  -- 16. Kernel-checked concrete witness bundle
  kernel_witnesses :
    (IsHankel witnessPeriodicMod2 ∧ numRows witnessPeriodicMod2 = 2 ∧
      numCols witnessPeriodicMod2 = 2 ∧ hankelM0 witnessPeriodicMod2 = 0 ∧
      hankelM1 witnessPeriodicMod2 = 3 ∧ hankelLam witnessPeriodicMod2 = 2) ∧
    (numSubwords witnessSubwordPeriodic 3 = 2 ∧
      numSubwords witnessSubwordPeriodic 2 = 2 ∧
      numSubwords witnessSubwordNonPeriodic 3 = 2 ∧
      numSubwords witnessSubwordNonPeriodic 2 = 3 ∧
      numSubwords [false, false, false, false, false] 4 = 1 ∧
      numSubwords [false, false, false, false, false] 2 = 1)

/-- Master theorem witnessing `AJL03HankelSymmetricOneWayPackage` without sorries or custom axioms. -/
theorem ajl03_hankel_symmetric_oneWay_atlas : AJL03HankelSymmetricOneWayPackage where
  fact1_alice_bob_eq :=
    ⟨fun f => fact1_oneWayAliceSize_eq_numRows f,
     fun f => fact1_oneWayBobSize_eq_numCols f⟩
  obs_table_anchor :=
    ⟨fun M => distinctRows_matToObsTable M,
     fun M => distinctRows_matToObsTable_transpose M⟩
  comm_rect_anchor :=
    ⟨fun h => hasOneWayAliceSize_implies_hasCCCost h,
     fun h => hasOneWayBobSize_implies_hasCCCost h,
     fun h => hasOneWayAliceSize_implies_hasRectPartition h⟩
  fooling_set_anchor := fun hS => isFoolingSet_length_le_oneWaySizes hS
  nof_oneWay_anchor := oneWayNOF_twoParty_exact_roundtrip
  periodicity_lemmas :=
    ⟨fun hH hm1 hm01 hlam1 hlam2 => by
      rw [lemma1_periodic_iff_rowEq hH hm1 hm01 hlam1 hlam2]
      exact ⟨fun h x k hx hxk _ _ => h x k hx hxk,
        fun h x k hx hxk => h x k hx hxk (by omega) (by omega)⟩,
     fun hH hij => cor1_rowEq_iff_periodic hH hij⟩
  thm1_periodicity_e1 :=
    ⟨fun hm hH hrow => thm1_hankel_periodicity hm hH hrow,
     ajl03_e1_printed_thm1_counterexample⟩
  cor3_cor4_bounds :=
    ⟨fun hm hH hrow => cor3_numRows_eq hm hH hrow,
     fun hm hH hrow => cor4_numCols_le_numRows hm hH hrow⟩
  lemma4_expansion := fun hH hrow => lemma4_hankel_expansion hH hrow
  thm2_equality_e2 :=
    ⟨fun hm hH hrow => thm2_numRows_eq_numCols_of_lt hm hH hrow,
     ajl03_e2_cor4_boundary_witness⟩
  thm3_full_rows_e3 :=
    ⟨fun hm hH hrow => thm3_numCols_ge_of_full_rows hm hH hrow,
     fun hrow => ajl03_e3_full_rows_no_coincidences hrow⟩
  mod_tightness_family := fun hm hr1 hr2 => ajl03_mod_tightness_family hm hr1 hr2
  thm4_oneWay_hankel := fun hm hH => thm4_hankel_oneWay hm hH
  cor5_symmetric_bool :=
    ⟨fun hm hF => cor5_symmetric_bool_oneWay hm hF,
     fun G hperm => isSymmetricTwoParty_of_perm_invariant G hperm⟩
  thm5_subword_complexity := fun w m hm => thm5_subword_count w m hm
  kernel_witnesses := ⟨witnessPeriodicMod2_params, witnessSubwordCounts_decide⟩

end PNP.HankelSymmetricOneWayAtlas
