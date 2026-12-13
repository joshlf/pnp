/-
Copyright (c) 2026 Josh Liebow-Feeser.
Released under Apache 2.0 or MIT license; see LICENSE-APACHE / LICENSE-MIT.
-/
import PNP.Egidy23BHPrelimCore
import PNP.Egidy23DPCoDPUpwardTheorem
import PNP.BF99TwoQBoundedQueryOracleCore
import PNP.FiniteDomainIncompletenessConjecturesCore

/-!
# Section 5 Boolean Hierarchy Upward Translation and Concrete `SAT`/`UNSAT` Equivalence (`Egidy23`)

Formalizes Section 5 upward translation across all levels `BH_k(𝒞)` and `coBH_k(𝒞)` and the
universal and concrete `SAT`/`coSAT` Corollary 41 of Egidy, Glaßer, and Herold (*Upward
Translation of Optimal and P-Optimal Proof Systems in the Boolean Hierarchy over NP*, MFCS 2023,
`arXiv:2304.14702`, `doi:10.4230/LIPIcs.MFCS.2023.44`) without oracle constructions or black boxes:

1. Universal Hausdorff Boolean Hierarchy `BH_over 𝒞 k` and co-hierarchy `CoBH_over 𝒞 k`,
   Wagner's inclusion `BH_k(𝒞) ⊆ coBH_{k+1}(𝒞)` (`bh_over_subset_coBH_succ`), and the Section 5
   distributive identity `coDP(𝒞) ∧ coBH_k(𝒞) ⊇ coBH_{k+1}(𝒞)`
   (`coDP_and_coBH_superset_coBH_succ`).
2. `universal_bh_upward_equiv`: six-way equivalence across `𝒞 ∪ co𝒞`, `(𝒞, co𝒞)`, `DP(𝒞)`,
   `coDP(𝒞)`, `∀ k, coBH_k(𝒞)`, and `∀ k, BH_k(𝒞)`, given standard polynomial-time closure of `𝒞`
   and `DP(𝒞) → coDP(𝒞)` upward transfer.
3. `universal_cor41`: equivalence between `HasPOptimalPS (markedJoin K₁ K₂)` for complete
   languages `(K₁, K₂)` of `(𝒞, co𝒞)` and `p`-optimal proof systems across all Boolean Hierarchy
   levels.
4. Concrete instantiation at `𝒞 = InBM_SigmaP 1` (`NP`) via `cor26_DP_iff_coDP_pOptimal`, bridging
   `HasPOptimalPS` with `ExistsPOptimalSAT`, `ExistsPOptimal`, `ProofSystemsWithAdvice.InBM_BHLevel`,
   and `BF99.InBH` (`cor41_sat_coSat_iff_BH`, `cor41_iff_all_repo_bh_levels`).
-/

namespace PNP.Egidy23BHCollapseAndConSatTheorem

open PNP.Egidy23BHPrelimCore hiding Word
open PNP.Egidy23DPCoDPUpwardTheorem hiding Word
open PNP.OptimalProofSystems
open PNP.HeytingFPBinaryBridge
open PNP.HeytingRefutationLattice hiding Word
open PNP.SATCertificate hiding Word
open PNP.FiniteSearch (Formula)
open PNP.FK96InstanceAndKolmogorovModelCore hiding Word
open PNP.BKM09AdviceAndSparseOracleProofCore hiding Word
open PNP.BKM09OptimalAdviceAndNICCharTheorem hiding Word
open PNP.SecondOrderBoundedArith (InBM_P)
open PNP.SecondOrderPHHierarchy
  (InBM_SigmaP InBM_PiP InBM_Alt altQuantSat inBM_P_to_alt inBM_P_iff_corePolyTimeFn
   inBM_Alt_and inBM_Alt_or inBM_Alt_precomp_core
   inBM_SigmaP_compl_iff_inBM_PiP inBM_PiP_compl_iff_inBM_SigmaP core_lenLe)
open PNP.UniversalMachineNKt (InBM_NP inBM_NP_iff_satCertificate_inNP)
open PNP.PolyTimeTransducerBridge
  (corePolyTimeFn_iff_polyTimeBlockMap inBM_NP_cookLevin_reduction)
open PNP.FiniteDomainIncompletenessConjecturesCore
  (PSimulatesFor IsPOptimalFor ExistsPOptimal ExistsPOptimalSAT
   isPOptimalFor_iff_isPOptimal)

/-- Binary word (`List Bool`) used uniformly throughout. -/
abbrev Word := List Bool

section BooleanHierarchyCore

/-- Hausdorff Boolean Hierarchy `BH_k(𝒞)` parameterized over an arbitrary base class `𝒞`:
`BH_0(𝒞) = {∅}`, `BH_{k+1}(𝒞) = BH_k(𝒞) ∪ 𝒞` for even `k`, and `BH_k(𝒞) \ 𝒞` for odd `k`. -/
def BH_over (𝒞 : (Word → Bool) → Prop) : Nat → (Word → Bool) → Prop
  | 0, L => ∀ x, L x = false
  | k + 1, L =>
      if k % 2 = 0 then
        ∃ B A : Word → Bool, BH_over 𝒞 k B ∧ 𝒞 A ∧ ∀ x, L x = (B x || A x)
      else
        ∃ B A : Word → Bool, BH_over 𝒞 k B ∧ 𝒞 A ∧ ∀ x, L x = (B x && !A x)

/-- Co-Boolean Hierarchy `coBH_k(𝒞) = { L | !L ∈ BH_k(𝒞) }`. -/
def CoBH_over (𝒞 : (Word → Bool) → Prop) (k : Nat) (L : Word → Bool) : Prop :=
  BH_over 𝒞 k (fun x => !L x)

/-- Second Hausdorff level `DP(𝒞) = BH_2(𝒞)`. -/
abbrev DP_over (𝒞 : (Word → Bool) → Prop) (L : Word → Bool) : Prop :=
  BH_over 𝒞 2 L

/-- Complement of the second Hausdorff level `coDP(𝒞) = coBH_2(𝒞)`. -/
abbrev CoDP_over (𝒞 : (Word → Bool) → Prop) (L : Word → Bool) : Prop :=
  CoBH_over 𝒞 2 L

/-- `BH_over 𝒞 k` is invariant under extensional equality on `Word → Bool`. -/
theorem bh_over_congr {𝒞 : (Word → Bool) → Prop}
    {k : Nat} {L₁ L₂ : Word → Bool} (h1 : BH_over 𝒞 k L₁) (heq : ∀ x, L₁ x = L₂ x) :
    BH_over 𝒞 k L₂ := by
  cases k with
  | zero =>
      intro x
      rw [← heq x]
      exact h1 x
  | succ k =>
      dsimp only [BH_over] at h1 ⊢
      split_ifs at h1 ⊢ with hm
      · rcases h1 with ⟨B, A, hB, hA, hspec⟩
        exact ⟨B, A, hB, hA, fun x => (heq x).symm.trans (hspec x)⟩
      · rcases h1 with ⟨B, A, hB, hA, hspec⟩
        exact ⟨B, A, hB, hA, fun x => (heq x).symm.trans (hspec x)⟩

/-- `CoBH_over 𝒞 k` is invariant under extensional equality on `Word → Bool`. -/
theorem coBH_over_congr {𝒞 : (Word → Bool) → Prop}
    {k : Nat} {L₁ L₂ : Word → Bool} (h1 : CoBH_over 𝒞 k L₁) (heq : ∀ x, L₁ x = L₂ x) :
    CoBH_over 𝒞 k L₂ :=
  bh_over_congr h1 fun x => congrArg (fun b => !b) (heq x)

/-- First level `BH_1(𝒞)` coincides with `𝒞` whenever `𝒞` is closed under extensional equality. -/
theorem bh_over_one_iff {𝒞 : (Word → Bool) → Prop}
    (hext : ∀ {A B : Word → Bool}, (∀ x, A x = B x) → 𝒞 A → 𝒞 B) (L : Word → Bool) :
    BH_over 𝒞 1 L ↔ 𝒞 L := by
  constructor
  · rintro ⟨B, A, hB, hA, hspec⟩
    exact hext (fun x => by rw [hspec x, hB x, Bool.false_or]) hA
  · intro hL
    exact ⟨fun _ => false, L, fun _ => rfl, hL, fun x => by simp⟩

/-- First co-level `coBH_1(𝒞)` coincides with `co𝒞` when `𝒞` is extensional. -/
theorem coBH_over_one_iff {𝒞 : (Word → Bool) → Prop}
    (hext : ∀ {A B : Word → Bool}, (∀ x, A x = B x) → 𝒞 A → 𝒞 B) (L : Word → Bool) :
    CoBH_over 𝒞 1 L ↔ 𝒞 (fun x => !L x) :=
  bh_over_one_iff hext (fun x => !L x)

/-- Characterization of `DP_over 𝒞` as `A ∧ ¬B` for `A, B ∈ 𝒞` when `𝒞` is extensional. -/
theorem dp_over_iff {𝒞 : (Word → Bool) → Prop}
    (hext : ∀ {A B : Word → Bool}, (∀ x, A x = B x) → 𝒞 A → 𝒞 B) (L : Word → Bool) :
    DP_over 𝒞 L ↔ ∃ A B : Word → Bool, 𝒞 A ∧ 𝒞 B ∧ ∀ x, L x = (A x && !B x) := by
  constructor
  · rintro ⟨B₀, A₀, hB₀, hA₀, hspec⟩
    exact ⟨B₀, A₀, (bh_over_one_iff hext B₀).mp hB₀, hA₀, hspec⟩
  · rintro ⟨A, B, hA, hB, hspec⟩
    exact ⟨A, B, (bh_over_one_iff hext A).mpr hA, hB, hspec⟩

/-- Characterization of `CoDP_over 𝒞` as `¬A ∨ B` for `A, B ∈ 𝒞` when `𝒞` is extensional. -/
theorem coDP_over_iff {𝒞 : (Word → Bool) → Prop}
    (hext : ∀ {A B : Word → Bool}, (∀ x, A x = B x) → 𝒞 A → 𝒞 B) (L : Word → Bool) :
    CoDP_over 𝒞 L ↔ ∃ A B : Word → Bool, 𝒞 A ∧ 𝒞 B ∧ ∀ x, L x = (!A x || B x) := by
  constructor
  · intro h
    rcases (dp_over_iff hext _).mp h with ⟨A, B, hA, hB, hspec⟩
    refine ⟨A, B, hA, hB, fun x => ?_⟩
    have hx := congrArg (fun b => !b) (hspec x)
    simpa [Bool.not_and, Bool.not_not] using hx
  · rintro ⟨A, B, hA, hB, hspec⟩
    refine (dp_over_iff hext _).mpr ⟨A, B, hA, hB, fun x => ?_⟩
    rw [hspec x]
    simp [Bool.not_or, Bool.not_not]

private theorem bh_over_succ (𝒞 : (Word → Bool) → Prop) (k : Nat) (L : Word → Bool) :
    BH_over 𝒞 (k + 1) L =
      if k % 2 = 0 then
        ∃ B A : Word → Bool, BH_over 𝒞 k B ∧ 𝒞 A ∧ ∀ x, L x = (B x || A x)
      else
        ∃ B A : Word → Bool, BH_over 𝒞 k B ∧ 𝒞 A ∧ ∀ x, L x = (B x && !A x) :=
  rfl

/-- Monotonicity `BH_k(𝒞) ⊆ BH_{k+1}(𝒞)` whenever `∅ ∈ 𝒞`. -/
theorem bh_over_mono_succ {𝒞 : (Word → Bool) → Prop} (hFalse : 𝒞 (fun _ => false))
    {k : Nat} {L : Word → Bool} (hL : BH_over 𝒞 k L) : BH_over 𝒞 (k + 1) L := by
  rw [bh_over_succ]
  split_ifs with hm
  · exact ⟨L, fun _ => false, hL, hFalse, fun x => by simp⟩
  · exact ⟨L, fun _ => false, hL, hFalse, fun x => by simp⟩

/-- Monotonicity `coBH_k(𝒞) ⊆ coBH_{k+1}(𝒞)` whenever `∅ ∈ 𝒞`. -/
theorem coBH_over_mono_succ {𝒞 : (Word → Bool) → Prop} (hFalse : 𝒞 (fun _ => false))
    {k : Nat} {L : Word → Bool} (hL : CoBH_over 𝒞 k L) : CoBH_over 𝒞 (k + 1) L :=
  bh_over_mono_succ hFalse hL

/-- Wagner's inclusion `BH_k(𝒞) ⊆ coBH_{k+1}(𝒞)` whenever `Word ∈ 𝒞`. -/
theorem bh_over_subset_coBH_succ {𝒞 : (Word → Bool) → Prop} (hTrue : 𝒞 (fun _ => true)) :
    ∀ {k : Nat} {L : Word → Bool}, BH_over 𝒞 k L → CoBH_over 𝒞 (k + 1) L
  | 0, L, hL => by
      refine ⟨fun _ => false, fun _ => true, fun _ => rfl, hTrue, fun x => ?_⟩
      simp [hL x]
  | k + 1, L, hL => by
      dsimp only [CoBH_over]
      rw [bh_over_succ] at hL ⊢
      by_cases hm : k % 2 = 0
      · have hm' : (k + 1) % 2 ≠ 0 := by omega
        simp only [hm, ↓reduceIte] at hL
        simp only [hm', ↓reduceIte]
        rcases hL with ⟨B, A, hB, hA, hspec⟩
        refine ⟨fun x => !B x, A, bh_over_subset_coBH_succ hTrue hB, hA, fun x => ?_⟩
        dsimp only
        rw [hspec x, Bool.not_or]
      · have hm' : (k + 1) % 2 = 0 := by omega
        simp only [hm, ↓reduceIte] at hL
        simp only [hm', ↓reduceIte]
        rcases hL with ⟨B, A, hB, hA, hspec⟩
        refine ⟨fun x => !B x, A, bh_over_subset_coBH_succ hTrue hB, hA, fun x => ?_⟩
        dsimp only
        rw [hspec x, Bool.not_and, Bool.not_not]

/-- Symmetric Wagner inclusion `coBH_k(𝒞) ⊆ BH_{k+1}(𝒞)` whenever `Word ∈ 𝒞`. -/
theorem coBH_over_subset_bh_succ {𝒞 : (Word → Bool) → Prop} (hTrue : 𝒞 (fun _ => true))
    {k : Nat} {L : Word → Bool} (hL : CoBH_over 𝒞 k L) : BH_over 𝒞 (k + 1) L :=
  bh_over_congr (bh_over_subset_coBH_succ hTrue hL) fun x => Bool.not_not (L x)

private theorem bh_even_and_not {𝒞 : (Word → Bool) → Prop}
    (hUnion : ∀ {X Y : Word → Bool}, 𝒞 X → 𝒞 Y → 𝒞 (fun x => X x || Y x)) :
    ∀ {k : Nat} {C₀ A : Word → Bool},
      k % 2 = 0 → BH_over 𝒞 k C₀ → 𝒞 A → BH_over 𝒞 k (fun x => C₀ x && !A x)
  | 0, C₀, _, _, hC, _ => fun x => by simp [hC x]
  | m + 1, C₀, A, hm, hC, hA => by
      have hm_prev : m % 2 ≠ 0 := by omega
      rw [bh_over_succ] at hC ⊢
      simp only [hm_prev, ↓reduceIte] at hC ⊢
      rcases hC with ⟨B₁, A₁, hB₁, hA₁, hspec⟩
      refine ⟨B₁, fun x => A₁ x || A x, hB₁, hUnion hA₁ hA, fun x => ?_⟩
      dsimp only
      rw [hspec x]
      cases B₁ x <;> cases A₁ x <;> cases A x <;> rfl

/-- Section 5 Boolean Hierarchy distributive identity (`coDP(𝒞) ∧ coBH_k(𝒞) ⊇ coBH_{k+1}(𝒞)`):
assuming `∅ ∈ 𝒞` and `𝒞` is closed under union, every language in `coBH_{k+1}(𝒞)` splits
pointwise as `X x && Y x` with `X ∈ CoDP_over 𝒞` and `Y ∈ CoBH_over 𝒞 k`. -/
theorem coDP_and_coBH_superset_coBH_succ {𝒞 : (Word → Bool) → Prop}
    (hext : ∀ {A B : Word → Bool}, (∀ x, A x = B x) → 𝒞 A → 𝒞 B)
    (hFalse : 𝒞 (fun _ => false))
    (hUnion : ∀ {X Y : Word → Bool}, 𝒞 X → 𝒞 Y → 𝒞 (fun x => X x || Y x)) :
    ∀ {k : Nat} {L : Word → Bool}, CoBH_over 𝒞 (k + 1) L →
      ∃ X Y : Word → Bool, CoDP_over 𝒞 X ∧ CoBH_over 𝒞 k Y ∧ ∀ x, L x = (X x && Y x)
  | 0, L, hL => by
      have hLc : 𝒞 (fun x => !L x) := (coBH_over_one_iff hext L).mp hL
      refine ⟨L, fun _ => true, ?_, ?_, fun x => by simp⟩
      · exact (coDP_over_iff hext L).mpr ⟨fun x => !L x, fun _ => false, hLc, hFalse,
          fun x => by simp⟩
      · intro x; rfl
  | k + 1, L, hL => by
      dsimp only [CoBH_over] at hL
      rw [bh_over_succ] at hL
      by_cases hm : (k + 1) % 2 = 0
      · simp only [hm, ↓reduceIte] at hL
        rcases hL with ⟨B, A, hB, hA, hspec⟩
        refine ⟨fun x => !A x, fun x => !B x, ?_,
          bh_over_congr hB (fun x => (Bool.not_not (B x)).symm), fun x => ?_⟩
        · exact (coDP_over_iff hext _).mpr ⟨A, fun _ => false, hA, hFalse, fun x => by simp⟩
        · have hx := congrArg (fun b => !b) (hspec x)
          simpa [Bool.not_or, Bool.and_comm] using hx
      · simp only [hm, ↓reduceIte] at hL
        rcases hL with ⟨B, A, hB, hA, hspec⟩
        have hm_k : k % 2 = 0 := by omega
        rw [bh_over_succ] at hB
        simp only [hm_k, ↓reduceIte] at hB
        rcases hB with ⟨C₀, D₀, hC₀, hD₀, hBspec⟩
        refine ⟨fun x => !D₀ x || A x, fun x => !(C₀ x && !A x), ?_, ?_, fun x => ?_⟩
        · exact (coDP_over_iff hext _).mpr ⟨D₀, A, hD₀, hA, fun _ => rfl⟩
        · have hC₀A := bh_even_and_not hUnion hm_k hC₀ hA
          refine bh_over_congr (bh_over_mono_succ hFalse hC₀A) fun x => ?_
          simp [Bool.not_not]
        · have hx := congrArg (fun b => !b) (hspec x)
          dsimp only
          rw [hBspec x, Bool.not_and, Bool.not_not] at hx
          rw [hx]
          cases C₀ x <;> cases D₀ x <;> cases A x <;> rfl

end BooleanHierarchyCore

section UniversalSection5AndCorollary41

/-- `HasPOptimalPS` is invariant under extensional equality on `Word → Bool`. -/
theorem hasPOptimalPS_congr {A B : Word → Bool} (heq : ∀ x, A x = B x)
    (hA : HasPOptimalPS A) : HasPOptimalPS B := by
  rcases hA with ⟨f, hf⟩
  let f' : TotalPS B :=
    { fn := f.fn
      poly := f.poly
      sound := fun pf => (heq (f.fn pf)).symm.trans (f.sound pf)
      complete := fun x hx => f.complete x ((heq x).trans hx) }
  refine ⟨f', fun g => ?_⟩
  let g' : TotalPS A :=
    { fn := g.fn
      poly := g.poly
      sound := fun pf => (heq (g.fn pf)).trans (g.sound pf)
      complete := fun x hx => g.complete x ((heq x).symm.trans hx) }
  exact hf g'

/-- Every nonempty `InBM_P` language has a `p`-optimal `TotalPS` proof system. -/
theorem inP_has_pOptimalPS {L : Word → Bool} (hL : InBM_P L) {x₀ : Word} (hx₀ : L x₀ = true) :
    HasPOptimalPS L := by
  have hLc : CorePolyTimeFn (fun x => [L x]) := (inBM_P_iff_corePolyTimeFn L).mp hL
  let fn : Word → Word := fun pf => if L pf then pf else x₀
  have hpoly : CorePolyTimeFn fn := core_cond_word hLc core_id (core_const x₀)
  refine ⟨⟨fn, hpoly, fun pf => by dsimp only [fn]; split_ifs with h <;> simp [h, hx₀],
    fun x hx => ⟨x, by simp [fn, hx]⟩⟩, fun g => ⟨g.fn, g.poly, fun w => by
      simp [fn, g.sound w]⟩⟩

/-- Closure hypotheses on a complexity class `𝒞` sufficient for Section 5 Boolean Hierarchy
upward translation (`P ⊆ 𝒞`, union, intersection, and `CorePolyTimeFn` many-one closure). -/
structure ClassClosedUnderClosure (𝒞 : (Word → Bool) → Prop) : Prop where
  ext : ∀ {A B : Word → Bool}, (∀ x, A x = B x) → 𝒞 A → 𝒞 B
  of_inP : ∀ {L : Word → Bool}, InBM_P L → 𝒞 L
  union : ∀ {A B : Word → Bool}, 𝒞 A → 𝒞 B → 𝒞 (fun x => A x || B x)
  inter : ∀ {A B : Word → Bool}, 𝒞 A → 𝒞 B → 𝒞 (fun x => A x && B x)
  precomp : ∀ {L : Word → Bool} {f : Word → Word}, 𝒞 L → CorePolyTimeFn f → 𝒞 (fun x => L (f x))

private theorem inBM_P_of_const_bool (b : Bool) : InBM_P (fun _ => b) :=
  (inBM_P_iff_corePolyTimeFn _).mpr (core_const [b])

/-- `[Egidy23]` Section 5 universal upward equivalence across all Boolean Hierarchy levels:
assuming closure of `𝒞` and `DP(𝒞) → coDP(𝒞)` transfer, the existence of `p`-optimal proof
systems for nonempty languages in `𝒞 ∪ co𝒞`, `(𝒞, co𝒞)`, `DP(𝒞)`, `coDP(𝒞)`, all `coBH_k(𝒞)`,
and all `BH_k(𝒞)` are pairwise equivalent. -/
theorem universal_bh_upward_equiv {𝒞 : (Word → Bool) → Prop} (hC : ClassClosedUnderClosure 𝒞)
    (hDP_to_coDP : ClassHasPOptimalPS (DP_over 𝒞) → ClassHasPOptimalPS (CoDP_over 𝒞)) :
    (ClassHasPOptimalPS (fun L => 𝒞 L ∨ CoBH_over 𝒞 1 L) ↔
      (ClassHasPOptimalPS (BH_over 𝒞 1) ∧ ClassHasPOptimalPS (CoBH_over 𝒞 1))) ∧
    ((ClassHasPOptimalPS (BH_over 𝒞 1) ∧ ClassHasPOptimalPS (CoBH_over 𝒞 1)) ↔
      ClassHasPOptimalPS (DP_over 𝒞)) ∧
    (ClassHasPOptimalPS (DP_over 𝒞) ↔ ClassHasPOptimalPS (CoDP_over 𝒞)) ∧
    (ClassHasPOptimalPS (CoDP_over 𝒞) ↔ ∀ k : Nat, ClassHasPOptimalPS (CoBH_over 𝒞 k)) ∧
    ((∀ k : Nat, ClassHasPOptimalPS (CoBH_over 𝒞 k)) ↔
      (∀ k : Nat, ClassHasPOptimalPS (BH_over 𝒞 k))) := by
  have hFalse : 𝒞 (fun _ => false) := hC.of_inP (inBM_P_of_const_bool false)
  have hTrue : 𝒞 (fun _ => true) := hC.of_inP (inBM_P_of_const_bool true)
  have h12 : ClassHasPOptimalPS (fun L => 𝒞 L ∨ CoBH_over 𝒞 1 L) ↔
      (ClassHasPOptimalPS (BH_over 𝒞 1) ∧ ClassHasPOptimalPS (CoBH_over 𝒞 1)) := by
    constructor
    · intro hU
      exact ⟨fun L hL hne => hU L (Or.inl ((bh_over_one_iff hC.ext L).mp hL)) hne,
        fun L hL hne => hU L (Or.inr hL) hne⟩
    · rintro ⟨h1, hco1⟩ L (hL | hL) hne
      · exact h1 L ((bh_over_one_iff hC.ext L).mpr hL) hne
      · exact hco1 L hL hne
  have h23 : (ClassHasPOptimalPS (BH_over 𝒞 1) ∧ ClassHasPOptimalPS (CoBH_over 𝒞 1)) →
      ClassHasPOptimalPS (DP_over 𝒞) := by
    rintro ⟨h1, hco1⟩ L hL ⟨x₀, hx₀⟩
    rcases (dp_over_iff hC.ext L).mp hL with ⟨A, B, hA, hB, hspec⟩
    have hx₀_ab : A x₀ = true ∧ (!B x₀) = true := by
      have hx := hspec x₀
      rw [hx₀] at hx
      exact (Bool.and_eq_true _ _).mp hx.symm
    have hA_opt := h1 A ((bh_over_one_iff hC.ext A).mpr hA) ⟨x₀, hx₀_ab.1⟩
    have hBc_opt := hco1 (fun x => !B x)
      ((coBH_over_one_iff hC.ext _).mpr (hC.ext (fun x => (Bool.not_not (B x)).symm) hB))
      ⟨x₀, hx₀_ab.2⟩
    exact hasPOptimalPS_congr (fun x => (hspec x).symm) (hasPOptimalPS_inter hA_opt hBc_opt hx₀_ab)
  have h34 : ClassHasPOptimalPS (DP_over 𝒞) → ClassHasPOptimalPS (CoDP_over 𝒞) := hDP_to_coDP
  have h45 : ClassHasPOptimalPS (CoDP_over 𝒞) → ∀ k : Nat, ClassHasPOptimalPS (CoBH_over 𝒞 k) := by
    intro hcoDP k
    induction k with
    | zero =>
        intro L hL ⟨x₀, _⟩
        have hP : InBM_P L := (inBM_P_iff_corePolyTimeFn _).mpr
          ((core_const [true]).of_eq fun x => by
            have hx := hL x
            cases hv : L x <;> simp_all)
        exact inP_has_pOptimalPS hP (by have hx := hL x₀; cases hv : L x₀ <;> simp_all)
    | succ k ih =>
        intro L hL ⟨x₀, hx₀⟩
        rcases coDP_and_coBH_superset_coBH_succ hC.ext hFalse hC.union hL with
          ⟨X, Y, hX, hY, hspec⟩
        have hx₀_xy : X x₀ = true ∧ Y x₀ = true := by
          have hx := hspec x₀
          rw [hx₀] at hx
          exact (Bool.and_eq_true _ _).mp hx.symm
        have hX_opt := hcoDP X hX ⟨x₀, hx₀_xy.1⟩
        have hY_opt := ih Y hY ⟨x₀, hx₀_xy.2⟩
        exact hasPOptimalPS_congr (fun x => (hspec x).symm)
          (hasPOptimalPS_inter hX_opt hY_opt hx₀_xy)
  have h56 : (∀ k : Nat, ClassHasPOptimalPS (CoBH_over 𝒞 k)) →
      ∀ k : Nat, ClassHasPOptimalPS (BH_over 𝒞 k) := by
    intro hCo k L hL hne
    exact hCo (k + 1) L (bh_over_subset_coBH_succ hTrue hL) hne
  have h62 : (∀ k : Nat, ClassHasPOptimalPS (BH_over 𝒞 k)) →
      (ClassHasPOptimalPS (BH_over 𝒞 1) ∧ ClassHasPOptimalPS (CoBH_over 𝒞 1)) := by
    intro hBH
    refine ⟨hBH 1, fun L hL hne => ?_⟩
    exact hBH 2 L (coBH_over_subset_bh_succ hTrue hL) hne
  exact ⟨h12,
    ⟨h23, fun hDP => h62 (h56 (h45 (h34 hDP)))⟩,
    ⟨h34, fun hCoDP => h23 (h62 (h56 (h45 hCoDP)))⟩,
    ⟨h45, fun hAll => hAll 2⟩,
    ⟨h56, fun hAll k L hL hne => hAll (k + 1) L (coBH_over_subset_bh_succ hTrue hL) hne⟩⟩

/-- Disjoint marked union `K₁ ⊕ K₂` mapping `false :: y` to `K₁ y`, `true :: y` to `K₂ y`, and
`[]` to `false`. -/
def markedJoin (K₁ K₂ : Word → Bool) (x : Word) : Bool :=
  match x with
  | false :: y => K₁ y
  | true :: y => K₂ y
  | [] => false

/-- `markedJoin K₁ K₂` lies in `CoDP_over 𝒞` whenever `K₁ ∈ 𝒞` and `!K₂ ∈ 𝒞`. -/
theorem markedJoin_in_coDP_over {𝒞 : (Word → Bool) → Prop} (hC : ClassClosedUnderClosure 𝒞)
    {K₁ K₂ : Word → Bool} (hK1 : 𝒞 K₁) (hK2 : 𝒞 (fun x => !K₂ x)) :
    CoDP_over 𝒞 (markedJoin K₁ K₂) := by
  let isTrueHead : Word → Bool := fun x => match x with | true :: _ => true | _ => false
  let isFalseHead : Word → Bool := fun x => match x with | false :: _ => true | _ => false
  have hcT : CorePolyTimeFn (fun x => [isTrueHead x]) :=
    (core_and_pred (core_not_pred (core_isEmpty_pred core_id))
      (core_headD_bool core_id)).of_eq fun x => by
        cases x with
        | nil => rfl
        | cons b y => cases b <;> rfl
  have hcF : CorePolyTimeFn (fun x => [isFalseHead x]) :=
    (core_and_pred (core_not_pred (core_isEmpty_pred core_id))
      (core_not_pred (core_headD_bool core_id))).of_eq fun x => by
        cases x with
        | nil => rfl
        | cons b y => cases b <;> rfl
  have hnotT : 𝒞 (fun x => !isTrueHead x) := hC.of_inP ((inBM_P_iff_corePolyTimeFn _).mpr
    (core_not_pred hcT))
  have hF : 𝒞 isFalseHead := hC.of_inP ((inBM_P_iff_corePolyTimeFn _).mpr hcF)
  have hX : 𝒞 (fun x => !isTrueHead x || !K₂ x.tail) :=
    hC.union hnotT (hC.precomp hK2 core_tailW)
  have hY : 𝒞 (fun x => isFalseHead x && K₁ x.tail) :=
    hC.inter hF (hC.precomp hK1 core_tailW)
  refine (coDP_over_iff hC.ext _).mpr ⟨_, _, hX, hY, fun x => ?_⟩
  cases x with
  | nil => simp [markedJoin, isTrueHead, isFalseHead]
  | cons b y => cases b <;> simp [markedJoin, isTrueHead, isFalseHead]

/-- `[Egidy23]` Universal Corollary 41: for any pair `(K₁, K₂)` of `≤_m^p`-complete languages for
`𝒞` and `co𝒞` carrying `TotalPS` systems, `markedJoin K₁ K₂` has a `p`-optimal proof system iff
every nonempty language in `𝒞 ∪ co𝒞` does (and hence iff every level `BH_k(𝒞)` and `coBH_k(𝒞)`
does, by `universal_bh_upward_equiv`). -/
theorem universal_cor41 {𝒞 : (Word → Bool) → Prop} (hC : ClassClosedUnderClosure 𝒞)
    (hDP_to_coDP : ClassHasPOptimalPS (DP_over 𝒞) → ClassHasPOptimalPS (CoDP_over 𝒞))
    {K₁ K₂ : Word → Bool}
    (hK1 : IsClassComplete 𝒞 K₁) (hK2 : IsClassComplete (CoBH_over 𝒞 1) K₂)
    (fK1 : TotalPS K₁) (fK2 : TotalPS K₂)
    (hx1 : ∃ x₁, K₁ x₁ = true) (hx2 : ∃ x₂, K₂ x₂ = true) :
    HasPOptimalPS (markedJoin K₁ K₂) ↔ ClassHasPOptimalPS (fun L => 𝒞 L ∨ CoBH_over 𝒞 1 L) := by
  have heq := universal_bh_upward_equiv hC hDP_to_coDP
  constructor
  · intro hMJ
    have hK1_red : ManyOnePolyReduces K₁ (markedJoin K₁ K₂) :=
      ⟨fun x => false :: x, core_append (core_const [false]) core_id, fun _ => rfl⟩
    have hK2_red : ManyOnePolyReduces K₂ (markedJoin K₁ K₂) :=
      ⟨fun x => true :: x, core_append (core_const [true]) core_id, fun _ => rfl⟩
    have hK1_opt : HasPOptimalPS K₁ := kmt03_prop2_pOptimal hK1_red fK1 hMJ
    have hK2_opt : HasPOptimalPS K₂ := kmt03_prop2_pOptimal hK2_red fK2 hMJ
    have hC1 : ClassHasPOptimalPS 𝒞 :=
      (kmt03_cor3_complete_pOptimal hK1 hx1
        (fun L hL ⟨x₀, hx₀⟩ => ⟨totalPSOfManyOneReduces (hK1.2 L hL) fK1 hx₀⟩)).mp hK1_opt
    have hCo1 : ClassHasPOptimalPS (CoBH_over 𝒞 1) :=
      (kmt03_cor3_complete_pOptimal hK2 hx2
        (fun L hL ⟨x₀, hx₀⟩ => ⟨totalPSOfManyOneReduces (hK2.2 L hL) fK2 hx₀⟩)).mp hK2_opt
    exact heq.1.mpr ⟨fun L hL hne => hC1 L ((bh_over_one_iff hC.ext L).mp hL) hne, hCo1⟩
  · intro hU
    have hCoDP : ClassHasPOptimalPS (CoDP_over 𝒞) :=
      heq.2.2.1.mp (heq.2.1.mp (heq.1.mp hU))
    have hMJ_coDP : CoDP_over 𝒞 (markedJoin K₁ K₂) :=
      markedJoin_in_coDP_over hC hK1.1 ((coBH_over_one_iff hC.ext K₂).mp hK2.1)
    rcases hx1 with ⟨x₁, hx₁⟩
    exact hCoDP (markedJoin K₁ K₂) hMJ_coDP ⟨false :: x₁, hx₁⟩

end UniversalSection5AndCorollary41

section ConcreteBridgesAndCorollary41

private theorem clockedVerifierOfTotalPS_accepts_iff {L : Word → Bool} (f : TotalPS L)
    (x pf : Word) : (clockedVerifierOfTotalPS f).accepts x pf = true ↔ f.fn pf = x := by
  rw [ClockedVerifierFor.accepts_eq_true_iff]
  constructor
  · intro hev
    have hSpec : ∃ w : BMDeciderWitness (fun z : Word =>
        decide (pairWord (fstWord z) (sndWord z) = z) && decide (f.fn (sndWord z) = fstWord z)),
        (clockedVerifierOfTotalPS f).prog = w.prog ∧
          (clockedVerifierOfTotalPS f).c = w.coeff ∧
          (clockedVerifierOfTotalPS f).k = w.deg := ⟨_, rfl, rfl, rfl⟩
    rcases hSpec with ⟨w, hp, hc, hk⟩
    rw [hp, hc, hk] at hev
    have hs2 := w.spec (pairWord x pf)
    change BinaryMachine.evaluate w.prog (pairWord x pf)
        (w.coeff * ((pairWord x pf).length + 1) ^ w.deg) = some _ at hs2
    change BinaryMachine.evaluate w.prog (pairWord x pf)
        (w.coeff * ((pairWord x pf).length + 1) ^ w.deg) = some true at hev
    rw [hev] at hs2
    have hvt := Option.some.inj hs2.symm
    simp only [Bool.and_eq_true, decide_eq_true_eq, fstWord_pairWord, sndWord_pairWord] at hvt
    exact hvt.2
  · intro hfx
    have hSpec : ∃ w : BMDeciderWitness (fun z : Word =>
        decide (pairWord (fstWord z) (sndWord z) = z) && decide (f.fn (sndWord z) = fstWord z)),
        (clockedVerifierOfTotalPS f).prog = w.prog ∧
          (clockedVerifierOfTotalPS f).c = w.coeff ∧
          (clockedVerifierOfTotalPS f).k = w.deg := ⟨_, rfl, rfl, rfl⟩
    rcases hSpec with ⟨w, hp, hc, hk⟩
    have hs2 := w.spec (pairWord x pf)
    change BinaryMachine.evaluate w.prog (pairWord x pf)
        (w.coeff * ((pairWord x pf).length + 1) ^ w.deg) = some _ at hs2
    have hvt : (decide (pairWord (fstWord (pairWord x pf)) (sndWord (pairWord x pf)) =
        pairWord x pf) && decide (f.fn (sndWord (pairWord x pf)) = fstWord (pairWord x pf))) =
        true := by
      simp [fstWord_pairWord, sndWord_pairWord, hfx]
    rw [hvt] at hs2
    rw [hp, hc, hk]
    exact hs2

private theorem totalPSOfClockedVerifier_eval {L : Word → Bool} (U : ClockedVerifierFor L)
    {x₀ : Word} (hx₀ : L x₀ = true) {x π : Word} (hacc : U.accepts x π = true) :
    (totalPSOfClockedVerifier U hx₀).fn (pairWord x π) = x := by
  have hev := (ClockedVerifierFor.accepts_eq_true_iff U x π).mp hacc
  dsimp only [totalPSOfClockedVerifier]
  simp only [fstWord_pairWord, sndWord_pairWord, evalBMCodeDecision_encBMProg, unaryPoly_length]
  have hev' : BinaryMachine.evaluate U.prog (pairWord x π)
      (U.c * ((pairWord x π).length + 1) ^ U.k) = some true := hev
  rw [hev']
  simp [encodeOptBool]

/-- Exact equivalence between `HasPOptimalPS L` (`TotalPS`) and existence of a `p`-optimal
`ClockedVerifierFor L` for any nonempty language `L`. -/
theorem hasPOptimalPS_iff_existsPOptimalFor {L : Word → Bool} {x₀ : Word} (hx₀ : L x₀ = true) :
    HasPOptimalPS L ↔ ∃ U : ClockedVerifierFor L, IsPOptimalFor U := by
  constructor
  · rintro ⟨f, hf⟩
    refine ⟨clockedVerifierOfTotalPS f, fun V => ?_⟩
    rcases hf (totalPSOfClockedVerifier V hx₀) with ⟨t, ht, hsim⟩
    refine ⟨t, (corePolyTimeFn_iff_polyTimeBlockMap t).mp ht, fun x π hacc => ?_⟩
    rw [clockedVerifierOfTotalPS_accepts_iff]
    rw [hsim (pairProof x π)]
    exact totalPSOfClockedVerifier_eval V hx₀ hacc
  · rintro ⟨U, hU⟩
    refine ⟨totalPSOfClockedVerifier U hx₀, fun g => ?_⟩
    rcases hU (clockedVerifierOfTotalPS g) with ⟨t, ht, hsim⟩
    have htc : CorePolyTimeFn t := (corePolyTimeFn_iff_polyTimeBlockMap t).mpr ht
    let tr : Word → Word := fun w => pairWord (g.fn w) (t (pairWord (g.fn w) w))
    refine ⟨tr, core_pair g.poly (core_comp htc (core_pair g.poly core_id)), fun w => ?_⟩
    have hacc_g : (clockedVerifierOfTotalPS g).accepts (g.fn w) w = true :=
      (clockedVerifierOfTotalPS_accepts_iff g (g.fn w) w).mpr rfl
    exact totalPSOfClockedVerifier_eval U hx₀ (hsim (g.fn w) w hacc_g)

/-- `HasPOptimalPS satWord` is equivalent to `ExistsPOptimalSAT`. -/
theorem hasPOptimalPS_satWord_iff : HasPOptimalPS satWord ↔ ExistsPOptimalSAT := by
  have hsat : satWord (encodeFormula (Formula.neg Formula.falsum : Formula 0)) = true := by
    rw [satWord_encodeFormula]
    simp [FiniteSearch.sat, Formula.eval]
  exact hasPOptimalPS_iff_existsPOptimalFor hsat

/-- `HasPOptimalPS coSatWord` is equivalent to `ExistsPOptimal` (a `p`-optimal Cook–Reckhow
proof system). -/
theorem hasPOptimalPS_coSatWord_iff : HasPOptimalPS coSatWord ↔ ExistsPOptimal := by
  have hcoSat : coSatWord (encodeFormula (Formula.falsum : Formula 0)) = true := by
    rw [coSatWord_encodeFormula]
    simp [FiniteSearch.sat, Formula.eval]
  constructor
  · intro h
    rcases (hasPOptimalPS_iff_existsPOptimalFor hcoSat).mp h with ⟨U, hU⟩
    exact ⟨U, (isPOptimalFor_iff_isPOptimal U).mp hU⟩
  · rintro ⟨U, hU⟩
    exact (hasPOptimalPS_iff_existsPOptimalFor hcoSat).mpr
      ⟨U, (isPOptimalFor_iff_isPOptimal U).mpr hU⟩

/-- `InBM_SigmaP 1` satisfies all `ClassClosedUnderClosure` properties. -/
theorem inBM_SigmaP1_closure : ClassClosedUnderClosure (InBM_SigmaP 1) where
  ext := fun heq ⟨degs, R, hR, hspec⟩ =>
    ⟨degs, R, hR, fun x => by rw [← heq x]; exact hspec x⟩
  of_inP := fun hL => inBM_P_to_alt true 1 hL
  union := fun hA hB => inBM_Alt_or hA hB
  inter := fun hA hB => inBM_Alt_and hA hB
  precomp := fun hL hf => inBM_Alt_precomp_core hL hf

/-- `DP_over (InBM_SigmaP 1)` coincides with `InBM_DP`. -/
theorem dp_over_inBM_SigmaP1_iff (L : Word → Bool) :
    DP_over (InBM_SigmaP 1) L ↔ InBM_DP L :=
  dp_over_iff inBM_SigmaP1_closure.ext L

/-- `CoDP_over (InBM_SigmaP 1)` coincides with `InBM_coDP`. -/
theorem coDP_over_inBM_SigmaP1_iff (L : Word → Bool) :
    CoDP_over (InBM_SigmaP 1) L ↔ InBM_coDP L :=
  dp_over_inBM_SigmaP1_iff (fun x => !L x)

/-- Constructive `TotalPS` proof system for any nonempty `L ∈ InBM_SigmaP 1`. -/
noncomputable def totalPSOfInBM_SigmaP1 {L : Word → Bool} (hL : InBM_SigmaP 1 L)
    {x₀ : Word} (hx₀ : L x₀ = true) : TotalPS L :=
  let hntm := inBM_SigmaP1_to_ntm hL
  let i := Classical.choose hntm
  let C := Classical.choose (Classical.choose_spec hntm)
  let D := Classical.choose (Classical.choose_spec (Classical.choose_spec hntm))
  have hspec : ∀ x p : Word, C * (x.length + 2) ^ D ≤ p.length →
      L x = ntmWitnessExists i x p.length :=
    Classical.choose_spec (Classical.choose_spec (Classical.choose_spec hntm))
  let fn : Word → Word := fun pf =>
    if isEncPair2 pf && evalNTMCheck (bijNatToWord i) (decPair_1 pf) (decPair_2 pf)
        (unaryPoly C D (decPair_1 pf ++ [false]))
    then decPair_1 pf else x₀
  have hpoly : CorePolyTimeFn fn :=
    core_cond_word
      (core_and_pred (core_isEncPair2 core_id)
        (core_evalNTMCheck (core_const (bijNatToWord i)) (core_decPair_1 core_id)
          (core_decPair_2 core_id)
          (core_unaryPoly C D (core_append (core_decPair_1 core_id) (core_const [false])))))
      (core_decPair_1 core_id) (core_const x₀)
  { fn := fn
    poly := hpoly
    sound := fun pf => by
      dsimp only [fn]
      split_ifs with h
      · simp only [Bool.and_eq_true] at h
        have hc := (evalNTMCheck_eq_true_iff _ _ _ _).mp h.2
        rw [wordToBijNat_bijNatToWord] at hc
        have hlen : C * ((decPair_1 pf).length + 2) ^ D ≤
            (unaryPoly C D (decPair_1 pf ++ [false])).length := by
          simp [unaryPoly]
        rw [hspec (decPair_1 pf) _ hlen, ntmWitnessExists_eq_true_iff]
        exact ⟨decPair_2 pf, hc.1, hc.2⟩
      · exact hx₀
    complete := fun x hx => by
      have hlen : C * (x.length + 2) ^ D ≤ (unaryPoly C D (x ++ [false])).length := by
        simp [unaryPoly]
      rw [hspec x _ hlen, ntmWitnessExists_eq_true_iff] at hx
      rcases hx with ⟨w, hw, hev⟩
      refine ⟨encPair2 x w, ?_⟩
      have hd := decPair2_encPair2 x w
      have hchk : evalNTMCheck (bijNatToWord i) x w (unaryPoly C D (x ++ [false])) = true :=
        (evalNTMCheck_eq_true_iff _ _ _ _).mpr
          ⟨hw, by simpa [wordToBijNat_bijNatToWord] using hev⟩
      simp [fn, isEncPair2_encPair2, hd.1, hd.2, hchk] }

/-- `satWord` is `≤_m^p`-complete for `InBM_SigmaP 1`. -/
theorem satWord_complete_SigmaP1 : IsClassComplete (InBM_SigmaP 1) satWord := by
  refine ⟨(ProofSystemsWithAdvice.inBM_SigmaP1_iff_inNP satWord).mpr inNP_satWord, fun L hL => ?_⟩
  have hNP : UniversalMachineNKt.InBM_NP L :=
    (inBM_NP_iff_satCertificate_inNP L).mpr
      ((ProofSystemsWithAdvice.inBM_SigmaP1_iff_inNP L).mp hL)
  exact inBM_NP_cookLevin_reduction hNP

/-- `coSatWord` is `≤_m^p`-complete for `CoBH_over (InBM_SigmaP 1) 1` (`coNP`). -/
theorem coSatWord_complete_coNP :
    IsClassComplete (CoBH_over (InBM_SigmaP 1) 1) coSatWord := by
  constructor
  · exact (coBH_over_one_iff inBM_SigmaP1_closure.ext coSatWord).mpr
      (inBM_SigmaP1_closure.ext (fun x => by simp [coSatWord]) satWord_complete_SigmaP1.1)
  · intro L hL
    have hNc : InBM_SigmaP 1 (fun x => !L x) := (coBH_over_one_iff inBM_SigmaP1_closure.ext L).mp hL
    rcases satWord_complete_SigmaP1.2 (fun x => !L x) hNc with ⟨f, hf, hred⟩
    refine ⟨f, hf, fun x => ?_⟩
    have hx := congrArg (fun b => !b) (hred x)
    simpa [coSatWord] using hx

/-- Concrete `DP → coDP` transfer at `𝒞 = InBM_SigmaP 1` via `cor26_DP_iff_coDP_pOptimal`. -/
theorem dp_to_codp_over_SigmaP1 :
    ClassHasPOptimalPS (DP_over (InBM_SigmaP 1)) →
      ClassHasPOptimalPS (CoDP_over (InBM_SigmaP 1)) := by
  intro hDP L hL hne
  have hDP' : ClassHasPOptimalPS InBM_DP :=
    fun M hM hneM => hDP M ((dp_over_inBM_SigmaP1_iff M).mpr hM) hneM
  exact (cor26_DP_iff_coDP_pOptimal.mp hDP') L ((coDP_over_inBM_SigmaP1_iff L).mp hL) hne

/-- Concrete Section 5 six-way upward equivalence for `NP` (`InBM_SigmaP 1`) and its Boolean
Hierarchy `BH_k(NP)` / `coBH_k(NP)`. -/
theorem inBM_SigmaP1_bh_upward_equiv :
    (ClassHasPOptimalPS (fun L => InBM_SigmaP 1 L ∨ CoBH_over (InBM_SigmaP 1) 1 L) ↔
      (ClassHasPOptimalPS (BH_over (InBM_SigmaP 1) 1) ∧
        ClassHasPOptimalPS (CoBH_over (InBM_SigmaP 1) 1))) ∧
    ((ClassHasPOptimalPS (BH_over (InBM_SigmaP 1) 1) ∧
        ClassHasPOptimalPS (CoBH_over (InBM_SigmaP 1) 1)) ↔
      ClassHasPOptimalPS (DP_over (InBM_SigmaP 1))) ∧
    (ClassHasPOptimalPS (DP_over (InBM_SigmaP 1)) ↔
      ClassHasPOptimalPS (CoDP_over (InBM_SigmaP 1))) ∧
    (ClassHasPOptimalPS (CoDP_over (InBM_SigmaP 1)) ↔
      ∀ k : Nat, ClassHasPOptimalPS (CoBH_over (InBM_SigmaP 1) k)) ∧
    ((∀ k : Nat, ClassHasPOptimalPS (CoBH_over (InBM_SigmaP 1) k)) ↔
      ∀ k : Nat, ClassHasPOptimalPS (BH_over (InBM_SigmaP 1) k)) :=
  universal_bh_upward_equiv inBM_SigmaP1_closure dp_to_codp_over_SigmaP1

/-- `[Egidy23]` Concrete Corollary 41 (`SAT ⊕ coSAT` equivalence):
`markedJoin satWord coSatWord` has a `p`-optimal proof system iff both `satWord` and `coSatWord`
admit `p`-optimal proof systems (`ExistsPOptimalSAT ∧ ExistsPOptimal`), and iff every level
`BH_k(NP)` and `coBH_k(NP)` of the Boolean Hierarchy has `p`-optimal proof systems. -/
theorem cor41_sat_coSat_iff_BH :
    (HasPOptimalPS (markedJoin satWord coSatWord) ↔ (ExistsPOptimalSAT ∧ ExistsPOptimal)) ∧
    ((ExistsPOptimalSAT ∧ ExistsPOptimal) ↔
      (∀ k : Nat, ClassHasPOptimalPS (BH_over (InBM_SigmaP 1) k) ∧
        ClassHasPOptimalPS (CoBH_over (InBM_SigmaP 1) k))) := by
  have hsat_wit : satWord (encodeFormula (Formula.neg Formula.falsum : Formula 0)) = true := by
    rw [satWord_encodeFormula]
    simp [FiniteSearch.sat, Formula.eval]
  have hcoSat_wit : coSatWord (encodeFormula (Formula.falsum : Formula 0)) = true := by
    rw [coSatWord_encodeFormula]
    simp [FiniteSearch.sat, Formula.eval]
  let fSat : TotalPS satWord := totalPSOfInBM_SigmaP1 satWord_complete_SigmaP1.1 hsat_wit
  let fCoSat : TotalPS coSatWord := totalPSOfClockedVerifier truthTableVerifier hcoSat_wit
  have hU := universal_cor41 inBM_SigmaP1_closure dp_to_codp_over_SigmaP1
    satWord_complete_SigmaP1 coSatWord_complete_coNP fSat fCoSat ⟨_, hsat_wit⟩ ⟨_, hcoSat_wit⟩
  have heq := inBM_SigmaP1_bh_upward_equiv
  have hSat_class : HasPOptimalPS satWord ↔ ClassHasPOptimalPS (BH_over (InBM_SigmaP 1) 1) := by
    have h1 := kmt03_cor3_complete_pOptimal satWord_complete_SigmaP1 ⟨_, hsat_wit⟩
      (fun L hL ⟨x₀, hx₀⟩ => ⟨totalPSOfInBM_SigmaP1 hL hx₀⟩)
    refine h1.trans ⟨fun h L hL hne => h L ((bh_over_one_iff inBM_SigmaP1_closure.ext L).mp hL) hne,
      fun h L hL hne => h L ((bh_over_one_iff inBM_SigmaP1_closure.ext L).mpr hL) hne⟩
  have hCoSat_class :
      HasPOptimalPS coSatWord ↔ ClassHasPOptimalPS (CoBH_over (InBM_SigmaP 1) 1) :=
    kmt03_cor3_complete_pOptimal coSatWord_complete_coNP ⟨_, hcoSat_wit⟩
      (fun L hL ⟨x₀, hx₀⟩ => ⟨totalPSOfManyOneReduces (coSatWord_complete_coNP.2 L hL) fCoSat hx₀⟩)
  have hPair : (ExistsPOptimalSAT ∧ ExistsPOptimal) ↔
      (ClassHasPOptimalPS (BH_over (InBM_SigmaP 1) 1) ∧
        ClassHasPOptimalPS (CoBH_over (InBM_SigmaP 1) 1)) := by
    rw [← hasPOptimalPS_satWord_iff, ← hasPOptimalPS_coSatWord_iff, hSat_class, hCoSat_class]
  have hAll : (ClassHasPOptimalPS (BH_over (InBM_SigmaP 1) 1) ∧
      ClassHasPOptimalPS (CoBH_over (InBM_SigmaP 1) 1)) ↔
      (∀ k : Nat, ClassHasPOptimalPS (BH_over (InBM_SigmaP 1) k) ∧
        ClassHasPOptimalPS (CoBH_over (InBM_SigmaP 1) k)) := by
    constructor
    · intro h k
      have hCo := heq.2.2.2.1.mp (heq.2.2.1.mp (heq.2.1.mp h))
      exact ⟨heq.2.2.2.2.mp hCo k, hCo k⟩
    · intro h
      have hBH : ∀ k, ClassHasPOptimalPS (BH_over (InBM_SigmaP 1) k) := fun k => (h k).1
      have hCo : ∀ k, ClassHasPOptimalPS (CoBH_over (InBM_SigmaP 1) k) := fun k => (h k).2
      exact heq.2.1.mpr (heq.2.2.1.mpr (heq.2.2.2.1.mpr hCo))
  exact ⟨hU.trans (heq.1.trans hPair.symm), hPair.trans hAll⟩

private theorem inBM_BHLevel_succ_succ (k : Nat) (L : Word → Bool) :
    ProofSystemsWithAdvice.InBM_BHLevel (k + 2) L =
      if k % 2 = 0 then
        ∃ X B : Word → Bool,
          ProofSystemsWithAdvice.InBM_BHLevel (k + 1) X ∧ InBM_SigmaP 1 B ∧
            ∀ x : Word, L x = (X x && !B x)
      else
        ∃ X B : Word → Bool,
          ProofSystemsWithAdvice.InBM_BHLevel (k + 1) X ∧ InBM_SigmaP 1 B ∧
            ∀ x : Word, L x = (X x || B x) :=
  rfl

/-- Exact equivalence for all `k ≥ 1` between `BH_over (InBM_SigmaP 1) (k + 1)` and
`ProofSystemsWithAdvice.InBM_BHLevel (k + 1)`. -/
theorem bh_over_SigmaP1_succ_iff_inBM_BHLevel : ∀ (k : Nat) (L : Word → Bool),
    BH_over (InBM_SigmaP 1) (k + 1) L ↔ ProofSystemsWithAdvice.InBM_BHLevel (k + 1) L
  | 0, L => bh_over_one_iff inBM_SigmaP1_closure.ext L
  | k + 1, L => by
      by_cases hm : k % 2 = 0
      · have hm' : (k + 1) % 2 ≠ 0 := by omega
        rw [bh_over_succ, inBM_BHLevel_succ_succ]
        simp only [hm, hm', ↓reduceIte]
        constructor
        · rintro ⟨B, A, hB, hA, hspec⟩
          exact ⟨B, A, (bh_over_SigmaP1_succ_iff_inBM_BHLevel k B).mp hB, hA, hspec⟩
        · rintro ⟨B, A, hB, hA, hspec⟩
          exact ⟨B, A, (bh_over_SigmaP1_succ_iff_inBM_BHLevel k B).mpr hB, hA, hspec⟩
      · have hm' : (k + 1) % 2 = 0 := by omega
        rw [bh_over_succ, inBM_BHLevel_succ_succ]
        simp only [hm, hm', ↓reduceIte]
        constructor
        · rintro ⟨B, A, hB, hA, hspec⟩
          exact ⟨B, A, (bh_over_SigmaP1_succ_iff_inBM_BHLevel k B).mp hB, hA, hspec⟩
        · rintro ⟨B, A, hB, hA, hspec⟩
          exact ⟨B, A, (bh_over_SigmaP1_succ_iff_inBM_BHLevel k B).mpr hB, hA, hspec⟩

/-- Exact equivalence between `InBM_SigmaP 1` and `BF99.InNP`. -/
theorem inBM_SigmaP1_iff_bf99_inNP (L : Word → Bool) : InBM_SigmaP 1 L ↔ BF99.InNP L := by
  constructor
  · rintro ⟨degs, R, hR, hspec⟩
    have hRc : CorePolyTimeFn (fun x => [R x]) := (inBM_P_iff_corePolyTimeFn R).mp hR
    let R' : Word → Bool := fun z =>
      R z && decide ((sndWord z).length ≤ ((fstWord z).length + 2) ^ (degs 0))
    have hbound : CorePolyTimeFn (fun z => unaryPoly 1 (degs 0) (fstWord z ++ [false])) :=
      core_unaryPoly 1 (degs 0) (core_append core_fst (core_const [false]))
    have hR'c : CorePolyTimeFn (fun z => [R' z]) := by
      refine (core_and_pred hRc (core_lenLe core_snd hbound)).of_eq fun z => ?_
      simp [R', unaryPoly]
    refine ⟨R', 2 ^ (degs 0), degs 0, hR'c, fun x => ?_⟩
    rw [hspec x]
    dsimp only [altQuantSat]
    constructor
    · rintro ⟨w, hw, hRw⟩
      have hpow : (x.length + 2) ^ (degs 0) ≤ 2 ^ (degs 0) * (x.length + 1) ^ (degs 0) := by
        have h2 : x.length + 2 ≤ 2 * (x.length + 1) := by omega
        exact le_trans (Nat.pow_le_pow_left h2 _) (by rw [Nat.mul_pow])
      refine ⟨w, le_trans hw hpow, ?_⟩
      simp [R', fstWord_pairWord, sndWord_pairWord, hw, hRw]
    · rintro ⟨w, _, hR'w⟩
      simp only [R', Bool.and_eq_true, decide_eq_true_eq, fstWord_pairWord, sndWord_pairWord] at hR'w
      exact ⟨w, hR'w.2, hR'w.1⟩
  · rintro ⟨R, c, d, hR, hspec⟩
    have hRp : InBM_P R := (inBM_P_iff_corePolyTimeFn R).mpr hR
    let R' : Word → Bool := fun z =>
      R z && decide ((sndWord z).length ≤ c * ((fstWord z).length + 1) ^ d)
    have hR'p : InBM_P R' := by
      refine (inBM_P_iff_corePolyTimeFn _).mpr
        ((core_and_pred hR (core_lenLe core_snd (core_unaryPoly c d core_fst))).of_eq fun z => ?_)
      simp [R', unaryPoly]
    refine ⟨fun _ => c + d, R', hR'p, fun x => ?_⟩
    rw [hspec x]
    dsimp only [altQuantSat]
    constructor
    · rintro ⟨w, hw, hRw⟩
      have hmul : c * (x.length + 1) ^ d ≤ (x.length + 2) ^ (c + d) := by
        have hc : c ≤ (x.length + 2) ^ c := by
          cases c with
          | zero => simp
          | succ m =>
              exact le_trans Nat.lt_two_pow_self.le (Nat.pow_le_pow_left (by omega) _)
        have hd : (x.length + 1) ^ d ≤ (x.length + 2) ^ d :=
          Nat.pow_le_pow_left (by omega) d
        calc
          c * (x.length + 1) ^ d ≤ (x.length + 2) ^ c * (x.length + 2) ^ d :=
            Nat.mul_le_mul hc hd
          _ = (x.length + 2) ^ (c + d) := (Nat.pow_add _ _ _).symm
      refine ⟨w, le_trans hw hmul, ?_⟩
      simp [R', fstWord_pairWord, sndWord_pairWord, hw, hRw]
    · rintro ⟨w, _, hR'w⟩
      simp only [R', Bool.and_eq_true, decide_eq_true_eq, fstWord_pairWord, sndWord_pairWord] at hR'w
      exact ⟨w, hR'w.2, hR'w.1⟩

/-- Exact equivalence for all `k : Nat` between `BH_over (InBM_SigmaP 1) k` and `BF99.InBH k`. -/
theorem bh_over_SigmaP1_iff_bf99_inBH : ∀ (k : Nat) (L : Word → Bool),
    BH_over (InBM_SigmaP 1) k L ↔ BF99.InBH k L
  | 0, _ => Iff.rfl
  | k + 1, L => by
      dsimp only [BH_over, BF99.InBH]
      split_ifs with hm
      · constructor
        · rintro ⟨B, A, hB, hA, hspec⟩
          exact ⟨B, A, (bh_over_SigmaP1_iff_bf99_inBH k B).mp hB,
            (inBM_SigmaP1_iff_bf99_inNP A).mp hA, hspec⟩
        · rintro ⟨B, A, hB, hA, hspec⟩
          exact ⟨B, A, (bh_over_SigmaP1_iff_bf99_inBH k B).mpr hB,
            (inBM_SigmaP1_iff_bf99_inNP A).mpr hA, hspec⟩
      · constructor
        · rintro ⟨B, A, hB, hA, hspec⟩
          exact ⟨B, A, (bh_over_SigmaP1_iff_bf99_inBH k B).mp hB,
            (inBM_SigmaP1_iff_bf99_inNP A).mp hA, hspec⟩
        · rintro ⟨B, A, hB, hA, hspec⟩
          exact ⟨B, A, (bh_over_SigmaP1_iff_bf99_inBH k B).mpr hB,
            (inBM_SigmaP1_iff_bf99_inNP A).mpr hA, hspec⟩

/-- Full bridge connecting Corollary 41 (`markedJoin satWord coSatWord`), `ExistsPOptimalSAT ∧
ExistsPOptimal`, `ProofSystemsWithAdvice.InBM_BHLevel`, and `BF99.InBH`. -/
theorem cor41_iff_all_repo_bh_levels :
    (HasPOptimalPS (markedJoin satWord coSatWord) ↔ (ExistsPOptimalSAT ∧ ExistsPOptimal)) ∧
    ((ExistsPOptimalSAT ∧ ExistsPOptimal) ↔
      ∀ k : Nat, ClassHasPOptimalPS (ProofSystemsWithAdvice.InBM_BHLevel (k + 1))) ∧
    ((∀ k : Nat, ClassHasPOptimalPS (ProofSystemsWithAdvice.InBM_BHLevel (k + 1))) ↔
      ∀ k : Nat, ClassHasPOptimalPS (BF99.InBH k)) := by
  have h41 := cor41_sat_coSat_iff_BH
  have h12 : (ExistsPOptimalSAT ∧ ExistsPOptimal) ↔
      ∀ k : Nat, ClassHasPOptimalPS (ProofSystemsWithAdvice.InBM_BHLevel (k + 1)) := by
    rw [h41.2]
    constructor
    · intro h k L hL hne
      exact (h (k + 1)).1 L ((bh_over_SigmaP1_succ_iff_inBM_BHLevel k L).mpr hL) hne
    · intro h
      have hBH : ∀ k : Nat, ClassHasPOptimalPS (BH_over (InBM_SigmaP 1) k) := by
        intro k
        cases k with
        | zero =>
            intro L hL ⟨x, hx⟩
            rw [hL x] at hx
            cases hx
        | succ k =>
            intro L hL hne
            exact h k L ((bh_over_SigmaP1_succ_iff_inBM_BHLevel k L).mp hL) hne
      have hCo := inBM_SigmaP1_bh_upward_equiv.2.2.2.2.mpr hBH
      exact fun k => ⟨hBH k, hCo k⟩
  have h23 : (∀ k : Nat, ClassHasPOptimalPS (ProofSystemsWithAdvice.InBM_BHLevel (k + 1))) ↔
      ∀ k : Nat, ClassHasPOptimalPS (BF99.InBH k) := by
    constructor
    · intro h k L hL hne
      cases k with
      | zero =>
          rcases hne with ⟨x, hx⟩
          rw [hL x] at hx
          cases hx
      | succ k =>
          have hbh : BH_over (InBM_SigmaP 1) (k + 1) L :=
            (bh_over_SigmaP1_iff_bf99_inBH (k + 1) L).mpr hL
          exact h k L ((bh_over_SigmaP1_succ_iff_inBM_BHLevel k L).mp hbh) hne
    · intro h k L hL hne
      have hbh : BH_over (InBM_SigmaP 1) (k + 1) L :=
        (bh_over_SigmaP1_succ_iff_inBM_BHLevel k L).mpr hL
      exact h (k + 1) L ((bh_over_SigmaP1_iff_bf99_inBH (k + 1) L).mp hbh) hne
  exact ⟨h41.1, h12, h23⟩

end ConcreteBridgesAndCorollary41

end PNP.Egidy23BHCollapseAndConSatTheorem
