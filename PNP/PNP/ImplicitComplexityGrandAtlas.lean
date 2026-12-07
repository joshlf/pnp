/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/

import PNP.LeivantTieredWordRecFPEquiv
import PNP.LeivantMarionTieredPSpace
import PNP.BonfanteMarionSupInterpretations
import PNP.BoundedLinearLogicFPEquiv
import PNP.LightLinearLogicFPEquiv
import PNP.HofmannLFPLCharacterization
import PNP.ElementaryLinearLogicEquiv
import PNP.ElementaryLinearLogicNorm

/-!
# Unified Seven-Paradigm Implicit Computational Complexity Grand Atlas

This module synthesizes seven independent machine-free characterizations of deterministic
polynomial time (`BMPolyTimeFn` / `FP`) together with the three-tier super-`FP` implicit
complexity ladder (`FP ⊆ PSPACE ⊆ ELEMENTARY ⊊ Tower`) over physical clocked 3-symbol
`BinaryMachine` transducers (`PNP.BinaryMachine`).

## Main Results

1. **Seven-Way Machine-Free `FP` Equivalence (`implicit_complexity_seven_way_fp_equiv`):**
   Unifies seven independent characterizations of `BMPolyTimeFn F` for every binary word function
   `F : Word → Word`:
   - Bellantoni–Cook safe recursion (`InBCFunc F`, *Comput. Complex.* 1992);
   - Leivant predicative `k`-tier word recurrence (`∀ k ≥ 1, InTieredWordComputable k F`,
     *POPL* 1993 / *Inf. Comput.* 1994);
   - Bonfante–Marion–Moyen polynomial sup-interpretations plus predicative path ordering
     (`InSupInterpFOPComputable F`, *TCS* 2011; Marion *LICS* 2003);
   - Girard–Scedrov–Scott Bounded Linear Logic (`InBLLComputable F`, *TCS* 1992);
   - Lafont Soft Linear Logic (`InSLLComputable F`, *TCS* 2004);
   - Girard / Asperti–Roversi Light Linear Logic (`InLLLComputable F`, *Inf. Comput.* 1998 /
     *TOCL* 2002);
   - Hofmann `LFPL₁` affine heap-allocated recursion with polynomial diamonds
     (`LFPL1WithPolyDiamonds F`, *LICS* 2000), alongside non-size-increasing `LFPL1ScratchPreserving`.
2. **Physical `PSPACE ⊆ ELEMENTARY` (`inBM_pspace_implies_bmElementaryBoolFn`):**
   Bridges `BMPSpaceWitness` (`2 ^ (timeCoeff * S)` transitions) via `BinaryMachine.evaluate_spec`
   to Kalmár elementary deciders (`BMElementaryBoolFn`) and stratified `ELL2` (`ELLComputable`).
3. **Super-`FP` Implicit Complexity Ladder & Grand Synthesis
   (`implicit_complexity_super_fp_ladder`, `implicit_complexity_seven_way_fp_and_pspace_atlas`):**
   Chains `FP ⊆ PSPACE` (`InTieredSubstPSpace L ↔ InBM_PSPACE L`, Leivant–Marion *Inf. Comput.*
   1997), `PSPACE ⊆ ELEMENTARY` (`ELLComputable ↔ BMElementaryFn`, Girard 1998 / Danos–Joinet
   2003), and strict separations witnessing why each stratification discipline is essential
   (`exp2Unstrat` / `iterTowerUnstrat`, `expTreeCountProg` / `loopIdProg`, and `ell_vs_ll_tower_separation`).

## Prior Art & Contribution

In external proof assistants, Heraud & Nowak (*ITP* 2011) formalized Bellantoni–Cook's two-sort
function algebra against Cobham's `PV` in Coq, Férée, Hainry, Hoyrup, & Péchoux (*CPP* 2018)
formalized first-order polynomial quasi-interpretations in Coq, and Glover & Hoffmann (*LICS*
2026) mechanized `LFPL` in Istari. Here all seven `FP` characterizations, Leivant–Marion
parameter-substitution `PSPACE`, Bonfante–Marion–Moyen sup-interpretations, and `ELL2` / `LL2`
tower separations are unified over a single physical `BinaryMachine` model in Lean 4.
-/

namespace PNP.ImplicitComplexityGrandAtlas

open PNP.BellantoniCookSafeRecCore
open PNP.HeytingFPBinaryBridge
open PNP.LeivantTieredWordRecCore
open PNP.LeivantTieredWordRecFPEquiv
open PNP.BonfanteMarionSupInterpretations
open PNP.HofmannLFPLCharacterization
open PNP.ElementaryLinearLogic

/-! ## Section 1: Elementary Tower Bridges (`PSPACE ⊆ ELEMENTARY = ELL2`) -/

section PSpaceToElementary

private theorem nat_le_two_pow : ∀ n : Nat, n ≤ 2 ^ n
  | 0 => Nat.zero_le 1
  | n + 1 => by
      have ih := nat_le_two_pow n
      have hpos : 1 ≤ 2 ^ n := Nat.one_le_pow n 2 (by decide)
      rw [Nat.pow_succ]
      omega

private theorem poly_bound_le_iterExp2 (c k n : Nat) :
    c * (n + 1) ^ k ≤ iterExp 2 (n + c + k + 2) := by
  have h1 : n + 1 ≤ 2 ^ (n + 1) := nat_le_two_pow (n + 1)
  have h2 : (n + 1) ^ k ≤ 2 ^ ((n + 1) * k) := by
    calc (n + 1) ^ k ≤ (2 ^ (n + 1)) ^ k := Nat.pow_le_pow_left h1 k
      _ = 2 ^ ((n + 1) * k) := (Nat.pow_mul 2 (n + 1) k).symm
  have h3 : c ≤ 2 ^ c := nat_le_two_pow c
  have h4 : c * (n + 1) ^ k ≤ 2 ^ (c + (n + 1) * k) := by
    calc c * (n + 1) ^ k ≤ 2 ^ c * 2 ^ ((n + 1) * k) := Nat.mul_le_mul h3 h2
      _ = 2 ^ (c + (n + 1) * k) := (Nat.pow_add 2 c ((n + 1) * k)).symm
  have hmul : (n + 1) * k ≤ 2 ^ (n + 1) * 2 ^ k :=
    Nat.mul_le_mul (nat_le_two_pow (n + 1)) (nat_le_two_pow k)
  have hmul2 : c + (n + 1) * k ≤ 2 ^ (n + c + k + 2) := by
    have hpow : 2 ^ (n + 1) * 2 ^ k = 2 ^ (n + k + 1) := by
      rw [← Nat.pow_add, show n + 1 + k = n + k + 1 by omega]
    have hpow2 : 2 ^ (n + k + 1) ≤ 2 ^ (n + c + k + 1) :=
      Nat.pow_le_pow_right (by decide) (by omega)
    have hc : c ≤ 2 ^ (n + c + k + 1) :=
      Nat.le_trans h3 (Nat.pow_le_pow_right (by decide) (by omega))
    calc c + (n + 1) * k ≤ 2 ^ (n + c + k + 1) + 2 ^ (n + c + k + 1) :=
          Nat.add_le_add hc (Nat.le_trans hmul (hpow ▸ hpow2))
      _ = 2 ^ (n + c + k + 2) := by
          rw [show n + c + k + 2 = (n + c + k + 1) + 1 by omega, Nat.pow_succ]
          omega
  exact Nat.le_trans h4 (Nat.pow_le_pow_right (by decide) hmul2)

/-- Every deterministic polynomial-space `BinaryMachine` decider runs within a fixed height-`3`
iterated exponential clock `iterExp 3 (|x| + shift)`, witnessing `BMElementaryBoolFn L`. -/
theorem inBM_pspace_implies_bmElementaryBoolFn {L : Word → Bool}
    (hL : LeivantMarionTieredPSpace.InBM_PSPACE L) :
    BMElementaryBoolFn L := by
  rcases hL with ⟨w⟩
  let cCoeff := w.timeCoeff * (w.spaceCoeff + 1) + 1
  let dDeg := w.spaceDeg + 1
  let shift := cCoeff + dDeg + 2
  refine ⟨⟨w.prog, 3, shift, fun x => ?_⟩⟩
  rcases w.spec x with ⟨t, ht, final, he, _, _, ho⟩
  let S := w.spaceCoeff * (x.length + 1) ^ w.spaceDeg + x.length + 1
  have hpow1 : (x.length + 1) ^ w.spaceDeg ≤ (x.length + 1) ^ dDeg :=
    Nat.pow_le_pow_right (Nat.succ_pos _) (Nat.le_succ _)
  have hpow2 : x.length + 1 ≤ (x.length + 1) ^ dDeg :=
    Nat.le_self_pow (Nat.succ_ne_zero _) _
  have hS : S ≤ (w.spaceCoeff + 1) * (x.length + 1) ^ dDeg := by
    dsimp only [S]
    calc w.spaceCoeff * (x.length + 1) ^ w.spaceDeg + x.length + 1
        = w.spaceCoeff * (x.length + 1) ^ w.spaceDeg + (x.length + 1) := by omega
      _ ≤ w.spaceCoeff * (x.length + 1) ^ dDeg + (x.length + 1) ^ dDeg :=
            Nat.add_le_add (Nat.mul_le_mul_left _ hpow1) hpow2
      _ = (w.spaceCoeff + 1) * (x.length + 1) ^ dDeg := by
            rw [Nat.add_mul, Nat.one_mul]
  have hMul : w.timeCoeff * S ≤ cCoeff * (x.length + 1) ^ dDeg := by
    calc w.timeCoeff * S
        ≤ w.timeCoeff * ((w.spaceCoeff + 1) * (x.length + 1) ^ dDeg) :=
            Nat.mul_le_mul_left _ hS
      _ = (w.timeCoeff * (w.spaceCoeff + 1)) * (x.length + 1) ^ dDeg := by
            rw [Nat.mul_assoc]
      _ ≤ cCoeff * (x.length + 1) ^ dDeg :=
            Nat.mul_le_mul_right _ (by dsimp only [cCoeff]; omega)
  have hExp2 : w.timeCoeff * S ≤ iterExp 2 (x.length + shift) := by
    simpa [shift, Nat.add_assoc] using Nat.le_trans hMul (poly_bound_le_iterExp2 cCoeff dDeg x.length)
  have hExp3 : 2 ^ (w.timeCoeff * S) ≤ iterExp 3 (x.length + shift) :=
    Nat.pow_le_pow_right (by decide) hExp2
  exact (BinaryMachine.evaluate_spec w.prog x (iterExp 3 (x.length + shift)) (L x)).mpr
    ⟨t, Nat.le_trans ht hExp3, final, he, ho⟩

/-- Every `InBM_PSPACE` decision predicate has its characteristic word function
`fun x => [L x]` computable in stratified second-order Elementary Linear Logic (`ELL2`). -/
theorem inBM_pspace_implies_ellComputable {L : Word → Bool}
    (hL : LeivantMarionTieredPSpace.InBM_PSPACE L) :
    ELLComputable (fun x => [L x]) :=
  bmElementaryBoolFn_implies_ellComputable (inBM_pspace_implies_bmElementaryBoolFn hL)

/-- Every `InBM_PSPACE` decision predicate has its characteristic word function
`fun x => [L x]` computable by a physical Kalmár elementary-time transducer (`BMElementaryFn`). -/
theorem inBM_pspace_implies_bmElementaryFn {L : Word → Bool}
    (hL : LeivantMarionTieredPSpace.InBM_PSPACE L) :
    BMElementaryFn (fun x => [L x]) :=
  (ellComputable_iff_bmElementaryFn (fun x => [L x])).mp (inBM_pspace_implies_ellComputable hL)

end PSpaceToElementary

/-! ## Section 2: Seven-Way Machine-Free `FP` Equivalence -/

section SevenWayFP

/-- All positive predicative word-recurrence tiers (`∀ k ≥ 1, InTieredWordComputable k F`)
coincide with `BMPolyTimeFn F`. -/
theorem tieredWord_all_tiers_iff_fp (F : Word → Word) :
    (∀ k : Nat, 1 ≤ k → InTieredWordComputable k F) ↔ BMPolyTimeFn F :=
  ⟨fun h => (leivant_tiered_word_rec_iff_fp 1 (Nat.le_refl 1) F).1.mp (h 1 (Nat.le_refl 1)),
   fun h k hk => (leivant_tiered_word_rec_iff_fp k hk F).1.mpr h⟩

/-- **Seven-Way Machine-Free `FP` Equivalence (`implicit_complexity_seven_way_fp_equiv`):**
For every binary word function `F : Word → Word`, physical clocked `BinaryMachine` polynomial time
(`BMPolyTimeFn F`) is equivalent to seven independent implicit complexity characterizations:
1. Bellantoni–Cook safe recursion (`InBCFunc F`);
2. Leivant predicative `k`-tier word recurrence (`∀ k ≥ 1, InTieredWordComputable k F`);
3. Bonfante–Marion–Moyen polynomial sup-interpretations plus predicative path ordering
   (`InSupInterpFOPComputable F`);
4. Girard–Scedrov–Scott Bounded Linear Logic (`InBLLComputable F`);
5. Lafont Soft Linear Logic (`InSLLComputable F`);
6. Girard / Asperti–Roversi Light Linear Logic (`InLLLComputable F`);
7. Hofmann `LFPL₁` with polynomial diamond supply (`LFPL1WithPolyDiamonds F`), paired with exact
   non-size-increasing scratch-preserving `LFPL1ScratchPreserving F ↔ BMPolyTimeFn F ∧ NonSizeIncreasing F`. -/
theorem implicit_complexity_seven_way_fp_equiv (F : Word → Word) :
    (BMPolyTimeFn F ↔ BellantoniCookFPCharacterization.InBCFunc F) ∧
    (BMPolyTimeFn F ↔ ∀ k : Nat, 1 ≤ k → InTieredWordComputable k F) ∧
    (BMPolyTimeFn F ↔ InSupInterpFOPComputable F) ∧
    (BMPolyTimeFn F ↔ BoundedLinearLogic.InBLLComputable F) ∧
    (BMPolyTimeFn F ↔ SoftLinearLogic.InSLLComputable F) ∧
    (BMPolyTimeFn F ↔ LightLinearLogic.InLLLComputable F) ∧
    (BMPolyTimeFn F ↔ LFPL1WithPolyDiamonds F) ∧
    (LFPL1ScratchPreserving F ↔ BMPolyTimeFn F ∧ NonSizeIncreasing F) :=
  ⟨(BellantoniCookFPCharacterization.bellantoni_cook_fp_equivalence F).2.2.symm,
   (tieredWord_all_tiers_iff_fp F).symm,
   (supInterp_predicative_iff_fp F).symm,
   (BoundedLinearLogic.girard_scedrov_scott_bll_iff_fp F).symm,
   (SoftLinearLogic.lafont_soft_linear_logic_iff_fp F).symm,
   (LightLinearLogic.girard_light_linear_logic_iff_fp F).symm,
   bmPolyTimeFn_iff_lfpl1_with_poly_diamonds F,
   lfpl1_computable_iff_nonSizeIncreasing_bmFP F⟩

end SevenWayFP

/-! ## Section 3: Super-`FP` Complexity Ladder & Grand Synthesis -/

section GrandAtlas

/-- **Three-Tier Super-`FP` Implicit Complexity Ladder (`implicit_complexity_super_fp_ladder`):**
Establishes the full containment hierarchy together with strict necessity separations:
1. **`FP ⊆ PSPACE`:** Every predicate computable in `k`-tier predicative word recurrence (or in
   `BMPolyTimeFn`) is decidable in `InBM_PSPACE`.
2. **`PSPACE = Leivant–Marion Tiered Recurrence + Parameter Substitution`:**
   `InBM_PSPACE L ↔ InTieredSubstPSpace L`.
3. **`PSPACE ⊆ ELEMENTARY = ELL2`:**
   `InBM_PSPACE L → ELLComputable (fun x => [L x]) ∧ BMElementaryFn (fun x => [L x])` and
   `ELLComputable f ↔ BMElementaryFn f`.
4. **Strict Stratification Separations:**
   - Dropping tier stratification in `UnstratifiedWordProg` computes `2 ^ |w|` and `wordTower d |w|`
     outside `BMPolyTimeFn` and `InTieredWordComputable k` (`unstratified_rec_strictly_exceeds_fp`);
   - Dropping `PolySupInterp` in `FOPProgram` (`expTreeCountProg`) preserves `LMPOTerminating` yet
     computes `2 ^ |w|` outside `BMPolyTimeFn` and `PredicativePathOrder`, while dropping
     `PredicativePathOrder` (`loopIdProg`) preserves additive `PolySupInterp` yet diverges;
   - Restoring full `LL` dereliction + digging recovers `tower n` cut-elimination blowup strictly
     exceeding every fixed-depth `ELL2` envelope (`ell_vs_ll_tower_separation`,
     `dereliction_digging_recovers_tower_growth`). -/
theorem implicit_complexity_super_fp_ladder :
    (∀ (k : Nat) (L : Word → Bool),
      InTieredWordComputable k (fun x => [L x]) → LeivantMarionTieredPSpace.InBM_PSPACE L) ∧
    (∀ (L : Word → Bool),
      BMPolyTimeFn (fun x => [L x]) → LeivantMarionTieredPSpace.InBM_PSPACE L) ∧
    (∀ (L : Word → Bool),
      LeivantMarionTieredPSpace.InBM_PSPACE L ↔ LeivantMarionTieredPSpace.InTieredSubstPSpace L) ∧
    (∀ (L : Word → Bool),
      LeivantMarionTieredPSpace.InBM_PSPACE L →
        ELLComputable (fun x => [L x]) ∧ BMElementaryFn (fun x => [L x])) ∧
    (∀ (f : Word → Word), ELLComputable f ↔ BMElementaryFn f) ∧
    (¬ BMPolyTimeFn (fun w => evalUnstrat exp2Unstrat (fun _ => w)) ∧
      ∀ k : Nat, ¬ InTieredWordComputable k (fun w => evalUnstrat exp2Unstrat (fun _ => w))) ∧
    (∀ d : Nat, 1 ≤ d →
      ¬ BMPolyTimeFn (fun w => evalUnstrat (iterTowerUnstrat d) (fun _ => w)) ∧
      ∀ k : Nat, ¬ InTieredWordComputable k
        (fun w => evalUnstrat (iterTowerUnstrat d) (fun _ => w))) ∧
    (Nonempty (LMPOTerminating expTreeCountProg) ∧
      (∀ w : Word, EvalFOP expTreeCountProg (.call expTreeCountProg.main [wordToTerm w])
        (fun _ => []) (List.replicate (2 ^ w.length) false)) ∧
      ¬ (∃ _ : PolySupInterp expTreeCountProg, True) ∧
      ¬ (∃ _ : PredicativePathOrder expTreeCountProg, True) ∧
      ¬ BMPolyTimeFn (fun w => List.replicate (2 ^ w.length) false)) ∧
    (Nonempty (PolySupInterp loopIdProg) ∧
      (∀ w v : Word, ¬ EvalFOP loopIdProg (.call loopIdProg.main [wordToTerm w]) (fun _ => []) v) ∧
      ¬ (∃ _ : PredicativePathOrder loopIdProg, True) ∧
      ¬ (∃ _ : LMPOTerminating loopIdProg, True)) ∧
    (∀ d : Nat,
      (∀ {Δ : List ELLTy} {Γ : List (Option ELLTy)} {A : ELLTy} {t : ELLTerm},
        HasType Δ Γ t A → boxDepth t ≤ d →
        ∃ nf k, ELLSteps t nf ∧ IsNormal nf ∧
          k ≤ iterExp d ((fullSize t + 4) ^ 3) ∧
          fullSize nf ≤ iterExp d ((fullSize t + 4) ^ 3)) ∧
      (∃ N : Nat, ∀ n ≥ N,
        let t := LLTerm.app towerLL (churchNatLL n)
        let nf := churchNatLL (StatmanOrevkovNonelementarySpeedup.tower n)
        LLHasType [] [] t natLLTy ∧ LLSteps t nf ∧ IsLLNormal nf ∧
        iterExp d ((llSize t + 4) ^ 3) < llSize nf)) :=
  ⟨fun _ _ hL => LeivantMarionTieredPSpace.inTieredWordComputable_implies_inBM_PSPACE hL,
   fun _ hL =>
     LeivantMarionTieredPSpace.inTieredWordComputable_implies_inBM_PSPACE
       (bmPolyTimeFn_to_inTieredWordComputable_one hL),
   LeivantMarionTieredPSpace.inBM_pspace_iff_tieredSubstRec,
   fun _ hL => ⟨inBM_pspace_implies_ellComputable hL, inBM_pspace_implies_bmElementaryFn hL⟩,
   ellComputable_iff_bmElementaryFn,
   unstratified_rec_strictly_exceeds_fp.2.1,
   unstratified_rec_strictly_exceeds_fp.2.2,
   bonfante_marion_sup_interp_synthesis.2.1,
   bonfante_marion_sup_interp_synthesis.2.2,
   ell_vs_ll_tower_separation⟩

/-- **Unified Implicit Computational Complexity Grand Atlas
(`implicit_complexity_seven_way_fp_and_pspace_atlas`):**
Master synthesis theorem combining:
1. All seven machine-free characterizations of `BMPolyTimeFn F` (`InBCFunc`,
   `∀ k ≥ 1, InTieredWordComputable k`, `InSupInterpFOPComputable`, `InBLLComputable`,
   `InSLLComputable`, `InLLLComputable`, `LFPL1WithPolyDiamonds`) plus exact non-size-increasing
   `LFPL1ScratchPreserving`;
2. The complete three-tier super-`FP` ladder `FP ⊆ PSPACE = TieredSubstRec ⊆ ELEMENTARY = ELL2`
   plus strict witnesses (`exp2Unstrat`/`iterTowerUnstrat`, `expTreeCountProg`/`loopIdProg`, and
   `ell_vs_ll_tower_separation`). -/
theorem implicit_complexity_seven_way_fp_and_pspace_atlas :
    (∀ F : Word → Word,
      (BMPolyTimeFn F ↔ BellantoniCookFPCharacterization.InBCFunc F) ∧
      (BMPolyTimeFn F ↔ ∀ k : Nat, 1 ≤ k → InTieredWordComputable k F) ∧
      (BMPolyTimeFn F ↔ InSupInterpFOPComputable F) ∧
      (BMPolyTimeFn F ↔ BoundedLinearLogic.InBLLComputable F) ∧
      (BMPolyTimeFn F ↔ SoftLinearLogic.InSLLComputable F) ∧
      (BMPolyTimeFn F ↔ LightLinearLogic.InLLLComputable F) ∧
      (BMPolyTimeFn F ↔ LFPL1WithPolyDiamonds F) ∧
      (LFPL1ScratchPreserving F ↔ BMPolyTimeFn F ∧ NonSizeIncreasing F)) ∧
    ((∀ (k : Nat) (L : Word → Bool),
        InTieredWordComputable k (fun x => [L x]) → LeivantMarionTieredPSpace.InBM_PSPACE L) ∧
      (∀ (L : Word → Bool),
        BMPolyTimeFn (fun x => [L x]) → LeivantMarionTieredPSpace.InBM_PSPACE L) ∧
      (∀ (L : Word → Bool),
        LeivantMarionTieredPSpace.InBM_PSPACE L ↔ LeivantMarionTieredPSpace.InTieredSubstPSpace L) ∧
      (∀ (L : Word → Bool),
        LeivantMarionTieredPSpace.InBM_PSPACE L →
          ELLComputable (fun x => [L x]) ∧ BMElementaryFn (fun x => [L x])) ∧
      (∀ (f : Word → Word), ELLComputable f ↔ BMElementaryFn f) ∧
      (¬ BMPolyTimeFn (fun w => evalUnstrat exp2Unstrat (fun _ => w)) ∧
        ∀ k : Nat, ¬ InTieredWordComputable k (fun w => evalUnstrat exp2Unstrat (fun _ => w))) ∧
      (∀ d : Nat, 1 ≤ d →
        ¬ BMPolyTimeFn (fun w => evalUnstrat (iterTowerUnstrat d) (fun _ => w)) ∧
        ∀ k : Nat, ¬ InTieredWordComputable k
          (fun w => evalUnstrat (iterTowerUnstrat d) (fun _ => w))) ∧
      (Nonempty (LMPOTerminating expTreeCountProg) ∧
        (∀ w : Word, EvalFOP expTreeCountProg (.call expTreeCountProg.main [wordToTerm w])
          (fun _ => []) (List.replicate (2 ^ w.length) false)) ∧
        ¬ (∃ _ : PolySupInterp expTreeCountProg, True) ∧
        ¬ (∃ _ : PredicativePathOrder expTreeCountProg, True) ∧
        ¬ BMPolyTimeFn (fun w => List.replicate (2 ^ w.length) false)) ∧
      (Nonempty (PolySupInterp loopIdProg) ∧
        (∀ w v : Word,
          ¬ EvalFOP loopIdProg (.call loopIdProg.main [wordToTerm w]) (fun _ => []) v) ∧
        ¬ (∃ _ : PredicativePathOrder loopIdProg, True) ∧
        ¬ (∃ _ : LMPOTerminating loopIdProg, True)) ∧
      (∀ d : Nat,
        (∀ {Δ : List ELLTy} {Γ : List (Option ELLTy)} {A : ELLTy} {t : ELLTerm},
          HasType Δ Γ t A → boxDepth t ≤ d →
          ∃ nf k, ELLSteps t nf ∧ IsNormal nf ∧
            k ≤ iterExp d ((fullSize t + 4) ^ 3) ∧
            fullSize nf ≤ iterExp d ((fullSize t + 4) ^ 3)) ∧
        (∃ N : Nat, ∀ n ≥ N,
          let t := LLTerm.app towerLL (churchNatLL n)
          let nf := churchNatLL (StatmanOrevkovNonelementarySpeedup.tower n)
          LLHasType [] [] t natLLTy ∧ LLSteps t nf ∧ IsLLNormal nf ∧
          iterExp d ((llSize t + 4) ^ 3) < llSize nf))) :=
  ⟨implicit_complexity_seven_way_fp_equiv, implicit_complexity_super_fp_ladder⟩

end GrandAtlas

end PNP.ImplicitComplexityGrandAtlas
