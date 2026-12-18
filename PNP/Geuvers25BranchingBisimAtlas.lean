/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/

import PNP.Geuvers25BranchingApartnessTheorem

/-!
# Positive HML for Branching Bisimulation: Master Atlas and Sharpness Controls (Geuvers & Golov 2025)

Pure Core Lean 4 atlas (`0` external libraries) unifying the complete formalization of
Herman Geuvers and Komi Golov, *"Positive Hennessy-Milner Logic for Branching Bisimulation"*
(*Logical Methods in Computer Science*, Vol. 21, Issue 4, pp. 14:1-14:24, 2025,
`doi:10.46298/lmcs-21(4:14)2025`, `arXiv:2210.07380v6`), integrating:

1. **Module 1 (`PNP.Geuvers25StrongPHMLCore`):** Strong LTSs, HML, PHML normal form (`Thm. 1.10`),
   directed strong bisimulation (`Thm. 1.13`), inductive apartness (`Lem. 1.16`), directed strong
   Hennessy-Milner theorems (`Thms. 1.14, 1.17, 1.5`), and Example 1.9.
2. **Module 2 (`PNP.Geuvers25PHMLUEliminationCore`):** Silent-step `LTSTau`, `GuardedTauPath`,
   `HMLU`/`PHMLU`, silent transfer (`Lem. 2.9`), left-positivity (`Lem. 2.11`), Example 2.7,
   `NRS(I)` sequence compression (`Lems. A.2-A.6`), and `HMLU`-to-`PHMLU` elimination
   (`Thm. 2.14 / A.7`, `Cors. 2.15-2.17`).
3. **Module 3 (`PNP.Geuvers25BranchingApartnessTheorem`):** Branching bisimulation (`Def. 2.5`),
   directed branching bisimulation and apartness (`Lems. 2.19, 2.22, 2.23`, `Thms. 2.20, 2.24,
   2.26`, `Cor. 2.27`, guarded `Thm. 2.6`), unconditional coinductive `Thm. 2.28` (`R1`, `R2`,
   `S`), Section 2.4 process-sum controls, and Appendix B constructive witness synthesizer
   (`ApartDeriv`, `SatWitness`, `decideSatWitness`, `phmluToApartness`, Examples 2.25 & B.1).
4. **Module 4 (`PNP.Geuvers25BranchingBisimAtlas`):**
   - Non-image-finite sharpness witness `infBranchLTS` (`[Geuvers25-P2-1]`): `baseV` and `baseU`
     share identical full `HMLU` and `PHMLU` theories while remaining apart (`baseV #>_db baseU`),
     proving sharpness of `ImageFinite` and why unconditional `Thm. 2.28` must bypass `ThP`.
   - Section 2.4 (`[Geuvers25-P2-2]`) and `Thm. 2.6` (`[Geuvers25-P2-3]`) boundary controls.
   - Unified `Geuvers25PaperBundle` and `geuvers25_master_atlas`.
-/

set_option autoImplicit false

namespace PNP.Geuvers25

open PNP.Huet80AbstractRewritingCore
open PNP.Kildall73SemilatticeCFGCore

universe u v

/-! ## Section 1: Non-Image-Finite Sharpness Witness (`infBranchLTS`, `[Geuvers25-P2-1]`) -/

/-- State space for the canonical infinitely-branching sharpness LTS (`infBranchLTS`): finite
visible chains `chain n`, self-looping `omega`, `baseU` (branching to all `chain n`), and
`baseV` (branching to all `chain n` plus `omega`). -/
inductive InfBranchState : Type where
  -- Finite `n`-step visible chain state.
  | chain : Nat -> InfBranchState
  -- Infinite self-looping state `omega -> omega`.
  | omega : InfBranchState
  -- State branching to `chain n` for every `n : Nat`.
  | baseU : InfBranchState
  -- State branching to `chain n` for every `n : Nat` and to `omega`.
  | baseV : InfBranchState
  deriving DecidableEq

/-- Infinitely-branching `LTSTau` with no silent transitions (`tau := False`). -/
def infBranchLTS : LTSTau InfBranchState Unit where
  base := { step := fun _ x y =>
    match x, y with
    | .chain (n + 1), .chain m => m = n
    | .omega, .omega => True
    | .baseU, .chain _ => True
    | .baseV, .chain _ => True
    | .baseV, .omega => True
    | _, _ => False }
  tau _ _ := False

/-- Syntactic modal depth of an `HMLU` formula. -/
def hmluDepth {A : Type v} : HMLU A -> Nat
  | .top => 0
  | .neg phi => hmluDepth phi
  | .conj p1 p2 => max (hmluDepth p1) (hmluDepth p2)
  | .untilMod delta _ psi => max (hmluDepth delta) (hmluDepth psi) + 1

private theorem infBranch_tauStar_eq {s t : InfBranchState}
    (h : infBranchLTS.tauStar s t) : t = s := by
  rcases RedStar.cases_head h with rfl | htail
  . rfl
  . cases htail with | intro _ hw => exact False.elim hw.1

private theorem infBranch_sat_until_iff (s : InfBranchState) (delta : HMLU Unit)
    (alpha : Option Unit) (psi : HMLU Unit) :
    HMLU.sat infBranchLTS s (.untilMod delta alpha psi) <->
      HMLU.sat infBranchLTS s delta /\
      (match alpha with
       | none => HMLU.sat infBranchLTS s psi
       | some () => exists s'', infBranchLTS.base.step () s s'' /\ HMLU.sat infBranchLTS s'' psi) := by
  constructor
  . intro (Exists.intro s' (Exists.intro s'' (And.intro hgp (And.intro hstep hs''))))
    have hs' : s' = s := infBranch_tauStar_eq hgp.to_tauStar; subst hs'
    refine And.intro hgp.1 ?_
    cases alpha with
    | none => rcases hstep with rfl | htau; exact hs''; exact False.elim htau
    | some u => cases u; exact Exists.intro s'' (And.intro hstep hs'')
  . intro (And.intro hd hrest)
    cases alpha with
    | none => exact Exists.intro s (Exists.intro s
        (And.intro (GuardedTauPath.refl hd) (And.intro (Or.inl rfl) hrest)))
    | some u =>
      cases u
      cases hrest with | intro s'' hs'' =>
        exact Exists.intro s (Exists.intro s'' (And.intro (GuardedTauPath.refl hd) hs''))

/-- Modal-depth equivalence on `infBranchLTS`: every `HMLU` formula of modal depth `<= d` holds
at `chain d` iff it holds at `omega`. -/
theorem infBranch_chain_depth_equiv :
    forall (phi : HMLU Unit) (d : Nat), hmluDepth phi <= d ->
      (HMLU.sat infBranchLTS (.chain d) phi <-> HMLU.sat infBranchLTS .omega phi)
  | .top, _, _ => Iff.rfl
  | .neg psi, d, h => not_congr (infBranch_chain_depth_equiv psi d h)
  | .conj p1 p2, d, h => and_congr
      (infBranch_chain_depth_equiv p1 d (Nat.le_trans (Nat.le_max_left _ _) h))
      (infBranch_chain_depth_equiv p2 d (Nat.le_trans (Nat.le_max_right _ _) h))
  | .untilMod delta alpha psi, 0, h => False.elim (Nat.not_succ_le_zero _ h)
  | .untilMod delta alpha psi, k + 1, h => by
    have hk : max (hmluDepth delta) (hmluDepth psi) <= k := Nat.le_of_succ_le_succ h
    have hd_k1 : hmluDepth delta <= k + 1 := Nat.le_trans (Nat.le_max_left _ _) (Nat.le_succ_of_le hk)
    have hp_k : hmluDepth psi <= k := Nat.le_trans (Nat.le_max_right _ _) hk
    have hp_k1 : hmluDepth psi <= k + 1 := Nat.le_succ_of_le hp_k
    rw [infBranch_sat_until_iff, infBranch_sat_until_iff]
    cases alpha with
    | none =>
      exact and_congr (infBranch_chain_depth_equiv delta (k + 1) hd_k1)
        (infBranch_chain_depth_equiv psi (k + 1) hp_k1)
    | some u =>
      cases u
      refine and_congr (infBranch_chain_depth_equiv delta (k + 1) hd_k1) ?_
      constructor
      . intro (Exists.intro s'' hs'')
        cases s'' with
        | chain m =>
          cases hs''.1
          exact Exists.intro .omega (And.intro trivial ((infBranch_chain_depth_equiv psi k hp_k).mp hs''.2))
        | omega | baseU | baseV => exact False.elim hs''.1
      . intro (Exists.intro s'' hs'')
        cases s'' with
        | omega =>
          exact Exists.intro (.chain k) (And.intro rfl ((infBranch_chain_depth_equiv psi k hp_k).mpr hs''.2))
        | chain _ | baseU | baseV => exact False.elim hs''.1

/-- In `infBranchLTS`, states `baseV` and `baseU` have identical full `HMLU` theories
(`Th(baseV) = Th(baseU)`). -/
theorem infBranch_base_hmlu_equiv :
    forall phi : HMLU Unit,
      HMLU.sat infBranchLTS .baseV phi <-> HMLU.sat infBranchLTS .baseU phi
  | .top => Iff.rfl
  | .neg psi => not_congr (infBranch_base_hmlu_equiv psi)
  | .conj p1 p2 => and_congr (infBranch_base_hmlu_equiv p1) (infBranch_base_hmlu_equiv p2)
  | .untilMod delta alpha psi => by
    rw [infBranch_sat_until_iff, infBranch_sat_until_iff]
    cases alpha with
    | none => exact and_congr (infBranch_base_hmlu_equiv delta) (infBranch_base_hmlu_equiv psi)
    | some u =>
      cases u
      refine and_congr (infBranch_base_hmlu_equiv delta) ?_
      constructor
      . intro (Exists.intro s'' hs'')
        cases s'' with
        | chain n => exact Exists.intro (.chain n) (And.intro trivial hs''.2)
        | omega =>
          let d := hmluDepth psi
          exact Exists.intro (.chain d) (And.intro trivial
            ((infBranch_chain_depth_equiv psi d (Nat.le_refl _)).mpr hs''.2))
        | baseU | baseV => exact False.elim hs''.1
      . intro (Exists.intro s'' hs'')
        cases s'' with
        | chain n => exact Exists.intro (.chain n) (And.intro trivial hs''.2)
        | omega | baseU | baseV => exact False.elim hs''.1

/-- Consequently, `baseV` and `baseU` also share identical positive `PHMLU` theories
(`ThP(baseV) = ThP(baseU)`). -/
theorem infBranch_base_phmlu_equiv (phi : PHMLU Unit) :
    PHMLU.sat infBranchLTS .baseV phi <-> PHMLU.sat infBranchLTS .baseU phi :=
  infBranch_base_hmlu_equiv phi.toHMLU

/-- For every `n : Nat`, `omega` is directed branching apart from `chain n`. -/
theorem infBranch_omega_apart_chain :
    forall n : Nat, DirBranchingApart infBranchLTS .omega (.chain n)
  | 0 =>
    DirBranchingApart.step (s' := .omega) (s'' := .omega) (alpha := some ())
      (And.intro (RedStar.refl _) trivial) (fun t' t'' ht => by
        have ht' := infBranch_tauStar_eq ht.1; subst ht'
        cases t'' <;> exact False.elim ht.2)
  | n + 1 =>
    DirBranchingApart.step (s' := .omega) (s'' := .omega) (alpha := some ())
      (And.intro (RedStar.refl _) trivial) (fun t' t'' ht => by
        have ht' := infBranch_tauStar_eq ht.1; subst ht'
        cases t'' with
        | chain m => cases ht.2; exact Or.inr (Or.inl (infBranch_omega_apart_chain n))
        | omega | baseU | baseV => exact False.elim ht.2)

/-- `baseV` is directed branching apart from `baseU` (`baseV #>_db baseU`). -/
theorem infBranch_baseV_apart_baseU :
    DirBranchingApart infBranchLTS .baseV .baseU :=
  DirBranchingApart.step (s' := .baseV) (s'' := .omega) (alpha := some ())
    (And.intro (RedStar.refl _) trivial) (fun t' t'' ht => by
      have ht' := infBranch_tauStar_eq ht.1; subst ht'
      cases t'' with
      | chain n => exact Or.inr (Or.inl (infBranch_omega_apart_chain n))
      | omega | baseU | baseV => exact False.elim ht.2)

private def infBranchChainDepth : InfBranchState -> Nat
  | .chain n => n
  | _ => 0

private def infBranchMaxDepth (l : List InfBranchState) : Nat :=
  l.foldr (fun s acc => max (infBranchChainDepth s) acc) 0

private theorem infBranch_mem_le_max :
    forall (l : List InfBranchState) (x : InfBranchState),
      Membership.mem l x -> infBranchChainDepth x <= infBranchMaxDepth l
  | [], _, h => False.elim (List.not_mem_nil h)
  | a :: as, x, h => by
    cases List.mem_cons.mp h with
    | inl hxa =>
      subst hxa
      exact Nat.le_max_left _ _
    | inr hrest =>
      exact Nat.le_trans (infBranch_mem_le_max as x hrest) (Nat.le_max_right _ _)

/-- `infBranchLTS` is strictly non-image-finite (`baseU` has infinitely many `()`-successors). -/
theorem infBranch_not_imageFinite : Not infBranchLTS.ImageFinite := by
  intro hfin
  cases hfin.1 .baseU () with | intro l hl =>
    let k := infBranchMaxDepth l + 1
    have hmem : Membership.mem l (.chain k) := hl (.chain k) trivial
    have hle := infBranch_mem_le_max l (.chain k) hmem
    exact Nat.not_succ_le_self (infBranchMaxDepth l) hle

/-- **Sharpness & Unconditional `Thm. 2.28` Control (`[Geuvers25-P2-1]`):**
1. On `infBranchLTS`, `Th(baseV) = Th(baseU)` and `ThP(baseV) = ThP(baseU)`, yet
   `baseV #>_db baseU`, `~ (baseV ->_db baseU)`, `~ (baseV <->_b baseU)`, and
   `~ infBranchLTS.ImageFinite`.
2. This proves sharpness of `ImageFinite` in `Thms. 1.14, 1.17, 1.5, 2.24, 2.6` and shows why
   unconditional `thm2_28_branchingBisim_iff_dsb` must use coinductive `R1 + R2 + S` rather than
   `ThP` inclusion. -/
theorem geuvers25_p2_1_unconditional_thm2_28_and_sharpness :
    (forall phi : HMLU Unit,
      HMLU.sat infBranchLTS .baseV phi <-> HMLU.sat infBranchLTS .baseU phi) /\
    (forall phi : PHMLU Unit,
      PHMLU.sat infBranchLTS .baseV phi <-> PHMLU.sat infBranchLTS .baseU phi) /\
    DirBranchingApart infBranchLTS .baseV .baseU /\
    Not (DirBranchingBisim infBranchLTS .baseV .baseU) /\
    Not (BranchingBisim infBranchLTS .baseV .baseU) /\
    Not infBranchLTS.ImageFinite /\
    (forall {X : Type u} {A : Type v} (L : LTSTau X A) (p q : X),
      BranchingBisim L p q <-> DirStrongOrBranchingBisim L p q /\ DirStrongOrBranchingBisim L q p) :=
  And.intro infBranch_base_hmlu_equiv
    (And.intro infBranch_base_phmlu_equiv
      (And.intro infBranch_baseV_apart_baseU
        (And.intro ((lem2_22_dirBranchingApart_iff_not_bisim infBranchLTS .baseV .baseU).mp
            infBranch_baseV_apart_baseU)
          (And.intro (fun hb =>
              (lem2_22_dirBranchingApart_iff_not_bisim infBranchLTS .baseV .baseU).mp
                infBranch_baseV_apart_baseU ((thm2_20_branchingBisim_iff_dir infBranchLTS .baseV .baseU).mp hb).1)
            (And.intro infBranch_not_imageFinite (fun L p q => thm2_28_branchingBisim_iff_dsb L p q))))))

/-! ## Section 2: Section 2.4 Sum Controls & Positive Guard Witnesses (`[Geuvers25-P2-2..3]`) -/

/-- **Section 2.4 Sum Controls (`[Geuvers25-P2-2]`):**
Pairs the printed-diagram check (`u + v <->_b v` and `u + v ->_db v` for `u = a.0`,
`v = tau.(a.0 + b.0)`) with the repaired witness (`u' = a.0`, `v' = b.0 + tau.a.0`: `u' ->_db v'`,
`u' + v' #>_db v'`, `~ (u' + v' ->_db v')`, separated by `(<b> top) <a> top`). -/
theorem geuvers25_p2_2_sec24_controls :
    (let sumOrig := sumLTSTau u24LTS .u0 v24OrigLTS .v0
     BranchingBisim sumOrig .root (.inr .v0) /\ DirBranchingBisim sumOrig .root (.inr .v0)) /\
    (let sumRep := sumLTSTau u24LTS .u0 v24RepairedLTS .v0
     let sep : PHMLU Sec24Act := .untilDiff (PHMLU.dia (some .b) .top) (some .a) .top .bot
     DirBranchingBisim sumRep (.inl .u0) (.inr .v0) /\
     PHMLU.sat sumRep .root sep /\
     Not (PHMLU.sat sumRep (.inr .v0) sep) /\
     DirBranchingApart sumRep .root (.inr .v0) /\
     Not (DirBranchingBisim sumRep .root (.inr .v0))) :=
  And.intro sec24_printed_diagram_sum_bisim sec24_repaired_sum_counterexample

/-- **`Thm. 2.6` Guard & Concrete Witness Suite (`[Geuvers25-P2-3]`):**
Bundles guarded `Thm. 2.6` (`LTSTau.ImageFinite`) with Examples 1.9, 2.7, 2.25, and B.1. -/
theorem geuvers25_p2_3_imageFinite_positive_guard :
    (forall {X : Type u} {A : Type v} (L : LTSTau X A), L.ImageFinite ->
      forall s t : X, BranchingBisim L s t <->
        forall phi : HMLU A, HMLU.sat L s phi <-> HMLU.sat L t phi) /\
    (let phi : HMLU Ex27Act := .untilMod (.neg (HMLU.dia (some .a) .top)) (some .b) .top
     ex27LTS.tau .s .t /\ phi.isPos = false /\
     HMLU.sat ex27LTS .t phi /\ Not (HMLU.sat ex27LTS .s phi)) /\
    (PHML.sat ex19LTS .s (PHML.dia () (PHML.dia () .top)) /\
     Not (PHML.sat ex19LTS .t (PHML.dia () (PHML.dia () .top))) /\
     DirStrongBisim ex19LTS .r .t /\
     DirStrongApart ex19LTS .s .t) /\
    (apartnessToPHMLU ex225_deriv =
      PHMLU.untilDiff (PHMLU.dia (some Ex225Act.d) .top) (some Ex225Act.c) .top .bot /\
     DirBranchingApart ex225LTS .s .r) /\
    (PHMLU.sat exB1LTS .t0 exB1_phi /\ Not (PHMLU.sat exB1LTS .s0 exB1_phi) /\
     exists _ : ApartDeriv exB1LTS .t0 .s0, DirBranchingApart exB1LTS .t0 .s0) :=
  And.intro (fun L hfin s t => thm2_6_dnv95_branchingBisim_iff_th_eq L hfin s t)
    (And.intro ex27_non_positive_left_counterexample
      (And.intro (And.intro ex19_witness_separations.1
          (And.intro ex19_witness_separations.2.1
            (And.intro ex19_dirStrong_relations.1 ex19_dirStrong_relations.2.2.1)))
        (And.intro (And.intro ex225_witness_verification.1 ex225_witness_verification.2.2.2)
          exB1_synthesized_witness)))

/-! ## Section 3: Unified Paper Bundle & Master Atlas -/

/-- Master certification bundle unifying all four modules of Geuvers & Golov (2025):
strong HML/PHML (`Sec. 1`), `HMLU`-to-`PHMLU` elimination (`Sec. 2.1, App. A`), branching
apartness and Hennessy-Milner theorems (`Sec. 2.2-2.3`), unconditional `Thm. 2.28` and
Appendix B synthesis (`Sec. 2.4, App. B`), and `[Geuvers25-P2-1..3]` controls. -/
structure Geuvers25PaperBundle : Prop where
  -- Section 1: Strong HML negation collapse, PHML normal form, directed strong apartness/HML.
  sec1_strong_hml_phml :
    (forall {X : Type u} {A : Type v} (L : LTS X A) {s t : X},
      (forall phi : HML A, HML.Th L s phi -> HML.Th L t phi) ->
      forall phi : HML A, HML.Th L s phi <-> HML.Th L t phi) /\
    (forall {X : Type u} {A : Type v} (L : LTS X A) (phi : HML A) (s : X),
      HML.sat L s phi <-> HML.sat L s (PMConj.bigDisjHML (hmlToDNF phi))) /\
    (forall {X : Type u} {A : Type v} (L : LTS X A) (s t : X),
      StrongBisim L s t <-> DirStrongBisim L s t /\ DirStrongBisim L t s) /\
    (forall {X : Type u} {A : Type v} (L : LTS X A) (s t : X),
      DirStrongApart L s t <-> Not (DirStrongBisim L s t)) /\
    (forall {X : Type u} {A : Type v} (L : LTS X A), L.ImageFinite -> forall s t : X,
      (DirStrongApart L s t <-> exists phi : PHML A, PHML.sat L s phi /\ Not (PHML.sat L t phi)) /\
      (DirStrongBisim L s t <-> forall phi : PHML A, PHML.sat L s phi -> PHML.sat L t phi) /\
      (StrongBisim L s t <-> forall phi : HML A, HML.sat L s phi <-> HML.sat L t phi))
  -- Section 2.1 & Appendix A: Silent-step transfer, left-positivity, and PHMLU elimination.
  sec2_phmlu_elimination :
    (forall {X : Type u} {A : Type v} (L : LTSTau X A) (phi : HMLU A),
      (phi.isPos = true -> forall s t, L.tau s t -> HMLU.sat L t phi -> HMLU.sat L s phi) /\
      (phi.isNeg = true -> forall s t, L.tau s t -> HMLU.sat L s phi -> HMLU.sat L t phi)) /\
    (forall {X : Type u} {A : Type v} (L : LTSTau X A) (phi : HMLU A),
      phi.isLeftPos = true -> forall s : X, HMLU.sat L s phi <-> HMLU.satJustBefore L s phi) /\
    (forall {X : Type u} {A : Type v} (L : LTSTau X A) (phi : HMLU A) (s : X),
      HMLU.sat L s phi <-> HMLU.sat L s (PMConjU.bigDisjHMLU (hmluToDNF phi))) /\
    (forall {X : Type u} {A : Type v} (L : LTSTau X A) (phi : HMLU A) (hpos : phi.isPos = true)
      (s : X), HMLU.sat L s phi <-> PHMLU.sat L s (posHMLUToPHMLU phi hpos)) /\
    (forall {X : Type u} {A : Type v} (L : LTSTau X A) (s t : X),
      (forall p : PHMLU A, PHMLU.sat L s p <-> PHMLU.sat L t p) <->
      (forall phi : HMLU A, HMLU.sat L s phi <-> HMLU.sat L t phi))
  -- Sections 2.2-2.3: Branching bisimulation equivalence, stuttering, and branching HML theorems.
  sec2_branching_hml :
    (forall {X : Type u} {A : Type v} (L : LTSTau X A) (s t : X),
      BranchingBisim L s t <-> DirBranchingBisim L s t /\ DirBranchingBisim L t s) /\
    (forall {X : Type u} {A : Type v} (L : LTSTau X A) (s t : X),
      DirBranchingApart L s t <-> Not (DirBranchingBisim L s t)) /\
    (forall {X : Type u} {A : Type v} (L : LTSTau X A) {s t : X},
      DirBranchingBisim L s t ->
      (forall q, L.tauStar s q -> DirBranchingBisim L q t) /\
      (forall r, L.tauStar r t -> DirBranchingBisim L s r)) /\
    (forall {X : Type u} {A : Type v} (L : LTSTau X A), L.ImageFinite -> forall s t : X,
      (DirBranchingApart L s t <->
        exists phi : PHMLU A, PHMLU.sat L s phi /\ Not (PHMLU.sat L t phi)) /\
      (DirBranchingBisim L s t <->
        forall phi : PHMLU A, PHMLU.sat L s phi -> PHMLU.sat L t phi) /\
      (BranchingBisim L s t <->
        forall phi : HMLU A, HMLU.sat L s phi <-> HMLU.sat L t phi)) /\
    (forall {X : Type u} {A : Type v} (L : LTSTau X A) (s t : X),
      DirBranchingBisim L s t <-> exists r, L.tauStar t r /\ DirBranchingBisimEquiv L s r)
  -- Section 2.4 & Appendix B: Unconditional Theorem 2.28 and constructive witness synthesis.
  sec2_4_and_appB :
    (forall {X : Type u} {A : Type v} (L : LTSTau X A) (p q : X),
      BranchingBisim L p q <-> DirStrongOrBranchingBisim L p q /\ DirStrongOrBranchingBisim L q p) /\
    (forall {X : Type u} {A : Type v} {L : LTSTau X A} {s t : X} (d : ApartDeriv L s t),
      DirBranchingApart L s t /\
      PHMLU.sat L s (apartnessToPHMLU d) /\
      Not (PHMLU.sat L t (apartnessToPHMLU d))) /\
    (forall {X : Type u} {A : Type v} {L : LTSTau X A} {s : X} {p : PHMLU A},
      SatWitness L s p -> PHMLU.sat L s p)
  -- Sharpness counterexample `infBranchLTS`, Section 2.4 sum witnesses, and `Thm. 2.6` guard.
  p2_controls :
    (forall phi : HMLU Unit,
      HMLU.sat infBranchLTS .baseV phi <-> HMLU.sat infBranchLTS .baseU phi) /\
    DirBranchingApart infBranchLTS .baseV .baseU /\
    Not infBranchLTS.ImageFinite /\
    (let sumRep := sumLTSTau u24LTS .u0 v24RepairedLTS .v0
     DirBranchingBisim sumRep (.inl .u0) (.inr .v0) /\
     DirBranchingApart sumRep .root (.inr .v0)) /\
    DirBranchingApart ex225LTS .s .r /\
    DirBranchingApart exB1LTS .t0 .s0

/-- **Master Atlas Certificate (`geuvers25_master_atlas`):**
Certifies the complete `0`-Mathlib formalization of Geuvers & Golov (2025) across all four
modules, including unconditional Theorem 2.28, constructive witness synthesis, and
`[Geuvers25-P2-1..3]` sharpness and counterexample controls. -/
theorem geuvers25_master_atlas : Geuvers25PaperBundle.{u, v} where
  sec1_strong_hml_phml :=
    And.intro (fun L _ _ hsub => prop1_6_th_inclusion_eq L hsub)
      (And.intro (fun L phi s => thm1_10_hml_to_dnf L phi s)
        (And.intro (fun L s t => thm1_13_strongBisim_iff_dir L s t)
          (And.intro (fun L s t => lem1_16_dirStrongApart_iff_not_bisim L s t)
            (fun L hfin s t => And.intro (thm1_17_dirStrongApart_iff_phml_distinguishing L hfin s t)
              (And.intro (thm1_14_dirStrongBisim_iff_thP_subset L hfin s t)
                (thm1_5_hm85_strongBisim_iff_th_eq L hfin s t))))))
  sec2_phmlu_elimination :=
    And.intro (fun L phi => HMLU.lem2_9_tau_transfer L phi)
      (And.intro (fun L phi => HMLU.lem2_11_leftPos_sat_iff L phi)
        (And.intro (fun L phi s => thm2_14_hmlu_to_dnf L phi s)
          (And.intro (fun L phi hpos s => cor2_15_pos_hmlu_equiv_phmlu L phi hpos s)
            (fun L s t => cor2_17_thP_eq_iff_th_eq L s t))))
  sec2_branching_hml :=
    And.intro (fun L s t => thm2_20_branchingBisim_iff_dir L s t)
      (And.intro (fun L s t => lem2_22_dirBranchingApart_iff_not_bisim L s t)
        (And.intro (fun L _ _ hdb => lem2_19_bisim_stuttering L hdb)
          (And.intro (fun L hfin s t => And.intro (thm2_24_dirBranchingApart_iff_phmlu L hfin s t)
              (And.intro (thm2_24_dirBranchingBisim_iff_thP_subset L hfin s t)
                (thm2_6_dnv95_branchingBisim_iff_th_eq L hfin s t)))
            (fun L s t => thm2_26_dirBranchingBisim_iff_tau_equiv L s t))))
  sec2_4_and_appB :=
    And.intro (fun L p q => thm2_28_branchingBisim_iff_dsb L p q)
      (And.intro (fun d => And.intro (apartDeriv_to_prop d) (apartnessToPHMLU_sound d))
        (fun w => w.to_sat))
  p2_controls :=
    And.intro infBranch_base_hmlu_equiv
      (And.intro infBranch_baseV_apart_baseU
        (And.intro infBranch_not_imageFinite
          (And.intro (And.intro sec24_repaired_sum_counterexample.1
              sec24_repaired_sum_counterexample.2.2.2.1)
            (And.intro ex225_witness_verification.2.2.2
              (exB1_synthesized_witness.2.2.elim (fun _ h => h))))))

end PNP.Geuvers25
