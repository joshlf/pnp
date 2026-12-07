/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.BFVPNC1Completeness
import PNP.CookNguyenSevenTierLatticeAtlas
import PNP.VNC1ToFregeTranslation

/-!
# Grand Atlas: Buss `BFVP ∈ ALOGTIME = NC¹`, `CVP ≤_{NC¹} BFVP ↔ P ⊆ NC¹`, `VNC¹`, and `KRW`

This module synthesizes our four-module formalization of Samuel R. Buss's (*STOC 1987*)
`BFVP ∈ ALOGTIME` theorem, Walter L. Ruzzo's (*JCSS* 1981) `ALOGTIME = NC¹` characterization,
Buss–Cook–Gupta–Ramachandran's (*SICOMP* 1992) `NC¹`-completeness of `BFVP`, and Ladner's (1975)
`P`-completeness of `CVP`, directly integrated into the repository's Cook–Nguyen seven-tier
bounded-arithmetic lattice, `VNC¹ → NC¹`-Frege propositional translation, Spira formula balancing,
and Karchmer–Raz–Wigderson (`KRW`) non-reducibility frontier:

1. **Uniform Seven-Tier Complexity Tower with `ALOGTIME` (`alogtime_seven_tier_complexity_tower`):**
   Embeds `InUniformAlogtime = InUniformNC1` directly into the verified tower
   `AC⁰ ⊊ TC⁰ ⊆ U-ALOGTIME = U-NC¹ ⊆ L ⊆ NL = coNL ⊆ NC² ⊆ P`.
2. **Bounded Reverse-Mathematics Transfer (`vnc1_eq_v1_implies_cvp_reduces_to_bfvp`):**
   If `VNC¹` proves every `V¹`-provable `Σ^B_1` string-existence sentence, then
   `P ⊆ U-ALOGTIME = U-NC¹ ⊆ NC¹`, `ProjReduces cvpWord bfvpWord`, and `NC1Reduces cvpWord bfvpWord`.
3. **KRW Non-Reducibility and Theory Separation (`krw_implies_vnc1_strictly_below_v1_and_cvp_not_reduces`):**
   Under `KRWConjecture`, `krwIteratedTarget ∈ P \ NC¹`, `CVP` neither projection-reduces nor
   `NC¹`-reduces to `BFVP`, and `VNC¹ ≠_{Σ^B_1} V¹`.
4. **Grand Synthesis Theorem (`alogtime_bfvp_nc1_grand_atlas`):**
   Packages all five verified pillars—Buss 1/3–2/3 pebbling and linear-size log-depth compilation
   agreeing with `SpiraFormulaBalancing`, `ALOGTIME = NC¹` and unconditional `NC¹`-completeness of
   `BFVP`, `P`-completeness of `CVP` and the exact 4-way collapse `CVP ≤_{NC¹} BFVP ↔ P ⊆ NC¹ ↔
   P/poly ⊆ NC¹`, the Cook–Nguyen seven-tier lattice and `VNC¹ → NC¹`-Frege translation, and the
   KRW barrier—into one self-contained theorem.

## Attribution & Scope

Builds on Buss (*STOC 1987*), Ruzzo (*JCSS* 1981), Spira (1971), Brent (*JACM* 1974), Ladner
(*SIGACT News* 1975), Buss–Cook–Gupta–Ramachandran (*SICOMP* 1992), Cook–Nguyen (2010), and
Karchmer–Raz–Wigderson (*Comput. Complexity* 1995), connecting `PNP.AlogtimeAndBFVPCore`,
`PNP.BussFormulaPebblingCore`, `PNP.BFVPNC1Completeness`, `PNP.SpiraFormulaBalancing`,
`PNP.CookNguyenSevenTierLatticeAtlas`, `PNP.VNC1ToFregeTranslation`, and
`PNP.MultiplexorAndKRWToPNotInNC1`. Related Lean 4 prior art on Spira formula balancing appears
in `cslib-community/cslib-frontier` (`Computability/Circuit/Boolean/Spira.lean`).

Standard open complexity questions (`P ≠ NC¹`, `VNC¹ ≠ V¹`, `KRWConjecture`) remain completely
open; no unresolved separation is claimed or assumed. All definitions and proofs rely solely on
Lean's standard axioms (`[propext, Quot.sound, Classical.choice]`).
-/

namespace PNP.FormulaEvalAndNC1Atlas

open PNP.OracleCircuit (Word lookup)
open PNP.ConstructiveKarpLipton (InPPoly)
open PNP.SpiraFormulaBalancing (spiraBalance)
open PNP.ParisWilkieAC0FregeIndependence (NumTerm SigmaB0Form)
open PNP.SecondOrderBoundedArith (NC1Formula InNC1 InUniformAC0 InUniformTC0 InUniformNC1 InBM_P
  VNC1Proof V1Proof)
open PNP.SecondOrderBoundedArith (vnc1_eq_v1_implies_p_eq_nc1)
open PNP.VLVNLSecondOrder (NC2Circuit InL InNL InNC2 InNC2Circuit
  cook_nguyen_seven_tier_complexity_tower)
open PNP.FregeTreeAndDepth (DAGFregeProof TreeFregeProof)
open PNP.VNC1ToFregeTranslation (bSeqForm bformTranslate stdBFormEnv
  vnc1_proof_translates_to_poly_nc1_frege)
open PNP.MultiplexorAndKRWToPNotInNC1 (KRWConjecture krwIteratedTarget krwIteratedTarget_in_BM_P
  krw_conjecture_implies_target_not_inNC1 krw_conjecture_implies_P_not_subseteq_NC1
  krw_conjecture_implies_superpoly_formula_size)
open PNP.KRWBlockCompositionCore (DeMorganFormula)
open PNP.AlogtimeAndBFVP
open PNP.BussFormulaPebbling

/-! ## Section 1: `ALOGTIME` in the Seven-Tier Uniform Tower & `VNC¹`/`KRW` Transfers -/

/-- **Uniform Seven-Tier Complexity Tower with `ALOGTIME`:**
`AC⁰ ⊊ TC⁰ ⊆ U-ALOGTIME = U-NC¹ ⊆ L ⊆ NL = coNL ⊆ NC² ⊆ P`. -/
theorem alogtime_seven_tier_complexity_tower :
    (∀ L, InUniformAC0 L → InUniformTC0 L) ∧
    (InUniformTC0 PNP.AC0ParityLowerBound.parityWord ∧
      ¬ InUniformAC0 PNP.AC0ParityLowerBound.parityWord) ∧
    (∀ L, InUniformTC0 L → InUniformAlogtime L) ∧
    (∀ L, InUniformAlogtime L ↔ InUniformNC1 L) ∧
    (∀ L, InUniformAlogtime L → InL L) ∧
    (∀ L, InL L → InNL L) ∧
    (∀ L, InNL L ↔ InNL (fun x => !L x)) ∧
    (∀ L, InNL L → InNC2 L) ∧
    (∀ L, InNL L → InNC2Circuit L) ∧
    (∀ L, InNC2 L → InBM_P L) := by
  obtain ⟨hAC0TC0, hPar, hTC0NC1, hNC1L, hLNL, hcoNL, hNLNC2, hNLNC2C, hNC2P⟩ :=
    cook_nguyen_seven_tier_complexity_tower
  exact ⟨hAC0TC0, hPar,
    fun L h => (alogtime_iff_uniform_nc1 L).mpr (hTC0NC1 L h),
    alogtime_iff_uniform_nc1,
    fun L h => hNC1L L ((alogtime_iff_uniform_nc1 L).mp h),
    hLNL, hcoNL, hNLNC2, hNLNC2C, hNC2P⟩

/-- **Bounded Reverse-Mathematics Transfer (`VNC¹ =_{Σ^B_1} V¹ → P = U-ALOGTIME ∧ CVP ≤_{proj} BFVP`):**
If `VNC¹` proves every `V¹`-provable `Σ^B_1` string-existence sentence, then every polynomial-time
language lies in `InUniformAlogtime` (`= InUniformNC1 ⊆ InNC1`), and `cvpWord` reduces to
`bfvpWord` under both pure bit projections and `NC¹` reductions. -/
theorem vnc1_eq_v1_implies_cvp_reduces_to_bfvp
    (hEq : ∀ (lenTerm : NumTerm) (φ : SigmaB0Form),
      Nonempty (V1Proof [] [] [.bExStr 1 lenTerm φ]) →
      Nonempty (VNC1Proof [] [] [.bExStr 1 lenTerm φ])) :
    (∀ L : Word → Bool, InBM_P L → InUniformAlogtime L ∧ InUniformNC1 L ∧ InNC1 L) ∧
    ProjReduces cvpWord bfvpWord ∧
    NC1Reduces cvpWord bfvpWord := by
  have hCol := vnc1_eq_v1_implies_p_eq_nc1 hEq
  have hPSubNC1 : ∀ L : Word → Bool, InBM_P L → InNC1 L := fun L hL => (hCol L hL).2
  have hNC1Red : NC1Reduces cvpWord bfvpWord :=
    (cvp_reduces_to_bfvp_iff_p_eq_nc1.2.1).mpr hPSubNC1
  have hProjRed : ProjReduces cvpWord bfvpWord :=
    (cvp_reduces_to_bfvp_iff_p_eq_nc1.1).mpr hNC1Red
  exact ⟨fun L hL => ⟨(alogtime_iff_uniform_nc1 L).mpr (hCol L hL).1, (hCol L hL).1, (hCol L hL).2⟩,
    hProjRed, hNC1Red⟩

/-- **KRW Non-Reducibility & Bounded-Arithmetic Separation (`KRWConjecture`):**
Under `KRWConjecture`, the explicit polynomial-time language `krwIteratedTarget` separates `P`
from `NC¹`, `CVP` neither `NC¹`-reduces nor projection-reduces to `BFVP`, and `VNC¹` is strictly
weaker than `V¹` on `Σ^B_1` string-existence theorems. -/
theorem krw_implies_vnc1_strictly_below_v1_and_cvp_not_reduces (hKRW : KRWConjecture) :
    (InBM_P krwIteratedTarget ∧ ¬ InNC1 krwIteratedTarget) ∧
    ¬ NC1Reduces cvpWord bfvpWord ∧
    ¬ ProjReduces cvpWord bfvpWord ∧
    ¬ (∀ (lenTerm : NumTerm) (φ : SigmaB0Form),
        Nonempty (V1Proof [] [] [.bExStr 1 lenTerm φ]) →
        Nonempty (VNC1Proof [] [] [.bExStr 1 lenTerm φ])) := by
  have hNotNC1 := krw_conjecture_implies_target_not_inNC1 hKRW
  obtain ⟨hNotRed, hNotProj⟩ := krw_implies_cvp_not_reduces_to_bfvp hKRW
  refine ⟨⟨krwIteratedTarget_in_BM_P, hNotNC1⟩, hNotRed, hNotProj, fun hEq => ?_⟩
  exact hNotProj (vnc1_eq_v1_implies_cvp_reduces_to_bfvp hEq).2.1

/-! ## Section 2: Grand Synthesis — `ALOGTIME`, `BFVP`, `CVP`, `VNC¹`, and `KRW` Atlas -/

/-- **Grand Synthesis — Buss `BFVP ∈ ALOGTIME = NC¹`, `CVP ↔ BFVP`, `VNC¹`, & `KRW` Atlas:**
Packages all five verified pillars into one self-contained theorem:
1. **Buss (1987) 1/3–2/3 Centroid Pebbling & Linear-Size Log-Depth Balancing:**
   exact 1/3–2/3 decomposition (`exists_balanced_subformula_ctx`), `2 log₂ |F| + 2`-round pebble
   game (`bussGame_correct_tight`), `buss_bfvp_in_alogtime` for arbitrary unbalanced formulas,
   linear-size `≤ 32 |F|` / depth `≤ 10 log₂ |F| + 10` circuit and `NC1Formula` compilation
   (`buss_unbalanced_formula_to_log_depth_circuit`), and exact agreement with
   `SpiraFormulaBalancing.spiraBalance` (`buss_agrees_with_spiraBalance`).
2. **Ruzzo (1981) `ALOGTIME = NC¹` & Unconditional `NC¹`-Completeness of `BFVP`:**
   exact equivalences `InRATMAlogtime ↔ InAlogtime ↔ InNC1 ↔ InLogDepthCircuit`, uniform
   `InUniformAlogtime ↔ InUniformNC1`, unconditional `NC¹`-completeness of `bfvpWord` under both
   `ProjReduces` and `NC1Reduces` (`bfvp_is_nc1_complete`), and polynomial-length compilation of
   arbitrary unbalanced formulas into `bfvpWord` (`unbalanced_formula_to_bfvpWord`).
3. **Ladner (1975) `P`-Completeness of `CVP` & the 4-Way `CVP ≤_{NC¹} BFVP ↔ P ⊆ NC¹` Collapse:**
   `cvpWord ∈ InBM_P`, `ProjReduces bfvpWord cvpWord`, linear-size `boolFormula_to_cvp`,
   `P`-hardness and `P/poly`-hardness of `cvpWord` (`cvp_is_p_complete`), and the unconditional
   4-way equivalence `ProjReduces cvpWord bfvpWord ↔ NC1Reduces cvpWord bfvpWord ↔
   (∀ L, InBM_P L → InNC1 L) ↔ (∀ L, InPPoly L → InNC1 L)`.
4. **Cook–Nguyen Seven-Tier Tower, `VNC¹ → NC¹`-Frege, & Reverse-Math Transfer:**
   `AC⁰ ⊊ TC⁰ ⊆ U-ALOGTIME = U-NC¹ ⊆ L ⊆ NL = coNL ⊆ NC² ⊆ P`, constructive `VNC¹ → NC¹`-Frege
   (`DAG` and `Tree`) propositional translation (`vnc1_proof_translates_to_poly_nc1_frege`), and
   `VNC¹ =_{Σ^B_1} V¹ → P ⊆ U-ALOGTIME ∧ ProjReduces cvpWord bfvpWord`.
5. **Karchmer–Raz–Wigderson (`KRW`) Barrier:**
   `KRWConjecture` simultaneously separates `P` from `NC¹`, blocks `CVP ≤_{NC¹} BFVP` and
   `CVP ≤_{proj} BFVP`, separates `VNC¹` from `V¹`, and yields super-polynomial `DeMorganFormula`
   size lower bounds on `krwIteratedTarget`. -/
theorem alogtime_bfvp_nc1_grand_atlas :
    -- (1) Buss (1987) 1/3–2/3 centroid pebbling, linear-size log-depth DAG, & Spira agreement
    ((∀ F : BoolFormula, 2 ≤ F.size →
        ∃ (ctx : FormulaCtx) (sub : BoolFormula),
          ctx.plug sub = F ∧ ctx.size + sub.size = F.size ∧
          1 ≤ sub.size ∧ sub.size ≤ (2 * F.size + 1) / 3 ∧
          1 ≤ ctx.size ∧ ctx.size ≤ (2 * F.size + 1) / 3 ∧
          3 * (sub.size - 1) ≤ 2 * (F.size - 1) ∧
          3 * (ctx.size - 1) ≤ 2 * (F.size - 1)) ∧
     (∀ (ρ : Nat → Bool) (F : BoolFormula) (v : Bool),
        BussGameWins ρ (2 * Nat.log2 F.size + 2) (.form F v) ↔ bfvpEval ρ F = v) ∧
     (∀ L : Word → Bool,
        (∃ (A k : Nat) (F : Nat → BoolFormula),
          (∀ n, (F n).WellFormed n) ∧
          (∀ n, (F n).size ≤ A * (n + 2) ^ k) ∧
          (∀ n, ∀ x : Word, x.length = n → bfvpEvalWord x (F n) = L x)) →
        InAlogtime L ∧ InNC1 L) ∧
     (∀ (n : Nat) (F : BoolFormula), F.WellFormed n →
        let C := bussToCircuit n F
        let Φ := bussToNC1Formula F
        C.WellFormed ∧ C.varCount = n ∧
        C.depth ≤ 10 * Nat.log2 F.size + 10 ∧ C.gates.length ≤ 32 * F.size ∧
        (∀ x : Word, C.eval x = bfvpEvalWord x F) ∧
        Φ.WellFormed n ∧ Φ.depth ≤ 10 * Nat.log2 F.size + 10 ∧
        Φ.size ≤ 2 ^ 12 * (F.size + 1) ^ 10 ∧
        (∀ x : Word, Φ.eval x = bfvpEvalWord x F)) ∧
     (∀ (n : Nat) (F : BoolFormula), F.WellFormed n → ∀ x : Word,
        (bussEvalGame F).eval x = (spiraBalance F.toBForm).bEval (lookup x) ∧
        (bussToCircuit n F).eval x = (spiraBalance F.toBForm).bEval (lookup x) ∧
        (bussToNC1Formula F).eval x = (spiraBalance F.toBForm).bEval (lookup x))) ∧
    -- (2) Ruzzo (1981) `ALOGTIME = NC¹` & unconditional `NC¹`-completeness of `BFVP`
    ((∀ L : Word → Bool, InRATMAlogtime L ↔ InAlogtime L) ∧
     (∀ L : Word → Bool, InAlogtime L ↔ InNC1 L) ∧
     (∀ L : Word → Bool, InLogDepthCircuit L ↔ InAlogtime L) ∧
     (∀ L : Word → Bool, InUniformAlogtime L ↔ InUniformNC1 L) ∧
     (InAlogtime bfvpWord ∧ InNC1 bfvpWord ∧
      (∀ L : Word → Bool, InAlogtime L → ProjReduces L bfvpWord) ∧
      (∀ L : Word → Bool, InNC1 L → ProjReduces L bfvpWord) ∧
      (∀ L : Word → Bool, InNC1 L ↔ ProjReduces L bfvpWord) ∧
      (∀ L : Word → Bool, InNC1 L ↔ NC1Reduces L bfvpWord)) ∧
     (∀ (F : BoolFormula) (n : Nat), F.valid n = true →
        ∃ ps : List BitProj,
          ps.length ≤ 3072 * F.size ^ 10 ∧
          (∀ p ∈ ps, p.valid n = true) ∧
          (∀ x : Word, bfvpWord (evalProjList ps x) = bfvpEvalWord x F))) ∧
    -- (3) Ladner (1975) `P`-completeness of `CVP` & 4-way `CVP ≤_{NC¹} BFVP ↔ P ⊆ NC¹` collapse
    ((InBM_P cvpWord ∧
      (∀ L : Word → Bool, InBM_P L → ProjReduces L cvpWord) ∧
      (∀ L : Word → Bool, InPPoly L → ProjReduces L cvpWord)) ∧
     ProjReduces bfvpWord cvpWord ∧
     (∀ (F : BoolFormula) (x : Word),
        ∃ gs : List CVPGate,
          gs.length = F.size ∧
          cvpWord (encodeCVP (gs ++ [.andGate (gs.length - 1) (gs.length - 1)])) =
            bfvpEvalWord x F) ∧
     ((ProjReduces cvpWord bfvpWord ↔ NC1Reduces cvpWord bfvpWord) ∧
      (NC1Reduces cvpWord bfvpWord ↔ ∀ L : Word → Bool, InBM_P L → InNC1 L) ∧
      (NC1Reduces cvpWord bfvpWord ↔ ∀ L : Word → Bool, InPPoly L → InNC1 L) ∧
      (ProjReduces cvpWord bfvpWord ↔ ∀ L : Word → Bool, InBM_P L → InAlogtime L))) ∧
    -- (4) Seven-tier uniform tower with `U-ALOGTIME`, `VNC¹ → NC¹`-Frege, & `VNC¹ = V¹` transfer
    (((∀ L, InUniformAC0 L → InUniformTC0 L) ∧
      (InUniformTC0 PNP.AC0ParityLowerBound.parityWord ∧
        ¬ InUniformAC0 PNP.AC0ParityLowerBound.parityWord) ∧
      (∀ L, InUniformTC0 L → InUniformAlogtime L) ∧
      (∀ L, InUniformAlogtime L ↔ InUniformNC1 L) ∧
      (∀ L, InUniformAlogtime L → InL L) ∧
      (∀ L, InL L → InNL L) ∧
      (∀ L, InNL L ↔ InNL (fun x => !L x)) ∧
      (∀ L, InNL L → InNC2 L) ∧
      (∀ L, InNL L → InNC2Circuit L) ∧
      (∀ L, InNC2 L → InBM_P L)) ∧
     (∀ (Γ Δ : List SigmaB0Form), VNC1Proof [] Γ (Δ.map .s0) →
        ∃ (c₁ c₂ k cT₁ cT₂ kT : Nat), ∀ n : Nat,
          (∃ D_dag : DAGFregeProof
              (bSeqForm (Γ.map (bformTranslate (fun _ => 0) (stdBFormEnv n)))
                        (Δ.map (bformTranslate (fun _ => 0) (stdBFormEnv n)))),
            D_dag.dagMaxDepth ≤ c₁ * (Nat.log2 (n + 2) + 1) + c₂ ∧
            D_dag.dagSize ≤ (n + 2) ^ k) ∧
          (∃ T_tree : TreeFregeProof
              (bSeqForm (Γ.map (bformTranslate (fun _ => 0) (stdBFormEnv n)))
                        (Δ.map (bformTranslate (fun _ => 0) (stdBFormEnv n)))),
            T_tree.treeMaxDepth ≤ cT₁ * (Nat.log2 (n + 2) + 1) + cT₂ ∧
            T_tree.treeSize ≤ (n + 2) ^ kT)) ∧
     ((∀ (lenTerm : NumTerm) (φ : SigmaB0Form),
        Nonempty (V1Proof [] [] [.bExStr 1 lenTerm φ]) →
        Nonempty (VNC1Proof [] [] [.bExStr 1 lenTerm φ])) →
        (∀ L : Word → Bool, InBM_P L → InUniformAlogtime L ∧ InUniformNC1 L ∧ InNC1 L) ∧
        ProjReduces cvpWord bfvpWord ∧ NC1Reduces cvpWord bfvpWord)) ∧
    -- (5) Karchmer–Raz–Wigderson (`KRW`) barrier
    ((KRWConjecture →
        (InBM_P krwIteratedTarget ∧ ¬ InNC1 krwIteratedTarget) ∧
        ¬ NC1Reduces cvpWord bfvpWord ∧
        ¬ ProjReduces cvpWord bfvpWord ∧
        ¬ (∀ (lenTerm : NumTerm) (φ : SigmaB0Form),
            Nonempty (V1Proof [] [] [.bExStr 1 lenTerm φ]) →
            Nonempty (VNC1Proof [] [] [.bExStr 1 lenTerm φ]))) ∧
     (KRWConjecture →
        ∀ (A k : Nat) (Φ : ∀ n : Nat, DeMorganFormula n),
          (∀ n : Nat, ∀ x : Word, x.length = n →
            (Φ n).eval (PNP.ConstructiveKarpLipton.wordAssignment x) = krwIteratedTarget x) →
          ∃ n : Nat, A * (n + 2) ^ k < (Φ n).leafSize)) :=
  ⟨⟨exists_balanced_subformula_ctx,
    bussGame_correct_tight,
    fun _ h => buss_bfvp_in_alogtime h,
    buss_unbalanced_formula_to_log_depth_circuit,
    buss_agrees_with_spiraBalance⟩,
   ⟨ratm_iff_altTree,
    inAlogtime_iff_inNC1,
    inLogDepthCircuit_iff_inAlogtime,
    alogtime_iff_uniform_nc1,
    bfvp_is_nc1_complete,
    unbalanced_formula_to_bfvpWord⟩,
   ⟨cvp_is_p_complete,
    bfvp_reduces_to_cvp,
    boolFormula_to_cvp,
    cvp_reduces_to_bfvp_iff_p_eq_nc1⟩,
   ⟨alogtime_seven_tier_complexity_tower,
    fun _ _ π => vnc1_proof_translates_to_poly_nc1_frege π,
    vnc1_eq_v1_implies_cvp_reduces_to_bfvp⟩,
   ⟨krw_implies_vnc1_strictly_below_v1_and_cvp_not_reduces,
    krw_conjecture_implies_superpoly_formula_size⟩⟩

end PNP.FormulaEvalAndNC1Atlas
