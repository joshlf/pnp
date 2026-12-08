/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.WilliamsACC0Bridge
import PNP.MW18NQPNotInACC0AndCircuitSATCore
import PNP.Williams14ACC0ThrToSymSymCore
import PNP.Williams14SymmetricRankCoppersmithEval
import PNP.ChenWilliams19PCPPTighteningAndSumApproxCore
import PNP.NaturalProofsBarrier
import PNP.AlgebrizationBarrier
import PNP.PichVTC0AndVNC1Unprovability
import PNP.GrandBarrierSynthesis

/-!
# Threshold-Circuit & `ACC⁰ ◦ THR` Lower-Bounds Synthesis Atlas

This top-level synthesis atlas integrates the formalization of constant-depth and depth-2
threshold-circuit lower bounds across four pillars while importing only `PNP.*` modules:

1. **Four Primary-Paper Errata Repairs (`PrimaryPaperErrataAtlas`):**
   - Williams (`doi:10.1145/2591796.2591858`) Eq. (3): repairs the third trilinear term
     `(a₁₁ + x² a₂₂)(b₂₁ - x b₁₂) c₁₂` and refutes the printed `(b₂₁ - x b₂₁) c₂₂` typo at
     `(a₂₂, b₂₁, c₁₂, x) = (1, 1, 1, 1)` (`0 ≠ 1`).
   - Chen–Williams (`doi:10.4230/LIPIcs.CCC.2019.19`) Lemma 45: verifies the exact block-carry
     quadratic check over all `D` blocks under `w_i, T < 2^(BD)` and gives a counterexample when `D`
     truncates the top block.
   - Chen–Williams (`doi:10.4230/LIPIcs.CCC.2019.19`) Lemma 48: enforces `0 ≤ T_b` in integer-to-
     natural threshold reduction and refutes `T_b = -1` when dropped.
   - Chen–Williams (`doi:10.4230/LIPIcs.CCC.2019.19`) Lemma 33: enforces `0 ≤ ε < 1 / 2` for strict
     `(1 + ε)² < 9 / 4` soundness amplification and refutes `ε = 1 / 2`.
2. **Williams (`2014`, `doi:10.1145/2591796.2591858`) `SYM ◦ SYM` & Coppersmith `#SAT`
   (`Williams14SymSymAtlas`):**
   Compiles `ACC⁰[m] ◦ THR` (`2 ≤ m`) into `SymSymCircuit` without touching `SymPlusCircuit`,
   establishes `O(t³)` symmetric rank, evaluates batches via Coppersmith rectangular matrix
   multiplication and cyclic trace invariance, separates `majMajParity` (breaking the `SYM⁺`
   monomial wall while sitting in `n + 1`-wire `SYM ◦ SYM`), proves weak `AND` closure and
   gate-by-gate `#SAT` soundness, and exports `NEXP ⊄ ACC⁰[m] ◦ THR` and `NQP ⊄ ACC⁰[m] ◦ THR`.
3. **Chen–Williams (`2019`, `doi:10.4230/LIPIcs.CCC.2019.19`) Query-Tight `PCPP` & Approximate Sum
   (`ChenWilliams19Atlas`):**
   Formalizes the 2-query `ECC`-`PCPP` reduction to `CAPP` on `OR₂ / AND₂ / ⊕₂ ◦ 𝒞`, Lemma 3.1
   modular `ETHR` compilation, Structure Lemmas I (`THR ◦ THR → GapOR ◦ THR ◦ MAJ`) and II
   (`THR ◦ THR → DOR ◦ MAJ ◦ MAJ`), exact `DOR` additivity, `THR ◦ THR` vs `THR ◦ MAJ` /
   `MAJ ◦ MAJ` `CAPP` equivalences, `ℓ₂` booleanity (`z²(1 - z)² = 0`), `< 1/2` rounding, exact
   `THR → 2 ReLU` decomposition, and `1/2 - δ` depth-2 threshold/ReLU neural inapproximability.
4. **Repository Barriers & Bounded-Arithmetic Contrast (`acc0_thr_and_threshold_lower_bounds_atlas`
   and `acc0_thr_peano_consistent_grand_synthesis`):**
   Pairs the threshold-circuit atlas with the repository's unconditional barriers (Natural Proofs,
   Algebrization, and bounded-arithmetic `V⁰` / `VTC⁰` / `VNC¹` witnessing separations).

**Scope boundary.** Structural compilations, symmetric-rank bounds, matrix-trace invariance,
2-query `PCPP → CAPP` reductions, errata repairs, and algebraic/rounding identities hold
unconditionally; `NEXP` / `NQP` / `NTIME` lower bounds are conditional on their algorithmic `#SAT` /
`CAPP` and complexity-system hypotheses. Unrelativized `P vs NP` remains open.
-/

set_option autoImplicit false

namespace PNP.ACC0ThrAndThresholdLowerBoundsAtlas

open PNP.OracleCircuit (lookup)
open PNP.OracleComplexityClasses (InPA InNPA)
open PNP.CircuitClosureOracle (bstar)
open PNP.SecondOrderBoundedArith (V0CalcProof VTC0Proof circuitEncLen)
open PNP.ParisWilkieAC0FregeIndependence (NumTerm SigmaB0Form singleLen isParityPrefixForm)
open PNP.PichVTC0AndVNC1Unprovability (witnessedCircuitLBMatrix)
open PNP.WilliamsPolynomialMethod (wordToMask maskToWord)
open PNP.MW18NQPNotInACC0AndCircuitSATCore (weightedBitSum BeatsBruteForceQuasipoly)
open PNP.Williams14ACC0ThrToSymSymCore
open PNP.Williams14SymmetricRankCoppersmithEval
open PNP.ChenWilliams19PCPPTighteningAndSumApproxCore

/-- Canonical Boolean word type shared across threshold-circuit and barrier modules. -/
abbrev Word := PNP.MW18NQPNotInACC0AndCircuitSATCore.Word

/-! ## Section 1: Four Primary-Paper Errata Repairs & Counterexamples -/

/-- Prop-level atlas bundling all four primary-paper errata repairs across
`doi:10.1145/2591796.2591858` and `doi:10.4230/LIPIcs.CCC.2019.19` together with explicit
counterexamples refuting the uncorrected versions. -/
structure PrimaryPaperErrataAtlas : Prop where
  -- Repaired Williams (`2014`) Eq. (3) trilinear identity over any `[CommRing R]`.
  eq3_repaired : ∀ {R : Type} [CommRing R]
      (a11 a12 a13 a22 a23 b11 b12 b21 b31 c11 c12 c21 x : R),
    (a11 + x ^ 2 * a12) * (b21 + x ^ 2 * b11) * c11 +
      (a11 + x ^ 2 * a13) * b31 * (c11 - x * c21) +
      (a11 + x ^ 2 * a22) * (b21 - x * b12) * c12 +
      (a11 + x ^ 2 * a23) * (b31 + x * b12) * (c12 + x * c21) -
      a11 * (b21 + b31) * (c11 + c12) =
    x ^ 2 * (a11 * b11 * c11 + a11 * b12 * c21 + a12 * b21 * c11 +
        a13 * b31 * c11 + a22 * b21 * c12 + a23 * b31 * c12) +
      x ^ 3 * (a12 * b11 * c11 * x - a13 * b31 * c21 - a22 * b12 * c12 +
        a23 * b31 * c21 + a23 * b12 * c12 + a23 * b12 * c21 * x)
  -- Scalar witness refuting the printed Eq. (3) `a₁₂` / `c₂₂` typo (`0 ≠ 1`).
  eq3_typo_counterexample :
    let a22 : Int := 1; let b21 : Int := 1; let c12 : Int := 1; let c22 : Int := 0; let x : Int := 1
    (0 + x ^ 2 * a22) * (b21 - x * b21) * c22 = 0 ∧
    (0 + x ^ 2 * a22) * (b21 - x * 0) * c12 = 1
  -- Repaired Chen–Williams (`2019`) Lemma 45 block-carry quadratic check over all `D` blocks.
  lemma45_repaired : ∀ (d B D : Nat), 1 ≤ B → 1 ≤ D →
      ∀ (w : Fin d → Nat) (T : Nat),
        (∀ i : Fin d, w i < 2 ^ (B * D)) → T < 2 ^ (B * D) → ∀ g : Fin d → Bool,
        (∑ i : Fin d, if g i then w i else 0) = T ↔
          ∃! c : Fin (D + 1) → Nat,
            c ⟨0, Nat.succ_pos D⟩ = 0 ∧
            c ⟨D, Nat.lt_succ_self D⟩ = 0 ∧
            (∀ j : Fin D, c ⟨j.val + 1, Nat.succ_lt_succ j.isLt⟩ ≤ d) ∧
            (∑ j : Fin D,
              ((∑ i : Fin d, if g i then ((w i / 2 ^ (B * j.val)) % 2 ^ B : Int) else 0) +
                (c ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩ : Int) -
                (((T / 2 ^ (B * j.val)) % 2 ^ B : Int) +
                  (2 ^ B : Int) * (c ⟨j.val + 1, Nat.succ_lt_succ j.isLt⟩ : Int))) ^ 2) ≤ 0
  -- Top-block counterexample showing why Lemma 45 cannot omit block `D - 1`.
  lemma45_counterexample :
    (2 : Nat) < 2 ^ (1 * 2) ∧ (0 : Nat) < 2 ^ (1 * 2) ∧ (2 : Nat) ≠ 0 ∧
    (((2 : Nat) / 2 ^ (1 * 0)) % 2 ^ 1 : Int) = (((0 : Nat) / 2 ^ (1 * 0)) % 2 ^ 1 : Int)
  -- Repaired Chen–Williams (`2019`) Lemma 48 non-negativity guard `0 ≤ T_b`.
  lemma48_repaired : ∀ {d : Nat} (w : Fin d → Nat) (T_b : Int) (x : Fin d → Bool),
    ((∑ i : Fin d, if x i then (w i : Int) else 0) = T_b) ↔
      (0 ≤ T_b ∧ (∑ i : Fin d, if x i then w i else 0) = T_b.toNat)
  -- Counterexample at `T_b = -1`: `(0 : Int) ≠ -1` yet `(0 : Nat) = (-1 : Int).toNat`.
  lemma48_counterexample : (0 : Int) ≠ (-1 : Int) ∧ (0 : Nat) = (-1 : Int).toNat
  -- Repaired Chen–Williams (`2019`) Lemma 33 strict proximity bound `0 ≤ ε < 1/2`.
  lemma33_repaired : ∀ ε : Rat, 0 ≤ ε → ε < 1 / 2 →
    (1 + ε) ^ 2 < 9 / 4 ∧ 7 / 16 < 1 - (1 + ε) ^ 2 / 4
  -- Boundary counterexample at `ε = 1 / 2`.
  lemma33_counterexample :
    ¬ ((1 + (1 / 2 : Rat)) ^ 2 < 9 / 4) ∧
    (1 + (1 / 2 : Rat)) ^ 2 = 9 / 4 ∧
    ¬ (7 / 16 < 1 - (1 + (1 / 2 : Rat)) ^ 2 / 4)

/-- Unconditional verification of `PrimaryPaperErrataAtlas`. -/
theorem primary_paper_errata_atlas : PrimaryPaperErrataAtlas where
  eq3_repaired a11 a12 a13 a22 a23 b11 b12 b21 b31 c11 c12 c21 x :=
    williams14_eq3_repaired_trilinear a11 a12 a13 a22 a23 b11 b12 b21 b31 c11 c12 c21 x
  eq3_typo_counterexample := by decide
  lemma45_repaired := cw19_lemma45_repaired_carry_decomp
  lemma45_counterexample := cw19_lemma45_top_block_counterexample
  lemma48_repaired w T_b x := cw19_lemma48_repaired_nonneg_threshold w T_b x
  lemma48_counterexample := cw19_lemma48_negative_threshold_counterexample
  lemma33_repaired := cw19_lemma33_repaired_soundness_gap
  lemma33_counterexample := cw19_lemma33_half_counterexample

/-! ## Section 2: Williams (`2014`) `SYM ◦ SYM`, Coppersmith `#SAT`, & Wall Evasion -/

/-- Prop-level atlas synthesizing Williams (`2014`, `doi:10.1145/2591796.2591858`):
`ACC⁰[m] ◦ THR → SYM ◦ SYM`, `O(t³)` symmetric rank, `SYM⁺` monomial wall evasion,
Coppersmith batch evaluation & `#SAT`, weak `AND` closure, gate-by-gate `#SAT` soundness,
and conditional `NEXP` / `NQP` lower bounds. -/
structure Williams14SymSymAtlas : Prop where
  -- Compilation from `ACC0ThrCircuit m` (`2 ≤ m`) to `SymSymCircuit`.
  acc0_thr_to_sym_sym : ∀ {m : Nat}, 2 ≤ m →
    ∀ (n d : Nat) (C : PNP.MW18NQPNotInACC0AndCircuitSATCore.ACC0ThrCircuit m),
      C.WellFormed → C.varCount = n → C.depth ≤ d →
      ∃ (SS : SymSymCircuit n) (W_sp : Nat),
        Nat.log 2 W_sp + 1 ≤ williamsBTDeg m d (C.thrLayer.length * (2 * williamsSubK n))
          (C.thrLayer.length * claTotalGates (williamsSubK n) + C.top.gates.length) 1 ∧
        SS.bottom.length ≤ W_sp ∧
        ∀ w : Word, w.length = n → SS.evalWord w = C.eval w
  -- Symmetric rank upper bound `(B + 1)² · S ≤ (wireCount + 1)³` & matrix factorization.
  sym_rank_cubed : ∀ (n : Nat) (C : SymSymCircuit n),
    let B := symMaxBottomWireCount C
    let r := (B + 1) * ((B + 1) * C.bottom.length)
    r ≤ (C.wireCount + 1) ^ 3 ∧
    ∃ D : SymRankDecomp n r,
      ∀ (i : Fin (2 ^ splitLeft n)) (k : Fin (2 ^ splitRight n)),
        D.eval i k = C.evalWord (maskToWord (splitLeft n) i.val ++ maskToWord (splitRight n) k.val)
  -- Wall evasion: `majMajParity n` forces `IntPTF` degree `≥ n`, yet fits in `n + 1` wires
  -- and rank `≤ (n + 2)³` of `SYM ◦ SYM`.
  wall_contrast : ∀ n : Nat,
    (∀ P : PNP.WilliamsACC0Bridge.IntPTF n,
      (∀ w : Word, w.length = n →
        P.evalMask (wordToMask w) =
          (PNP.WilliamsACC0Bridge.majMajParity n).eval w) → n ≤ P.deg) ∧
    (∀ splitK M_bound : Nat → Nat, 2 ^ n ≤ 2 ^ splitK n * M_bound n →
      2 ^ n ≤ PNP.WilliamsACC0Bridge.symPlusSatTime splitK M_bound (fun _ => 0) n) ∧
    (∃ SS : SymSymCircuit n,
      SS.wireCount = n + 1 ∧
      ((symMaxBottomWireCount SS + 1) * ((symMaxBottomWireCount SS + 1) * SS.bottom.length) ≤
        (n + 2) ^ 3) ∧
      ∀ w : Word, w.length = n →
        SS.evalWord w = (PNP.WilliamsACC0Bridge.majMajParity n).eval w)
  -- Cyclic trace invariance `tr((AB)C) = tr((BC)A)` over any `[CommRing R]`.
  trace_cycle : ∀ {R : Type} [CommRing R] {p q s : Nat}
      (A : RMatrix R p q) (B : RMatrix R q s) (C : RMatrix R s p),
    matTrace (matMul (matMul A B) C) = matTrace (matMul (matMul B C) A)
  -- Exact Coppersmith `#SAT` on `SymSymCircuit` inside rank capacity.
  coppersmith_sharpSAT : ∀ (M : CoppersmithRectMMModel) (n : Nat) (C : SymSymCircuit n),
    (symMaxBottomWireCount C + 1) * ((symMaxBottomWireCount C + 1) * C.bottom.length) ≤
      M.rMax (2 ^ splitRight n) →
    symSymCoppersmithCount M n C = symSymExactAcceptCount n C
  -- Bit-sliced Coppersmith batch `#SAT` for `ACC0ThrCircuit m`.
  bitSlice_batch : ∀ {m : Nat} (M : CoppersmithRectMMModel) (hm : 2 ≤ m)
      (n' d t : Nat) (Bs : List (PNP.MW18NQPNotInACC0AndCircuitSATCore.ACC0ThrCircuit m))
      (hBs : ∀ B ∈ Bs, B.WellFormed ∧ B.varCount = n' ∧ B.depth ≤ d),
    Bs.length < 2 ^ t →
    (∀ SS : SymSymCircuit n',
      (∀ w : Word, w.length = n' →
        ∃ i : Fin t, SS.evalWord w = bitSlicePred i.val (Bs.countP (fun B => B.eval w))) →
      SS.bottom.length ≤
        (williams14_sym_acc0_thr_to_sym_sym hm n' d (bitSlicePred 0) Bs hBs).choose.bottom.length) →
    ∃ SS : Fin t → SymSymCircuit n',
      (∀ i : Fin t, ∀ w : Word, w.length = n' →
        (SS i).evalWord w = bitSlicePred i.val (Bs.countP (fun B => B.eval w))) ∧
      ((∀ i : Fin t,
          (symMaxBottomWireCount (SS i) + 1) *
            ((symMaxBottomWireCount (SS i) + 1) * (SS i).bottom.length) ≤
          M.rMax (2 ^ splitRight n')) →
        (∑ i : Fin t, 2 ^ i.val * symSymCoppersmithCount M n' (SS i)) =
          (Bs.map fun B => ((List.range (2 ^ n')).filter fun mask =>
            B.eval (maskToWord n' mask)).length).sum)
  -- Weak closure of `ACC⁰[m] ∘ THR` under `AND` (`depth ≤ d + 1`).
  weak_and_closure : ∀ {m n d : Nat}
      (G H : PNP.MW18NQPNotInACC0AndCircuitSATCore.ACC0ThrCircuit m),
    (G.WellFormed ∧ G.varCount = n ∧ G.depth ≤ d) →
    (H.WellFormed ∧ H.varCount = n ∧ H.depth ≤ d) →
    let R := andOfACC0Thr n [G, H]
    R.WellFormed ∧ R.varCount = n ∧ R.depth ≤ d + 1 ∧ R.size = G.size + H.size + 1 ∧
    ∀ x : Word, R.eval x = (G.eval x && H.eval x)
  -- Gate-by-gate `#SAT` consistency soundness for DAG circuits (Theorem 2.5).
  gate_by_gate_sound : ∀ (n : Nat) (gs : List DAGGateOp) (G : Nat → Word → Bool),
    (∀ (j : Nat) (hj : j < gs.length), match gs[j]'hj with
      | .input idx => ∀ w : Word, w.length = n → G j w = lookup w idx
      | .const b => ∀ w : Word, w.length = n → G j w = b
      | .neg s => s < j ∧ wordSharpSAT n (G s) + wordSharpSAT n (G j) = 2 ^ n ∧
          wordSharpSAT n (fun w => G s w && G j w) = 0
      | .andGate s₁ s₂ => s₁ < j ∧ s₂ < j ∧
          wordSharpSAT n (fun w => G s₁ w && G s₂ w) =
            wordSharpSAT n (fun w => (G s₁ w && G s₂ w) && G j w) ∧
          wordSharpSAT n (G j) =
            wordSharpSAT n (fun w => (G s₁ w && G s₂ w) && G j w)) →
    ∀ j : Nat, j < gs.length → ∀ w : Word, w.length = n → G j w = lookup (evalDAGOps w gs) j
  -- Conditional `NEXP ⊄ ACC⁰[m] ◦ THR` via `SymmetricRankCoppersmithCAPP`.
  nexp_lower_bound : ∀ {m d : Nat} {S D_bound sBound rankBound timeBound : Nat → Nat},
    PNP.EasyWitnessWilliamsBridge.WilliamsComplexitySystem →
    ∀ (M : CoppersmithRectMMModel),
    SymmetricRankCoppersmithCAPP
      (PNP.MW18NQPNotInACC0AndCircuitSATCore.acc0ThrCircuitClass m d)
      M sBound rankBound timeBound →
    (∀ V : PNP.EasyWitnessWilliamsBridge.SuccinctTableVerifier,
      PNP.EasyWitnessWilliamsBridge.HasEasyWitnesses V S) →
    (∀ V : PNP.EasyWitnessWilliamsBridge.SuccinctTableVerifier,
      PNP.EasyWitnessWilliamsBridge.DefectCircuitSpec V D_bound) →
    ∀ (encToCirc : Nat → PNP.OracleCircuit.Circuit →
        (PNP.MW18NQPNotInACC0AndCircuitSATCore.acc0ThrCircuitClass m d).Circ),
      (∀ n D, D.WellFormed → D.varCount = n →
        (PNP.MW18NQPNotInACC0AndCircuitSATCore.acc0ThrCircuitClass m d).varCount
          (encToCirc n D) = n) →
      (∀ n D, (PNP.OracleCircuit.encode D).length ≤ D_bound n →
        (PNP.MW18NQPNotInACC0AndCircuitSATCore.acc0ThrCircuitClass m d).size
          (encToCirc n D) ≤ sBound n) →
      (∀ n D (w : Word), D.WellFormed → D.varCount = n → w.length = n →
        (PNP.MW18NQPNotInACC0AndCircuitSATCore.acc0ThrCircuitClass m d).eval
          (encToCirc n D) w = PNP.ConstructiveKarpLipton.evalPure D w) →
      (∃ n₀ : Nat, ∀ n ≥ n₀,
        (S n + timeBound n + D_bound n + n + 1) * (n + 1) * (n + 1) < 2 ^ n) →
      False
  -- Conditional `NQP ⊄ ACC⁰[m] ◦ THR` via `SymmetricRankCoppersmithCAPP`.
  nqp_lower_bound : ∀ {m d k w : Nat} {sCAPP rankBound timeBound wSize tSmall tBig : Nat → Nat}
      (M : CoppersmithRectMMModel),
    PNP.MW18NQPNotInACC0AndCircuitSATCore.MW18AlgorithmicLBSystem
      (PNP.MW18NQPNotInACC0AndCircuitSATCore.acc0ThrCircuitClass m d)
      (PNP.MW18EasyWitnessForNPAndNQPCore.quasipolyBound k)
      sCAPP timeBound wSize tSmall tBig w →
    SymmetricRankCoppersmithCAPP
      (PNP.MW18NQPNotInACC0AndCircuitSATCore.acc0ThrCircuitClass m d)
      M sCAPP rankBound timeBound →
    BeatsBruteForceQuasipoly timeBound w →
    ∃ L : Word → Bool,
      PNP.MW18EasyWitnessForNPAndNQPCore.InNQP L ∧
      ¬ PNP.MW18NQPNotInACC0AndCircuitSATCore.InACC0ThrQuasipoly m d k L
  -- Sibling polynomial-method `NQP ⊄ ACC⁰[m]` from `PolyMethodSymPlusCAPP`.
  nqp_acc0_poly_method : ∀ {m d k w : Nat} {sCAPP M_bound T_compile wSize tSmall tBig : Nat → Nat},
    PNP.MW18NQPNotInACC0AndCircuitSATCore.MW18AlgorithmicLBSystem
      (PNP.MW18NQPNotInACC0AndCircuitSATCore.acc0CircuitClass m d)
      (PNP.MW18EasyWitnessForNPAndNQPCore.quasipolyBound k)
      sCAPP (PNP.WilliamsACC0Bridge.symPlusSatTime (fun r => r / 4) M_bound T_compile)
      wSize tSmall tBig w →
    PNP.MW18NQPNotInACC0AndCircuitSATCore.PolyMethodSymPlusCAPP
      (PNP.MW18NQPNotInACC0AndCircuitSATCore.acc0CircuitClass m d)
      sCAPP (fun r => r / 4) M_bound T_compile →
    (∃ m₁ : Nat, ∀ r ≥ m₁, M_bound r ≤ 2 ^ (r / 4)) →
    (∃ m₂ : Nat, ∀ r ≥ m₂, T_compile r ≤ 2 ^ (r / 2)) →
    ∃ L : Word → Bool,
      PNP.MW18EasyWitnessForNPAndNQPCore.InNQP L ∧
      ¬ PNP.MW18NQPNotInACC0AndCircuitSATCore.InACC0Quasipoly m d k L

/-- Unconditional verification of `Williams14SymSymAtlas`. -/
theorem williams14_symSym_coppersmith_and_wall_evasion_atlas : Williams14SymSymAtlas where
  acc0_thr_to_sym_sym hm n d C hwf hvc hd := by
    obtain ⟨SS, W_sp, hlog, hbl, _, hev⟩ := williams14_acc0_thr_to_sym_sym hm n d C hwf hvc hd
    exact ⟨SS, W_sp, hlog, hbl, hev⟩
  sym_rank_cubed := symSym_symRank_O_t_cubed
  wall_contrast n :=
    ⟨(symPlus_vs_symSym_wall_contrast n).1,
     (symPlus_vs_symSym_wall_contrast n).2.1,
     (symPlus_vs_symSym_wall_contrast n).2.2.1⟩
  trace_cycle A B C := matTrace_mul_cycle A B C
  coppersmith_sharpSAT := symSym_coppersmith_sharpSAT
  bitSlice_batch := fun M hm n' d t Bs hBs ht hCopp => by
    obtain ⟨SS, h1, h2⟩ := acc0Thr_bitSlice_batch_exact M hm n' d t Bs hBs ht hCopp
    exact ⟨SS, fun i => (h1 i).2, h2⟩
  weak_and_closure := acc0Thr_weaklyClosedUnderAND
  gate_by_gate_sound := gateByGate_sharpSAT_sound
  nexp_lower_bound := fun sys M P hE hD enc hvc hsz hev hF =>
    williams14_nexp_not_in_acc0_thr sys M P hE hD enc hvc hsz hev hF
  nqp_lower_bound := fun M sys P hFast =>
    (mw18_nqp_not_in_acc0_thr_via_symSym M sys P hFast).1
  nqp_acc0_poly_method := fun sys poly hM hT =>
    PNP.MW18NQPNotInACC0AndCircuitSATCore.mw18_nqp_not_in_acc0_from_poly_method
      sys poly hM hT

/-! ## Section 3: Chen–Williams (`2019`) Query-Tight `PCPP` & Sum Approximation -/

/-- Prop-level atlas synthesizing Chen–Williams (`2019`, `doi:10.4230/LIPIcs.CCC.2019.19`):
2-query `PCPP → CAPP` tightening, Lemma 3.1 `ETHR → DOR ◦ MAJ`, Structure Lemmas I & II,
exact `DOR` additivity, `THR ◦ THR ↔ MAJ ◦ MAJ` `CAPP` reduction, `ℓ₂` booleanity, `< 1/2`
recovery rounding, `THR → 2 ReLU` simulation, and `1/2 - δ` depth-2 neural inapproximability. -/
structure ChenWilliams19Atlas : Prop where
  -- Query-tight 2-query `PCPP → CAPP` lower bound (`NQP ⊄ 𝒞(sCirc)`).
  two_query_nqp_lb : ∀ {𝒞 : PNP.MW18NQPNotInACC0AndCircuitSATCore.CircuitClass} {q : TwoQueryGate}
      {sCirc sCAPP tCAPP wSize tSmall tBig : Nat → Nat} {w : Nat},
    CW19PCPPLBSystem 𝒞 q sCirc sCAPP tCAPP wSize tSmall tBig w →
    PNP.MW18NQPNotInACC0AndCircuitSATCore.NonTrivialCAPP (twoQueryClass 𝒞 q) sCAPP tCAPP →
    BeatsBruteForceQuasipoly tCAPP w →
    ∃ L : Word → Bool, PNP.MW18EasyWitnessForNPAndNQPCore.InNQP L ∧ ¬ 𝒞.InClass sCirc L
  -- 2-query `PCPP → CAPP` lower bound for `NEXP`.
  two_query_nexp_lb : ∀ {𝒞 : PNP.MW18NQPNotInACC0AndCircuitSATCore.CircuitClass} {q : TwoQueryGate}
      {S D_bound sCirc sCAPP tCAPP : Nat → Nat},
    PNP.EasyWitnessWilliamsBridge.WilliamsComplexitySystem →
    ∀ (P : ECCPCPPVerifier 𝒞 q sCirc),
    (∀ n, 2 * sCirc n + 1 ≤ sCAPP n) →
    ∀ A : PNP.MW18NQPNotInACC0AndCircuitSATCore.NonTrivialCAPP (twoQueryClass 𝒞 q) sCAPP tCAPP,
      4 * P.sDen < (P.sDen - P.sNum) * A.errDenom →
      (∀ V : PNP.EasyWitnessWilliamsBridge.SuccinctTableVerifier,
        PNP.EasyWitnessWilliamsBridge.HasEasyWitnesses V S) →
      (∀ V : PNP.EasyWitnessWilliamsBridge.SuccinctTableVerifier,
        PNP.EasyWitnessWilliamsBridge.DefectCircuitSpec V D_bound) →
      PNP.EasyWitnessWilliamsBridge.FasterThanBruteForceSAT D_bound
        (fun n => P.numChecks n * tCAPP n + n + 1) →
      (∃ n₀ : Nat, ∀ n ≥ n₀,
        (S n + (P.numChecks n * tCAPP n + n + 1) + D_bound n + n + 1) * (n + 1) * (n + 1) < 2 ^ n) →
      False
  -- Lemma 3.1: `ETHR` modulo `p` compiles to `DOR_{n+1} ◦ ETHR`.
  lemma31_mod_p : ∀ (g : ExactThresholdGate) (p : Nat), 1 ≤ p → ∀ x : Word,
    let checks := (List.range (g.weights.length + 1)).map fun k : Nat =>
      ({ weights := g.weights.map fun w => w % (p : Int)
         threshold := g.threshold % (p : Int) + (k : Int) * (p : Int) } : ExactThresholdGate).eval x
    isDisjointBoolList checks ∧
    (evalDOR checks = true ↔ weightedBitSum g.weights x % (p : Int) = g.threshold % (p : Int))
  -- Structure Lemma I (`THR ◦ ETHR → GapOR ◦ THR ◦ MAJ`).
  structure_lemma_I : ∀ (C : ThrEthrCircuit), C.WellFormed → (∀ w ∈ C.top.weights, w ≤ 0) →
    ∀ (P_max : Nat) (ps : List Nat), ps ≠ [] →
    ∀ (hps : ∀ p ∈ ps, 1 ≤ p ∧ p ≤ P_max),
    (∀ x : Word, x.length = C.varCount → C.eval x = true →
      ps.length ≤ 2 * (ps.filter fun p : Nat =>
        C.bottom.all fun e =>
          decide (weightedBitSum e.weights x % (p : Int) = e.threshold % (p : Int) →
            weightedBitSum e.weights x = e.threshold)).length) →
    let W_max := (C.varCount + 1) * P_max
    let branches := ps.attach.map fun ⟨p, hp⟩ =>
      compileModPToThrMaj C p W_max (hps p hp).1 (Nat.mul_le_mul_left _ (hps p hp).2)
    (∀ b ∈ branches, b.WellFormed ∧ b.varCount = C.varCount ∧
      b.size = 2 * (C.varCount + 1) * C.bottom.length + 1) ∧
    (∀ x : Word, C.eval x = false → (branches.map fun b => b.eval x).count true = 0) ∧
    (∀ x : Word, x.length = C.varCount →
      isGapORBoolList (branches.map fun b => b.eval x) ∧
      evalDOR (branches.map fun b => b.eval x) = C.eval x)
  -- Exact `DOR` `#SAT` additivity across disjoint `MAJ ◦ MAJ` branches.
  dor_additivity : ∀ {W_max : Nat} (D : DorMajMajCircuit W_max),
    ((List.range (2 ^ D.varCount)).filter fun mask =>
      D.eval (maskToWord D.varCount mask)).length =
    ∑ j : Fin D.branches.length,
      PNP.MW18NQPNotInACC0AndCircuitSATCore.classAcceptCount (majMajCircuitClass W_max)
        ⟨D.branches[j.val]'j.isLt, (D.wf _ (List.getElem_mem j.isLt)).1⟩
  -- `MAJ ◦ MAJ` fine-error `CAPP` lifts back to `THR ◦ THR` `CAPP`.
  thr_vs_maj_capp : ∀ {sThr sMaj tMaj L : Nat → Nat} (W_max B D_blk : Nat),
    (∀ C : { C : ThrThrCircuit // C.WellFormed },
      C.1.size ≤ sThr C.1.varCount →
      DorMajMajDecompSpec W_max C B D_blk (L C.1.varCount) (sMaj C.1.varCount)) →
    ∀ A : PNP.MW18NQPNotInACC0AndCircuitSATCore.NonTrivialCAPP
        (majMajCircuitClass W_max) sMaj tMaj,
    (∀ n : Nat, 5 * L n ≤ A.errDenom) →
    Nonempty (PNP.MW18NQPNotInACC0AndCircuitSATCore.NonTrivialCAPP
      thrThrCircuitClass sThr (fun n => L n * tMaj n + n + 1))
  -- `ℓ₂` Booleanity verification (`∑ z_i² (1 - z_i)² = 0 ↔ ∀ i, z_i ∈ {0, 1}`).
  ell2_booleanity : ∀ (N : Nat) (z : Fin N → Rat),
    0 ≤ (∑ i : Fin N, (z i) ^ 2 * (1 - z i) ^ 2) ∧
    ((∑ i : Fin N, (z i) ^ 2 * (1 - z i) ^ 2) = 0 ↔ ∀ i : Fin N, z i = 0 ∨ z i = 1)
  -- Exact `< 1/2` rounding recovery and `THR → 2 ReLU` identity.
  rounding_and_relu :
    (∀ {r ε : Rat} {b : Bool}, ε < 1 / 2 → |r - boolToRat b| ≤ ε → decide (1 / 2 ≤ r) = b) ∧
    ∀ (g : PNP.MW18NQPNotInACC0AndCircuitSATCore.LinearThresholdGate) (x : Word),
      boolToRat (g.eval x) =
        ({ weights := g.weights, bias := 1 - g.threshold } : ReLUGate).evalRat x -
          ({ weights := g.weights, bias := -g.threshold } : ReLUGate).evalRat x
  -- Depth-2 threshold & ReLU neural-network `1/2 - δ` inapproximability (Theorem 1.13).
  sum_approx_and_relu_inapprox : ∀ {m d : Nat}
      {sBound sThr sCAPP rankBound timeBound wSize tSmall tBig : Nat → Nat}
      {w : Nat} {M : CoppersmithRectMMModel},
    1 ≤ d →
    (∀ n : Nat, 2 * sThr n + 1 ≤ sBound n) →
    ∀ (sys : CW19SumApproxLBSystem m d sBound sCAPP rankBound timeBound wSize tSmall tBig w M)
      (δ : Rat), 0 < δ → δ ≤ 1 / 2 →
    let ε := 1 / 2 - δ
    PNP.MW18EasyWitnessForNPAndNQPCore.InNTIME tBig sys.hier.sepLang ∧
    ¬ ApproxBySum (PNP.MW18NQPNotInACC0AndCircuitSATCore.acc0ThrCircuitClass m d)
      sBound ε sys.hier.sepLang ∧
    ¬ ApproxBySum thrCircuitClass sThr ε sys.hier.sepLang ∧
    ∀ (F : Nat → LinearCombCircuit thrCircuitClass)
      (hF : ∀ n : Nat, (F n).varCount = n ∧ (F n).size ≤ sThr n),
      ∃ (n : Nat) (x : Word), x.length = n ∧
        let reluN := thrSumToReLUNet n (F n) (hF n).1
        reluN.evalRat x = (F n).evalRat x ∧
        ε < |reluN.evalRat x - boolToRat (sys.hier.sepLang x)|

/-- Unconditional verification of `ChenWilliams19Atlas`. -/
theorem chen_williams19_pcpp_and_sum_approx_atlas : ChenWilliams19Atlas where
  two_query_nqp_lb sys capp2 hFast := (cw19_two_query_pcpp_to_lower_bound sys capp2 hFast).2
  two_query_nexp_lb sys P hSz A hErr hE hD hSat hFast :=
    cw19_two_query_capp_to_nexp_lb sys P hSz A hErr hE hD hSat hFast
  lemma31_mod_p := cw19_lemma31_mod_p_ethr
  structure_lemma_I := cw19_structure_lemma_I
  dor_additivity D := dor_classAcceptCount_eq_sum D
  thr_vs_maj_capp := fun W_max B D_blk compile A hErr =>
    ⟨thrThr_vs_majMaj_capp_equiv W_max B D_blk compile A hErr⟩
  ell2_booleanity := cw19_ell2_booleanity_identity.2
  rounding_and_relu := ⟨fun hlt happ => (rounding_recovers_bool_of_lt_half hlt happ).1, thr_to_two_relus⟩
  sum_approx_and_relu_inapprox := fun hd hsThr sys δ hδ0 hδle => by
    have hlt : 1 / 2 - δ < 1 / 2 := by linarith
    have h0 : 0 ≤ 1 / 2 - δ := by linarith
    have hnt := cw19_ntime_not_in_sum_acc0_thr sys (1 / 2 - δ) h0 hlt
    have hnn := cw19_depth2_threshold_relu_inapproximability hd hsThr sys δ hδ0 hδle
    exact ⟨hnt.1, hnn.1, hnn.2.1, hnn.2.2⟩

/-! ## Section 4: Unified Unconditional Atlas & `Peano`-Consistent Grand Synthesis -/

/-- Unified Prop-level structure combining the four errata repairs, Williams (`2014`)
`SYM ◦ SYM` Coppersmith atlas, Chen–Williams (`2019`) `PCPP` & approximate-sum atlas,
and unconditional barrier/witnessing contrasts (`P/poly`, Natural Proofs, Algebrization, and
`V⁰` / `VTC⁰` / `VNC¹`), without any arithmetic-consistency assumption. -/
structure ACC0ThrLowerBoundsAtlas : Prop where
  -- Four primary-paper errata repairs and refutation witnesses.
  errata : PrimaryPaperErrataAtlas
  -- Williams (`2014`) `ACC⁰[m] ◦ THR → SYM ◦ SYM` and Coppersmith `#SAT` atlas.
  williams14 : Williams14SymSymAtlas
  -- Chen–Williams (`2019`) query-tight 2-query `PCPP`, Structure Lemmas, and neural approx atlas.
  chen_williams19 : ChenWilliams19Atlas
  -- Constructive Shannon non-uniform lower bound `diagonalHardLang ∉ P/poly`.
  constructive_diagonal_not_in_p_poly :
    ¬ PNP.ConstructiveKarpLipton.InPPoly PNP.ConstructiveKarpLipton.diagonalHardLang
  -- Algebrization boundary: collapsing oracle `bstar` vs separating `sepOracle` & `algExtOracle`.
  algebrization_contrast :
    (∀ L : Word → Bool, InNPA bstar L → InPA bstar L) ∧
    (InNPA PNP.AlgebrizationBarrier.sepOracle
        (PNP.CircuitClosureOracle.satBool PNP.AlgebrizationBarrier.sepOracle) ∧
      ¬ InPA
        (PNP.AlgebrizationBarrier.algExtOracle PNP.AlgebrizationBarrier.sepOracle)
        (PNP.CircuitClosureOracle.satBool PNP.AlgebrizationBarrier.sepOracle))
  -- Bounded-arithmetic witnessing contrast: `V⁰ ⊬ Parity`, `V⁰` cannot prove witnessed linear-size
  -- circuit lower bounds, yet `VTC⁰ ⊢ Parity` and `VTC⁰ ⊆ VNC¹`.
  bounded_arithmetic_contrast :
    IsEmpty (V0CalcProof [] [] [.bExStr 1 (.len 0) isParityPrefixForm]) ∧
    Nonempty (VTC0Proof [] [] [.bExStr 1 (.len 0) isParityPrefixForm]) ∧
    ∀ (lenTerm : NumTerm) (fBit : SigmaB0Form),
      (∀ n : Nat,
        let N := n + (5 * n + 1) + 2 + circuitEncLen n (5 * n + 1)
        n + (5 * n + 1) ≤ lenTerm.evalLen (fun _ => 0) (singleLen N)) →
      IsEmpty (V0CalcProof [] [] [.bExStr 1 lenTerm (witnessedCircuitLBMatrix fBit)])

/-- **Unconditional Verification of `ACC0ThrLowerBoundsAtlas`
(`acc0_thr_and_threshold_lower_bounds_atlas`):**
Establishes every threshold-circuit compilation, symmetric-rank bound, errata repair, 2-query PCPP
reduction, neural-network inapproximability bound, and unconditional barrier contrast using only
Lean's standard axioms. -/
theorem acc0_thr_and_threshold_lower_bounds_atlas : ACC0ThrLowerBoundsAtlas where
  errata := primary_paper_errata_atlas
  williams14 := williams14_symSym_coppersmith_and_wall_evasion_atlas
  chen_williams19 := chen_williams19_pcpp_and_sum_approx_atlas
  constructive_diagonal_not_in_p_poly :=
    PNP.GrandBarrierSynthesis.unconditional_constructive_separations_choice_free.2.1
  algebrization_contrast :=
    ⟨PNP.AlgebrizationBarrier.three_barriers_p_vs_np_synthesis.1.1,
     PNP.AlgebrizationBarrier.three_barriers_p_vs_np_synthesis.2.2.2.2.2⟩
  bounded_arithmetic_contrast :=
    ⟨PNP.PichVTC0AndVNC1Unprovability.v0_vtc0_vnc1_unconditional_witnessing_contrast.1.2.2.2.2.2,
     PNP.PichVTC0AndVNC1Unprovability.v0_vtc0_vnc1_unconditional_witnessing_contrast.1.2.2.2.1,
     PNP.PichVTC0AndVNC1Unprovability.v0_vtc0_vnc1_unconditional_witnessing_contrast.2.1⟩

/-- **Grand Synthesis Linking Threshold Lower Bounds & Classical Barriers
(`acc0_thr_peano_consistent_grand_synthesis`):**
The unique theorem in this atlas assuming
`[FFL.Entailment.Consistent FFL.FirstOrder.Arithmetic.Peano]`, pairing
`acc0_thr_and_threshold_lower_bounds_atlas` with the non-extensional counterexample oracle and
four-barrier theorems from `GrandBarrierSynthesis` and `AlgebrizationBarrier`. -/
theorem acc0_thr_peano_consistent_grand_synthesis
    [FFL.Entailment.Consistent FFL.FirstOrder.Arithmetic.Peano] :
    ACC0ThrLowerBoundsAtlas ∧
    (¬ PNP.OracleCounterexample.RelativizedQ1 ∧
      ¬ PNP.OracleCounterexample.RelativizedQ4 ∧
      (∀ q : Word,
        PNP.OracleCounterexample.counterexampleOracle q = PNP.CircuitClosureOracle.bstar q) ∧
      (FFL.FirstOrder.Arithmetic.Peano ⊬
        PNP.OracleCounterexample.counterexampleWordwiseEqBstar)) ∧
    (∀ n S : Nat, S + 1 ≤ 2 ^ n →
      ¬ PNP.ConstructiveKarpLipton.HasCircuitOfBitSize
        (PNP.ConstructiveKarpLipton.evalTable n (PNP.NaturalProofsBarrier.switchedHardTable n S)) n S) := by
  have h4 := PNP.GrandBarrierSynthesis.four_barrier_and_escape_route_synthesis
  have h3 := PNP.AlgebrizationBarrier.three_barriers_with_nonextensional_counterexample
  exact ⟨acc0_thr_and_threshold_lower_bounds_atlas,
    ⟨h4.1.1.2.1, h4.1.1.2.2.2.2.1, h3.2.2.1, h3.2.2.2.1⟩, h3.2.2.2.2⟩

end PNP.ACC0ThrAndThresholdLowerBoundsAtlas
