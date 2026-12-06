/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.HeltonMcCulloughNCPositzCore
import PNP.FreeConvexLMIRepresentabilityCore
import PNP.LocalCommNCFormulaIPSCore
import PNP.QuantumKikuchiPauliNCSosCore
import PNP.AGHTPositivstellensatzResLinCore
import PNP.GrigorievPositivstellensatzAndCharSep
import PNP.NaturalProofsBarrier
import PNP.GrandBarrierSynthesis

/-!
# Free Real Nullstellensatz, Matrix-Convex LMI Representability, and Proof-Complexity Atlas

This synthesis module unifies the non-commutative real algebraic geometry core developed in
`PNP.HeltonMcCulloughNCPositzCore` and `PNP.FreeConvexLMIRepresentabilityCore` with the repository's
proof-complexity and metamathematical complexity-barrier anchors:

1. **Unconditional Free Real Positivstellensatz & LMI Atlas
   (`helton_mccullough_nc_positz_unconditional_summary`):**
   - **Helton ('02, `helton02_matrixPos_iff_isSOHS`)**: Matrix-positive symmetric free polynomials
     are exact Sums of Hermitian Squares (SOHS) with zero Motzkin gap, contrasted directly with
     commutative Motzkin non-SOS (`commMotzkin_nonneg`, `commMotzkin_not_sos`) via the `2 × 2`
     symmetric NC-Motzkin lift (`ncMotzkin_not_matrixPos`, `ncMotzkin_not_sohs`).
   - **Helton–McCullough ('04, `helton_mccullough04_archimedean_positivstellensatz`)**: Archimedean
     non-commutative Positivstellensatz inside the pure quadratic module `M_Q` (without `q_i q_j`
     cross-products), contrasted directly with Prestel's commutative preordering counterexample
     (`prestel_in_preordering`, `prestel_not_in_quadMod`).
   - **HM '12 / Effros–Winkler & HKM '12 (`bounded_matrixConvex_eq_iInter_freeSpectrahedron`,
     `hkm12_convex_positivstellensatz`, `hkm12_monic_ucp_inclusion`)**: Matrix-convex sets possess
     monic LMI outer approximations and exact Choi–Kraus / UCP inclusion characterizations,
     contrasted with commutative Helton–Vinnikov TV-screen rigidity
     (`tvScreen_not_matrixConvex_2x2`, `tvScreen_no_comm_lmi_rep`).
   - **CHMN '13 Free Real Left-Ideal Nullstellensatz (`chmn13_leftIdeal_nullstellensatz`)**:
     Direct left-ideal membership without real-radical exponents on unrestricted real matrices,
     contrasted with the symmetric left-zero `x² + 1` obstruction
     (`symMatrix_leftZero_x_sq_add_one`) and commutative radical gaps
     (`comm_nilpotent_not_radical`, `comm_sum_sq_not_radical`).

2. **Non-Commutative Proof-Complexity & Quantum Kikuchi Bridge
   (`nc_ips_kikuchi_and_positz_bridge`):**
   Connects free `*`-algebra SOHS / pure-quadratic-module completeness to dynamic
   `LocalComm-NCFormula-IPS` (`O(m³)` upper bound vs. `Ω(m)` static `ncSoS` / `NPA` lower bound
   and characteristic-`2` impossibility in `PNP.LocalCommNCFormulaIPSCore`) and Quantum Kikuchi /
   Pauli `ncSoS` + `LWE` `TC⁰`-Frege hardness (`PNP.QuantumKikuchiPauliNCSosCore`).

3. **Commutative Positivstellensatz & Characteristic Contrast
   (`comm_aght_grigoriev_positz_contrast`):**
   Contrasts commutative Motzkin / Prestel / TV-screen / radical gaps against
   `PNP.AGHTPositivstellensatzResLinCore` (`StaticPosProof`, `Res(lin_F)`, `ROABP-IPS_LIN`,
   gadget lifts) and `PNP.GrigorievPositivstellensatzAndCharSep` (`NS_{𝔽₂}` degree `≤ 22` vs.
   `SoS` / `NS` / `PC` degree `> n / 200` over characteristic `≠ 2`).

4. **Choice-Free / Unconditional Atlas & Peano-Conditional Grand Capstone:**
   `unconditional_nc_positz_and_nullstellensatz_atlas` assembles Sections 1–3 with unconditional
   Razborov–Rudich (`PNP.NaturalProofsBarrier`) and `Classical.choice`-free circuit lower bounds
   (`PNP.GrandBarrierSynthesis.unconditional_constructive_separations_choice_free`).
   `nc_positz_lmi_nullstellensatz_grand_capstone` is the **sole** theorem carrying
   `[FFL.Entailment.Consistent FFL.FirstOrder.Arithmetic.Peano]`.
-/

namespace PNP.FreeRealNullstellensatzAndPositzAtlas

open scoped BigOperators Matrix
open PNP.HeltonMcCulloughNCPositz
open PNP.FreeConvexLMIRepresentability

/-! ## Section 1: Unconditional Helton–McCullough, HKM '12 & CHMN '13 Summary -/

/-- **Unconditional Free Real Positivstellensatz, Matrix-Convex LMI, and Left-Ideal Nullstellensatz
Atlas (`helton_mccullough_nc_positz_unconditional_summary`):**
Packages Helton '02, the `2 × 2` NC-Motzkin witness, Helton–McCullough '04, Prestel's commutative
quadratic-module separation, Effros–Winkler / HM '12 bounded matrix-convex LMI intersection, HKM '12
Convex Positivstellensatz & Monic UCP Inclusion, Helton–Vinnikov TV-screen rigidity, CHMN '13 Free
Real Left-Ideal Nullstellensatz, the symmetric `x² + 1` obstruction, and the commutative radical gaps
using only `[propext, Classical.choice, Quot.sound]`. -/
theorem helton_mccullough_nc_positz_unconditional_summary :
    -- (1) Helton '02 Matrix-Positivity SOHS Theorem:
    (∀ {α : Type} [Fintype α] [DecidableEq α] {σ : α → α}, Function.Involutive σ →
      ∀ {p : FreeStarPoly ℝ α}, IsSymPoly σ p →
      ((∀ (k : Nat) (X : α → Matrix (Fin k) (Fin k) ℝ),
          IsStarTuple σ X → (evalMat X p).PosSemidef) ↔ IsSOHS σ p)) ∧
    -- (2) Commutative Motzkin vs. `2 × 2` symmetric NC-Motzkin separation:
    ((∀ x y : ℝ, 0 ≤ MvPolynomial.eval ![x, y] commMotzkinPoly) ∧
      ¬ IsCommSOS commMotzkinPoly ∧
      abelianize ncMotzkinPoly = commMotzkinPoly ∧
      ¬ (∀ (k : Nat) (X : Fin 2 → Matrix (Fin k) (Fin k) ℝ),
          IsStarTuple id X → (evalMat X ncMotzkinPoly).PosSemidef) ∧
      ¬ IsSOHS id ncMotzkinPoly) ∧
    -- (3) Helton–McCullough '04 Archimedean NC Positivstellensatz vs. Prestel '01:
    ((∀ {α : Type} [Fintype α] [DecidableEq α] {σ : α → α}, Function.Involutive σ →
        ∀ {Q : List (FreeStarPoly ℝ α)}, (∀ q ∈ Q, IsSymPoly σ q) → IsArchimedean σ Q →
        ∀ {p : FreeStarPoly ℝ α}, IsSymPoly σ p →
        (∀ (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
          (X : α → (H →L[ℝ] H)), OpDomain σ Q X → ∀ h : H, 0 ≤ inner ℝ (evalOp X p h) h) →
        ∀ ε : ℝ, 0 < ε → InPureQuadMod σ Q (p + freeC ε)) ∧
      (InCommPreorder prestelQ prestelTarget ∧ ¬ InCommQuadMod prestelQ prestelTarget)) ∧
    -- (4) Effros–Winkler / HM '12 LMI Representability, HKM '12 Convex Positz & UCP Inclusion:
    ((∀ {g : Nat} {K : ∀ d : Nat, Set (Fin g → Matrix (Fin d) (Fin d) ℝ)},
        IsMatrixConvex K → (∀ d, (0 : Fin g → Matrix (Fin d) (Fin d) ℝ) ∈ K d) →
        (∀ d, IsClosed (K d)) → (∀ d, ∃ R : ℝ, ∀ X ∈ K d, ∀ j a b, |X j a b| ≤ R) →
        ∀ d : Nat, K d = ⋂ L : { L : Fin g → Matrix (Fin d) (Fin d) ℝ //
          IsSymTuple L ∧ ∀ m, K m ⊆ FreeSpectrahedron L m }, FreeSpectrahedron L.1 d) ∧
      (∀ {m₁ m₂ g : Nat} {A : Fin g → Matrix (Fin m₁) (Fin m₁) ℝ}, IsSymTuple A →
        ∀ {B₀ : Matrix (Fin m₂) (Fin m₂) ℝ}, B₀ᵀ = B₀ →
        ∀ {B : Fin g → Matrix (Fin m₂) (Fin m₂) ℝ}, IsSymTuple B →
        ((∀ (d : Nat) (X : Fin g → Matrix (Fin d) (Fin d) ℝ),
            X ∈ FreeSpectrahedron A d → (evalLinearPencil B₀ B X).PosSemidef) ↔
          ∀ X ∈ FreeSpectrahedron A m₂, (evalLinearPencil B₀ B X).PosSemidef) ∧
        ((∀ X ∈ FreeSpectrahedron A m₂, (evalLinearPencil B₀ B X).PosSemidef) ↔
          ∃ (r : Nat) (S : Matrix (Fin m₂) (Fin m₂) ℝ)
            (V : Fin r → Matrix (Fin m₁) (Fin m₂) ℝ),
            B₀ = Sᵀ * S + ∑ t : Fin r, (V t)ᵀ * V t ∧
            ∀ j : Fin g, B j = ∑ t : Fin r, (V t)ᵀ * A j * V t)) ∧
      (∀ {m₁ m₂ g : Nat}, 0 < m₁ →
        ∀ {A : Fin g → Matrix (Fin m₁) (Fin m₁) ℝ}, IsSymTuple A →
        ∀ {R_bdd : ℝ}, (∀ X ∈ FreeSpectrahedron A 1, ∀ j : Fin g, |X j 0 0| ≤ R_bdd) →
        ∀ {B : Fin g → Matrix (Fin m₂) (Fin m₂) ℝ}, IsSymTuple B →
        ((∀ d : Nat, FreeSpectrahedron A d ⊆ FreeSpectrahedron B d) ↔
          FreeSpectrahedron A m₂ ⊆ FreeSpectrahedron B m₂) ∧
        (FreeSpectrahedron A m₂ ⊆ FreeSpectrahedron B m₂ ↔
          ∃ (r : Nat) (V : Fin r → Matrix (Fin m₁) (Fin m₂) ℝ),
            (∑ t : Fin r, (V t)ᵀ * V t = 1) ∧
            ∀ j : Fin g, B j = ∑ t : Fin r, (V t)ᵀ * A j * V t))) ∧
    -- (5) Helton–Vinnikov TV-screen rigidity contrast:
    ((∃ (X₁ Y₁ X₂ Y₂ : Matrix (Fin 2) (Fin 2) ℝ),
        (fun j : Fin 2 => if j = 0 then X₁ else Y₁) ∈ FreeSemialgDomain [tvScreenNCPoly] 2 ∧
        (fun j : Fin 2 => if j = 0 then X₂ else Y₂) ∈ FreeSemialgDomain [tvScreenNCPoly] 2 ∧
        ((1 / 2 : ℝ) • (fun j : Fin 2 => if j = 0 then X₁ else Y₁) +
          (1 / 2 : ℝ) • (fun j : Fin 2 => if j = 0 then X₂ else Y₂)) ∉
            FreeSemialgDomain [tvScreenNCPoly] 2) ∧
      (∀ (m : Nat) (A₁ A₂ : Matrix (Fin m) (Fin m) ℝ), A₁ᵀ = A₁ → A₂ᵀ = A₂ →
        { p : ℝ × ℝ | (1 + p.1 • A₁ + p.2 • A₂).PosSemidef } ≠
          { p : ℝ × ℝ | 0 ≤ 1 - p.1 ^ 4 - p.2 ^ 4 })) ∧
    -- (6) CHMN '13 Free Real Left-Ideal Nullstellensatz + obstructions:
    ((∀ {α : Type} [Fintype α] [DecidableEq α]
        (Q : List (FreeStarPoly ℝ α)) (p : FreeStarPoly ℝ α),
        InLeftIdeal Q p ↔
          ∀ (d : Nat) (X : α → Matrix (Fin d) (Fin d) ℝ) (v : Fin d → ℝ),
            (X, v) ∈ MatrixLeftZeroSet Q d → evalMat X p *ᵥ v = 0) ∧
      ((∀ (d : Nat) (X : Fin 1 → Matrix (Fin d) (Fin d) ℝ) (v : Fin d → ℝ),
          IsSymTuple X → evalMat X (freeX 0 ^ 2 + 1 : SymNCPoly ℝ 1) *ᵥ v = 0 →
          evalMat X (1 : SymNCPoly ℝ 1) *ᵥ v = 0) ∧
        ¬ InLeftIdeal [freeX 0 ^ 2 + 1] (1 : SymNCPoly ℝ 1)) ∧
      ((∀ x : ℝ,
          MvPolynomial.eval (fun _ : Fin 1 => x)
            (MvPolynomial.X 0 ^ 2 : MvPolynomial (Fin 1) ℝ) = 0 →
          MvPolynomial.eval (fun _ : Fin 1 => x) (MvPolynomial.X 0) = 0) ∧
        ¬ ∃ g : MvPolynomial (Fin 1) ℝ, MvPolynomial.X 0 = g * (MvPolynomial.X 0 ^ 2)) ∧
      ((∀ v : Fin 2 → ℝ,
          MvPolynomial.eval v
            (MvPolynomial.X 0 ^ 2 + MvPolynomial.X 1 ^ 2 : MvPolynomial (Fin 2) ℝ) = 0 →
          MvPolynomial.eval v (MvPolynomial.X 0) = 0) ∧
        ¬ ∃ g : MvPolynomial (Fin 2) ℝ,
          MvPolynomial.X 0 = g * (MvPolynomial.X 0 ^ 2 + MvPolynomial.X 1 ^ 2))) :=
  ⟨fun hσ _ hp_sym => helton02_matrixPos_iff_isSOHS hσ hp_sym,
   ⟨commMotzkin_nonneg, commMotzkin_not_sos, abelianize_ncMotzkin,
     ncMotzkin_not_matrixPos, ncMotzkin_not_sohs⟩,
   ⟨fun hσ _ hQ hArch _ hp_sym hpos ε hε =>
      helton_mccullough04_archimedean_positivstellensatz hσ hQ hArch hp_sym hpos ε hε,
    ⟨prestel_in_preordering, prestel_not_in_quadMod⟩⟩,
   ⟨fun hK hK0 hKc hKb d => bounded_matrixConvex_eq_iInter_freeSpectrahedron hK hK0 hKc hKb d,
    fun hA _ hB₀ _ hB => hkm12_convex_positivstellensatz hA hB₀ hB,
    fun hm₁ _ hA _ hAbdd _ hB => hkm12_monic_ucp_inclusion hm₁ hA hAbdd hB⟩,
   ⟨tvScreen_not_matrixConvex_2x2, tvScreen_no_comm_lmi_rep⟩,
   ⟨fun Q p => chmn13_leftIdeal_nullstellensatz Q p, symMatrix_leftZero_x_sq_add_one,
     comm_nilpotent_not_radical, comm_sum_sq_not_radical⟩⟩

/-! ## Section 2: Non-Commutative Proof-Complexity & Quantum Kikuchi Bridge -/

/-- **Non-Commutative Proof-Complexity & Quantum Kikuchi Bridge (`nc_ips_kikuchi_and_positz_bridge`):**
Unites Helton '02's bounded-dimension operator-positivity bridge
(`helton02_boundedMatrixPos_implies_opPos`) and Helton–McCullough '04's coercive pure quadratic-module
completeness (`helton_mccullough04_coercive_positivstellensatz`) with:
1. `PNP.LocalCommNCFormulaIPSCore.dynamic_localComm_ncIPS_separates_above_static_ncSoS` (`O(m³)`
   dynamic `LocalComm-NCFormula-IPS` refutations vs. `Ω(m)` static `ncSoS` / `NPA` degree bounds
   and characteristic-`2` impossibility on planar grid Tseitin formulas);
2. `PNP.QuantumKikuchiPauliNCSosCore.quantum_kikuchi_pauli_ncsos_and_lwe_tc0_capstone` (Pauli
   `X_i Z_i = -Z_i X_i` relations, `Ω(m)` Pauli `ncSoS` Quantum Kikuchi bounds, and post-quantum
   `LWE` hardness for `TC⁰`-Frege weak automatability). -/
theorem nc_ips_kikuchi_and_positz_bridge :
    -- (1) Bounded-matrix Helton '02 -> operator positivity & coercive HM '04 exact `InPureQuadMod`:
    ((∀ {α : Type} [Fintype α] [DecidableEq α] {σ : α → α}, Function.Involutive σ →
        ∀ {d : Nat} {p : FreeStarPoly ℝ α}, IsSymPoly σ p → wordDeg p ≤ 2 * d →
        (∀ X : α → Matrix (BoundedWord α d) (BoundedWord α d) ℝ,
          IsStarTuple σ X → (evalMat X p).PosSemidef) →
        ∀ {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
          (Xop : α → (H →L[ℝ] H)), IsOpStarTuple σ Xop → ∀ h : H, 0 ≤ inner ℝ (evalOp Xop p h) h) ∧
      (∀ {α : Type} [Fintype α] [DecidableEq α] {σ : α → α}, Function.Involutive σ →
        ∀ {Q : List (FreeStarPoly ℝ α)}, (∀ q ∈ Q, IsSymPoly σ q) → IsArchimedean σ Q →
        ∀ {p : FreeStarPoly ℝ α}, IsSymPoly σ p →
        ∀ {δ : ℝ}, 0 < δ →
        (∀ (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
          (X : α → (H →L[ℝ] H)), OpDomain σ Q X → ∀ h : H, δ * ‖h‖ ^ 2 ≤ inner ℝ (evalOp X p h) h) →
        InPureQuadMod σ Q p)) ∧
    -- (2) Dynamic `LocalComm-NCFormula-IPS` vs. static `ncSoS` / `NPA` & `char = 2` sharpness:
    ((∀ (F : Type) [Field F], (2 : F) ≠ 0 →
        ∀ (m : Nat) (b : Fin (PNP.LocalCommNCFormulaIPSCore.gridVertCount m m) → Bool),
          PNP.LocalCommNCFormulaIPSCore.totalCharge b = true →
          ∃ π : PNP.LocalCommNCFormulaIPSCore.LocalCommNCIPSProof F
            (PNP.LocalCommNCFormulaIPSCore.gridGraph m m) b, π.size ≤ 48 * (m + 1) ^ 3) ∧
      (∀ m : Nat, 4 ≤ m →
        ∀ b : Fin (PNP.LocalCommNCFormulaIPSCore.gridVertCount m m) → Bool,
          IsEmpty (PNP.LocalCommNCFormulaIPSCore.StaticNCSosRefutation ((m - 3) / 4)
            (PNP.LocalCommNCFormulaIPSCore.gridGraph m m) b)) ∧
      (∀ (F : Type) [Field F], (2 : F) = 0 →
        ∀ (m : Nat) (b : Fin (PNP.LocalCommNCFormulaIPSCore.gridVertCount m m) → Bool),
          IsEmpty (PNP.LocalCommNCFormulaIPSCore.LocalCommNCIPSProof F
            (PNP.LocalCommNCFormulaIPSCore.gridGraph m m) b))) ∧
    -- (3) Pauli `ncSoS` Quantum Kikuchi `Ω(m)` lower bound & post-quantum `LWE` `TC⁰`-Frege hardness:
    ((∀ (n : Nat) (i : Fin n),
        PNP.QuantumKikuchiPauliNCSosCore.PauliAlg.basis
            (PNP.QuantumKikuchiPauliNCSosCore.singlePauli i .X) *
          PNP.QuantumKikuchiPauliNCSosCore.PauliAlg.basis
            (PNP.QuantumKikuchiPauliNCSosCore.singlePauli i .Z) =
          -(PNP.QuantumKikuchiPauliNCSosCore.PauliAlg.basis
              (PNP.QuantumKikuchiPauliNCSosCore.singlePauli i .Z) *
            PNP.QuantumKikuchiPauliNCSosCore.PauliAlg.basis
              (PNP.QuantumKikuchiPauliNCSosCore.singlePauli i .X))) ∧
      (∀ (m : Nat), 11 ≤ m →
        ∀ (b : Fin (PNP.LocalCommNCFormulaIPSCore.gridVertCount m m) → Bool) (lam : ℚ),
          lam < (PNP.LocalCommNCFormulaIPSCore.gridVertCount m m : ℚ) →
          IsEmpty (PNP.QuantumKikuchiPauliNCSosCore.PauliNCSosCert
            (PNP.LocalCommNCFormulaIPSCore.gridEdgeCount m m) ((m - 3) / 4)
            (PNP.QuantumKikuchiPauliNCSosCore.graphTseitinPauliHamiltonian
              (PNP.LocalCommNCFormulaIPSCore.gridGraph m m) b) lam)) ∧
      (∀ (p : PNP.QuantumKikuchiPauliNCSosCore.LWEParams)
        (pk : PNP.QuantumKikuchiPauliNCSosCore.LWEPublicKey p)
        (ct : PNP.QuantumKikuchiPauliNCSosCore.LWECiphertext p),
        ¬ (PNP.QuantumKikuchiPauliNCSosCore.InLWE0 pk ct ∧
          PNP.QuantumKikuchiPauliNCSosCore.InLWE1 pk ct)) ∧
      (∀ (p : PNP.QuantumKikuchiPauliNCSosCore.LWEParams)
        (pk : PNP.QuantumKikuchiPauliNCSosCore.LWEPublicKey p) (d S : Nat)
        (C : PNP.QuantumKikuchiPauliNCSosCore.LWEDisjointCNFCompiler p pk d S)
        (accProb : ∀ {n : Nat}, PNP.PigeonholeTreeResolution.CNF n → Nat → ℚ),
        PNP.QuantumKikuchiPauliNCSosCore.IsWeakAutomatorForTC0Frege d accProb →
        let D : PNP.QuantumKikuchiPauliNCSosCore.LWECiphertext p → ℚ := fun ct => accProb (C.disjCNF ct) S
        (1 : ℚ) / 3 ≤ PNP.QuantumKikuchiPauliNCSosCore.regevEncExpectation pk false D -
            PNP.QuantumKikuchiPauliNCSosCore.regevEncExpectation pk true D ∧
        ((1 : ℚ) / 6 ≤ PNP.QuantumKikuchiPauliNCSosCore.ratAbs
            (PNP.QuantumKikuchiPauliNCSosCore.regevEncExpectation pk false D -
              PNP.QuantumKikuchiPauliNCSosCore.uniformCiphertextExpectation D) ∨
         (1 : ℚ) / 6 ≤ PNP.QuantumKikuchiPauliNCSosCore.ratAbs
            (PNP.QuantumKikuchiPauliNCSosCore.regevEncExpectation pk true D -
              PNP.QuantumKikuchiPauliNCSosCore.uniformCiphertextExpectation D)))) := by
  have hloc := PNP.LocalCommNCFormulaIPSCore.dynamic_localComm_ncIPS_separates_above_static_ncSoS
  have hqk := PNP.QuantumKikuchiPauliNCSosCore.quantum_kikuchi_pauli_ncsos_and_lwe_tc0_capstone
  refine ⟨⟨fun hσ _ _ hp_sym hdeg hpos _ _ _ _ Xop hXop h =>
      helton02_boundedMatrixPos_implies_opPos hσ hp_sym hdeg hpos Xop hXop h,
    fun hσ _ hQ hArch _ hp_sym _ hδ hcoercive =>
      helton_mccullough04_coercive_positivstellensatz hσ hQ hArch hp_sym hδ hcoercive⟩,
   ⟨fun F _ h2 m b hodd => hloc.1 F h2 m b hodd, hloc.2.1,
    fun F _ h2 m b => hloc.2.2.1 F h2 m b⟩,
   ⟨hqk.1, hqk.2.1, hqk.2.2.1, hqk.2.2.2.1⟩⟩

/-! ## Section 3: Commutative Positivstellensatz, `AGHT`, & Grigoriev Contrast -/

/-- **Commutative Positivstellensatz & Characteristic Separation Contrast
(`comm_aght_grigoriev_positz_contrast`):**
Unites the commutative Motzkin / Prestel / Helton–Vinnikov / real-radical obstructions with:
1. `PNP.AGHTPositivstellensatzResLinCore`: unconditional `StaticPosProof` and `Res(lin_F)`
   soundness (`staticPos_sound`, `resLin_sound`), `Pos₁` vs. Cutting Planes vs. `NS`/`PC`/`ROABP`
   separations (`aght_nat_nonneg_encoding`), and substitution gadget lifting (`aght_gadget_lift`);
2. `PNP.GrigorievPositivstellensatzAndCharSep`: `Ω(n)` degree lower bounds for Positivstellensatz
   across Fourier, Boolean, and CNF encodings (`grigoriev_explicit_tseitin_sos_degree_lb`) and
   sharp `NS_{𝔽₂}` degree `≤ 22` vs. `> n / 200` characteristic separation
   (`ns_f2_not_simulated_by_sos_or_charNe2_pc`). -/
theorem comm_aght_grigoriev_positz_contrast :
    -- (1) Commutative Motzkin, Prestel, & Helton–Vinnikov non-SOHS / non-QM / non-LMI gaps:
    (¬ IsCommSOS commMotzkinPoly ∧ ¬ InCommQuadMod prestelQ prestelTarget ∧
      ∀ (m : Nat) (A₁ A₂ : Matrix (Fin m) (Fin m) ℝ), A₁ᵀ = A₁ → A₂ᵀ = A₂ →
        { p : ℝ × ℝ | (1 + p.1 • A₁ + p.2 • A₂).PosSemidef } ≠
          { p : ℝ × ℝ | 0 ≤ 1 - p.1 ^ 4 - p.2 ^ 4 }) ∧
    -- (2) AGHT `StaticPosProof` & `Res(lin_F)` soundness, knapsack/subset-sum bounds & gadget lift:
    ((∀ {F : Type} [Field F] [LinearOrder F] [IsStrictOrderedRing F] {n : Nat}
        {axioms ineqs : List (PNP.IdealProofSystem.AlgCircuit F n)},
        PNP.AGHTPositivstellensatzResLinCore.StaticPosProof F axioms ineqs →
        ∀ x : Fin n → F,
        (∀ i : Fin n, x i ^ 2 - x i = 0) →
        (∀ j : Fin axioms.length, (axioms[j.val]'j.isLt).eval x = 0) →
        (∀ k : Fin ineqs.length, 0 ≤ (ineqs[k.val]'k.isLt).eval x) → False) ∧
      (∀ {F : Type} [CommRing F] [DecidableEq F] {n : Nat}
        {axioms : List (PNP.AGHTPositivstellensatzResLinCore.LinEq F n)},
        PNP.AGHTPositivstellensatzResLinCore.ResLinProof F axioms →
        ∀ a : Fin n → Bool,
        (∀ e ∈ axioms, e.Satisfies (PNP.ROABPAndEvalDimension.boolVec a)) → False) ∧
      (∀ {F : Type} [Field F] [LinearOrder F] [IsStrictOrderedRing F] {n : Nat}
        (w : Fin n → F) (c : F), (∀ i, 0 ≤ w i) → 0 < c →
        (∀ a : Fin n → Bool,
          c ≤ (PNP.AGHTPositivstellensatzResLinCore.natNonnegLinearCircuit F w c).eval
            (PNP.ROABPAndEvalDimension.boolVec a)) ∧
        Nonempty (PNP.AGHTPositivstellensatzResLinCore.DegreeOnePosProof F
          [PNP.AGHTPositivstellensatzResLinCore.natNonnegLinearCircuit F w c] []) ∧
        ∃ π : PNP.AGHTPositivstellensatzResLinCore.StaticPosProof F
          [PNP.AGHTPositivstellensatzResLinCore.natNonnegLinearCircuit F w c] [],
          π.formalDegree ≤ 2) ∧
      (∀ (n : Nat) (π : PNP.FunctionalLowerBoundMethodIPS.ROABPIPSProof ℚ
          [PNP.SubsetSumROABPIPSLowerBound.binarySubsetSumAxiom ℚ n]),
        2 ^ (n / 2) ≤ π.size)) ∧
    -- (3) Grigoriev `Ω(n)` Tseitin Positivstellensatz LB & `char = 2` NS vs `char ≠ 2` SoS/NS/PC:
    ((∀ {F : Type} [Field F] [LinearOrder F] [IsStrictOrderedRing F]
        (n : Nat), 4200 ≤ n →
        ∀ (χ : Fin (PNP.GrigorievLinearNSAndPCLowerBound.explicitTseitinGraph n).numV → Bool),
          PNP.DAGResolutionWidthSize.totalCharge
            (PNP.GrigorievLinearNSAndPCLowerBound.explicitTseitinGraph n) χ = true →
          ∀ π : PNP.GrigorievPositivstellensatzAndCharSep.PsatzRefutation F
            (PNP.GrigorievPositivstellensatzAndCharSep.boolBools F
              (PNP.GrigorievLinearNSAndPCLowerBound.explicitTseitinGraph n).numE)
            ((PNP.DAGResolutionWidthSize.tseitinCNF
              (PNP.GrigorievLinearNSAndPCLowerBound.explicitTseitinGraph n) χ).map
              (PNP.AlgebraicProofCore.clausePoly F)),
            n / 200 < π.deg) ∧
      (∀ (n : Nat), 4200 ≤ n →
        ∀ (χ : Fin (PNP.GrigorievLinearNSAndPCLowerBound.explicitTseitinGraph n).numV → Bool),
          PNP.DAGResolutionWidthSize.totalCharge
            (PNP.GrigorievLinearNSAndPCLowerBound.explicitTseitinGraph n) χ = true →
          (∃ π : PNP.AlgebraicProofCore.AlgNSRefutation (ZMod 2)
              ((PNP.DAGResolutionWidthSize.tseitinCNF
                (PNP.GrigorievLinearNSAndPCLowerBound.explicitTseitinGraph n) χ).map
                (PNP.AlgebraicProofCore.clausePoly (ZMod 2))),
              π.deg ≤ 22) ∧
          (∀ (F : Type) [Field F], (2 : F) ≠ 0 →
            (∀ π : PNP.AlgebraicProofCore.AlgNSRefutation F
                ((PNP.DAGResolutionWidthSize.tseitinCNF
                  (PNP.GrigorievLinearNSAndPCLowerBound.explicitTseitinGraph n) χ).map
                  (PNP.AlgebraicProofCore.clausePoly F)),
                n / 200 < π.deg) ∧
            (∀ π : PNP.AlgebraicProofCore.PCProof F
                ((PNP.DAGResolutionWidthSize.tseitinCNF
                  (PNP.GrigorievLinearNSAndPCLowerBound.explicitTseitinGraph n) χ).map
                  (PNP.AlgebraicProofCore.clausePoly F)),
                n / 200 < π.deg)))) := by
  have haght := PNP.AGHTPositivstellensatzResLinCore.aght_nat_nonneg_encoding
  refine ⟨⟨commMotzkin_not_sos, prestel_not_in_quadMod, tvScreen_no_comm_lmi_rep⟩,
   ⟨fun π x hb hax hineq => PNP.AGHTPositivstellensatzResLinCore.staticPos_sound π x hb hax hineq,
    fun π a hax => PNP.AGHTPositivstellensatzResLinCore.resLin_sound π a hax,
    fun w c hw hc => haght.1 w c hw hc,
    haght.2.2.2⟩,
   ⟨fun {F} _ _ _ n hn χ hodd =>
      (PNP.GrigorievPositivstellensatzAndCharSep.grigoriev_explicit_tseitin_sos_degree_lb
        (F := F) n hn χ hodd).2.2,
    fun n hn χ hodd =>
      let hsep := PNP.GrigorievPositivstellensatzAndCharSep.ns_f2_not_simulated_by_sos_or_charNe2_pc
        n hn χ hodd
      ⟨hsep.1, hsep.2.1⟩⟩⟩

/-! ## Section 4: Unconditional Free Real Nullstellensatz & Positivstellensatz Atlas -/

/-- **Unconditional Cross-Repository Atlas (`unconditional_nc_positz_and_nullstellensatz_atlas`):**
Combines all unconditional algebraic theorems of Modules 1–2 (`helton_mccullough_nc_positz_unconditional_summary`),
the non-commutative proof-complexity & Quantum Kikuchi bridge (`nc_ips_kikuchi_and_positz_bridge`),
the commutative `AGHT` & Grigoriev contrast (`comm_aght_grigoriev_positz_contrast`), and the
unconditional / `Classical.choice`-free barrier foundations (`razborov_rudich_natural_proofs_barrier`,
`firstHardTable_useful_yet_anti_large`, `compileTableauWord_non_extensional`,
`unconditional_constructive_separations_choice_free`) with ZERO Peano-consistency hypotheses. -/
theorem unconditional_nc_positz_and_nullstellensatz_atlas :
    -- (1) Helton '02, NC-Motzkin, HM '04, Prestel, HM '12, HKM '12, TV-screen, CHMN '13:
    (∀ {α : Type} [Fintype α] [DecidableEq α] {σ : α → α}, Function.Involutive σ →
      ∀ {p : FreeStarPoly ℝ α}, IsSymPoly σ p →
      ((∀ (k : Nat) (X : α → Matrix (Fin k) (Fin k) ℝ),
          IsStarTuple σ X → (evalMat X p).PosSemidef) ↔ IsSOHS σ p)) ∧
    ¬ IsCommSOS commMotzkinPoly ∧
    ¬ IsSOHS id ncMotzkinPoly ∧
    (InCommPreorder prestelQ prestelTarget ∧ ¬ InCommQuadMod prestelQ prestelTarget) ∧
    (∀ {α : Type} [Fintype α] [DecidableEq α]
        (Q : List (FreeStarPoly ℝ α)) (p : FreeStarPoly ℝ α),
        InLeftIdeal Q p ↔
          ∀ (d : Nat) (X : α → Matrix (Fin d) (Fin d) ℝ) (v : Fin d → ℝ),
            (X, v) ∈ MatrixLeftZeroSet Q d → evalMat X p *ᵥ v = 0) ∧
    -- (2) Non-commutative IPS / Pauli ncSoS / LWE bridge & commutative Grigoriev separation:
    (∀ m : Nat, 4 ≤ m →
      ∀ b : Fin (PNP.LocalCommNCFormulaIPSCore.gridVertCount m m) → Bool,
        IsEmpty (PNP.LocalCommNCFormulaIPSCore.StaticNCSosRefutation ((m - 3) / 4)
          (PNP.LocalCommNCFormulaIPSCore.gridGraph m m) b)) ∧
    (∀ (m : Nat), 11 ≤ m →
      ∀ (b : Fin (PNP.LocalCommNCFormulaIPSCore.gridVertCount m m) → Bool) (lam : ℚ),
        lam < (PNP.LocalCommNCFormulaIPSCore.gridVertCount m m : ℚ) →
        IsEmpty (PNP.QuantumKikuchiPauliNCSosCore.PauliNCSosCert
          (PNP.LocalCommNCFormulaIPSCore.gridEdgeCount m m) ((m - 3) / 4)
          (PNP.QuantumKikuchiPauliNCSosCore.graphTseitinPauliHamiltonian
            (PNP.LocalCommNCFormulaIPSCore.gridGraph m m) b) lam)) ∧
    (∀ {F : Type} [Field F] [LinearOrder F] [IsStrictOrderedRing F]
        (n : Nat), 4200 ≤ n →
        ∀ (χ : Fin (PNP.GrigorievLinearNSAndPCLowerBound.explicitTseitinGraph n).numV → Bool),
          PNP.DAGResolutionWidthSize.totalCharge
            (PNP.GrigorievLinearNSAndPCLowerBound.explicitTseitinGraph n) χ = true →
          ∀ π : PNP.GrigorievPositivstellensatzAndCharSep.PsatzRefutation F
            (PNP.GrigorievPositivstellensatzAndCharSep.boolBools F
              (PNP.GrigorievLinearNSAndPCLowerBound.explicitTseitinGraph n).numE)
            ((PNP.DAGResolutionWidthSize.tseitinCNF
              (PNP.GrigorievLinearNSAndPCLowerBound.explicitTseitinGraph n) χ).map
              (PNP.AlgebraicProofCore.clausePoly F)),
            n / 200 < π.deg) ∧
    -- (3) Choice-free Razborov–Rudich barrier & anti-large non-extensional witnesses:
    ((∀ {S invDenom : Nat → Nat} (F : PNP.NaturalProofsBarrier.PRFEnsemble S),
        PNP.NaturalProofsBarrier.PRFSecure F invDenom →
        ∀ P : PNP.NaturalProofsBarrier.TruthTableProperty,
          ¬(PNP.NaturalProofsBarrier.ConstructiveProperty P ∧
            PNP.NaturalProofsBarrier.LargeDensity P invDenom ∧
            PNP.NaturalProofsBarrier.UsefulAgainstBitSize P S)) ∧
      (∀ (S : Nat → Nat), (∃ n₀ : Nat, ∀ n ≥ n₀, S n + 1 ≤ 2 ^ n) →
        PNP.NaturalProofsBarrier.UsefulAgainstBitSize
          (PNP.NaturalProofsBarrier.isFirstHardProp S) S ∧
        (∀ n : Nat, S n + 1 ≤ 2 ^ n →
          PNP.NaturalProofsBarrier.uniformHits (PNP.NaturalProofsBarrier.isFirstHardProp S) n = 1)) ∧
      (∃ p₁ p₂ : PNP.BinaryMachine.Program,
        (∀ (x : PNP.OracleCircuit.Word) (m T : Nat) (w : PNP.OracleCircuit.Word),
          w.length = m →
          PNP.BinaryMachine.evaluate p₁ (x ++ w) T =
            PNP.BinaryMachine.evaluate p₂ (x ++ w) T) ∧
        (∀ (x : PNP.OracleCircuit.Word) (m T : Nat),
          PNP.SATCertificate.compileTableauWord p₁ x m T ≠
            PNP.SATCertificate.compileTableauWord p₂ x m T)) ∧
      ¬PNP.ConstructiveKarpLipton.InPPoly PNP.ConstructiveKarpLipton.diagonalHardLang) := by
  have hs := helton_mccullough_nc_positz_unconditional_summary
  have hb := nc_ips_kikuchi_and_positz_bridge
  have hc := comm_aght_grigoriev_positz_contrast
  have hne := PNP.NaturalProofsBarrier.compileTableauWord_non_extensional
  have hcf := PNP.GrandBarrierSynthesis.unconditional_constructive_separations_choice_free
  exact ⟨hs.1, hs.2.1.2.1, hs.2.1.2.2.2.2, hs.2.2.1.2, hs.2.2.2.2.2.1, hb.2.1.2.1, hb.2.2.2.1,
    fun {F} _ _ _ n hn χ hodd => hc.2.2.1 n hn χ hodd,
    ⟨fun F hSec P => PNP.NaturalProofsBarrier.razborov_rudich_natural_proofs_barrier F hSec P,
     fun S hS => let h := PNP.NaturalProofsBarrier.firstHardTable_useful_yet_anti_large S hS
       ⟨h.1, h.2.1⟩,
     ⟨hne.choose, hne.choose_spec.choose, hne.choose_spec.choose_spec.1,
       hne.choose_spec.choose_spec.2.2⟩,
     hcf.2.1⟩⟩

/-! ## Section 5: Peano-Conditional Grand Capstone -/

section PeanoCapstone

open scoped FFL.FirstOrder FFL.FirstOrder.Arithmetic

/-- **Peano-Conditional Grand Capstone (`nc_positz_lmi_nullstellensatz_grand_capstone`):**
The **sole** theorem in this atlas carrying `[FFL.Entailment.Consistent FFL.FirstOrder.Arithmetic.Peano]`,
uniting the unconditional Helton / HM / HKM / CHMN / NC-IPS / Quantum-Kikuchi / AGHT / Grigoriev
algebraic atlas with Gödel unprovability of non-collapse triggers (`pa_cannot_prove_no_contradiction_trigger`),
the full unconditional conservativity panorama (`unconditional_proved_separations_and_conservativity_panorama`),
and the four-barrier synthesis (`four_barrier_and_escape_route_synthesis`). -/
theorem nc_positz_lmi_nullstellensatz_grand_capstone
    [FFL.Entailment.Consistent FFL.FirstOrder.Arithmetic.Peano] :
    -- (1) Full unconditional Free Real Positz / LMI / Nullstellensatz & NC/Comm barrier core:
    ((∀ {α : Type} [Fintype α] [DecidableEq α] {σ : α → α}, Function.Involutive σ →
        ∀ {p : FreeStarPoly ℝ α}, IsSymPoly σ p →
      ((∀ (k : Nat) (X : α → Matrix (Fin k) (Fin k) ℝ),
          IsStarTuple σ X → (evalMat X p).PosSemidef) ↔ IsSOHS σ p)) ∧
      ¬ IsSOHS id ncMotzkinPoly ∧
      (∀ {α : Type} [Fintype α] [DecidableEq α]
          (Q : List (FreeStarPoly ℝ α)) (p : FreeStarPoly ℝ α),
        InLeftIdeal Q p ↔
          ∀ (d : Nat) (X : α → Matrix (Fin d) (Fin d) ℝ) (v : Fin d → ℝ),
            (X, v) ∈ MatrixLeftZeroSet Q d → evalMat X p *ᵥ v = 0) ∧
      ¬PNP.ConstructiveKarpLipton.InPPoly PNP.ConstructiveKarpLipton.diagonalHardLang) ∧
    -- (2) Gödel Second Incompleteness for internalized non-collapse triggers:
    ((∀ K : Nat, FFL.FirstOrder.Arithmetic.Peano ⊢
        ∼PNP.FiniteObstruction.boundedProofLE K) ∧
      (FFL.FirstOrder.Arithmetic.Peano ⊬ PNP.NaturalProofsBarrier.switchedGuardASTSentence) ∧
      (FFL.FirstOrder.Arithmetic.Peano ⊬ PNP.NaturalProofsBarrier.switchedGuardBlueprintSentence) ∧
      (FFL.FirstOrder.Arithmetic.Peano ⊬
        PNP.NaturalProofsBarrier.switchedNonCollapsePiSentence)) ∧
    -- (3) Friedman Π₂⁰ conservativity & Williams `n + G` / relativization / natural-proofs synthesis:
    ((∀ (R : FFL.FirstOrder.ArithmeticSemisentence 2),
        PNP.BoundedTranslation.Bounded R →
        ((FFL.FirstOrder.Arithmetic.Peano ⊢ ∀¹ (∃¹ R)) ↔
          (PNP.StandardRoot.Heyting ⊢ ∀¹ (∃¹ PNP.StandardRoot.intuitionisticReading R)))) ∧
      (PNP.OracleComplexityClasses.InPA PNP.OracleCounterexample.counterexampleOracle
        (PNP.CircuitClosureOracle.satBool PNP.OracleCounterexample.counterexampleOracle) ∧
        ¬PNP.OracleCounterexample.RelativizedQ1 ∧ ¬PNP.OracleCounterexample.RelativizedQ2 ∧
        ¬PNP.OracleCounterexample.RelativizedQ3 ∧ ¬PNP.OracleCounterexample.RelativizedQ4) ∧
      (∀ {B S D_bound T_fast : Nat → Nat},
        PNP.EasyWitnessWilliamsBridge.AlgorithmicLowerBoundHypothesis B S D_bound T_fast →
          False)) := by
  have hat := unconditional_nc_positz_and_nullstellensatz_atlas
  have hpa := PNP.NaturalProofsBarrier.pa_cannot_prove_no_contradiction_trigger
  have hpan := PNP.GrandBarrierSynthesis.unconditional_proved_separations_and_conservativity_panorama
  have hbar := PNP.GrandBarrierSynthesis.four_barrier_and_escape_route_synthesis
  exact ⟨⟨hat.1, hat.2.2.1, hat.2.2.2.2.1, hat.2.2.2.2.2.2.2.2.2.2.2⟩,
    ⟨hpa.1, hpa.2.1, hpa.2.2.1, hpa.2.2.2.1⟩,
    ⟨hpan.2.2.1.1,
     ⟨hbar.1.1.1, hbar.1.1.2.1, hbar.1.1.2.2.1, hbar.1.1.2.2.2.1, hbar.1.1.2.2.2.2.1⟩,
     hbar.2.2.2.1⟩⟩

end PeanoCapstone

end PNP.FreeRealNullstellensatzAndPositzAtlas
