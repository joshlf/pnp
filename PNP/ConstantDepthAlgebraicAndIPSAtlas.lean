/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.LSTSetMultilinearImbalancedCore
import PNP.LSTConstantDepthConversionCore
import PNP.StraighteningAndConstantDepthIPSCore
import PNP.LSTSharpnessAndWitnessTheorem
import PNP.Depth4IMMLowerBoundAtlas
import PNP.FunctionalLowerBoundMethodIPS
import PNP.EGOWDepth3AndDepth4RankBarrier
import PNP.AlgebraicNaturalProofsBarrier
import PNP.GrandBarrierSynthesis

/-!
# Constant-Depth Unrestricted Algebraic Circuits & Constant-Depth `IPS`: Unified Atlas

This capstone unifies the four modules formalizing unrestricted constant product-depth algebraic
circuit lower bounds, determinantal ideal bitableau straightening and isolation debordering,
constant-depth `IPS` lower bounds, and sharpness contrasts:

- **Limaye–Srinivasan–Tavenas (`LST`, *J. ACM* 2025, `doi:10.1145/3734215`; *FOCS '21*,
  `ECCC TR21-081`):** Imbalanced Fibonacci Sturmian relative partial-derivative rank,
  unrestricted product-depth-`Δ` to set-multilinear conversion, and super-polynomial lower bounds
  for unrestricted constant-depth circuits computing `IMM_{n,d}`.
- **Andrews–Forbes (*STOC '22*, `arXiv:2112.00792`) & Dey–Guo (*ITCS '26*,
  `arXiv:2511.16492`):** Determinantal minor ideal `I_r(X)` membership, exact `2×2` and `3×3`
  Grassmann–Plücker bitableau straightening laws, block-diagonal isolation debordering, and
  border-circuit debordering into `det_{\Theta(r^{1/3})}`.
- **Elbaz–Govindasamy–Lu–Tzameret (`EGLT`, *STOC '26*, `arXiv:2506.17210`) &
  Behera–Hansen–Limaye–Srinivasan (`BHLS`, `arXiv:2601.06299`):** Constant-depth `IPS` and
  `IPS_LIN` soundness, multiples-method lower-bound transfer for isolated multiples of `IMM_{n,d}`,
  finite-field multilinear constant-depth `IPS_{\mathbb{F}_p}` lower bounds, and algebraic
  natural-proof evasion on singleton target properties.

## Architecture

1. **Four Core Pillars (`lst_pillar1_imbalanced_setMultilinear`,
   `lst_pillar2_constant_depth_conversion_and_imm_lb`,
   `lst_pillar3_straightening_debordering_and_constDepth_ips`,
   `lst_pillar4_sharpness_and_witnesses`):** Choice-and-consistency-free synthesis of the four
   core modules (Modules 1–4).
2. **Five Live Bridges:**
   - **Bridge 1 (`lst_bridge_depth4_imm`):** Connects `IMM_{n,d}` unrestricted constant-depth
     lower bounds and `O(log d)` product-depth upper bounds with `PNP.Depth4IMMLowerBoundAtlas`.
   - **Bridge 2 (`lst_bridge_functional_ips`):** Connects `ConstDepthIPSProof`, linear-size
     `AlgCircuit` compilation, and finite-field multilinear `IPS_{\mathbb{F}_p}` lower bounds with
     `PNP.FunctionalLowerBoundMethodIPS`.
   - **Bridge 3 (`lst_bridge_egow_rank_barrier`):** Contrasts imbalanced relative-rank separation
     and balanced-word collapse against `PNP.EGOWDepth3AndDepth4RankBarrier`.
   - **Bridge 4 (`lst_bridge_algebraic_natural_proofs`):** Connects singleton-target evasion and
     multiples-method lower bounds with `PNP.AlgebraicNaturalProofsBarrier`.
   - **Bridge 5 (`lst_bridge_grand_barrier_synthesis`):** Connects unconditional constant-depth
     algebraic and `IPS` separations with `PNP.GrandBarrierSynthesis` (isolating
     `[FFL.Entailment.Consistent FFL.FirstOrder.Arithmetic.Peano]` strictly to Bridge 5 and the
     unified atlas `lst_const_depth_algebraic_and_ips_atlas`).
3. **Unified Atlas (`lst_const_depth_algebraic_and_ips_atlas`):** Aggregates all four pillars and
   all five live bridges into a single verified theorem.

## Honest Scope Notes

- All constant-depth lower bounds apply to fixed product depth `Δ` (with explicit escalation
  collapse formalized at `Δ = Ω(log log d)` via `sharpness_depth_loglog_escalation_limit`);
  unrestricted polynomial-depth `VP vs VNP` and `P vs NP` remain open.
- `[FFL.Entailment.Consistent FFL.FirstOrder.Arithmetic.Peano]` is isolated strictly to Bridge 5
  and the unified atlas; all four core pillars and Bridges 1–4 are completely free of arithmetic
  consistency hypotheses.
-/

namespace PNP.ConstantDepthAlgebraicAndIPSAtlas

open scoped BigOperators
open PNP.IteratedMatrixMultCore (immPoly LayeredABP)
open PNP.IdealProofSystem (AlgCircuit)
open PNP.LSTSetMultilinearImbalancedCore
open PNP.LSTConstantDepthConversionCore
open PNP.StraighteningAndConstantDepthIPSCore
open PNP.LSTSharpnessAndWitnessTheorem

/-! ## Section 1: Four Core Pillars -/

/-- **Pillar 1 (`lst_pillar1_imbalanced_setMultilinear`):**
Packages the closed-form escalation bound `lstBeta_closed_form` and the unconditional imbalanced
Fibonacci Sturmian set-multilinear lower bound `lst_imbalanced_setMultilinear_lower_bound` over
every field `F`. -/
theorem lst_pillar1_imbalanced_setMultilinear :
    (∀ Λ δ : Nat, 1 ≤ δ → lstBeta Λ δ = (8 * Λ ^ 2) ^ (2 ^ (δ - 1) - 1)) ∧
    (∀ (F : Type) [Field F] {r d Δ Λ : Nat} (hr : 2 ≤ r),
      1 ≤ d → 1 ≤ Δ → 4 ≤ Λ →
      4 * Λ * lstBeta Λ Δ ≤ Nat.fib r →
      Λ * lstBeta Λ Δ ≤ d →
      ∀ C : SetMultilinAlgCircuit F (fibSturmianWord r d),
        C.WellFormed → C.prodDepth ≤ Δ → C.wireSet C.out = Finset.univ →
        ∀ {c : F}, c ≠ 0 → C.eval = c • fibWordPoly F r d (by omega) →
        2 ^ (Nat.fib r * (Λ - 3)) ≤ C.size ∧
          (4 ^ Nat.fib (r + 2)) ^ (Λ - 3) ≤ C.size ^ 6) :=
  ⟨lstBeta_closed_form,
   fun _ _ _ _ _ _ hr hd hΔ hΛ hK hd_ge C hWF hpd hws _ hc heval =>
     lst_imbalanced_setMultilinear_lower_bound hr hd hΔ hΛ hK hd_ge C hWF hpd hws hc heval⟩

/-- **Pillar 2 (`lst_pillar2_constant_depth_conversion_and_imm_lb`):**
Packages unrestricted constant-depth-`Δ` to set-multilinear compilation
(`lst_depthDelta_to_setMultilinear`), Flagship Theorem 1 (`lst_constant_depth_imm_superpoly_lb`),
its super-polynomial dominance over every fixed polynomial bound over `ℚ`
(`lst_constant_depth_imm_beats_any_poly`), and the finite-field multilinear constant-depth `IPS`
separation (`lst_eglt_const_depth_multilinear_lb`). -/
theorem lst_pillar2_constant_depth_conversion_and_imm_lb :
    -- (1) Unrestricted depth-Δ to set-multilinear conversion
    (∀ (F : Type) [Field F] {n d : Nat} {w : WordSig d},
      HasInvertibleUpTo F d →
      ∀ (φ : Fin n → Option (WordVar w)) (C : ConstDepthAlgCircuit F n),
        C.WellFormed →
        ∃ C_sm : SetMultilinAlgCircuit F w,
          C_sm.WellFormed ∧
          C_sm.prodDepth ≤ 2 * C.prodDepth ∧
          C_sm.wireSet C_sm.out = Finset.univ ∧
          C_sm.eval = setMultilinPart w Finset.univ (MvPolynomial.aeval (optVarEval φ) C.eval) ∧
          C_sm.size ≤ lstConvOverhead d * C.wireSize) ∧
    -- (2) Flagship Theorem 1: unconditional constant-depth IMM_{n,d} lower bound
    (∀ (F : Type) [Field F] {r d Δ Λ : Nat},
      HasInvertibleUpTo F d → 2 ≤ r → 1 ≤ d → 1 ≤ Δ → 4 ≤ Λ →
      4 * Λ * lstBeta Λ (2 * Δ) ≤ Nat.fib r →
      Λ * lstBeta Λ (2 * Δ) ≤ d →
      ∀ C : ConstDepthAlgCircuit F (d * (4 ^ Nat.fib (r + 2) * 4 ^ Nat.fib (r + 2))),
        C.WellFormed → C.prodDepth ≤ Δ →
        C.eval = immPoly F (4 ^ Nat.fib (r + 2)) d →
        2 ^ (Nat.fib r * (Λ - 3)) ≤ lstConvOverhead d * C.wireSize ∧
          (lstConvOverhead d ≤ 2 ^ Nat.fib r →
            2 ^ (Nat.fib r * (Λ - 4)) ≤ C.wireSize ∧
            (4 ^ Nat.fib (r + 2)) ^ (Λ - 4) ≤ C.wireSize ^ 6)) ∧
    -- (3) Beats every fixed polynomial c * (N + 2)^k over ℚ
    (∀ (Δ c k : Nat), 1 ≤ Δ →
      ∃ r d : Nat, 2 ≤ r ∧ 1 ≤ d ∧
        let n := 4 ^ Nat.fib (r + 2)
        let N := d * (n * n)
        ∀ C : ConstDepthAlgCircuit ℚ N,
          C.WellFormed → C.prodDepth ≤ Δ → C.eval = immPoly ℚ n d →
          c * (N + 2) ^ k < C.wireSize) ∧
    -- (4) Finite-field constant-depth multilinear IPS lower bound
    (∀ (F : Type) [Field F] {r d Δ Λ : Nat},
      HasInvertibleUpTo F d → (2 : F) ≠ 0 →
      ∀ (hr : 2 ≤ r), 1 ≤ d → 1 ≤ Δ → 4 ≤ Λ →
      4 * Λ * lstBeta Λ (2 * Δ) ≤ Nat.fib r →
      Λ * lstBeta Λ (2 * Δ) ≤ d →
      ∀ (e : WordVar (fibSturmianWord r d) ≃
          Fin (Fintype.card (WordVar (fibSturmianWord r d))))
        (C : ConstDepthAlgCircuit F (Fintype.card (WordVar (fibSturmianWord r d)))),
        C.WellFormed → C.prodDepth ≤ Δ →
        IsMultilinearPoly
          (MvPolynomial.aeval (optVarEval (R := F) (fun v => some (e.symm v))) C.eval) →
        (∀ a : WordVar (fibSturmianWord r d) → Bool, BlockAtMostOne a →
          MvPolynomial.eval (wordBoolVec (F := F) a) (1 + fibWordPoly F r d (by omega)) *
            MvPolynomial.eval (wordBoolVec (F := F) a)
              (MvPolynomial.aeval (optVarEval (R := F) (fun v => some (e.symm v))) C.eval) = 1) →
        2 ^ (Nat.fib r * (Λ - 3)) ≤ lstConvOverhead d * C.wireSize ∧
          (lstConvOverhead d ≤ 2 ^ Nat.fib r →
            2 ^ (Nat.fib r * (Λ - 4)) ≤ C.wireSize ∧
            (4 ^ Nat.fib (r + 2)) ^ (Λ - 4) ≤ C.wireSize ^ 6)) :=
  ⟨fun _ _ _ _ _ hinv φ C hWF => lst_depthDelta_to_setMultilinear hinv φ C hWF,
   fun _ _ _ _ _ _ hinv hr hd hΔ hΛ hK hd_ge C hWF hpd heval =>
     lst_constant_depth_imm_superpoly_lb hinv hr hd hΔ hΛ hK hd_ge C hWF hpd heval,
   lst_constant_depth_imm_beats_any_poly,
   fun _ _ _ _ _ _ hinv h2 hr hd hΔ hΛ hK hd_ge e C hWF hpd hM hinv_bool =>
     lst_eglt_const_depth_multilinear_lb hinv h2 hr hd hΔ hΛ hK hd_ge e C hWF hpd hM hinv_bool⟩

/-- **Pillar 3 (`lst_pillar3_straightening_debordering_and_constDepth_ips`):**
Packages exact `2×2`/`3×3` Grassmann–Plücker bitableau straightening and standard linear
independence, determinantal ideal preservation and divisibility, cube-root isolation debordering
(`straightening_debordering_cbrt`) and border debordering (`border_debordering_compile`), and
Flagship Theorem 2 (`constDepth_ips_multiples_lower_bound`). -/
theorem lst_pillar3_straightening_debordering_and_constDepth_ips :
    -- (1) 2×2 and 3×3 Plücker straightening laws + standard 2×2 linear independence
    ((∀ (R : Type) [CommRing R] (M : Matrix (Fin 2) (Fin 4) R),
        minor2x4 M 0 3 * minor2x4 M 1 2 =
          minor2x4 M 0 2 * minor2x4 M 1 3 - minor2x4 M 0 1 * minor2x4 M 2 3) ∧
      (∀ (R : Type) [CommRing R] (M : Matrix (Fin 3) (Fin 6) R),
        minor3xN M 0 1 2 * minor3xN M 3 4 5 =
          minor3xN M 0 1 3 * minor3xN M 2 4 5 -
          minor3xN M 0 1 4 * minor3xN M 2 3 5 +
          minor3xN M 0 1 5 * minor3xN M 2 3 4) ∧
      (∀ (R : Type) [CommRing R] (α β : R),
        let Xmat : Matrix (Fin 2) (Fin 4) (MvPolynomial (Fin 2 × Fin 4) R) :=
          Matrix.of fun i j => MvPolynomial.X (i, j)
        α • (minor2x4 Xmat 0 1 * minor2x4 Xmat 2 3) +
          β • (minor2x4 Xmat 0 2 * minor2x4 Xmat 1 3) = 0 →
        α = 0 ∧ β = 0)) ∧
    -- (2) Cube-root Θ(r^{1/3}) isolation debordering from detIdeal F n n r
    (∀ (F : Type) [Field F] {r n D : Nat},
      HasInvertibleUpTo F D → r ≤ n →
      ∀ {f : MvPolynomial (Fin n × Fin n) F}, f ∈ detIdeal F n n r →
      (MvPolynomial.aeval (fun p : Fin n × Fin n =>
        padDiagMat r (natCbrt r) n (Matrix.of fun i j : Fin (natCbrt r) => (MvPolynomial.X (i, j) :
          MvPolynomial (Fin (natCbrt r) × Fin (natCbrt r)) F)) p.1 p.2) f).totalDegree ≤ D →
      (∀ q : MvPolynomial (Fin (natCbrt r) × Fin (natCbrt r)) F,
        MvPolynomial.aeval (fun p : Fin n × Fin n =>
          padDiagMat r (natCbrt r) n (Matrix.of fun i j : Fin (natCbrt r) => (MvPolynomial.X (i, j) :
            MvPolynomial (Fin (natCbrt r) × Fin (natCbrt r)) F)) p.1 p.2) f =
          q * detMatPoly F (natCbrt r) →
        q.coeff 0 ≠ 0) →
      natCbrt r ^ 3 ≤ r ∧ r < (natCbrt r + 1) ^ 3 ∧
        ∃ O : OracleLinComb F (Fin n × Fin n) (Fin (natCbrt r) × Fin (natCbrt r)),
          O.size = D + 1 ∧ O.eval f = detMatPoly F (natCbrt r)) ∧
    -- (3) Border-circuit debordering
    (∀ (F : Type) [Field F] {r k n D E : Nat},
      HasInvertibleUpTo F D → HasInvertibleUpTo F E → k ≤ r → r ≤ n →
      ∀ (F_eps : MvPolynomial (Option (Fin n × Fin n)) F),
      (∀ μ ∈ F_eps.support, μ none ≤ E) →
      MvPolynomial.aeval (fun v : Option (Fin n × Fin n) =>
        match v with | none => (0 : MvPolynomial (Fin n × Fin n) F) | some p => MvPolynomial.X p)
        F_eps ∈ detIdeal F n n r →
      (MvPolynomial.aeval (fun p : Fin n × Fin n =>
        padDiagMat r k n (Matrix.of fun i j : Fin k => (MvPolynomial.X (i, j) :
          MvPolynomial (Fin k × Fin k) F)) p.1 p.2)
        (MvPolynomial.aeval (fun v : Option (Fin n × Fin n) =>
          match v with | none => (0 : MvPolynomial (Fin n × Fin n) F) | some p => MvPolynomial.X p)
          F_eps)).totalDegree ≤ D →
      (∀ q : MvPolynomial (Fin k × Fin k) F,
        MvPolynomial.aeval (fun p : Fin n × Fin n =>
          padDiagMat r k n (Matrix.of fun i j : Fin k => (MvPolynomial.X (i, j) :
            MvPolynomial (Fin k × Fin k) F)) p.1 p.2)
          (MvPolynomial.aeval (fun v : Option (Fin n × Fin n) =>
            match v with | none => (0 : MvPolynomial (Fin n × Fin n) F) | some p => MvPolynomial.X p)
            F_eps) = q * detMatPoly F k →
        q.coeff 0 ≠ 0) →
      ∃ O : OracleLinComb F (Option (Fin n × Fin n)) (Fin k × Fin k),
        O.size = (E + 1) * (D + 1) ∧ O.eval F_eps = detMatPoly F k) ∧
    -- (4) Concrete nontrivial isolated witness + Flagship Theorem 2
    ((∀ (R : Type) [CommRing R] [Nontrivial R] {r k n : Nat}, k ≤ r → (hrn : r ≤ n) →
      ∀ (h : MvPolynomial (Fin n × Fin n) R),
        MvPolynomial.eval (fun p : Fin n × Fin n =>
          padDiagMat r k n (0 : Matrix (Fin k) (Fin k) R) p.1 p.2) h = 0 →
        let inc : Fin r → Fin n := fun i => ⟨i.val, lt_of_lt_of_le i.isLt hrn⟩
        let f : MvPolynomial (Fin n × Fin n) R := (1 + h) * minorPoly R n n r inc inc
        let Ymat : Matrix (Fin k) (Fin k) (MvPolynomial (Fin k × Fin k) R) :=
          Matrix.of fun i j => MvPolynomial.X (i, j)
        let hpad := MvPolynomial.aeval (fun p : Fin n × Fin n => padDiagMat r k n Ymat p.1 p.2) h
        f ∈ detIdeal R n n r ∧
          MvPolynomial.aeval (fun p : Fin n × Fin n => padDiagMat r k n Ymat p.1 p.2) f =
            (1 + hpad) * detMatPoly R k ∧
          (1 + hpad).coeff 0 = 1) ∧
      (∀ (R : Type) [CommRing R] [Nontrivial R] {Δ n : Nat}
        {axioms : List (MvPolynomial (Fin n) R)},
        ConstDepthIPSProof R Δ axioms →
        ∀ a : Fin n → Bool,
          (∀ f ∈ axioms, MvPolynomial.eval (fun i => boolToField (F := R) (a i)) f = 0) → False)) :=
  ⟨⟨fun _ _ M => plucker_2x2_straightening M,
    fun _ _ M => plucker_3x3_straightening M,
    fun _ _ α β => standard_2x2_bitableaux_linear_indep α β⟩,
   fun _ _ _ _ _ hinv hrn _ hf hdeg hiso =>
     straightening_debordering_cbrt hinv hrn hf hdeg hiso,
   fun _ _ _ _ _ _ _ hinvD hinvE hkr hrn F_eps hE hlim hdeg hiso =>
     border_debordering_compile hinvD hinvE hkr hrn F_eps hE hlim hdeg hiso,
   ⟨fun R _ _ _ _ _ hkr hrn h hh0 => minor_comb_isolated_leading_factor R hkr hrn h hh0,
    constDepth_ips_multiples_lower_bound.1.1⟩⟩

/-- **Pillar 4 (`lst_pillar4_sharpness_and_witnesses`):**
Packages all three sharpness contrasts (`sharpness_balanced_word_collapse`,
`sharpness_depth_loglog_escalation_limit`, `sharpness_commutative_vs_noncommutative_straightening`)
together with all six kernel-verified `decide` witnesses. -/
theorem lst_pillar4_sharpness_and_witnesses :
    -- Sharpness 1: Balanced-word collapse
    (∀ (F : Type) [Field F] {K m : Nat}, 1 ≤ K →
      (∀ k : Fin m, signedWeight (balWord K m) ({balEven k, balOdd k} : Finset _) = 0) ∧
      evalImbalancedRelRank F (balWord K m) Finset.univ (balDiagPoly F K m) = 1 ∧
      (∃ C : SetMultilinAlgCircuit F (balWord K m),
        C.WellFormed ∧ C.prodDepth ≤ 2 ∧ C.wireSet C.out = Finset.univ ∧
        C.eval = balDiagPoly F K m ∧ C.size ≤ m * (3 * 4 ^ K + 1) + 2)) ∧
    -- Sharpness 2: Depth Δ = Ω(log log d) escalation limit vs O(log d) IMM upper bound
    ((∀ {d Δ Λ : Nat}, 1 ≤ d → 1 ≤ Δ → 2 ≤ Λ → Nat.log 2 d + 2 ≤ 2 ^ (2 * Δ - 1) →
        d < Λ * lstBeta Λ (2 * Δ)) ∧
      (∀ (R : Type) [CommRing R] {n d : Nat} [NeZero n], 1 ≤ d →
        ∃ C : ConstDepthAlgCircuit R (d * (n * n)),
          C.WellFormed ∧ C.prodDepth ≤ Nat.log 2 d + 1 ∧ C.eval = immPoly R n d ∧
          C.wireSize ≤ 8 * d * (n ^ 3 + n ^ 2) + 1)) ∧
    -- Sharpness 3: Commutative r=1 vs r=2 and non-commutative Plücker failure
    ((∀ (R : Type) [CommRing R] (m n : Nat),
        detIdeal R m n 1 =
          Ideal.span { f : MvPolynomial (Fin m × Fin n) R |
            ∃ p : Fin m × Fin n, f = MvPolynomial.X p }) ∧
      (∀ (R : Type) [CommRing R] [Nontrivial R],
        let Xmat : Matrix (Fin 2) (Fin 4) (MvPolynomial (Fin 2 × Fin 4) R) :=
          Matrix.of fun i j => MvPolynomial.X (i, j)
        minor2x4 Xmat 0 3 * minor2x4 Xmat 1 2 ≠ minor2x4 Xmat 0 2 * minor2x4 Xmat 1 3) ∧
      (ncMinor2 ncPluckerWitnessMat 0 3 * ncMinor2 ncPluckerWitnessMat 1 2 -
        ncMinor2 ncPluckerWitnessMat 0 2 * ncMinor2 ncPluckerWitnessMat 1 3 +
        ncMinor2 ncPluckerWitnessMat 0 1 * ncMinor2 ncPluckerWitnessMat 2 3 ≠ 0)) ∧
    -- Six kernel-verified decide witnesses
    ((Nat.fib 6 = 8 ∧ Nat.fib 7 = 13) ∧
      (∀ k : Fin 17, fibPrefixSum 5 k.val < Nat.fib 7) ∧
      (let M : Matrix (Fin 2) (Fin 4) ℤ := !![1, 2, 3, 5; 7, 11, 13, 17]
       minor2x4 M 0 3 * minor2x4 M 1 2 =
         minor2x4 M 0 2 * minor2x4 M 1 3 - minor2x4 M 0 1 * minor2x4 M 2 3 ∧
       minor2x4 M 0 1 * minor2x4 M 2 3 ≠ 0) ∧
      (ncMinor2 ncPluckerWitnessMat 0 3 * ncMinor2 ncPluckerWitnessMat 1 2 -
        ncMinor2 ncPluckerWitnessMat 0 2 * ncMinor2 ncPluckerWitnessMat 1 3 +
        ncMinor2 ncPluckerWitnessMat 0 1 * ncMinor2 ncPluckerWitnessMat 2 3 =
        !![-1, 0; 0, 1]) ∧
      (balWord 3 4 0 + balWord 3 4 1 = 0 ∧
        ∀ i j : Fin 8, i ≠ j → fibSturmianWord 5 8 i + fibSturmianWord 5 8 j ≠ 0) ∧
      (2 * lstBeta 2 2 ≤ 100 ∧ 100 < 2 * lstBeta 2 4)) :=
  ⟨fun F _ _ _ hK => sharpness_balanced_word_collapse F hK,
   sharpness_depth_loglog_escalation_limit,
   sharpness_commutative_vs_noncommutative_straightening,
   ⟨⟨witness_fib_diophantine_r6.1, witness_fib_diophantine_r6.2.1⟩,
    witness_sturmian_prefix_r5_d16.1,
    witness_plucker_2x2_numeric,
    witness_noncomm_plucker_failure,
    witness_balanced_vs_imbalanced_zero_sum,
    witness_loglog_depth_threshold⟩⟩

/-! ## Section 2: Five Live Repository Bridges -/

/-- **Bridge 1 (`lst_bridge_depth4_imm`):**
Wires our unrestricted constant product-depth `Δ` super-polynomial `IMM_{n,d}` lower bound and
`O(log d)` product-depth upper bound directly alongside `PNP.Depth4IMMLowerBoundAtlas` (layered
ABP upper bound, shifted-PD depth-4 `n^{Ω(d/t)}` lower bound, and Tavenas optimality). -/
theorem lst_bridge_depth4_imm :
    -- Unrestricted constant-depth super-polynomial IMM lower bound over ℚ
    (∀ (Δ c k : Nat), 1 ≤ Δ →
      ∃ r d : Nat, 2 ≤ r ∧ 1 ≤ d ∧
        let n := 4 ^ Nat.fib (r + 2)
        let N := d * (n * n)
        ∀ C : ConstDepthAlgCircuit ℚ N,
          C.WellFormed → C.prodDepth ≤ Δ → C.eval = immPoly ℚ n d →
          c * (N + 2) ^ k < C.wireSize) ∧
    -- Matching O(log d) product-depth polynomial-size circuit for IMM_{n,d}
    (∀ (R : Type) [CommRing R] {n d : Nat} [NeZero n], 1 ≤ d →
      ∃ C : ConstDepthAlgCircuit R (d * (n * n)),
        C.WellFormed ∧ C.prodDepth ≤ Nat.log 2 d + 1 ∧ C.eval = immPoly R n d ∧
        C.wireSize ≤ 8 * d * (n ^ 3 + n ^ 2) + 1) ∧
    -- Depth4IMMLowerBoundAtlas: layered ABP + depth-4 n^{Ω(d/t)} bound + Tavenas construction
    ((∀ (F : Type) [CommSemiring F] [Nontrivial F] (n d : Nat) [NeZero n],
        (immPoly F n d).IsHomogeneous d ∧ (immPoly F n d).totalDegree = d ∧
        (∃ A : LayeredABP F (d * (n * n)) n d,
          A.eval 0 0 = immPoly F n d ∧ A.size = d * (n * n))) ∧
      (∀ (F : Type) [Field F] {n d t : Nat} [NeZero n], 3072 ^ 2 ≤ n → 1 ≤ t → 2 * t + 2 ≤ d →
        ∀ C : PNP.ShiftedPartialDerivativesCore.SigmaPiSigmaPi F (d * (n * n)),
          C.HasDegSumBounds d t → C.eval = immPoly F n d →
          n ^ ((d - 1) / (2 * t + 1)) ≤ 2 ^ 16 * C.size ^ 4)) := by
  have hatlas := PNP.Depth4IMMLowerBoundAtlas.depth4_imm_lower_bound_grand_atlas
  exact ⟨lst_constant_depth_imm_beats_any_poly,
    sharpness_depth_loglog_escalation_limit.2,
    ⟨hatlas.1, hatlas.2.2.1⟩⟩

/-- **Bridge 2 (`lst_bridge_functional_ips`):**
Connects `ConstDepthIPSProof` soundness, linear-size compilation `constDepthToAlgCircuit`, and
the finite-field constant-depth multilinear `IPS_{\mathbb{F}_p}` lower bound with
`PNP.FunctionalLowerBoundMethodIPS` (`IPS_LIN` p-simulation of depth-3 and multilinear `ΣΠΣ-IPS_LIN`
and the FSTW single-axiom Boolean functional-inverse identity). -/
theorem lst_bridge_functional_ips :
    -- Constant-depth IPS soundness + linear-size compilation to Grochow–Pitassi AlgCircuit
    ((∀ (R : Type) [CommRing R] [Nontrivial R] {Δ n : Nat}
        {axioms : List (MvPolynomial (Fin n) R)},
        ConstDepthIPSProof R Δ axioms →
        ∀ a : Fin n → Bool,
          (∀ f ∈ axioms, MvPolynomial.eval (fun i => boolToField (F := R) (a i)) f = 0) → False) ∧
      (∀ (R : Type) [CommRing R] {n : Nat} (C : ConstDepthAlgCircuit R n),
        C.WellFormed → ∃ A : AlgCircuit R n, A.toMvPoly = C.eval ∧ A.size ≤ C.wireSize + 1)) ∧
    -- Finite-field constant-depth multilinear IPS_{ZMod p} lower bound
    (∀ (p : Nat) [Fact p.Prime], 3 ≤ p →
      ∀ {r d Δ Λ : Nat}, d < p → (hr : 2 ≤ r) → 1 ≤ d → 1 ≤ Δ → 4 ≤ Λ →
        4 * Λ * lstBeta Λ (2 * Δ) ≤ Nat.fib r →
        Λ * lstBeta Λ (2 * Δ) ≤ d →
        ∀ (e : WordVar (fibSturmianWord r d) ≃
            Fin (Fintype.card (WordVar (fibSturmianWord r d))))
          (C : ConstDepthAlgCircuit (ZMod p) (Fintype.card (WordVar (fibSturmianWord r d)))),
          C.WellFormed → C.prodDepth ≤ Δ →
          IsMultilinearPoly
            (MvPolynomial.aeval (optVarEval (R := ZMod p) (fun v => some (e.symm v))) C.eval) →
          (∀ a : WordVar (fibSturmianWord r d) → Bool, BlockAtMostOne a →
            MvPolynomial.eval (wordBoolVec (F := ZMod p) a)
                (1 + fibWordPoly (ZMod p) r d (by omega)) *
              MvPolynomial.eval (wordBoolVec (F := ZMod p) a)
                (MvPolynomial.aeval (optVarEval (R := ZMod p) (fun v => some (e.symm v))) C.eval) =
              1) →
          2 ^ (Nat.fib r * (Λ - 3)) ≤ lstConvOverhead d * C.wireSize) ∧
    -- FunctionalLowerBoundMethodIPS: p-simulations + FSTW Boolean inverse identity
    ((∀ (R : Type) [CommRing R] [Nontrivial R] (d : Nat),
        PNP.FunctionalLowerBoundMethodIPS.PSimulatesCircuit
          (PNP.FunctionalLowerBoundMethodIPS.linearIPSCircuitSystem R)
          (PNP.FunctionalLowerBoundMethodIPS.depth3SPSIPSLinCircuitSystem R d)) ∧
      (∀ (R : Type) [CommRing R] [Nontrivial R],
        PNP.FunctionalLowerBoundMethodIPS.PSimulatesCircuit
          (PNP.FunctionalLowerBoundMethodIPS.linearIPSCircuitSystem R)
          (PNP.FunctionalLowerBoundMethodIPS.multilinearSPSIPSLinCircuitSystem R)) ∧
      (∀ (F : Type) [Field F] {n : Nat} {f : AlgCircuit F n},
        (∀ a : Fin n → Bool, f.eval (PNP.ROABPAndEvalDimension.boolVec a) ≠ 0) →
        ∀ (π : PNP.IdealProofSystem.LinearIPSProof F [f]) (a : Fin n → Bool),
          (π.axMults[0]'(by rw [π.axLen]; simp)).eval (PNP.ROABPAndEvalDimension.boolVec a) =
            (f.eval (PNP.ROABPAndEvalDimension.boolVec a))⁻¹)) :=
  ⟨constDepth_ips_multiples_lower_bound.1,
   constDepth_ips_multiples_lower_bound.2.2.1,
   ⟨fun R _ _ d => PNP.FunctionalLowerBoundMethodIPS.ips_lin_circuit_p_simulates_depth3_d R d,
    fun R _ _ => PNP.FunctionalLowerBoundMethodIPS.ips_lin_circuit_p_simulates_multilinear_sps R,
    fun _ _ _ _ hnv π a =>
      PNP.FunctionalLowerBoundMethodIPS.fstw_linear_ips_single_axiom_bool_eval hnv π a⟩⟩

/-- **Bridge 3 (`lst_bridge_egow_rank_barrier`):**
Places our imbalanced relative-rank separation (`lst_imbalanced_setMultilinear_lower_bound`),
balanced-word sharpness collapse (`sharpness_balanced_word_collapse`), and isolation debordering
(`straightening_debordering_compile`) alongside `PNP.EGOWDepth3AndDepth4RankBarrier`
(`rankBarriers_honest_open_scope`: universal `O_d(r · n^{⌊d/2⌋})` ceilings for subadditive
linear matrix-rank measures vs. explicit non-subadditive algebraic distinguishers). -/
theorem lst_bridge_egow_rank_barrier :
    -- Imbalanced relative-rank separation vs balanced-word collapse
    ((∀ (F : Type) [Field F] {r d Δ Λ : Nat} (hr : 2 ≤ r),
        1 ≤ d → 1 ≤ Δ → 4 ≤ Λ →
        4 * Λ * lstBeta Λ Δ ≤ Nat.fib r →
        Λ * lstBeta Λ Δ ≤ d →
        ∀ C : SetMultilinAlgCircuit F (fibSturmianWord r d),
          C.WellFormed → C.prodDepth ≤ Δ → C.wireSet C.out = Finset.univ →
          ∀ {c : F}, c ≠ 0 → C.eval = c • fibWordPoly F r d (by omega) →
          2 ^ (Nat.fib r * (Λ - 3)) ≤ C.size) ∧
      (∀ (F : Type) [Field F] {K m : Nat}, 1 ≤ K →
        evalImbalancedRelRank F (balWord K m) Finset.univ (balDiagPoly F K m) = 1 ∧
        ∃ C : SetMultilinAlgCircuit F (balWord K m),
          C.WellFormed ∧ C.prodDepth ≤ 2 ∧ C.wireSet C.out = Finset.univ ∧
          C.eval = balDiagPoly F K m ∧ C.size ≤ m * (3 * 4 ^ K + 1) + 2)) ∧
    -- EGOW linear-rank barrier ceilings & non-subadditive escape route
    (∀ (F : Type) [Field F] [Infinite F] [DecidableEq F] (n d r : Nat),
      1 ≤ n → 1 ≤ r → 3 * r * n < n ^ 3 →
      (∀ (I J : Type) [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
        (M : PNP.EGOWSubadditiveRankMeasureCore.LinearRankMeasure F
          (PNP.EGOWSubadditiveRankMeasureCore.TensorSpace F 3 n) I J) (c : Nat),
        (∀ v : Fin 3 → (Fin n → F),
          M.rank (PNP.EGOWSubadditiveRankMeasureCore.rankOneTensor v) ≤ c) →
        ∀ T : PNP.EGOWSubadditiveRankMeasureCore.TensorSpace F 3 n, M.rank T ≤ (6 * n + 2) * c) ∧
      (∀ (I J : Type) [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
        (M : PNP.EGOWSubadditiveRankMeasureCore.LinearRankMeasure F
          (PNP.EGOWSimplePolyRankCeilingCore.HomogPolySpace F n d) I J) (c : Nat),
        (∀ v : Fin d → (Fin n → F),
          M.rank (PNP.EGOWSimplePolyRankCeilingCore.homogProdMultilinear F n d v) ≤ c) →
        ∀ f : PNP.EGOWSimplePolyRankCeilingCore.HomogPolySpace F n d,
          M.rank f ≤ 2 * c * (1 + ∑ s ∈ Finset.Icc 1 (d / 2), Nat.choose d s * n ^ s)) ∧
      (∃ D : MvPolynomial (Fin (n ^ 3)) F, D ≠ 0 ∧
        let eCod : (Fin 3 → Fin n) ≃ Fin (n ^ 3) :=
          Fintype.equivFinOfCardEq (by simp [Fintype.card_pi])
        let ν := PNP.EGOWDepth3AndDepth4RankBarrier.algebraicRankDistinguisher eCod D (n ^ 2)
        (∀ T : PNP.EGOWSubadditiveRankMeasureCore.TensorSpace F 3 n,
          PNP.EGOWSubadditiveRankMeasureCore.HasTensorRankAtMost T r → ν T = 0) ∧
        (∃ T₀ : PNP.EGOWSubadditiveRankMeasureCore.TensorSpace F 3 n, ν T₀ = n ^ 2) ∧
        (¬ ∃ μ : PNP.EGOWSubadditiveRankMeasureCore.SubadditiveMeasure F
          (PNP.EGOWSubadditiveRankMeasureCore.TensorSpace F 3 n), ∀ T, μ.val T = ν T))) := by
  refine ⟨⟨fun _ _ _ _ _ _ hr hd hΔ hΛ hK hd_ge C hWF hpd hws _ hc heval =>
      (lst_imbalanced_setMultilinear_lower_bound hr hd hΔ hΛ hK hd_ge C hWF hpd hws hc heval).1,
    fun F _ _ _ hK => let h := sharpness_balanced_word_collapse F hK; ⟨h.2.1, h.2.2⟩⟩, ?_⟩
  intro F _ _ _ n d r hn hr hgap3
  have hsc := PNP.EGOWDepth3AndDepth4RankBarrier.rankBarriers_honest_open_scope F n d r hn hr hgap3
  exact ⟨hsc.1, hsc.2.1, hsc.2.2.2⟩

/-- **Bridge 4 (`lst_bridge_algebraic_natural_proofs`):**
Connects our multiples-method lower bound (`multiples_isolated_constDepth_lb`) and singleton-target
evasion (`singleton_poly_evades_alg_natural_proof`) with `PNP.AlgebraicNaturalProofs`
(`vp_algebraic_natural_proofs_barrier` and `five_barriers_p_vs_np_and_vp_synthesis`). -/
theorem lst_bridge_algebraic_natural_proofs :
    -- Multiples-method transfer + singleton-target evasion of algebraic natural proofs
    ((∀ (F : Type) [Field F] {r d Δ Λ D : Nat},
        HasInvertibleUpTo F (max d D) → 2 ≤ r → 1 ≤ d → 1 ≤ Δ → 4 ≤ Λ →
        4 * Λ * lstBeta Λ (2 * (Δ + 2)) ≤ Nat.fib r →
        Λ * lstBeta Λ (2 * (Δ + 2)) ≤ d →
        ∀ (q : MvPolynomial (Fin (d * (4 ^ Nat.fib (r + 2) * 4 ^ Nat.fib (r + 2)))) F),
          q.coeff 0 ≠ 0 →
          (q * immPoly F (4 ^ Nat.fib (r + 2)) d).totalDegree ≤ D →
          ∀ C : ConstDepthAlgCircuit F (d * (4 ^ Nat.fib (r + 2) * 4 ^ Nat.fib (r + 2))),
            C.WellFormed → C.prodDepth ≤ Δ →
            C.eval = q * immPoly F (4 ^ Nat.fib (r + 2)) d →
            2 ^ (Nat.fib r * (Λ - 3)) ≤
              lstConvOverhead d * ((D + 1) * (4 * C.wireSize + 6) + 2)) ∧
      (∀ (p : Nat) [Fact p.Prime], 3 ≤ p →
        ∀ (N D : Nat) (target : MvPolynomial (Fin N) (ZMod p))
          (dist : MvPolynomial (PNP.AlgebraicNaturalProofsCore.MonomialBound N D) (ZMod p)),
          dist ≠ 0 → dist.totalDegree ≤ p - 2 →
          PNP.AlgebraicNaturalProofs.CoeffSparseProp N D p 1 (fun Q => Q = target) ∧
          ¬ (∀ c : PNP.AlgebraicNaturalProofsCore.MonomialBound N D → ZMod p,
              MvPolynomial.eval c dist ≠ 0 →
              PNP.AlgebraicNaturalProofsCore.polyOfCoeffVec N D c = target))) ∧
    -- AlgebraicNaturalProofsBarrier: SuccinctHittingSet exclusion + win-win dichotomy
    ((∀ (F : Type) [CommSemiring F] (n d S_vp S_D d_D : Nat),
        PNP.AlgebraicNaturalProofs.SuccinctHittingSet F n d
          (PNP.AlgebraicNaturalProofsCore.AlgCircuitClass F n S_vp d)
          (PNP.AlgebraicNaturalProofsCore.AlgCircuitClass F
            (PNP.AlgebraicNaturalProofsCore.monomialDim n d) S_D d_D) →
        IsEmpty (PNP.AlgebraicNaturalProofs.AlgNaturalProof F n d
          (PNP.AlgebraicNaturalProofsCore.AlgCircuitClass F n S_vp d)
          (PNP.AlgebraicNaturalProofsCore.AlgCircuitClass F
            (PNP.AlgebraicNaturalProofsCore.monomialDim n d) S_D d_D))) ∧
      (∀ (F : Type) [CommSemiring F] (n d : Nat)
          (C : PNP.AlgebraicNaturalProofs.PolyClass F n)
          (D_class : PNP.AlgebraicNaturalProofs.DistinguisherClass F n d),
        Nonempty (PNP.AlgebraicNaturalProofs.AlgNaturalProof F n d C D_class) ↔
          ¬ PNP.AlgebraicNaturalProofs.UniversalHittingSet F n d C D_class)) := by
  have hfive := PNP.AlgebraicNaturalProofs.five_barriers_p_vs_np_and_vp_synthesis
  exact ⟨⟨constDepth_ips_multiples_lower_bound.2.1, constDepth_ips_multiples_lower_bound.2.2.2⟩,
    ⟨hfive.2.2.2.2.1, hfive.2.2.2.2.2.1⟩⟩

/-- **Bridge 5 (`lst_bridge_grand_barrier_synthesis`):**
Connects our unconditional constant-depth algebraic and `IPS` separations with
`PNP.GrandBarrierSynthesis` (`unconditional_constructive_separations_choice_free` and
`four_barrier_and_escape_route_synthesis`).
`[FFL.Entailment.Consistent FFL.FirstOrder.Arithmetic.Peano]` is isolated strictly to this bridge
and the unified atlas `lst_const_depth_algebraic_and_ips_atlas`. -/
theorem lst_bridge_grand_barrier_synthesis
    [FFL.Entailment.Consistent FFL.FirstOrder.Arithmetic.Peano] :
    -- Unconditional constant-depth algebraic IMM super-polynomial separation + IPS soundness
    ((∀ (Δ c k : Nat), 1 ≤ Δ →
        ∃ r d : Nat, 2 ≤ r ∧ 1 ≤ d ∧
          let n := 4 ^ Nat.fib (r + 2)
          let N := d * (n * n)
          ∀ C : ConstDepthAlgCircuit ℚ N,
            C.WellFormed → C.prodDepth ≤ Δ → C.eval = immPoly ℚ n d →
            c * (N + 2) ^ k < C.wireSize) ∧
      (∀ (R : Type) [CommRing R] [Nontrivial R] {Δ n : Nat}
          {axioms : List (MvPolynomial (Fin n) R)},
          ConstDepthIPSProof R Δ axioms →
          ∀ a : Fin n → Bool,
            (∀ f ∈ axioms, MvPolynomial.eval (fun i => boolToField (F := R) (a i)) f = 0) →
            False)) ∧
    -- GrandBarrierSynthesis: choice-free Shannon non-uniform separation + 4-barrier synthesis
    (¬ PNP.ConstructiveKarpLipton.InPPoly PNP.ConstructiveKarpLipton.diagonalHardLang ∧
      ((∀ {S invDenom : Nat → Nat} (F : PNP.NaturalProofsBarrier.PRFEnsemble S),
          PNP.NaturalProofsBarrier.PRFSecure F invDenom →
          ∀ P : PNP.NaturalProofsBarrier.TruthTableProperty,
            ¬(PNP.NaturalProofsBarrier.ConstructiveProperty P ∧
              PNP.NaturalProofsBarrier.LargeDensity P invDenom ∧
              PNP.NaturalProofsBarrier.UsefulAgainstBitSize P S)) ∧
        (∀ {B S D_bound T_fast : Nat → Nat},
          PNP.EasyWitnessWilliamsBridge.AlgorithmicLowerBoundHypothesis B S D_bound T_fast →
          False))) := by
  have hcore := PNP.GrandBarrierSynthesis.unconditional_constructive_separations_choice_free
  have hfour := PNP.GrandBarrierSynthesis.four_barrier_and_escape_route_synthesis
  exact ⟨⟨lst_constant_depth_imm_beats_any_poly, constDepth_ips_multiples_lower_bound.1.1⟩,
    ⟨hcore.2.1, ⟨hfour.2.1.1, hfour.2.2.2.1⟩⟩⟩

/-! ## Section 3: Unified Constant-Depth Algebraic Circuits & `IPS` Atlas -/

/-- **Unified Atlas (`lst_const_depth_algebraic_and_ips_atlas`):**
Master theorem unifying all four core pillars (imbalanced Fibonacci Sturmian set-multilinear lower
bounds, constant-depth-`Δ` conversion and Flagship Theorem 1 for `IMM_{n,d}`, Grassmann–Plücker
bitableau straightening / isolation debordering and Flagship Theorem 2 for constant-depth `IPS` and
multiples, and all three sharpness contrasts with six kernel-verified `decide` witnesses) together
with all five live repository bridges (`Depth4IMMLowerBoundAtlas`, `FunctionalLowerBoundMethodIPS`,
`EGOWDepth3AndDepth4RankBarrier`, `AlgebraicNaturalProofsBarrier`, and `GrandBarrierSynthesis`).
`[FFL.Entailment.Consistent FFL.FirstOrder.Arithmetic.Peano]` enters strictly via Bridge 5. -/
theorem lst_const_depth_algebraic_and_ips_atlas
    [FFL.Entailment.Consistent FFL.FirstOrder.Arithmetic.Peano] :
    -- Pillar 1: Imbalanced Fibonacci Sturmian set-multilinear lower bound
    (∀ (F : Type) [Field F] {r d Δ Λ : Nat} (hr : 2 ≤ r),
      1 ≤ d → 1 ≤ Δ → 4 ≤ Λ →
      4 * Λ * lstBeta Λ Δ ≤ Nat.fib r →
      Λ * lstBeta Λ Δ ≤ d →
      ∀ C : SetMultilinAlgCircuit F (fibSturmianWord r d),
        C.WellFormed → C.prodDepth ≤ Δ → C.wireSet C.out = Finset.univ →
        ∀ {c : F}, c ≠ 0 → C.eval = c • fibWordPoly F r d (by omega) →
        2 ^ (Nat.fib r * (Λ - 3)) ≤ C.size ∧
          (4 ^ Nat.fib (r + 2)) ^ (Λ - 3) ≤ C.size ^ 6) ∧
    -- Pillar 2 & Bridge 1: Unrestricted constant-depth IMM_{n,d} super-polynomial LB vs O(log d) UB
    ((∀ (Δ c k : Nat), 1 ≤ Δ →
        ∃ r d : Nat, 2 ≤ r ∧ 1 ≤ d ∧
          let n := 4 ^ Nat.fib (r + 2)
          let N := d * (n * n)
          ∀ C : ConstDepthAlgCircuit ℚ N,
            C.WellFormed → C.prodDepth ≤ Δ → C.eval = immPoly ℚ n d →
            c * (N + 2) ^ k < C.wireSize) ∧
      (∀ (R : Type) [CommRing R] {n d : Nat} [NeZero n], 1 ≤ d →
        ∃ C : ConstDepthAlgCircuit R (d * (n * n)),
          C.WellFormed ∧ C.prodDepth ≤ Nat.log 2 d + 1 ∧ C.eval = immPoly R n d ∧
          C.wireSize ≤ 8 * d * (n ^ 3 + n ^ 2) + 1) ∧
      (∀ (F : Type) [Field F] {n d t : Nat} [NeZero n], 3072 ^ 2 ≤ n → 1 ≤ t → 2 * t + 2 ≤ d →
        ∀ C : PNP.ShiftedPartialDerivativesCore.SigmaPiSigmaPi F (d * (n * n)),
          C.HasDegSumBounds d t → C.eval = immPoly F n d →
          n ^ ((d - 1) / (2 * t + 1)) ≤ 2 ^ 16 * C.size ^ 4)) ∧
    -- Pillar 3 & Bridges 2 & 4: Straightening/debordering, constant-depth IPS, multiples, & evasion
    ((∀ (R : Type) [CommRing R] (M : Matrix (Fin 2) (Fin 4) R),
        minor2x4 M 0 3 * minor2x4 M 1 2 =
          minor2x4 M 0 2 * minor2x4 M 1 3 - minor2x4 M 0 1 * minor2x4 M 2 3) ∧
      (∀ (F : Type) [Field F] {r n D : Nat},
        HasInvertibleUpTo F D → r ≤ n →
        ∀ {f : MvPolynomial (Fin n × Fin n) F}, f ∈ detIdeal F n n r →
        (MvPolynomial.aeval (fun p : Fin n × Fin n =>
          padDiagMat r (natCbrt r) n (Matrix.of fun i j : Fin (natCbrt r) =>
            (MvPolynomial.X (i, j) :
              MvPolynomial (Fin (natCbrt r) × Fin (natCbrt r)) F)) p.1 p.2) f).totalDegree ≤ D →
        (∀ q : MvPolynomial (Fin (natCbrt r) × Fin (natCbrt r)) F,
          MvPolynomial.aeval (fun p : Fin n × Fin n =>
            padDiagMat r (natCbrt r) n (Matrix.of fun i j : Fin (natCbrt r) =>
              (MvPolynomial.X (i, j) :
                MvPolynomial (Fin (natCbrt r) × Fin (natCbrt r)) F)) p.1 p.2) f =
            q * detMatPoly F (natCbrt r) →
          q.coeff 0 ≠ 0) →
        natCbrt r ^ 3 ≤ r ∧ r < (natCbrt r + 1) ^ 3 ∧
          ∃ O : OracleLinComb F (Fin n × Fin n) (Fin (natCbrt r) × Fin (natCbrt r)),
            O.size = D + 1 ∧ O.eval f = detMatPoly F (natCbrt r)) ∧
      (∀ (R : Type) [CommRing R] [Nontrivial R] {Δ n : Nat}
          {axioms : List (MvPolynomial (Fin n) R)},
          ConstDepthIPSProof R Δ axioms →
          ∀ a : Fin n → Bool,
            (∀ f ∈ axioms, MvPolynomial.eval (fun i => boolToField (F := R) (a i)) f = 0) →
            False) ∧
      (∀ (p : Nat) [Fact p.Prime], 3 ≤ p →
        ∀ {r d Δ Λ : Nat}, d < p → (hr : 2 ≤ r) → 1 ≤ d → 1 ≤ Δ → 4 ≤ Λ →
          4 * Λ * lstBeta Λ (2 * Δ) ≤ Nat.fib r →
          Λ * lstBeta Λ (2 * Δ) ≤ d →
          ∀ (e : WordVar (fibSturmianWord r d) ≃
              Fin (Fintype.card (WordVar (fibSturmianWord r d))))
            (C : ConstDepthAlgCircuit (ZMod p) (Fintype.card (WordVar (fibSturmianWord r d)))),
            C.WellFormed → C.prodDepth ≤ Δ →
            IsMultilinearPoly
              (MvPolynomial.aeval (optVarEval (R := ZMod p) (fun v => some (e.symm v))) C.eval) →
            (∀ a : WordVar (fibSturmianWord r d) → Bool, BlockAtMostOne a →
              MvPolynomial.eval (wordBoolVec (F := ZMod p) a)
                  (1 + fibWordPoly (ZMod p) r d (by omega)) *
                MvPolynomial.eval (wordBoolVec (F := ZMod p) a)
                  (MvPolynomial.aeval
                    (optVarEval (R := ZMod p) (fun v => some (e.symm v))) C.eval) = 1) →
            2 ^ (Nat.fib r * (Λ - 3)) ≤ lstConvOverhead d * C.wireSize) ∧
      (∀ (F : Type) [CommSemiring F] (n d S_vp S_D d_D : Nat),
        PNP.AlgebraicNaturalProofs.SuccinctHittingSet F n d
          (PNP.AlgebraicNaturalProofsCore.AlgCircuitClass F n S_vp d)
          (PNP.AlgebraicNaturalProofsCore.AlgCircuitClass F
            (PNP.AlgebraicNaturalProofsCore.monomialDim n d) S_D d_D) →
        IsEmpty (PNP.AlgebraicNaturalProofs.AlgNaturalProof F n d
          (PNP.AlgebraicNaturalProofsCore.AlgCircuitClass F n S_vp d)
          (PNP.AlgebraicNaturalProofsCore.AlgCircuitClass F
            (PNP.AlgebraicNaturalProofsCore.monomialDim n d) S_D d_D)))) ∧
    -- Pillar 4 & Bridge 3: Sharpness contrasts, 6 decide witnesses, & EGOW rank barriers
    ((∀ (F : Type) [Field F] {K m : Nat}, 1 ≤ K →
        evalImbalancedRelRank F (balWord K m) Finset.univ (balDiagPoly F K m) = 1 ∧
        ∃ C : SetMultilinAlgCircuit F (balWord K m),
          C.WellFormed ∧ C.prodDepth ≤ 2 ∧ C.wireSet C.out = Finset.univ ∧
          C.eval = balDiagPoly F K m ∧ C.size ≤ m * (3 * 4 ^ K + 1) + 2) ∧
      (2 * lstBeta 2 2 ≤ 100 ∧ 100 < 2 * lstBeta 2 4) ∧
      (ncMinor2 ncPluckerWitnessMat 0 3 * ncMinor2 ncPluckerWitnessMat 1 2 -
        ncMinor2 ncPluckerWitnessMat 0 2 * ncMinor2 ncPluckerWitnessMat 1 3 +
        ncMinor2 ncPluckerWitnessMat 0 1 * ncMinor2 ncPluckerWitnessMat 2 3 =
        !![-1, 0; 0, 1])) ∧
    -- Bridge 5: GrandBarrierSynthesis (isolated Consistent Peano)
    (¬ PNP.ConstructiveKarpLipton.InPPoly PNP.ConstructiveKarpLipton.diagonalHardLang ∧
      (∀ {B S D_bound T_fast : Nat → Nat},
        PNP.EasyWitnessWilliamsBridge.AlgorithmicLowerBoundHypothesis B S D_bound T_fast →
        False)) :=
  ⟨lst_pillar1_imbalanced_setMultilinear.2,
   ⟨lst_bridge_depth4_imm.1, lst_bridge_depth4_imm.2.1, lst_bridge_depth4_imm.2.2.2⟩,
   ⟨lst_pillar3_straightening_debordering_and_constDepth_ips.1.1,
    lst_pillar3_straightening_debordering_and_constDepth_ips.2.1,
    lst_bridge_functional_ips.1.1,
    lst_bridge_functional_ips.2.1,
    lst_bridge_algebraic_natural_proofs.2.1⟩,
   ⟨lst_bridge_egow_rank_barrier.1.2,
    lst_pillar4_sharpness_and_witnesses.2.2.2.2.2.2.2.2,
    lst_pillar4_sharpness_and_witnesses.2.2.2.2.2.2.1⟩,
   ⟨lst_bridge_grand_barrier_synthesis.2.1, lst_bridge_grand_barrier_synthesis.2.2.2⟩⟩

end PNP.ConstantDepthAlgebraicAndIPSAtlas
