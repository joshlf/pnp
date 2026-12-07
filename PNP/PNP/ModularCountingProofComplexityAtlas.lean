/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.BIKPPNullstellensatzDesignLB
import PNP.BIKPPAllPrimeAlgebraicIncomparability
import PNP.CountMV0Independence
import PNP.AC0ModPFregeCountingSeparations

/-!
# Grand Modular Counting Proof-Complexity Atlas (`Count_m^N`)

This capstone module synthesizes the full proof-complexity landscape of the Modular Counting
Principles `Count_m^N` across propositional algebraic proof systems (`AlgNS`, `PC`, `PCR`),
constant-depth modular Frege systems (`AC⁰`-Frege, `AC⁰[p]`-Frege, and `k`-evaluated
`QMatchTreeDeriv` trees over `AC⁰ + Count_p`), threshold/unrestricted propositional proof systems
(`CP*`, `TC⁰`-Frege `PKT`, `Frege` `PK`), and two-sorted bounded arithmetic (`V⁰`, `V⁰[p]`, `VTC⁰`):

1. **Pillar 1 — Exact `Count_m^N` Definitions, Unsatisfiability, & Degree-`1` Collapse (`p ∣ m`):**
   - `countCNF_unsat`, `countCompleteCNF_unsat`, `countCycleCNF_unsat`, `countPolySystem_unsat`
     whenever `m ∤ N` (`m ∤ S.numV`);
   - Degree-`≤ 1` Nullstellensatz (`count_m_ns_degree_one_over_char_div_m`) and Polynomial Calculus
     (`count_m_pc_degree_one_over_char_div_m`) refutations over every field `F` with `(m : F) = 0`
     and `(S.numV : F) ≠ 0`, plus bounded-degree CNF `AlgNS` refutations
     (`countCNF_algNS_poly_over_char_div_m`, `countCycleCNF_algNS_poly_over_char_div_m`), and the
     exact `Count_2^{2k+1}` ↔ odd-clique Tseitin equivalence (`count2_complete_odd_clique_equiv`).
2. **Pillar 2 — Explicit BIKPP (1994/1996) & BGIP (2001) Linear `Ω(N / q²)` Lower Bounds:**
   - BIKPP `q`-design soundness (`ns_degree_gt_of_bikpp_design`), tight characteristic-`0` `N / q`
     threshold (`bikpp_charZero_count_q_linear_deg_lb`), and for every prime `q`, every `[Field F]`
     with `(q : F) ≠ 0`, and every `N ≥ 35 * 30804 * q ^ 2` with `q ∤ N`, explicit `BIKPPDesign`
     witnesses (`bikpp_count_q_design_all_fields`) together with `Ω(N / q²)` degree lower bounds
     in both `AlgNS_F` (`bikpp_count_q_ns_degree_lb`) and `PC_F` (`bgip_count_q_pc_degree_lb`).
3. **Pillar 3 — All-Prime Pairwise Algebraic Incomparability (`NS`, `PC`, `PCR`):**
   - For all distinct primes `p ≠ q`, `all_prime_algebraic_incomparability` proves simultaneous
     pairwise polynomial incomparability `NS_{𝔽_p} ⋈_p NS_{𝔽_q}`, `PC_{𝔽_p} ⋈_p PC_{𝔽_q}`, and
     `PCR_{𝔽_p} ⋈_p PCR_{𝔽_q}` on explicit constant-width boundary-expander `Mod_q` CNFs.
4. **Pillar 4 — `AC⁰[p]`-Frege, `V⁰`, `V⁰[p]`, Smolensky Barriers, & Prime Incomparability:**
   - Polynomial depth-`d` (`d ≥ 1`) `AC⁰[p]`-Frege refutations of `Count_m^N` (`p ∣ m`, `p ∤ N`),
     unconditional exponential `AC⁰`-Frege lower bound and `AC⁰ ⊊_p AC⁰[p]` strict dominance,
     two-sorted independence `V⁰ ⊬ Count_m` (`v0_cannot_prove_count_m`, `m ≥ 2`), Smolensky
     `AC⁰[p]` circuit & interpolant exponential barriers against `Mod_q`, `Ω(N / q²)`
     `QMatchTreeDeriv` height lower bounds over `AC⁰ + Count_p` (explicitly noting that
     unrestricted non-tree-evaluated `AC⁰[p]`-Frege lower bounds on `Count_q^N` remain open), and
     all-prime bounded-arithmetic incomparability `V⁰(p) ⋈ V⁰(q)`.
5. **Pillar 5 — Unconditional `CP*` / `TC⁰`-Frege / `Frege` Collapse & `V⁰[p] ⊊ VTC⁰`:**
   - For EVERY `m ≥ 1` and `m ∤ S.numV`, constructive polynomial-size, polynomial unary-weight
     Cutting Planes (`countCNF_cp_poly_refutation`), depth-`d` (`d ≥ 1`) `TC⁰`-Frege (`PKT`,
     `countCNF_tc0Frege_poly_refutation`), and unrestricted `Frege` (`PK`,
     `countCNF_frege_poly_refutation`) refutations, together with `V⁰[p] ⊆ VTC⁰` and `V⁰[p] ⊬`
     majority / `NUMONES` comprehension vs. `VTC⁰ ⊢ NUMONES` across all primes `p`, strictly
     extending `V⁰ ⊊ V⁰[2] ⊊ VTC⁰`.

## Prior Art & Attribution

- Paul Beame, Russell Impagliazzo, Jan Krajíček, Toniann Pitassi, and Pavel Pudlák (1996),
  *"Lower bounds on Hilbert's Nullstellensatz and propositional proofs"*,
  Proc. London Math. Soc. 73(1):1–26 (*STOC* 1994).
- Sam Buss, Dima Grigoriev, Russell Impagliazzo, and Toniann Pitassi (2001),
  *"Linear gaps between degrees for the polynomial calculus modulo distinct primes"*,
  J. Comput. Syst. Sci. 62(2):267–289.
- Søren Riis (1997), *"Count(q) does not imply Count(p)"*, Ann. Pure Appl. Logic 86(1):1–45;
  Miklós Ajtai (1994), *"The complexity of the pigeonhole principle"*, Combinatorica 14(4):417–433;
  Alexander Razborov (1987); Roman Smolensky (1987); J. B. Paris and A. J. Wilkie (1985);
  Stephen Cook and Phuong Nguyen (2010), *Logical Foundations of Proof Complexity*.
- Constructively builds on `cslib-community/cslib-frontier`
  (`Logics/Propositional/Algebraic/{Nullstellensatz,PolynomialCalculus}/`),
  `open-goat/pequalnp-proofs` (`ProofComplexity/Helpers/*`), and the published `PNP.*` library
  together with `PNP.ModularCountingPrinciplesCore`, `PNP.BIKPPNullstellensatzDesignCore`,
  `PNP.BIKPPNullstellensatzDesignLB`, `PNP.BIKPPAllPrimeAlgebraicIncomparability`,
  `PNP.AC0ModPFregeCountingCore`, `PNP.CountMV0Independence`, and
  `PNP.AC0ModPFregeCountingSeparations`.
-/

namespace PNP.ModularCountingProofComplexityAtlas

open scoped BigOperators
open PNP.PigeonholeTreeResolution hiding Word nodup_length_le_of_subset
open PNP.BoundedDepthFregeAndInterpolation hiding Word
open PNP.BussFregePHP (cnfSize PSimulates FregeRefutation)
open PNP.TC0Frege
open PNP.AC0FregeTseitinSeparations (StrictPSimulates)
open PNP.AC0FregePHPLowerBound (natRoot)
open PNP.ParisWilkieAC0FregeIndependence
open PNP.ModularBoundedArith
open PNP.ModularFregeCore
open PNP.ModularFregeRefutations
open PNP.ModularFregeHierarchy
open PNP.ModularFregeSeparations
open PNP.AlgebraicProofCore
open PNP.AlekhnovichRazborovExpanderPC (PIncomparable)
open PNP.ModularCountingPrinciplesCore
open PNP.BIKPPNullstellensatzDesignCore
open PNP.BIKPPNullstellensatzDesignLB
open PNP.BIKPPAllPrimeAlgebraicIncomparability
open PNP.AC0ModPFregeCountingCore
open PNP.CountMV0Independence
open PNP.AC0ModPFregeCountingSeparations

/-- **Pillar 1 — Degree-`1` Nullstellensatz & Polynomial Calculus Collapse (`p ∣ m`, `p ∤ N`):**
bundles unsatisfiability of `Count_m^N`, explicit degree-`≤ 1` `AlgNS` and `PC` refutations over
any field `F` with `(m : F) = 0` and `(S.numV : F) ≠ 0`, bounded-degree CNF `AlgNS` refutations,
and the `Count_2^{2k+1}` ↔ odd-clique Tseitin equivalence. -/
theorem pillar1_count_m_unsat_and_char_div_m_collapse :
    (∀ {m : Nat} (S : UniformCountSpec m), ¬ (m ∣ S.numV) → (countCNF S).Unsatisfiable) ∧
    (∀ (F : Type) [Field F] {m : Nat} (S : UniformCountSpec m),
      ¬ (m ∣ S.numV) → ∀ x : Fin S.numE → F,
      (∀ f ∈ countPolySystem F S, MvPolynomial.eval x f = 0) →
      (∀ e : Fin S.numE, x e ^ 2 - x e = 0) → False) ∧
    (∀ (F : Type) [Field F] {m : Nat} (S : UniformCountSpec m),
      (m : F) = 0 → (S.numV : F) ≠ 0 →
      (∃ π : AlgNSRefutation F (countPolySystem F S),
        π.deg ≤ 1 ∧ (∀ e : Fin S.numE, π.boolPolys e = 0) ∧
        π.size ≤ (∑ v : Fin S.numV, ((S.inc v).length + 1)) + 1) ∧
      (∃ π : PCProof F (countPolySystem F S),
        π.deg ≤ 1 ∧ π.steps.length = 2 * S.numV + 2)) ∧
    (∀ (F : Type) [Field F] {m Δ : Nat} (S : UniformCountSpec m),
      (∀ v : Fin S.numV, (S.inc v).length ≤ Δ) → (m : F) = 0 → (S.numV : F) ≠ 0 →
      ∃ π : AlgNSRefutation F ((countCNF S).map (clausePoly F)),
        π.deg ≤ max 2 Δ ∧ π.size ≤ S.numV * (Δ ^ 2 + 2) * 2 ^ Δ + 1) ∧
    (∀ k : Nat,
      (combLists 2 (2 * k + 1)).length = Nat.choose (2 * k + 1) 2 ∧
      (∀ e : Fin (combLists 2 (2 * k + 1)).length,
        ∃! p : { q : Fin (2 * k + 1) × Fin (2 * k + 1) // q.1.val < q.2.val },
          combEdgeSet 2 (2 * k + 1) e = {p.val.1, p.val.2}) ∧
      (∀ v : Fin (2 * k + 1),
        vertexCountPoly (ZMod 2) (completeCountSpec 2 (2 * k + 1)) v =
          (∑ e ∈ (completeInc 2 (2 * k + 1) v).toFinset, MvPolynomial.X e) + 1) ∧
      (∀ α : Fin (combLists 2 (2 * k + 1)).length → Bool,
        (countCompleteCNF 2 (2 * k + 1)).eval α = true →
        ∀ v : Fin (2 * k + 1), (completeInc 2 (2 * k + 1) v).countP α % 2 = 1)) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro m S hndiv
    exact countCNF_unsat S hndiv
  · intro F _ m S hndiv x hax hbool
    exact countPolySystem_unsat S hndiv x hax hbool
  · intro F _ m S hmF hNF
    obtain ⟨π_ns, hns⟩ := count_m_ns_degree_one_over_char_div_m S hmF hNF
    obtain ⟨π_pc, hpc⟩ := count_m_pc_degree_one_over_char_div_m S hmF hNF
    exact ⟨⟨π_ns, hns⟩, ⟨π_pc, hpc⟩⟩
  · intro F _ m Δ S hΔ hmF hNF
    exact countCNF_algNS_poly_over_char_div_m S hΔ hmF hNF
  · exact count2_complete_odd_clique_equiv

/-- **Pillar 2 — Explicit BIKPP (1996) & BGIP (2001) `q`-Design and `Ω(N / q²)` `NS`/`PC` Lower Bounds:**
collects BIKPP `q`-design soundness, the sharp characteristic-`0` `N / q` threshold, and for every
prime `q`, every `[Field F]` with `(q : F) ≠ 0`, and every `N ≥ 35 * 30804 * q ^ 2` (`q ∤ N`),
explicit degree-`Ω(N / q²)` `BIKPPDesign` witnesses and linear degree lower bounds in both `AlgNS_F`
and `PC_F`. -/
theorem pillar2_bikpp_design_and_bgip_linear_lb :
    (∀ (R : Type) [CommRing R] [Nontrivial R] {m d : Nat} {S : UniformCountSpec m},
      BIKPPDesign R S d → ∀ π : AlgNSRefutation R (countPolySystem R S), d < π.deg) ∧
    (∀ (F : Type) [Field F] [CharZero F] {q N : Nat}, 1 ≤ q → q ≤ N →
      ∀ π : AlgNSRefutation F (countCompletePolySystem F q N), N / q < π.deg) ∧
    (∀ (F : Type) [Field F] {q N : Nat} [Fact q.Prime],
      (q : F) ≠ 0 → ¬ (q ∣ N) → 35 * 30804 * q ^ 2 ≤ N →
      let d := ((N / (35 * q ^ 2)) / 604 / 3) / 8 - 2
      Nonempty (BIKPPDesign F (completeCountSpec q N) d) ∧
      (∀ π : AlgNSRefutation F (countCompletePolySystem F q N), d < π.deg) ∧
      (∀ π : PCProof F (countCompletePolySystem F q N), d < π.deg)) := by
  refine ⟨?_, ?_, ?_⟩
  · intro R _ _ m d S D π
    exact ns_degree_gt_of_bikpp_design D π
  · intro F _ _ q N hq hqN π
    exact bikpp_charZero_count_q_linear_deg_lb F hq hqN π
  · intro F _ q N _ hqF hndiv hN
    exact bgip_bikpp_count_q_linear_lb_all_fields F hqF hndiv hN

/-- **Pillar 3 — Unconditional All-Prime Algebraic Incomparability (`NS`, `PC`, `PCR`):**
for every pair of distinct primes `p ≠ q`, `AlgNS`, `PC`, and `PCR` over `𝔽_p` and `𝔽_q` are
pairwise polynomially incomparable (`⋈_p`). -/
theorem pillar3_all_prime_algebraic_incomparability (p q : Nat) [Fact p.Prime] [Fact q.Prime]
    (hne : p ≠ q) :
    PIncomparable (algNSCNFSystem (ZMod p)) (algNSCNFSystem (ZMod q)) ∧
    PIncomparable (pcCNFSystem (ZMod p)) (pcCNFSystem (ZMod q)) ∧
    PIncomparable (pcrCNFSystem (ZMod p)) (pcrCNFSystem (ZMod q)) :=
  all_prime_algebraic_incomparability p q hne

/-- **Pillar 4 — `AC⁰[p]`-Frege, `V⁰`, `V⁰[p]`, Smolensky, BIKPP `q`-Tree, & `V⁰(p) ⋈ V⁰(q)`:**
combines:
1. All-prime `AC⁰[p]`-Frege polynomial refutability of `Count_m^N` (`p ∣ m`, `p ∤ N`),
   unconditional exponential `AC⁰`-Frege lower bound and `AC⁰ ⊊_p AC⁰[p]` dominance, Smolensky
   circuit & interpolant barriers against `Mod_q`, and BIKPP `Ω(N / q²)` `QMatchTreeDeriv` height
   lower bounds over `AC⁰ + Count_p` (unrestricted non-tree-evaluated `AC⁰[p]`-Frege lower bounds
   on `Count_q^N` remain open);
2. Two-sorted standard-model truth `countSigmaB0Form_true_standard` and independence
   `V⁰ ⊬ Count_m` (`v0_cannot_prove_count_m`) for every `m ≥ 2`;
3. All-prime pairwise bounded-arithmetic incomparability `V⁰(p) ⋈ V⁰(q)` and Paris–Wilkie
   reflection (`v0ModP_pairwise_incomparable_counting_and_smolensky`). -/
theorem pillar4_ac0ModP_v0_smolensky_and_prime_incomparability :
    (∀ (p q : Nat) [Fact p.Prime] [Fact q.Prime], p ≠ q →
      ((∀ (m N d : Nat), 1 ≤ d → p ∣ m → ¬ (p ∣ N) →
        ∀ (S : UniformCountSpec m), S.numV = N →
          ∃ π : AC0ModPFregeRefutation (p := p) (Fact.out : p.Prime).pos (countCNF S) d,
            π.symbolSize ≤ S.numV * (500 * p * p * (S.numE + 12) ^ 3) +
              6000 * p ^ 3 * (m * S.numE + S.numV * S.numE + S.numV + p + 12) ^ 4) ∧
      (∀ (m d : Nat), 2 ≤ m →
        let E := 5 ^ (max d 2 + 2)
        let N₀ := 4 ^ E
        ∀ (n : Nat), max 1 N₀ ≤ n →
          ∀ (π : AC0FregeRefutation (countCompleteCNF m (m * n + 1)) d),
            4 ≤ natRoot E n ∧
            2 ^ (natRoot E n) ≤
              π.symbolSize * (20 * (n + 4) * ((combLists m (m * n + 1)).length + n + 4))) ∧
      (∀ (d : Nat), 1 ≤ d →
        StrictPSimulates (ac0ModPFregeSystem p d (Fact.out : p.Prime).pos) (ac0PKFregeSystem d)) ∧
      (∀ (d k : Nat) (C : (n : Nat) → AC0ModPCircuit p n),
        (∀ n, (C n).depth ≤ d) → (∀ n, (C n).size ≤ (n + 2) ^ k) →
        ¬ ∀ (n : Nat) (x : Fin n → Bool), (C n).eval x = modQFin q n x) ∧
      (∀ (n d r S : Nat), 1 ≤ r → 4 * (2 * (r * (p - 1)) ^ d + 1) ^ 2 < n →
        ∀ (C : AC0ModPCircuit p (n + q)), C.depth ≤ d → C.size ≤ S →
        (∀ z : Fin (n + q) → Bool, C.eval z = modQFin q (n + q) z) →
        p ^ r < 4 * q * S) ∧
      (∀ (n : Nat) (x : Fin n → Bool),
        (modQGateFormula q n (Fact.out : q.Prime).pos).eval x = modQFin q n x) ∧
      (∀ (N : Nat), ¬ (p ∣ N) → Nonempty (QMatchTreeDeriv p p N 1 (.leaf false))) ∧
      (∀ (N h : Nat), ¬ (q ∣ N) → 35 * 30804 * q ^ 2 ≤ N →
        QMatchTreeDeriv p q N h (.leaf false) → ((N / (35 * q ^ 2)) / 604 / 3) / 16 ≤ h + 2)) ∧
      ((IsEmpty (V0ModPSigmaB1Proof p [] []
          [.bExStr 1 (.mul (numConst q) (.len 0)) (toModP p (isModQPrefixForm q))]) ∧
        (∀ w : Word,
          let y := (modQPrefixStrDef q).eval (fun _ => 0) (singleStr w)
          y.length = q * w.length ∧
          satSigmaB0 (fun _ => 0) (updateEnv (singleStr w) 1 y) (isModQPrefixForm q) = true) ∧
        IsEmpty (V0ModPSigmaB1Proof q [] []
          [.bExStr 1 (.mul (numConst p) (.len 0)) (toModP q (isModQPrefixForm p))]) ∧
        (∀ w : Word,
          let y := (modQPrefixStrDef p).eval (fun _ => 0) (singleStr w)
          y.length = p * w.length ∧
          satSigmaB0 (fun _ => 0) (updateEnv (singleStr w) 1 y) (isModQPrefixForm p) = true)) ∧
      (∀ (φ : SigmaB0ModPForm p),
        (∀ d k : Nat, ∃ n : Nat,
          ∀ D : AC0ModPFregeDerivation p (Fact.out : p.Prime).pos ([] : CNF n) d
              { lhs := [], rhs := [pwTranslateModP (Fact.out : p.Prime).pos n (fun _ => 0) φ] },
            (p + n + 2) ^ k < D.symbolSize) →
        IsEmpty (V0ModPProof p [] [φ])))) ∧
    (∀ (m : Nat), 2 ≤ m →
      (∀ w : Word, satSigmaB0 (fun _ => 0) (singleStr w) (countSigmaB0Form m) = true) ∧
      IsEmpty (V0Proof [] [countSigmaB0Form m])) := by
  refine ⟨?_, ?_⟩
  · intro p q _ _ hne
    exact ⟨ac0ModPFrege_counting_and_smolensky_bundle p q hne,
      v0ModP_pairwise_incomparable_counting_and_smolensky p q hne⟩
  · intro m hm
    exact ⟨countSigmaB0Form_true_standard m hm, v0_cannot_prove_count_m m hm⟩

/-- **Pillar 5 — Unconditional Polynomial `CP*` / `TC⁰`-Frege / `Frege` Collapse & `V⁰[p] ⊊ VTC⁰`:**
for every `m ≥ 1` and every `S : UniformCountSpec m` with `¬ (m ∣ S.numV)`, gives constructive
polynomial-size, polynomial unary-weight Cutting Planes, depth-`d` (`1 ≤ d`) `TC⁰`-Frege, and
unrestricted `Frege` refutations, together with `V⁰[p] ⊊ VTC⁰` for all primes `p` and
`V⁰ ⊊ V⁰[2] ⊊ VTC⁰`. -/
theorem pillar5_cp_tc0_frege_collapse_and_v0ModP_below_vtc0 :
    (∀ (m : Nat) (S : UniformCountSpec m), 1 ≤ m → ¬ (m ∣ S.numV) →
      (∃ π : CPProof (countCNF S),
        π.size ≤ 4 * (S.numV + 1) * (S.numE + 2) ^ 2 ∧
        cpUnarySize π ≤ 48 * (S.numV + S.numE + 2) ^ 5) ∧
      (∀ d : Nat, 1 ≤ d → ∃ π : PKTRefutation (countCNF S) d,
        π.symbolSize ≤ 2 ^ 38 * (56 * (S.numV + S.numE + 2) ^ 5) ^ 7) ∧
      (∃ π : FregeRefutation (countCNF S),
        π.symbolSize ≤
          2 ^ 51 * 8192 * (2 ^ 38 * (56 * (S.numV + S.numE + 2) ^ 5) ^ 7 + 2) ^ 26)) ∧
    (∀ (p : Nat) [Fact p.Prime],
      (∀ (φ : SigmaB0ModPForm p) (ρ : Nat → Nat) (σ : Nat → Word),
        satSigmaB0TC0 ρ σ (modPToTC0 p φ) = satSigmaB0ModP ρ σ φ) ∧
      IsEmpty (V0ModPSigmaB1Proof p [] []
        [.bExStr 1 numOnesLenTerm (toModP p isNumOnesTableForm)]) ∧
      Nonempty (VTC0SigmaB1Proof [] [] [.bExStr 1 numOnesLenTerm isNumOnesTableForm])) ∧
    (IsEmpty (V0SigmaB1Proof [] [] [.bExStr 1 (.len 0) isParityPrefixForm]) ∧
      (∀ w : Word,
        let y := (modQPrefixStrDef 2).eval (fun _ => 0) (singleStr w)
        y.length = 2 * w.length ∧
        satSigmaB0 (fun _ => 0) (updateEnv (singleStr w) 1 y) (isModQPrefixForm 2) = true)) :=
  tc0_frege_counting_collapse_and_v0ModP_below_vtc0

/-- **Grand Capstone Atlas of Modular Counting Principles (`modular_counting_proof_complexity_atlas`):**
unifies all five formal pillars across `ModularCountingPrinciplesCore`,
`BIKPPNullstellensatzDesignCore`, `BIKPPNullstellensatzDesignLB`,
`BIKPPAllPrimeAlgebraicIncomparability`, `AC0ModPFregeCountingCore`, `CountMV0Independence`, and
`AC0ModPFregeCountingSeparations`:
1. `Count_m^N` unsatisfiability and degree-`1` `NS`/`PC` collapse when `char(F) ∣ m` (`char(F) ∤ N`);
2. Explicit BIKPP `q`-design and BGIP `Ω(N / q²)` `AlgNS_F` / `PC_F` degree lower bounds whenever
   `char(F) ∤ q`;
3. All-prime pairwise polynomial incomparability `NS_{𝔽_p} ⋈_p NS_{𝔽_q}`,
   `PC_{𝔽_p} ⋈_p PC_{𝔽_q}`, and `PCR_{𝔽_p} ⋈_p PCR_{𝔽_q}`;
4. `AC⁰[p]`-Frege polynomial `Count_m^N` refutations, exponential `AC⁰`-Frege lower bounds and
   `AC⁰ ⊊_p AC⁰[p]`, `V⁰ ⊬ Count_m` (`m ≥ 2`), Smolensky barriers, `Ω(N / q²)` `QMatchTreeDeriv`
   bounds (unrestricted `AC⁰[p]`-Frege lower bounds on `Count_q^N` remain open), and
   `V⁰(p) ⋈ V⁰(q)`;
5. Unconditional polynomial `CP*`, depth-`d` `TC⁰`-Frege, and unrestricted `Frege` collapse for all
   `Count_m^N` (`1 ≤ m`, `m ∤ N`) together with `V⁰[p] ⊊ VTC⁰`. -/
theorem modular_counting_proof_complexity_atlas :
    ((∀ {m : Nat} (S : UniformCountSpec m), ¬ (m ∣ S.numV) → (countCNF S).Unsatisfiable) ∧
      (∀ (F : Type) [Field F] {m : Nat} (S : UniformCountSpec m),
        (m : F) = 0 → (S.numV : F) ≠ 0 →
        (∃ π : AlgNSRefutation F (countPolySystem F S),
          π.deg ≤ 1 ∧ (∀ e : Fin S.numE, π.boolPolys e = 0) ∧
          π.size ≤ (∑ v : Fin S.numV, ((S.inc v).length + 1)) + 1) ∧
        (∃ π : PCProof F (countPolySystem F S),
          π.deg ≤ 1 ∧ π.steps.length = 2 * S.numV + 2))) ∧
    (∀ (F : Type) [Field F] {q N : Nat} [Fact q.Prime],
      (q : F) ≠ 0 → ¬ (q ∣ N) → 35 * 30804 * q ^ 2 ≤ N →
      let d := ((N / (35 * q ^ 2)) / 604 / 3) / 8 - 2
      Nonempty (BIKPPDesign F (completeCountSpec q N) d) ∧
      (∀ π : AlgNSRefutation F (countCompletePolySystem F q N), d < π.deg) ∧
      (∀ π : PCProof F (countCompletePolySystem F q N), d < π.deg)) ∧
    (∀ (p q : Nat) [Fact p.Prime] [Fact q.Prime], p ≠ q →
      PIncomparable (algNSCNFSystem (ZMod p)) (algNSCNFSystem (ZMod q)) ∧
      PIncomparable (pcCNFSystem (ZMod p)) (pcCNFSystem (ZMod q)) ∧
      PIncomparable (pcrCNFSystem (ZMod p)) (pcrCNFSystem (ZMod q))) ∧
    ((∀ (p q : Nat) [Fact p.Prime] [Fact q.Prime], p ≠ q →
        ((∀ (m N d : Nat), 1 ≤ d → p ∣ m → ¬ (p ∣ N) →
          ∀ (S : UniformCountSpec m), S.numV = N →
            ∃ π : AC0ModPFregeRefutation (p := p) (Fact.out : p.Prime).pos (countCNF S) d,
              π.symbolSize ≤ S.numV * (500 * p * p * (S.numE + 12) ^ 3) +
                6000 * p ^ 3 * (m * S.numE + S.numV * S.numE + S.numV + p + 12) ^ 4) ∧
        (∀ (d : Nat), 1 ≤ d →
          StrictPSimulates (ac0ModPFregeSystem p d (Fact.out : p.Prime).pos) (ac0PKFregeSystem d)) ∧
        (∀ (d k : Nat) (C : (n : Nat) → AC0ModPCircuit p n),
          (∀ n, (C n).depth ≤ d) → (∀ n, (C n).size ≤ (n + 2) ^ k) →
          ¬ ∀ (n : Nat) (x : Fin n → Bool), (C n).eval x = modQFin q n x) ∧
        (∀ (N h : Nat), ¬ (q ∣ N) → 35 * 30804 * q ^ 2 ≤ N →
          QMatchTreeDeriv p q N h (.leaf false) → ((N / (35 * q ^ 2)) / 604 / 3) / 16 ≤ h + 2) ∧
        IsEmpty (V0ModPSigmaB1Proof p [] []
          [.bExStr 1 (.mul (numConst q) (.len 0)) (toModP p (isModQPrefixForm q))]) ∧
        (∀ w : Word,
          let y := (modQPrefixStrDef q).eval (fun _ => 0) (singleStr w)
          y.length = q * w.length ∧
          satSigmaB0 (fun _ => 0) (updateEnv (singleStr w) 1 y) (isModQPrefixForm q) = true))) ∧
      (∀ (m : Nat), 2 ≤ m →
        (∀ w : Word, satSigmaB0 (fun _ => 0) (singleStr w) (countSigmaB0Form m) = true) ∧
        IsEmpty (V0Proof [] [countSigmaB0Form m]))) ∧
    ((∀ (m : Nat) (S : UniformCountSpec m), 1 ≤ m → ¬ (m ∣ S.numV) →
        (∃ π : CPProof (countCNF S),
          π.size ≤ 4 * (S.numV + 1) * (S.numE + 2) ^ 2 ∧
          cpUnarySize π ≤ 48 * (S.numV + S.numE + 2) ^ 5) ∧
        (∀ d : Nat, 1 ≤ d → ∃ π : PKTRefutation (countCNF S) d,
          π.symbolSize ≤ 2 ^ 38 * (56 * (S.numV + S.numE + 2) ^ 5) ^ 7) ∧
        (∃ π : FregeRefutation (countCNF S),
          π.symbolSize ≤
            2 ^ 51 * 8192 * (2 ^ 38 * (56 * (S.numV + S.numE + 2) ^ 5) ^ 7 + 2) ^ 26)) ∧
      (∀ (p : Nat) [Fact p.Prime],
        (∀ (φ : SigmaB0ModPForm p) (ρ : Nat → Nat) (σ : Nat → Word),
          satSigmaB0TC0 ρ σ (modPToTC0 p φ) = satSigmaB0ModP ρ σ φ) ∧
        IsEmpty (V0ModPSigmaB1Proof p [] []
          [.bExStr 1 numOnesLenTerm (toModP p isNumOnesTableForm)]) ∧
        Nonempty (VTC0SigmaB1Proof [] [] [.bExStr 1 numOnesLenTerm isNumOnesTableForm]))) := by
  refine ⟨⟨pillar1_count_m_unsat_and_char_div_m_collapse.1,
      pillar1_count_m_unsat_and_char_div_m_collapse.2.2.1⟩,
    pillar2_bikpp_design_and_bgip_linear_lb.2.2,
    pillar3_all_prime_algebraic_incomparability,
    ⟨fun p q _ _ hne => by
        have h := (pillar4_ac0ModP_v0_smolensky_and_prime_incomparability.1 p q hne)
        exact ⟨h.1.1, h.1.2.2.1, h.1.2.2.2.1, h.1.2.2.2.2.2.2.2, h.2.1.1, h.2.1.2.1⟩,
      pillar4_ac0ModP_v0_smolensky_and_prime_incomparability.2⟩,
    ⟨pillar5_cp_tc0_frege_collapse_and_v0ModP_below_vtc0.1,
      pillar5_cp_tc0_frege_collapse_and_v0ModP_below_vtc0.2.1⟩⟩

end PNP.ModularCountingProofComplexityAtlas
