/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.CompositeModulusPolynomialCore
import PNP.BBR94Mod6DegreeUpperBound
import PNP.CompositeModularFregeAndV0m
import PNP.WilliamsACC0Bridge

/-!
# Prime-vs-Composite `ACC⁰`, BBR94 Degree Collapse, and Modular Frege Barrier Atlas

Grand synthesis atlas uniting our composite-modulus polynomial representation theory, the
Barrington–Beigel–Rudich (*Comput. Complex.* 4(4):367–382, 1994) `O(n^{1/r})` degree collapse
for `OR_n`, the composite-modulus breakdown of Razborov–Smolensky's polynomial approximation
method alongside Williams's `SYM⁺`/`ACC⁰` polynomial method, and the complete constant-depth
modular propositional and bounded-arithmetic proof-complexity hierarchy.

## Related Mechanizations & Scope

Constructively credits external Lean 4 prior art in `cslib-community/cslib-frontier`
(`Circuit/Boolean/Smolensky*`, `Logics/Propositional/Frege.lean`,
`Logics/Propositional/ParitySystem/Tseitin.lean`) and `open-goat/pequalnp-proofs`
(`Defs/ProofComplexityLin.lean`). This atlas integrates four verified pillars:

1. **Prime/Prime-Power vs. Composite Polynomial Degree Dichotomy (`or_degree_dichotomy_atlas`):**
   - Universal strong representation degree wall `P.degree = n` for every modulus `m ≥ 2`
     (including composite `m = 6` and `m = 30`),
   - Tight prime-modulus weak degree `⌈n / (p - 1)⌉` (exact `= n` at `p = 2`) and prime-power
     linear lower bound `n ≤ (p ^ k - 1) * P.degree` (BBR94 Theorem 2.1),
   - Explicit BBR94 CRT weak polynomials for `OR_n` achieving degree `≤ 3 * √n` modulo `6`,
     `≤ 5 * ⌊n^{1/3}⌋` modulo `30`, and `≤ p_max * ⌊n^{1/r}⌋` modulo `p_1 ⋯ p_r`,
   - Matching symmetric lower bound `n < (∏ p_i) * (d + 1)^r` and strict asymptotic degree
     separations (`primePow` vs. `mod 6`, and `mod 6` vs. `mod 30`).
2. **Razborov–Smolensky Breakdown at `m = 6` & Williams `SYM⁺` Bridge
   (`smolensky_breakdown_and_acc0_bridge_atlas`):**
   - Prime-field Smolensky exact `MOD_p` gate polynomials and low-degree `OR` approximation
     yielding `MOD_q ∉ AC⁰[p]` and `MAJ ∉ AC⁰[p]`,
   - Explicit algebraic and polynomial obstruction witnesses over `ZMod 6` (zero divisors
     `2 * 3 = 0`, Fermat failure `2^5 ≠ 1, 3^5 ≠ 1`, and weak degree `< n = strong degree`),
   - Connection to Williams's `ACC⁰` / `SYM⁺` compilation (`symOfRepresentsMod_in_symPlus`)
     and the unconditional degree-monomial barrier (`symPlus_degree_monomial_barrier`).
3. **Complete Modular Frege & Bounded-Arithmetic Hierarchy
   (`complete_modular_frege_and_v0m_atlas`):**
   - Unconditional soundness of `AC⁰[m]`-Frege for all `m ≥ 1`,
   - Strict propositional backbone `DAGRes ⊊_p AC⁰-Frege ⊊_p AC⁰[2]-Frege` and
     `DAGRes ⊊_p AC⁰-Frege ⊊_p AC⁰[6]-Frege`,
   - Divisibility `p`-simulation lattice `k ∣ m → AC⁰[k]-Frege ≤_p AC⁰[m]-Frege`
     (including `AC⁰[2]-Frege, AC⁰[3]-Frege ≤_p AC⁰[6]-Frege`), simultaneous polynomial
     refutation of `MOD_2` and `MOD_3` Tseitin/Partition contradictions in `AC⁰[6]-Frege`, and
     universal constant-depth containment `AC⁰[m]-Frege ≤_p TC⁰-Frege ≤_p Frege`,
   - Distinct-prime incomparability `AC⁰[p] ⋈ AC⁰[q]` / `V⁰[p] ⋈ V⁰[q]` vs. strict composite
     domination `AC⁰[p], AC⁰[q] ⊊ AC⁰[p·q]` and `V⁰ ⊊ {V⁰[2] ⋈ V⁰[3]} ⊊ V⁰[6] ⊆ VTC⁰`, plus
     the exponential `AC⁰[p]`-interpolant lower bound against depth-`2` `AC⁰[p·q]` circuits.
4. **Grand Synthesis (`prime_vs_composite_acc0_barrier_atlas`):**
   - Unites all three atlases into a single self-contained reference theorem.
-/

namespace PNP.PrimeVsCompositeACC0BarrierAtlas

open PNP.PigeonholeTreeResolution hiding Word nodup_length_le_of_subset
open PNP.BoundedDepthFregeAndInterpolation hiding Word
open PNP.DAGResolutionWidthSize
open PNP.ParisWilkieAC0FregeIndependence
open PNP.BussFregePHP
open PNP.AC02FregeWRPBarrier hiding Word
open PNP.AC0FregeTseitinSeparations
open PNP.ModularBoundedArith
open PNP.ModularFregeCore
open PNP.ModularFregeRefutations
open PNP.ModularFregeSeparations
open PNP.ModularFregeHierarchy
open PNP.FregeTreeAndLogDepth
open PNP.TC0Frege
open PNP.CompositeModulusPolynomialCore
open PNP.BBR94Mod6DegreeUpperBound
open PNP.CompositeModularFregeAndV0m

/-! ## Section 1: Prime/Prime-Power vs. Composite `OR_n` Polynomial Degree Dichotomy -/

/-- **Polynomial Degree Dichotomy Atlas (`or_degree_dichotomy_atlas`):**
Unites the universal strong-representation wall (`= n` for every `m ≥ 2`), the tight prime weak
degree `⌈n / (p - 1)⌉` (and exact `= n` at `p = 2`), the BBR94 prime-power linear lower bound
`n ≤ (p ^ k - 1) * deg`, the explicit BBR94 CRT `O(n^{1/r})` weak-degree collapse (`≤ 3 √n`
modulo `6`, `≤ 5 ⌊n^{1/3}⌋` modulo `30`, and `≤ p_max · ⌊n^{1/r}⌋` for any distinct primes `ps`),
the matching symmetric lower bound `n < (∏ p_i) * (d + 1)^r`, and the strict asymptotic degree
separations between prime powers, `mod 6`, and `mod 30`. -/
theorem or_degree_dichotomy_atlas :
    (∀ (m n : Nat), 2 ≤ m → ∀ P : ZModMLPoly m n,
      StrongRepMod m n (orFin n) P → P.degree = n) ∧
    (∀ (n : Nat) (P : ZModMLPoly 2 n),
      WeakRepMod 2 n (orFin n) P → P.degree = n) ∧
    (∀ (p : Nat) [Fact p.Prime] (n : Nat),
      (∀ P : ZModMLPoly p n, WeakRepMod p n (orFin n) P → (n + (p - 2)) / (p - 1) ≤ P.degree) ∧
      (∃ P : ZModMLPoly p n, WeakRepMod p n (orFin n) P ∧ P.degree ≤ (n + (p - 2)) / (p - 1))) ∧
    (∀ (p k : Nat) [Fact p.Prime], 1 ≤ k → ∀ (n : Nat) (P : ZModMLPoly (p ^ k) n),
      WeakRepMod (p ^ k) n (orFin n) P → n ≤ (p ^ k - 1) * P.degree) ∧
    (∀ n : Nat,
      WeakRepMod 6 n (orFin n) (bbr94Mod6Poly n) ∧ (bbr94Mod6Poly n).degree ≤ 3 * Nat.sqrt n) ∧
    (∀ n : Nat,
      ∃ P : ZModMLPoly 30 n, WeakRepMod 30 n (orFin n) P ∧ P.degree ≤ 5 * natFloorRoot 3 n) ∧
    (∀ (ps : List Nat), ps ≠ [] → ps.Nodup → (∀ p ∈ ps, p.Prime) → ∀ n : Nat,
      ∃ P : ZModMLPoly ps.prod n,
        WeakRepMod ps.prod n (orFin n) P ∧ P.degree ≤ listMaxNat ps * natFloorRoot ps.length n) ∧
    (∀ (ps : List Nat), ps.Nodup → (∀ p ∈ ps, p.Prime) → ∀ {n d : Nat} {P : ZModMLPoly ps.prod n},
      IsElemSymPoly ps.prod n d P → WeakRepMod ps.prod n (orFin n) P →
        n < ps.prod * (d + 1) ^ ps.length) ∧
    (∀ (p k : Nat) [Fact p.Prime], 1 ≤ k → ∀ C : Nat,
      ∃ n₀ : Nat, ∀ n ≥ n₀,
        WeakRepMod 6 n (orFin n) (bbr94Mod6Poly n) ∧
        ∀ P : ZModMLPoly (p ^ k) n, WeakRepMod (p ^ k) n (orFin n) P →
          C * (bbr94Mod6Poly n).degree < P.degree) ∧
    (∀ C : Nat,
      ∃ n₀ : Nat, ∀ n ≥ n₀,
        ∃ P₃₀ : ZModMLPoly 30 n, WeakRepMod 30 n (orFin n) P₃₀ ∧
          ∀ (d : Nat) (P₆ : ZModMLPoly 6 n),
            IsElemSymPoly 6 n d P₆ → WeakRepMod 6 n (orFin n) P₆ →
              C * P₃₀.degree < d) :=
  ⟨prime_and_primePow_or_degree_walls.1,
   prime_and_primePow_or_degree_walls.2.1,
   prime_and_primePow_or_degree_walls.2.2.1,
   prime_and_primePow_or_degree_walls.2.2.2,
   bbr94_weakRep_or_mod6_sqrt_deg,
   bbr94_weakRep_or_mod30_cubeRoot_deg,
   bbr94_general_r_primes_weakRep,
   fun _ hnd hpr _ _ _ hsym hweak => bbr94_symmetric_weakRep_lower_bound hnd hpr hsym hweak,
   fun _ _ _ hk C => primePow_vs_mod6_strict_degree_separation hk C,
   mod6_vs_mod30_strict_degree_separation⟩

/-! ## Section 2: Razborov–Smolensky Breakdown at `m = 6` & Williams `SYM⁺`/`ACC⁰` Bridge -/

/-- **Razborov–Smolensky Breakdown & Williams `SYM⁺`/`ACC⁰` Bridge Atlas
(`smolensky_breakdown_and_acc0_bridge_atlas`):**
Contrasts the prime-field Razborov–Smolensky polynomial method (which yields `MOD_q ∉ AC⁰[p]`
and `MAJ ∉ AC⁰[p]`) against the explicit algebraic and polynomial-degree breakdown at composite
modulus `m = 6` (`ZMod 6` zero divisors, Fermat's Little Theorem failure, and weak degree
`< n = strong degree` for `OR_n`), and connects directly to Williams's `SYM⁺` (`ACC⁰`)
polynomial-method compilation and degree-monomial barrier. -/
theorem smolensky_breakdown_and_acc0_bridge_atlas :
    (∀ (p : Nat) [Fact p.Prime] {n r D : Nat} (Ps : List (MultilinearPoly (ZMod p) n)),
      (∀ P ∈ Ps, P.degLe D) → (∀ P ∈ Ps, P.isBoolValued) →
      ∃ Q : MultilinearPoly (ZMod p) n,
        Q.degLe (r * (p - 1) * D) ∧ Q.isBoolValued ∧
        p ^ r * (Finset.univ.filter fun x : Fin n → Bool =>
          MultilinearPoly.eval Q (MultilinearPoly.boolVecToRing x) ≠
            MultilinearPoly.boolToRing (Ps.any fun P =>
              decide (MultilinearPoly.eval P (MultilinearPoly.boolVecToRing x) = 1))).card ≤
          2 ^ n) ∧
    (∀ (p q : Nat) [Fact p.Prime], q.Prime → p ≠ q →
      ∀ (d k : Nat) (C : (n : Nat) → AC0ModPCircuit p n),
        (∀ n, (C n).depth ≤ d) → (∀ n, (C n).size ≤ (n + 2) ^ k) →
        ¬ ∀ (n : Nat) (x : Fin n → Bool), (C n).eval x = modQFin q n x) ∧
    (∀ (p : Nat) [Fact p.Prime] (d k : Nat) (M : (n : Nat) → AC0ModPCircuit p n),
      (∀ n, (M n).depth ≤ d) → (∀ n, (M n).size ≤ (n + 2) ^ k) →
      ¬ ∀ (n : Nat) (x : Fin n → Bool), (M n).eval x = majFin n x) ∧
    (((2 : ZMod 6) ≠ 0 ∧ (3 : ZMod 6) ≠ 0 ∧ (2 : ZMod 6) * 3 = 0) ∧
     ((2 : ZMod 6) ^ 5 ≠ 1 ∧ (3 : ZMod 6) ^ 5 ≠ 1) ∧
     (∀ n ≥ 10,
       WeakRepMod 6 n (orFin n) (bbr94Mod6Poly n) ∧
       (bbr94Mod6Poly n).degree < n ∧
       ∀ P : ZModMLPoly 6 n, StrongRepMod 6 n (orFin n) P → P.degree = n)) ∧
    (∀ (n : Nat) (P : WilliamsPolynomialMethod.F2Poly n),
      (∀ mask < 2 ^ n, P.eval mask = WilliamsPolynomialMethod.orAll n mask) →
      P.coeffs = false :: List.replicate (2 ^ n - 1) true ∧
        (1 ≤ n → P.coeffs[2 ^ n - 1]?.getD false = true ∧
          ¬WilliamsPolynomialMethod.HasDegreeAtMost n (n - 1) P.coeffs)) ∧
    (∀ {n m k t d : Nat} (hm : 0 < m), k ≤ 2 ^ t →
      ∀ (g : Nat → Bool) (pairs : List (List WilliamsACC0Bridge.SymTerm × (Nat → Bool)))
        (hwf : ∀ pr ∈ pairs, ∀ u ∈ pr.1,
          u.mask < 2 ^ n ∧ WilliamsPolynomialMethod.popcount n u.mask ≤ d),
        (∀ pr ∈ pairs, WilliamsACC0Bridge.RepresentsMod n m pr.1 pr.2) →
        pairs.length < m ^ k →
        (WilliamsACC0Bridge.compileSymOverMod n m k t d hm g pairs hwf).deg = 3 ^ t * d ∧
        ∀ mask < 2 ^ n,
          (WilliamsACC0Bridge.compileSymOverMod n m k t d hm g pairs hwf).evalMask mask =
            g (WilliamsACC0Bridge.natSumList pairs (fun pr => if pr.2 mask then 1 else 0))) ∧
    (∀ n : Nat,
      (∀ (d : Nat) (ms : List Nat), ms.Nodup →
        (∀ s ∈ ms, s < 2 ^ n ∧ WilliamsPolynomialMethod.popcount n s ≤ d) →
        ms.length ≤ AC0ParityLowerBound.sumChoose n d ∧ ms.length ≤ 2 ^ n) ∧
      (∀ (M W b : Nat), W < 2 ^ b → M * (n + b) + (M * W + 1) < 2 ^ n →
        ∃ T ∈ ConstructiveKarpLipton.wordsOfLen (2 ^ n),
          ¬∃ C : WilliamsACC0Bridge.SymPlusCircuit n, C.terms.length ≤ M ∧ C.weightBound ≤ W ∧
            (List.range (2 ^ n)).map C.evalMask = T) ∧
      (∀ (S D_bound splitK M_bound T_compile : Nat → Nat),
        2 ^ n ≤ 2 ^ splitK n * M_bound n →
        2 ^ n ≤ WilliamsACC0Bridge.symPlusSatTime splitK M_bound T_compile n ∧
        ¬((S n + WilliamsACC0Bridge.symPlusSatTime splitK M_bound T_compile n +
            D_bound n + n + 1) * (n + 1) * (n + 1) < 2 ^ n))) :=
  ⟨fun _ _ _ _ _ Ps hd hb => smolensky_or_approx_modP Ps hd hb,
   fun _ _ _ hq hne d k C hd hs => modQ_not_in_ac0ModP hq hne d k C hd hs,
   fun _ _ d k M hd hs => maj_not_in_ac0ModP d k M hd hs,
   zmod6_smolensky_obstruction_witnesses,
   WilliamsPolynomialMethod.orAll_unique_degree_n,
   fun hm hk g pairs hwf hrep hr =>
     WilliamsACC0Bridge.symOfRepresentsMod_in_symPlus hm hk g pairs hwf hrep hr,
   fun n =>
     let h := WilliamsACC0Bridge.symPlus_degree_monomial_barrier n
     ⟨h.1, h.2.2.2.1, h.2.2.2.2.2⟩⟩

/-! ## Section 3: Complete Modular Frege & Bounded-Arithmetic Hierarchy -/

/-- **Complete Modular Frege & Bounded-Arithmetic Atlas
(`complete_modular_frege_and_v0m_atlas`):**
Unites the entire constant-depth modular proof-complexity and bounded-arithmetic hierarchy:
- Universal soundness of `AC⁰[m]`-Frege for all `m ≥ 1`,
- Unconditional strict propositional chain `DAGRes ⊊_p AC⁰-Frege ⊊_p AC⁰[2]-Frege` and
  `DAGRes ⊊_p AC⁰-Frege ⊊_p AC⁰[6]-Frege`,
- Divisibility `p`-simulation `k ∣ m → AC⁰[k]-Frege ≤_p AC⁰[m]-Frege` (including
  `AC⁰[2]-Frege, AC⁰[3]-Frege ≤_p AC⁰[6]-Frege`), simultaneous polynomial refutation of `MOD_2`
  and `MOD_3` Tseitin/Partition contradictions in `AC⁰[6]-Frege`, and universal threshold/Frege
  containment `AC⁰[m]-Frege ≤_p TC⁰-Frege ≤_p Frege`,
- Distinct-prime incomparability `AC⁰[p] ⋈ AC⁰[q]` / `V⁰[p] ⋈ V⁰[q]` contrasted with strict
  composite domination `AC⁰[p], AC⁰[q] ⊊ AC⁰[p·q]`, `V⁰[p], V⁰[q] ⊊ V⁰[p·q]`,
  `V⁰ ⊊ {V⁰[2] ⋈ V⁰[3]} ⊊ V⁰[6] ⊆ VTC⁰`, and the exponential `AC⁰[p]`-interpolant lower bound
  against depth-`2` `AC⁰[p·q]` circuits. -/
theorem complete_modular_frege_and_v0m_atlas :
    (∀ (m d : Nat) (hm : 0 < m) {n : Nat} {cnf : CNF n},
      AC0ModPFregeRefutation m hm cnf d → cnf.Unsatisfiable) ∧
    (∀ d : Nat, 6 ≤ d → StrictPSimulates (ac0PKFregeSystem d) dagResSystem) ∧
    (∀ d : Nat, 1 ≤ d → StrictPSimulates (ac0ModPFregeSystem 2 d Nat.zero_lt_two) (ac0PKFregeSystem d)) ∧
    (∀ d : Nat, 2 ≤ d → StrictPSimulates (ac0ModPFregeSystem 6 d (by decide)) (ac0PKFregeSystem d)) ∧
    (∀ d : Nat, 2 ≤ d → StrictPSimulates (ac0ModPFregeSystem 6 d (by decide)) (ac0FregeSystem d)) ∧
    (∀ d : Nat, 2 ≤ d → StrictPSimulates (ac0ModPFregeSystem 6 d (by decide)) dagResSystem) ∧
    (∀ (k m d : Nat) (hk : 0 < k) (hm : 0 < m), k ∣ m →
      PSimulates (ac0ModPFregeSystem m (2 * d) hm) (ac0ModPFregeSystem k d hk)) ∧
    (∀ d : Nat,
      PSimulates (ac0ModPFregeSystem 6 (2 * d) (by decide)) (ac0ModPFregeSystem 2 d Nat.zero_lt_two) ∧
      PSimulates (ac0ModPFregeSystem 6 (2 * d) (by decide)) (ac0ModPFregeSystem 3 d (by decide))) ∧
    (∀ d : Nat, 2 ≤ d →
      (∀ m : Nat,
        Nonempty (AC0ModPFregeRefutation 6 (by decide)
          (modPTseitinCNF Nat.zero_lt_two (cyclicModPHypergraph 2 m Nat.zero_lt_two)
            (cyclicModPCharge 2 m Nat.zero_lt_two)) d) ∧
        Nonempty (AC0ModPFregeRefutation 6 (by decide)
          (modPPartitionCNF (cycleModPPartitionSpec 2 m Nat.zero_lt_two)) d)) ∧
      (∀ m : Nat,
        Nonempty (AC0ModPFregeRefutation 6 (by decide)
          (modPTseitinCNF (by decide) (cyclicModPHypergraph 3 m (by decide))
            (cyclicModPCharge 3 m (by decide))) d) ∧
        Nonempty (AC0ModPFregeRefutation 6 (by decide)
          (modPPartitionCNF (cycleModPPartitionSpec 3 m (by decide))) d))) ∧
    (∀ (m d : Nat) (hm : 0 < m),
      PSimulates (tc0PKFregeSystem (3 * d + 6)) (ac0ModPFregeSystem m d hm) ∧
      PSimulates pkFregeSystem (ac0ModPFregeSystem m d hm)) ∧
    (∀ d : Nat,
      PSimulates (tc0PKFregeSystem (3 * d + 6)) (ac0ModPFregeSystem 6 d (by decide)) ∧
      PSimulates pkFregeSystem (tc0PKFregeSystem (3 * d + 6))) ∧
    (∀ (p q : Nat) [Fact p.Prime] [Fact q.Prime], p ≠ q →
      (∀ n, ∃ C : AC0ModPCircuit (p * q) n, C.depth ≤ 2 ∧ C.size ≤ (2 * p + 1) * (n + 1) ∧
        ∀ x, C.eval x = modQFin q n x) ∧
      (∀ n, ∃ C : AC0ModPCircuit (p * q) n, C.depth ≤ 2 ∧ C.size ≤ (2 * q + 1) * (n + 1) ∧
        ∀ x, C.eval x = modQFin p n x) ∧
      (∀ (d k : Nat) (C : (n : Nat) → AC0ModPCircuit p n),
        (∀ n, (C n).depth ≤ d) → (∀ n, (C n).size ≤ (n + 2) ^ k) →
        ¬ ∀ (n : Nat) (x : Fin n → Bool), (C n).eval x = modQFin q n x) ∧
      (∀ (d k : Nat) (C : (n : Nat) → AC0ModPCircuit q n),
        (∀ n, (C n).depth ≤ d) → (∀ n, (C n).size ≤ (n + 2) ^ k) →
        ¬ ∀ (n : Nat) (x : Fin n → Bool), (C n).eval x = modQFin p n x)) ∧
    (∀ (p q : Nat) [Fact p.Prime] [Fact q.Prime], p ≠ q →
      (∀ (φ : SigmaB0ModPForm p) (ρ : Nat → Nat) (σ : Nat → Word),
        satSigmaB0ModP ρ σ (sigmaB0ModKToModM p q φ) = satSigmaB0ModP ρ σ φ) ∧
      (∀ (φ : SigmaB0ModPForm q) (ρ : Nat → Nat) (σ : Nat → Word),
        satSigmaB0ModP ρ σ (sigmaB0ModKToModM q p φ) = satSigmaB0ModP ρ σ φ) ∧
      IsEmpty (V0ModPSigmaB1Proof p [] []
        [.bExStr 1 (.mul (numConst q) (.len 0)) (toModP p (isModQPrefixForm q))]) ∧
      IsEmpty (V0ModPSigmaB1Proof q [] []
        [.bExStr 1 (.mul (numConst p) (.len 0)) (toModP q (isModQPrefixForm p))])) ∧
    (∀ (p q d : Nat) [Fact p.Prime] [Fact q.Prime], p ≠ q →
      ∀ {n r S : Nat}, 1 ≤ r → 4 * (2 * (r * (p - 1)) ^ d + 1) ^ 2 < n →
        ∀ C : AC0ModPCircuit p (n + q), C.depth ≤ d → C.size ≤ S →
          (∀ z : Fin (n + q) → Bool, C.eval z = modQFin q (n + q) z) →
          p ^ r < 4 * q * S) :=
  ⟨fun _ _ _ _ _ π => ac0ModM_refutation_sound π,
   ac0PKFrege_strictly_p_dominates_dagRes,
   ac0ModP2_strictly_p_dominates_ac0PKFrege,
   ac0Mod6_strictly_p_dominates_ac0PKFrege,
   ac0Mod6_strictly_p_dominates_ac0Frege,
   ac0Mod6_strictly_p_dominates_dagRes,
   fun _ _ d hk hm hdiv => ac0ModM_p_simulates_divisor d hk hm hdiv,
   fun d => ⟨ac0Mod6_p_simulates_ac0Mod2 d, ac0Mod6_p_simulates_ac0Mod3 d⟩,
   ac0Mod6_poly_refutes_mod2_and_mod3,
   fun m d hm => ⟨tc0_frege_p_simulates_ac0ModM m d hm, frege_p_simulates_ac0ModM m d hm⟩,
   fun d => ⟨tc0_frege_p_simulates_ac0Mod6 d, frege_p_simulates_tc0_frege (3 * d + 6)⟩,
   fun p q _ _ hne =>
     let h := ac0ModP_strictly_below_ac0ModPQ_circuits p q hne
     ⟨h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2⟩,
   fun p q _ _ hne =>
     let h := v0ModP_strictly_below_v0ModPQ p q hne
     ⟨h.1, h.2.1, h.2.2.2.2.1, h.2.2.2.2.2⟩,
   fun p q d _ _ hne =>
     (ac0ModP_interpolant_barrier_against_ac0ModPQ p q d hne).2.1⟩

/-! ## Section 4: Grand Prime-vs-Composite `ACC⁰` & Modular Frege Barrier Atlas -/

/-- **Grand Prime-vs-Composite `ACC⁰` & Modular Frege Barrier Atlas
(`prime_vs_composite_acc0_barrier_atlas`):**
Master synthesis theorem combining:
1. Prime/prime-power `Ω(n)` weak degree walls vs. BBR94 `O(n^{1/r})` composite collapse
   (`O(√n)` mod `6`, `O(n^{1/3})` mod `30`) and universal strong degree `= n` (`∀ m ≥ 2`),
2. Razborov–Smolensky prime-field lower bounds vs. `ZMod 6` obstruction witnesses and the
   Williams `SYM⁺` / `ACC⁰` bridge,
3. The complete modular proof-complexity and bounded-arithmetic hierarchy
   `DAGRes ⊊_p AC⁰-Frege ⊊_p {AC⁰[2]-Frege, AC⁰[3]-Frege} ≤_p AC⁰[6]-Frege ≤_p TC⁰-Frege ≤_p Frege`
   and `V⁰ ⊊ {V⁰[2] ⋈ V⁰[3]} ⊊ V⁰[6] ⊆ VTC⁰`. -/
theorem prime_vs_composite_acc0_barrier_atlas :
    (∀ (m n : Nat), 2 ≤ m → ∀ P : ZModMLPoly m n,
      StrongRepMod m n (orFin n) P → P.degree = n) ∧
    (∀ (p k : Nat) [Fact p.Prime], 1 ≤ k → ∀ (n : Nat) (P : ZModMLPoly (p ^ k) n),
      WeakRepMod (p ^ k) n (orFin n) P → n ≤ (p ^ k - 1) * P.degree) ∧
    (∀ n : Nat,
      WeakRepMod 6 n (orFin n) (bbr94Mod6Poly n) ∧ (bbr94Mod6Poly n).degree ≤ 3 * Nat.sqrt n) ∧
    (∀ n : Nat,
      ∃ P : ZModMLPoly 30 n, WeakRepMod 30 n (orFin n) P ∧ P.degree ≤ 5 * natFloorRoot 3 n) ∧
    (∀ (ps : List Nat), ps ≠ [] → ps.Nodup → (∀ p ∈ ps, p.Prime) → ∀ n : Nat,
      ∃ P : ZModMLPoly ps.prod n,
        WeakRepMod ps.prod n (orFin n) P ∧ P.degree ≤ listMaxNat ps * natFloorRoot ps.length n) ∧
    (((2 : ZMod 6) ≠ 0 ∧ (3 : ZMod 6) ≠ 0 ∧ (2 : ZMod 6) * 3 = 0) ∧
     ((2 : ZMod 6) ^ 5 ≠ 1 ∧ (3 : ZMod 6) ^ 5 ≠ 1) ∧
     (∀ n ≥ 10,
       WeakRepMod 6 n (orFin n) (bbr94Mod6Poly n) ∧
       (bbr94Mod6Poly n).degree < n ∧
       ∀ P : ZModMLPoly 6 n, StrongRepMod 6 n (orFin n) P → P.degree = n)) ∧
    (∀ d : Nat, 6 ≤ d → StrictPSimulates (ac0PKFregeSystem d) dagResSystem) ∧
    (∀ d : Nat, 2 ≤ d → StrictPSimulates (ac0ModPFregeSystem 6 d (by decide)) (ac0PKFregeSystem d)) ∧
    (∀ (k m d : Nat) (hk : 0 < k) (hm : 0 < m), k ∣ m →
      PSimulates (ac0ModPFregeSystem m (2 * d) hm) (ac0ModPFregeSystem k d hk)) ∧
    (∀ (m d : Nat) (hm : 0 < m),
      PSimulates (tc0PKFregeSystem (3 * d + 6)) (ac0ModPFregeSystem m d hm) ∧
      PSimulates pkFregeSystem (ac0ModPFregeSystem m d hm)) ∧
    ((∀ (φ : SigmaB0ModPForm 2) (ρ : Nat → Nat) (σ : Nat → Word),
        satSigmaB0ModP ρ σ (sigmaB0ModKToModM 2 3 φ) = satSigmaB0ModP ρ σ φ) ∧
     (∀ (φ : SigmaB0ModPForm 3) (ρ : Nat → Nat) (σ : Nat → Word),
        satSigmaB0ModP ρ σ (sigmaB0ModKToModM 3 2 φ) = satSigmaB0ModP ρ σ φ) ∧
     IsEmpty (V0ModPSigmaB1Proof 2 [] []
       [.bExStr 1 (.mul (numConst 3) (.len 0)) (toModP 2 (isModQPrefixForm 3))]) ∧
     IsEmpty (V0ModPSigmaB1Proof 3 [] []
       [.bExStr 1 (.mul (numConst 2) (.len 0)) (toModP 3 (isModQPrefixForm 2))]) ∧
     (∀ (φ : SigmaB0ModPForm 6) (ρ : Nat → Nat) (σ : Nat → Word),
       satSigmaB0TC0 ρ σ (modPToTC0 (p := 6) φ) = satSigmaB0ModP ρ σ φ)) :=
  ⟨or_degree_dichotomy_atlas.1,
   or_degree_dichotomy_atlas.2.2.2.1,
   or_degree_dichotomy_atlas.2.2.2.2.1,
   or_degree_dichotomy_atlas.2.2.2.2.2.1,
   or_degree_dichotomy_atlas.2.2.2.2.2.2.1,
   smolensky_breakdown_and_acc0_bridge_atlas.2.2.2.1,
   complete_modular_frege_and_v0m_atlas.2.1,
   complete_modular_frege_and_v0m_atlas.2.2.2.1,
   complete_modular_frege_and_v0m_atlas.2.2.2.2.2.2.1,
   complete_modular_frege_and_v0m_atlas.2.2.2.2.2.2.2.2.2.1,
   let h := v0Mod2_and_v0Mod3_strictly_below_v0Mod6
   ⟨h.1, h.2.1, h.2.2.2.2.1, h.2.2.2.2.2.1, h.2.2.2.2.2.2⟩⟩

end PNP.PrimeVsCompositeACC0BarrierAtlas
