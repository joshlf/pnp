/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.BT88SolvableMonoidACC0Equiv
import PNP.PrimeVsCompositeACC0BarrierAtlas

/-!
# Finite Monoids and the Fine Structure of `NC¹` (Barrington & Thérien 1988 Atlas)

Capstone synthesis for Barrington & Thérien (*J. ACM* 35(4):941–952, 1988,
`doi:10.1145/48014.63138`; *STOC 1987*, pp. 101–109), uniting the three-level algebraic
characterization of non-uniform constant-depth and logarithmic-depth Boolean circuit classes via
polynomial-length finite-monoid branching programs (`MonoidProgram M n`):

1. **Level 1 (`AC⁰ ↔ AperiodicMonoid`, BT88 Theorem 4):**
   `bt88_ac0_aperiodic_equiv` establishes `InPureAC0 L ↔ ∃ M Aperiodic, PolyMonoidComputes M L`,
   with explicit `IteratedU2 (d + 1)` normal form (`inPureAC0_implies_polyMonoid_iteratedU2`)
   and unconditional Krohn–Rhodes word-problem compilation (`wordProblemComputable_aperiodic`).
2. **Level 2 (`ACC⁰ ↔ SolvableMonoid`, BT88 Theorem 6):**
   `bt88_acc0_solvable_equiv` establishes `(∃ m, 0 < m ∧ InACC0 m L) ↔ ∃ M Solvable,
   PolyMonoidComputes M L`, with explicit `SolvAccMonoid m (d + 1)` wreath towers and
   Kaloujnine–Krasner / derived-series decomposition into cyclic `Multiplicative (ZMod m)` factors.
3. **Level 3 (`NC¹ ↔ Non-Solvable`, BT88 Theorem 7 & Barrington 1989):**
   Every fixed finite monoid program evaluates in `InNC1` (`polyMonoidComputes_inNC1`), and every
   finite non-solvable monoid `M` computes all of `InNC1` (`nc1_equiv_polyMonoid_of_nonSolvable`),
   instantiated concretely for `A5 = alternatingGroup (Fin 5)` (`nc1_equiv_polyMonoid_a5`).
4. **Strict Algebraic Separations & Live Barrier Bridges:**
   - Bridges `InPureAC0` directly to `PNP.AC0ParityLowerBound.parity_not_in_AC0` and
     `PNP.WilliamsACC0Bridge.ac0ToACC0` (`InPureAC0 ⊊ InACC0 2 ⊆ ∃ m > 0, InACC0 m ⊆ InNC1`),
     proving `AperiodicMonoid ⊊ SolvableMonoid ⊊ Finite Monoids`.
   - Connects to `PNP.PrimeVsCompositeACC0BarrierAtlas`: Razborov–Smolensky prime-power walls
     (`MOD_q, MAJ ∉ AC⁰[p]`), BBR94 `O(n^{1/r})` composite degree collapse, Williams's
     `SYM⁺` compilation & degree-monomial barrier, and the modular Frege / `V⁰[m]` hierarchy.

## Scope & Modeling Notes

- **Non-uniform circuit & program families:** `InPureAC0`, `InACC0 m`, `InNC1`, and
  `PolyMonoidComputes M` formalize non-uniform families indexed by input length `n` (as in the
  non-uniform characterization of BT88 Theorems 4, 6, 7), rather than `DLOGTIME`-uniform
  circuit descriptions.
- **Depth constants:** `wordProblemComputable_aperiodic` and `wordProblemComputable_solvable` give
  unconditional Krohn–Rhodes depth `O(|M|)` (bounded by `(krRepsSorted M).length` and derived
  length), sufficient for constant-depth (`n`-independent) simulation for any fixed finite `M`.
- **Standalone `S₅`/`A₅` scope vs. BT88 trichotomy:** Non-solvable completeness here covers every
  finite non-solvable monoid `M` via derived-series stabilization (`nonSolvable_computes_nc1`),
  alongside the explicit 5-cycle commutator witness in `A₅` (`a5_commutator_witness`,
  `nc1_equiv_polyMonoid_a5`).
- **Open `ACC⁰ ⊊ NC¹` frontier:** While `AperiodicMonoid ⊊ SolvableMonoid` (`InPureAC0 ⊊ InACC0 2`)
  and `SolvableMonoid ⊊ Finite Monoids` (`¬ SolvableMonoid A5`) are proved unconditionally,
  whether `∃ L ∈ InNC1, ¬ (∃ m > 0, InACC0 m L)` (`ACC⁰ ⊊ NC¹`) holds remains an open frontier
  question in circuit complexity.
-/

namespace PNP.FiniteMonoidsNC1BT88Atlas

open PNP.OracleCircuit (Word)
open PNP.ConstructiveKarpLipton (wordsOfLen)
open PNP.AC0ParityLowerBound (parityWord parity_not_in_AC0)
open PNP.WilliamsACC0Bridge (ac0ToACC0 ac0ToACC0_spec compileSymOverMod RepresentsMod SymTerm
  symOfRepresentsMod_in_symPlus SymPlusCircuit symPlusSatTime symPlus_degree_monomial_barrier)
open PNP.ModularBoundedArith (AC0ModPCircuit modQFin majFin)
open PNP.CompositeModulusPolynomialCore (ZModMLPoly StrongRepMod WeakRepMod orFin)
open PNP.BBR94Mod6DegreeUpperBound (bbr94Mod6Poly)
open PNP.AllenderKouckyTC0Amplification (InACC0)
open PNP.SecondOrderBoundedArith (InNC1)
open PNP.BT88MonoidProgramCore (PolyMonoidComputes DividesMonoid MonoidDiv WreathProd
  wordProblemAt polyMonoidComputes_inNC1 wordProblemAt_inNC1 polyMonoidComputes_of_divides
  InACC0Cond WordProblemComputable polyMonoidComputes_inACC0Cond_of_wordProblem)
open PNP.BT88AperiodicMonoidAC0Equiv (AperiodicMonoid U1Elem U2Elem ResetMonoid IteratedU2
  aperiodic_u1 aperiodic_u2 aperiodic_resetMonoid u1_divides_u2 aperiodic_iteratedU2 InPureAC0
  inPureAC0_implies_polyMonoid_iteratedU2 polyMonoidComputes_inPureAC0_of_aperiodic
  bt88_ac0_aperiodic_equiv inPureAC0_implies_AC0 inPureAC0_not_parity aperiodic_not_computes_parity
  zmod2_computes_parity zmod2_not_divides_aperiodic zmod2_not_simulated_by_aperiodic
  wordProblemComputable_aperiodic)
open PNP.BT88SolvableMonoidACC0Equiv (SolvableMonoid aperiodic_implies_solvable zmod_solvable
  solvable_of_divides solvable_wreath solvable_iff_no_nonsolvable_group_divides
  inACC0_iff_inACC0Cond_false inACC0_zero_implies_pureAC0 inACC0_implies_polyMonoid_solvAcc
  acc0_implies_solvableMonoid SolvAccMonoid wordProblemComputable_zmod
  wordProblemComputable_solvable solvableMonoid_implies_acc0 bt88_acc0_solvable_equiv A5
  a5C0 a5HInv a5G1 a5G2 a5C1 a5C2 a5_commutator_witness a5_not_solvable a5_monoid_not_solvable
  nc1_implies_polyMonoid_a5 nc1_equiv_polyMonoid_a5 nonSolvable_computes_nc1
  nc1_equiv_polyMonoid_of_nonSolvable)
open PNP.PrimeVsCompositeACC0BarrierAtlas (or_degree_dichotomy_atlas
  smolensky_breakdown_and_acc0_bridge_atlas complete_modular_frege_and_v0m_atlas
  prime_vs_composite_acc0_barrier_atlas)

/-! ## Section 1: Three-Level Barrington–Thérien Trichotomy & Finite-Monoid Dichotomy -/

/-- **BT88 Three-Level Trichotomy (Theorems 4, 6, 7):**
Simultaneously packages the exact characterization of `AC⁰`, `ACC⁰`, and `NC¹` via
polynomial-length programs over finite monoids:
1. `InPureAC0 L ↔ ∃ M Aperiodic, PolyMonoidComputes M L`,
2. `(∃ m, 0 < m ∧ InACC0 m L) ↔ ∃ M Solvable, PolyMonoidComputes M L`,
3. Every fixed finite monoid program evaluates in `InNC1`, and for EVERY finite non-solvable
   monoid `M` (including `A5`), `InNC1 L ↔ PolyMonoidComputes M L`. -/
theorem bt88_three_level_trichotomy :
    (∀ L : Word → Bool,
      InPureAC0 L ↔
        ∃ (M : Type) (_ : Monoid M) (_ : Fintype M) (_ : DecidableEq M),
          AperiodicMonoid M ∧ PolyMonoidComputes M L) ∧
    (∀ L : Word → Bool,
      (∃ m : Nat, 0 < m ∧ InACC0 m L) ↔
        ∃ (M : Type) (_ : Monoid M) (_ : Fintype M) (_ : DecidableEq M),
          SolvableMonoid M ∧ PolyMonoidComputes M L) ∧
    (∀ (M : Type) [Monoid M] [Fintype M] [DecidableEq M] {L : Word → Bool},
      PolyMonoidComputes M L → InNC1 L) ∧
    (∀ (M : Type) [Monoid M] [Fintype M] [DecidableEq M],
      ¬ SolvableMonoid M → ∀ L : Word → Bool, InNC1 L ↔ PolyMonoidComputes M L) ∧
    (∀ L : Word → Bool, InNC1 L ↔ PolyMonoidComputes A5 L) :=
  ⟨bt88_ac0_aperiodic_equiv,
   bt88_acc0_solvable_equiv,
   fun _ _ _ _ _ hP => polyMonoidComputes_inNC1 hP,
   fun M _ _ _ hnon L => nc1_equiv_polyMonoid_of_nonSolvable M hnon L,
   nc1_equiv_polyMonoid_a5⟩

/-- **Complete Finite-Monoid Complexity Trichotomy:**
Every finite monoid `(M, *, 1)` falls into exactly one of three complexity-theoretic regimes:
1. **Aperiodic (`AperiodicMonoid M`):** every `M`-computable language lies in `InPureAC0` (hence `M`
   cannot compute `parityWord`);
2. **Properly Solvable (`SolvableMonoid M ∧ ¬ AperiodicMonoid M`):** every `M`-computable language
   lies in `InACC0 m` for some `m > 0`;
3. **Non-Solvable (`¬ SolvableMonoid M`):** `M` is `NC¹`-complete (`InNC1 L ↔ PolyMonoidComputes M L`). -/
theorem finite_monoid_complexity_dichotomy (M : Type) [Monoid M] [Fintype M] [DecidableEq M] :
    (AperiodicMonoid M ∧ (∀ L : Word → Bool, PolyMonoidComputes M L → InPureAC0 L) ∧
      ¬ PolyMonoidComputes M parityWord) ∨
    (SolvableMonoid M ∧ ¬ AperiodicMonoid M ∧
      ∀ L : Word → Bool, PolyMonoidComputes M L → ∃ m : Nat, 0 < m ∧ InACC0 m L) ∨
    (¬ SolvableMonoid M ∧ ∀ L : Word → Bool, InNC1 L ↔ PolyMonoidComputes M L) := by
  by_cases hS : SolvableMonoid M
  · by_cases hA : AperiodicMonoid M
    · exact Or.inl ⟨hA, fun _ hP => polyMonoidComputes_inPureAC0_of_aperiodic hA hP,
        aperiodic_not_computes_parity M hA⟩
    · exact Or.inr (Or.inl ⟨hS, hA, fun _ hP => solvableMonoid_implies_acc0 hS hP⟩)
  · exact Or.inr (Or.inr ⟨hS, fun L => nc1_equiv_polyMonoid_of_nonSolvable M hS L⟩)

/-- **Word-Problem Classification Across the Algebraic Trichotomy:**
Every finite monoid's word problem lies in `InNC1`, drops into `ACC⁰[m]` when `M` is solvable, and
drops into pure `AC⁰` (`WordProblemComputable m true M`) when `M` is aperiodic. -/
theorem finite_monoid_wordProblem_trichotomy (M : Type) [Monoid M] [Fintype M] [DecidableEq M] :
    (∀ target : M, InNC1 (wordProblemAt M target)) ∧
    (AperiodicMonoid M → ∀ m : Nat, WordProblemComputable m true M) ∧
    (SolvableMonoid M → ∃ m : Nat, 0 < m ∧ WordProblemComputable m false M) :=
  ⟨fun target => wordProblemAt_inNC1 M target,
   fun hA m => wordProblemComputable_aperiodic M hA m,
   fun hS => wordProblemComputable_solvable M hS⟩

/-! ## Section 2: Strict Algebraic & Circuit Class Containment Chain -/

/-- Live bridge from `InPureAC0` to `WilliamsACC0Bridge.ACC0Circuit 3` (`InACC0 3`) via
`inPureAC0_implies_AC0` and `WilliamsACC0Bridge.ac0ToACC0_spec`. -/
theorem inPureAC0_implies_inACC0_three {L : Word → Bool} (hL : InPureAC0 L) :
    InACC0 3 L := by
  obtain ⟨d, A, k, C, hwf, hvc, hdep, hsz, hev⟩ := inPureAC0_implies_AC0 hL
  refine ⟨d, A, k, fun n => ac0ToACC0 (C n),
    fun n => (ac0ToACC0_spec (C n)).2.1 (hwf n),
    fun n => hvc n,
    fun n => (ac0ToACC0_spec (C n)).2.2.symm ▸ hdep n,
    fun n => by dsimp only [ac0ToACC0]; rw [List.length_map]; exact hsz n,
    fun n x hx => (ac0ToACC0_spec (C n)).1 x ▸ hev n x hx⟩

/-- Every `InACC0 m L` (`m ≥ 0`) evaluates inside `InNC1`, handling both `m = 0` (via
`inACC0_zero_implies_pureAC0`) and `0 < m` (via `bt88_acc0_solvable_equiv`). -/
theorem inACC0_implies_inNC1 {m : Nat} {L : Word → Bool} (hL : InACC0 m L) : InNC1 L := by
  cases Nat.eq_zero_or_pos m with
  | inl hm0 =>
      subst hm0
      obtain ⟨M, _, _, _, _, hP⟩ := (bt88_ac0_aperiodic_equiv L).mp
        (inACC0_zero_implies_pureAC0 hL)
      exact polyMonoidComputes_inNC1 hP
  | inr hm =>
      obtain ⟨M, _, _, _, _, hP⟩ := (bt88_acc0_solvable_equiv L).mp ⟨m, hm, hL⟩
      exact polyMonoidComputes_inNC1 hP

/-- `parityWord` lies in `InACC0 2` via `zmod2_computes_parity` and `wordProblemComputable_zmod`. -/
theorem parityWord_in_acc0_two : InACC0 2 parityWord :=
  (inACC0_iff_inACC0Cond_false 2 parityWord).mpr
    (polyMonoidComputes_inACC0Cond_of_wordProblem (Multiplicative (ZMod 2))
      (wordProblemComputable_zmod 2 Nat.zero_lt_two) zmod2_computes_parity)

/-- `Multiplicative (ZMod 2)` is solvable yet non-aperiodic (`AperiodicMonoid ⊊ SolvableMonoid`). -/
theorem zmod2_solvable_not_aperiodic :
    SolvableMonoid (Multiplicative (ZMod 2)) ∧ ¬ AperiodicMonoid (Multiplicative (ZMod 2)) := by
  refine ⟨zmod_solvable 2, fun hA => ?_⟩
  exact aperiodic_not_computes_parity (Multiplicative (ZMod 2)) hA zmod2_computes_parity

/-- Unconditional circuit and monoid-variety separations:
`InPureAC0 ⊊ InACC0 2 ⊆ (∃ m > 0, InACC0 m) ⊆ InNC1`, and
`AperiodicMonoid ⊊ SolvableMonoid ⊊ Finite Monoids` (witnessed by `Multiplicative (ZMod 2)` and
`A5` of order `60` with explicit 5-cycle commutator). -/
theorem bt88_algebraic_hierarchy_separations :
    (∀ L : Word → Bool, InPureAC0 L → InACC0 3 L) ∧
    (∀ m : Nat, ∀ L : Word → Bool, InACC0 m L → InNC1 L) ∧
    (InACC0 2 parityWord ∧ ¬ InPureAC0 parityWord) ∧
    (∀ M : Type, [Monoid M] → [Fintype M] → [DecidableEq M] →
      AperiodicMonoid M → SolvableMonoid M) ∧
    (SolvableMonoid (Multiplicative (ZMod 2)) ∧ ¬ AperiodicMonoid (Multiplicative (ZMod 2)) ∧
      PolyMonoidComputes (Multiplicative (ZMod 2)) parityWord ∧
      (∀ (M : Type) [Monoid M] [Fintype M] [DecidableEq M],
        AperiodicMonoid M → ¬ DividesMonoid (Multiplicative (ZMod 2)) M ∧
          ¬ PolyMonoidComputes M parityWord)) ∧
    (¬ SolvableMonoid A5 ∧ ¬ Group.IsSolvable A5 ∧ Fintype.card A5 = 60 ∧
      a5C0 ≠ 1 ∧ a5HInv * a5C0 * a5HInv⁻¹ = a5C0⁻¹ ∧ a5C1 * a5C2 * a5C1⁻¹ * a5C2⁻¹ = a5C0) :=
  ⟨fun _ hL => inPureAC0_implies_inACC0_three hL,
   fun _ _ hL => inACC0_implies_inNC1 hL,
   ⟨parityWord_in_acc0_two, inPureAC0_not_parity⟩,
   fun _ _ _ _ hA => aperiodic_implies_solvable hA,
   ⟨zmod2_solvable_not_aperiodic.1, zmod2_solvable_not_aperiodic.2, zmod2_computes_parity,
     fun M _ _ _ hA => ⟨zmod2_not_divides_aperiodic M hA, aperiodic_not_computes_parity M hA⟩⟩,
   ⟨a5_monoid_not_solvable, a5_not_solvable, by decide, a5_commutator_witness⟩⟩

/-! ## Section 3: Bridges to `AC0ParityLowerBound`, `WilliamsACC0Bridge`, & Composite `ACC⁰` -/

/-- **BT88 + Prime-vs-Composite `ACC⁰` & `SYM⁺` Bridge (`bt88_prime_vs_composite_acc0_bridge`):**
Connects the algebraic Barrington–Thérien characterization directly to the published polynomial,
circuit, proof-complexity, and `SYM⁺` barriers in `PNP.PrimeVsCompositeACC0BarrierAtlas`:
1. **`AC⁰` parity wall (`AC0ParityLowerBound.parity_not_in_AC0`):** forbids any aperiodic finite
   monoid from simulating `Multiplicative (ZMod 2)` (`zmod2_not_simulated_by_aperiodic`).
2. **Prime-power Razborov–Smolensky walls (`AC⁰[p]`):** for distinct primes `p ≠ q`, `MOD_q` and
   `MAJ` lie outside polynomial-size constant-depth `AC⁰[p]` circuits.
3. **BBR94 composite degree collapse (`m = 6`, `m = 30`, general `p_1 ⋯ p_r`):** contrasts the
   prime-power `Ω(n)` weak-degree lower bound against `O(n^{1/r})` weak polynomials over composite
   moduli (`ZMod 6`, `ZMod 30`), while preserving the universal `= n` strong-representation wall.
4. **Williams `SYM⁺` compilation & degree-monomial barrier:** compiles constant-depth `ACC⁰[m]`
   into `SymPlusCircuit` (`compileSymOverMod`) at the `2^k · M ≥ 2^n` frontier
   (`symPlus_degree_monomial_barrier`).
5. **Modular circuit & `V⁰[m]` hierarchy:** `AC⁰[p], AC⁰[q] ⊊ AC⁰[p·q]` and
   `V⁰ ⊊ {V⁰[2] ⋈ V⁰[3]} ⊊ V⁰[6] ⊆ VTC⁰`. -/
theorem bt88_prime_vs_composite_acc0_bridge :
    (¬ ∃ (M : Type) (_ : Monoid M) (_ : Fintype M) (_ : DecidableEq M),
      AperiodicMonoid M ∧ PolyMonoidComputes M parityWord) ∧
    (∀ (d A k : Nat) (C : Nat → PNP.AC0ParityLowerBound.AC0Circuit),
      (∀ n, (C n).WellFormed) → (∀ n, (C n).varCount = n) → (∀ n, (C n).depth ≤ d) →
      (∀ n, (C n).gates.length ≤ A * (n + 2) ^ k) →
      ¬ ∀ (n : Nat) (x : Word), x ∈ wordsOfLen n → (C n).eval x = parityWord x) ∧
    (∀ (p q : Nat) [Fact p.Prime], q.Prime → p ≠ q →
      ∀ (d k : Nat) (C : (n : Nat) → AC0ModPCircuit p n),
        (∀ n, (C n).depth ≤ d) → (∀ n, (C n).size ≤ (n + 2) ^ k) →
        ¬ ∀ (n : Nat) (x : Fin n → Bool), (C n).eval x = modQFin q n x) ∧
    (∀ (p : Nat) [Fact p.Prime] (d k : Nat) (M : (n : Nat) → AC0ModPCircuit p n),
      (∀ n, (M n).depth ≤ d) → (∀ n, (M n).size ≤ (n + 2) ^ k) →
      ¬ ∀ (n : Nat) (x : Fin n → Bool), (M n).eval x = majFin n x) ∧
    (∀ (m n : Nat), 2 ≤ m → ∀ P : ZModMLPoly m n, StrongRepMod m n (orFin n) P → P.degree = n) ∧
    (∀ n : Nat, WeakRepMod 6 n (orFin n) (bbr94Mod6Poly n) ∧
      (bbr94Mod6Poly n).degree ≤ 3 * Nat.sqrt n) ∧
    (∀ {n m k t d : Nat} (hm : 0 < m), k ≤ 2 ^ t →
      ∀ (g : Nat → Bool) (pairs : List (List SymTerm × (Nat → Bool)))
        (hwf : ∀ pr ∈ pairs, ∀ u ∈ pr.1,
          u.mask < 2 ^ n ∧ PNP.WilliamsPolynomialMethod.popcount n u.mask ≤ d),
        (∀ pr ∈ pairs, RepresentsMod n m pr.1 pr.2) →
        pairs.length < m ^ k →
        (compileSymOverMod n m k t d hm g pairs hwf).deg = 3 ^ t * d ∧
        ∀ mask < 2 ^ n,
          (compileSymOverMod n m k t d hm g pairs hwf).evalMask mask =
            g (PNP.WilliamsACC0Bridge.natSumList pairs (fun pr => if pr.2 mask then 1 else 0))) ∧
    (∀ n : Nat,
      (∀ (M W b : Nat), W < 2 ^ b → M * (n + b) + (M * W + 1) < 2 ^ n →
        ∃ T ∈ wordsOfLen (2 ^ n),
          ¬ ∃ C : SymPlusCircuit n, C.terms.length ≤ M ∧ C.weightBound ≤ W ∧
            (List.range (2 ^ n)).map C.evalMask = T) ∧
      (∀ (S D_bound splitK M_bound T_compile : Nat → Nat),
        2 ^ n ≤ 2 ^ splitK n * M_bound n →
        2 ^ n ≤ symPlusSatTime splitK M_bound T_compile n ∧
        ¬((S n + symPlusSatTime splitK M_bound T_compile n + D_bound n + n + 1) *
            (n + 1) * (n + 1) < 2 ^ n))) ∧
    (∀ (p q : Nat) [Fact p.Prime] [Fact q.Prime], p ≠ q →
      (∀ n, ∃ C : AC0ModPCircuit (p * q) n, C.depth ≤ 2 ∧ C.size ≤ (2 * p + 1) * (n + 1) ∧
        ∀ x, C.eval x = modQFin q n x) ∧
      (∀ (d k : Nat) (C : (n : Nat) → AC0ModPCircuit p n),
        (∀ n, (C n).depth ≤ d) → (∀ n, (C n).size ≤ (n + 2) ^ k) →
        ¬ ∀ (n : Nat) (x : Fin n → Bool), (C n).eval x = modQFin q n x)) :=
  ⟨zmod2_not_simulated_by_aperiodic,
   parity_not_in_AC0,
   smolensky_breakdown_and_acc0_bridge_atlas.2.1,
   smolensky_breakdown_and_acc0_bridge_atlas.2.2.1,
   or_degree_dichotomy_atlas.1,
   or_degree_dichotomy_atlas.2.2.2.2.1,
   smolensky_breakdown_and_acc0_bridge_atlas.2.2.2.2.2.1,
   fun n =>
     ⟨(smolensky_breakdown_and_acc0_bridge_atlas.2.2.2.2.2.2 n).2.1,
      (smolensky_breakdown_and_acc0_bridge_atlas.2.2.2.2.2.2 n).2.2⟩,
   fun p q _ _ hne =>
     ⟨(complete_modular_frege_and_v0m_atlas.2.2.2.2.2.2.2.2.2.2.2.1 p q hne).1,
      (complete_modular_frege_and_v0m_atlas.2.2.2.2.2.2.2.2.2.2.2.1 p q hne).2.2.1⟩⟩

/-! ## Section 4: Grand Unified Barrington–Thérien 1988 Capstone Atlas -/

/-- **Grand Barrington–Thérien (1988) Atlas (`finite_monoids_nc1_bt88_atlas`):**
Master synthesis theorem combining:
1. All three BT88 algebraic-circuit equivalences (`InPureAC0 ↔ AperiodicMonoid`,
   `(∃ m > 0, InACC0 m) ↔ SolvableMonoid`, `InNC1 ↔ Non-Solvable`, including `A5`),
2. The complete finite-monoid complexity trichotomy (`finite_monoid_complexity_dichotomy`),
3. Constructive normal-form compilers (`IteratedU2` for pure `AC⁰`, `SolvAccMonoid` for `ACC⁰[m]`,
   and `barrCompile` `4^d` programs over `A5`),
4. Strict algebraic and circuit hierarchy separations (`AperiodicMonoid ⊊ SolvableMonoid ⊊ Finite
   Monoids`, `InPureAC0 ⊊ InACC0 2 ⊆ InNC1` via `parityWord`),
5. Live barriers from `PNP.AC0ParityLowerBound` and `PNP.PrimeVsCompositeACC0BarrierAtlas`
   (`MOD_q, MAJ ∉ AC⁰[p]`, BBR94 `mod 6` `O(√n)` degree collapse, Williams `SYM⁺` monomial
   barrier, and composite vs. prime circuit/proof hierarchies). -/
theorem finite_monoids_nc1_bt88_atlas :
    (∀ L : Word → Bool,
      InPureAC0 L ↔
        ∃ (M : Type) (_ : Monoid M) (_ : Fintype M) (_ : DecidableEq M),
          AperiodicMonoid M ∧ PolyMonoidComputes M L) ∧
    (∀ L : Word → Bool,
      (∃ m : Nat, 0 < m ∧ InACC0 m L) ↔
        ∃ (M : Type) (_ : Monoid M) (_ : Fintype M) (_ : DecidableEq M),
          SolvableMonoid M ∧ PolyMonoidComputes M L) ∧
    (∀ (M : Type) [Monoid M] [Fintype M] [DecidableEq M],
      ¬ SolvableMonoid M → ∀ L : Word → Bool, InNC1 L ↔ PolyMonoidComputes M L) ∧
    (∀ L : Word → Bool, InPureAC0 L → ∃ d : Nat, PolyMonoidComputes (IteratedU2 (d + 1)) L) ∧
    (∀ (m : Nat) (hm : 0 < m) (L : Word → Bool), InACC0 m L →
      ∃ d : Nat, letI : NeZero m := ⟨Nat.ne_of_gt hm⟩;
        PolyMonoidComputes (SolvAccMonoid m (d + 1)) L) ∧
    (∀ (M : Type) [Monoid M] [Fintype M] [DecidableEq M],
      (AperiodicMonoid M ∧ (∀ L : Word → Bool, PolyMonoidComputes M L → InPureAC0 L) ∧
        ¬ PolyMonoidComputes M parityWord) ∨
      (SolvableMonoid M ∧ ¬ AperiodicMonoid M ∧
        ∀ L : Word → Bool, PolyMonoidComputes M L → ∃ m : Nat, 0 < m ∧ InACC0 m L) ∨
      (¬ SolvableMonoid M ∧ ∀ L : Word → Bool, InNC1 L ↔ PolyMonoidComputes M L)) ∧
    ((InACC0 2 parityWord ∧ ¬ InPureAC0 parityWord) ∧
     (SolvableMonoid (Multiplicative (ZMod 2)) ∧ ¬ AperiodicMonoid (Multiplicative (ZMod 2))) ∧
     (¬ SolvableMonoid A5 ∧ ¬ Group.IsSolvable A5 ∧ Fintype.card A5 = 60)) ∧
    (∀ (d A k : Nat) (C : Nat → PNP.AC0ParityLowerBound.AC0Circuit),
      (∀ n, (C n).WellFormed) → (∀ n, (C n).varCount = n) → (∀ n, (C n).depth ≤ d) →
      (∀ n, (C n).gates.length ≤ A * (n + 2) ^ k) →
      ¬ ∀ (n : Nat) (x : Word), x ∈ wordsOfLen n → (C n).eval x = parityWord x) ∧
    (∀ (p q : Nat) [Fact p.Prime], q.Prime → p ≠ q →
      ∀ (d k : Nat) (C : (n : Nat) → AC0ModPCircuit p n),
        (∀ n, (C n).depth ≤ d) → (∀ n, (C n).size ≤ (n + 2) ^ k) →
        ¬ ∀ (n : Nat) (x : Fin n → Bool), (C n).eval x = modQFin q n x) :=
  ⟨bt88_three_level_trichotomy.1,
   bt88_three_level_trichotomy.2.1,
   bt88_three_level_trichotomy.2.2.2.1,
   fun _ hL => inPureAC0_implies_polyMonoid_iteratedU2 hL,
   fun _ hm _ hL => inACC0_implies_polyMonoid_solvAcc hm hL,
   finite_monoid_complexity_dichotomy,
   ⟨bt88_algebraic_hierarchy_separations.2.2.1,
    ⟨bt88_algebraic_hierarchy_separations.2.2.2.2.1.1,
     bt88_algebraic_hierarchy_separations.2.2.2.2.1.2.1⟩,
    ⟨a5_monoid_not_solvable, a5_not_solvable, by decide⟩⟩,
   parity_not_in_AC0,
   smolensky_breakdown_and_acc0_bridge_atlas.2.1⟩

end PNP.FiniteMonoidsNC1BT88Atlas
