import PNP.ProofComplexityGeneratorsCore
import PNP.ExtendedFregeTFNPWitnessing
import PNP.PV1BoundedArithmetic
import PNP.HardnessVsRandomnessNW
import PNP.AvoidAndIntuitionisticBounds
import PNP.NaturalProofsBarrier

/-!
# Proof Complexity Generators: Hardness, Natural Proofs, Witnessing, and Iteration

Builds on `PNP.ProofComplexityGeneratorsCore` (the `τ`-formulas `tauFormula`, the Student–Teacher
game formulas `gameCNF`, and the truth-table, Nisan–Wigderson, and dual weak pigeonhole
generators) and connects proof complexity generators to proof-size lower bounds, natural
proofs, range avoidance, and bounded arithmetic.

## Main results

1. **Hard generators versus polynomially bounded proof systems.**
   `hard_generator_implies_not_poly_bounded`: a generator hard for `P` shows that `P` is not
   polynomially bounded. `krajicek_hard_generator_implies_np_ne_conp`: a generator hard for
   every Cook–Reckhow proof system shows that `NP` is not closed under complement.
   `hardFor_of_pSimulates`: hardness transfers down along polynomial simulations.
2. **Natural proofs versus provability of circuit lower bounds.**
   `certified_property_useful`: a property all of whose accepted truth tables have refutable
   truth-table formulas is useful against small circuits.
   `ef_short_tau_ttGen_yields_distinguisher` and `razborov_krajicek_natural_proofs_vs_ef_ttGen`:
   a dense such property distinguishes pseudorandom function ensembles from random truth tables,
   so no feasible one exists if secure pseudorandom functions do.
3. **Range avoidance, Student–Teacher witnessing, and `PV₁`.**
   `krajicek_dwphp_avoid_equivalence` identifies `τ`-tautologies with solutions of `dWPHP` and
   `AVOID`. `kptWins_iff_beats_every_teacher` and `kpt_student_extracts_non_image_with_inverter`
   relate the Herbrand-style winning condition to plays against Teachers and inverters.
   `pv1_proves_dwphp_iff_kpt_witness` and `pcGen_pseudo_surjective_in_pv1_iff_no_kpt_witness`
   characterize provability of the dual weak pigeonhole principle in `PV₁(α)` by `PV₁(α)`
   Student–Teacher witnesses; `pv1_kpt_witness_yields_poly_query_trees` and
   `pv1_kpt_witness_extracts_tau_tautology` turn such witnesses into polynomial-depth query
   algorithms and into `τ`-tautologies.
4. **Composition and iteration.**
   `pcGen_compose_preserves_hardness`: hardness survives projection onto a prefix of the output.
   `iterMap_non_image_iff_kptWins` and `iterated_generator_hardness_amplification`: iterated
   hardness of `g` yields hardness of the non-range formulas of every iterate of `g`.
5. **Synthesis.** `proof_complexity_generators_synthesis`.

Scope note: every hardness statement is conditional on a hardness hypothesis for a generator.
The `PV₁` results concern the relativized theory `PV₁(α)` of `PNP.PV1BoundedArithmetic` and its
oracle generator–Teacher families; the unconditional statement
`generic_generator_pseudo_surjective_in_pv1` is about the generic oracle generator. No
unconditional lower bound for Extended Frege and no separation of `NP` from `coNP` is claimed.
-/

set_option maxHeartbeats 1600000
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

namespace PNP.ProofComplexityGenerators

open PNP.FiniteSearch
open PNP.PigeonholeTreeResolution hiding Word
open PNP.BoundedDepthFregeAndInterpolation hiding Word
open PNP.RangeAvoidanceAndNktAsymmetry hiding Word
open PNP.ConstructiveKarpLipton (emptyOracle wordsOfLen evalPure circuitTable)
open PNP.NearMaxCircuitAndLinearBounds (lookup_eq_getElem lookup_append_left_lt
  lookup_append_singleton_eq)
open PNP.ExtendedFregeTFNPWitnessing hiding Word
open PNP.OracleCircuit (lookup evalGates)
open PNP.AvoidAndIntuitionisticBounds (avoidSearchProblem dwphpSearchProblem encodeMultiCircuit)

/-! ## Section 1: Hard Generators, Polynomial Boundedness, and `NP` versus `coNP` -/

/-- `P` has polynomial-size refutations of every `τ`-formula of the generator `g`. -/
def PolyBoundedOn (P : CNFProofSystem) (g : PCGen) : Prop :=
  ∃ c d : Nat, ∀ (n : Nat) (b : Word), IsAvoidSolution (g.circ n) b →
    ∃ π : P.Proof (tauCNF (g.circ n) b), P.size π ≤ c * (g.tauSize n + 1) ^ d

/-- `P` is polynomially bounded: every unsatisfiable CNF has a refutation of size polynomial in
its number of variables and clauses. -/
def PolyBoundedSystem (P : CNFProofSystem) : Prop :=
  ∃ c d : Nat, ∀ (N : Nat) (cnf : CNF N), cnf.Unsatisfiable →
    ∃ π : P.Proof cnf, P.size π ≤ c * (N + cnf.length + 1) ^ d

/-- A generator that is hard for `P` witnesses that `P` is not polynomially bounded on its
`τ`-formulas. -/
theorem hardFor_not_polyBoundedOn {P : CNFProofSystem} {g : PCGen} (h : HardFor P g) :
    ¬ PolyBoundedOn P g := by
  rintro ⟨c, d, hpb⟩
  obtain ⟨n₀, hn₀⟩ := h c d
  obtain ⟨b, hb⟩ := g.exists_non_image n₀
  obtain ⟨π, hπ⟩ := hpb n₀ b hb
  exact absurd (hn₀ n₀ (Nat.le_refl _) b hb π) (Nat.not_lt.mpr hπ)

/-- A polynomially bounded proof system is polynomially bounded on the `τ`-formulas of every
generator, because `τ(g_n)_b` has `O(tauSize)` variables and clauses. -/
theorem polyBoundedSystem_polyBoundedOn {P : CNFProofSystem} (g : PCGen)
    (h : PolyBoundedSystem P) : PolyBoundedOn P g := by
  obtain ⟨c, d, hpb⟩ := h
  refine ⟨c * 4 ^ d, d, fun n b hb => ?_⟩
  obtain ⟨π, hπ⟩ := hpb _ (tauCNF (g.circ n) b) ((tauCNF_unsat_iff_avoid _ hb.1).mpr hb)
  refine ⟨π, Nat.le_trans hπ ?_⟩
  have hlen := g.tauCNF_length_le n b
  have hbase : (g.circ n).inLen + (g.circ n).gates.length + (tauCNF (g.circ n) b).length + 1 ≤
      4 * (g.tauSize n + 1) := by
    unfold PCGen.tauSize at hlen ⊢
    omega
  calc c * ((g.circ n).inLen + (g.circ n).gates.length + (tauCNF (g.circ n) b).length + 1) ^ d
      ≤ c * (4 * (g.tauSize n + 1)) ^ d :=
        Nat.mul_le_mul_left c (Nat.pow_le_pow_left hbase d)
    _ = c * 4 ^ d * (g.tauSize n + 1) ^ d := by rw [Nat.mul_pow, Nat.mul_assoc]

/-- **Hard generators refute polynomial boundedness:** if any proof complexity generator is
hard for `P`, then `P` is not a polynomially bounded proof system. -/
theorem hard_generator_implies_not_poly_bounded {P : CNFProofSystem} {g : PCGen}
    (h : HardFor P g) : ¬ PolyBoundedSystem P :=
  fun hpb => hardFor_not_polyBoundedOn h (polyBoundedSystem_polyBoundedOn g hpb)

/-- A generator hard for a Cook–Reckhow proof system on binary words witnesses that the system
has no polynomial bound on proof length. -/
theorem hardForVerifier_not_polyBoundedFor (S : OptimalProofSystems.CookReckhowSystem)
    (g : PCGen) (h : HardForVerifier S g) : ¬ OptimalProofSystems.PolyBoundedFor S := by
  rintro ⟨cp, kp, hpb⟩
  obtain ⟨n₀, hn₀⟩ := h cp kp
  obtain ⟨b, hb⟩ := g.exists_non_image n₀
  obtain ⟨pf, hlen, hacc⟩ := hpb (tauWord (g.circ n₀) b) ((unSatWord_tauWord_iff _ hb.1).mpr hb)
  exact absurd (hn₀ n₀ (Nat.le_refl _) b hb pf hacc) (Nat.not_lt.mpr hlen)

/-- **`krajicek_hard_generator_implies_np_ne_conp`:** if a single generator is hard for every
Cook–Reckhow proof system, then no proof system is polynomially bounded, the language of
unsatisfiable formulas is not in `NP`, and `NP` is not closed under complement. -/
theorem krajicek_hard_generator_implies_np_ne_conp (g : PCGen)
    (h : ∀ S : OptimalProofSystems.CookReckhowSystem, HardForVerifier S g) :
    (∀ S : OptimalProofSystems.CookReckhowSystem, ¬ OptimalProofSystems.PolyBoundedFor S) ∧
      ¬ SATCertificate.InNP OptimalProofSystems.unSatWord ∧
      ¬ (∀ L : Word → Bool, SATCertificate.InNP L → SATCertificate.InNP (fun x => !L x)) := by
  have h1 : ∀ S : OptimalProofSystems.CookReckhowSystem,
      ¬ OptimalProofSystems.PolyBoundedFor S :=
    fun S => hardForVerifier_not_polyBoundedFor S g (h S)
  refine ⟨h1, fun hNP => ?_, fun hclosed => ?_⟩
  · obtain ⟨S, hS⟩ := OptimalProofSystems.inNP_unSatWord_iff_polyBounded_proofSystem.mp hNP
    exact h1 S hS
  · obtain ⟨S, hS⟩ :=
      OptimalProofSystems.np_closed_under_complement_imp_polyBounded_proofSystem hclosed
    exact h1 S hS

/-- Contrapositive form: if `NP` is closed under complement, then for every generator some
Cook–Reckhow proof system has, infinitely often, short proofs of its `τ`-formulas. -/
theorem np_eq_conp_implies_no_universally_hard_generator
    (hclosed : ∀ L : Word → Bool, SATCertificate.InNP L → SATCertificate.InNP (fun x => !L x))
    (g : PCGen) : ¬ ∀ S : OptimalProofSystems.CookReckhowSystem, HardForVerifier S g :=
  fun h => (krajicek_hard_generator_implies_np_ne_conp g h).2.2 hclosed

/-! ## Section 2: Natural Proofs versus Provability of Circuit Lower Bounds

If a proof system `P` refutes the truth-table formulas `τ(tt_{n,s})_f` for all truth tables `f`
accepted by a property `D`, then by soundness `D` is useful against size-`s` circuits. If `D` is
moreover large it distinguishes every pseudorandom function ensemble of size `s` from random
truth tables, so by the Razborov–Rudich barrier no feasible such `D` exists when secure
pseudorandom functions do.

Proof size plays no role in these implications: soundness of `P` alone makes a certifying
property useful. The complexity-theoretic content is carried by the feasibility hypothesis
(`IsEasy`, `ConstructiveProperty`) and the density hypothesis on the property `D`, which is
where automatable proof search or feasible interpolation for `P` would enter. -/

open PNP.NaturalProofsBarrier (TruthTableProperty UsefulAgainstBitSize LargeDensity
  ConstructiveProperty PRFEnsemble PRFSecure prfHits uniformHits
  DistinguishesPRFWithInvAdvantage allTruthTables mem_allTruthTables_iff)

/-- Replace oracle gates by the constant `false` gate (their value under the empty oracle). -/
def purifyGate : OracleCircuit.Gate → OracleCircuit.Gate
  | .oracle _ => .falsum
  | g => g

/-- Purifying a gate does not change its value under the empty oracle. -/
theorem purifyGate_eval (x prev : Word) (g : OracleCircuit.Gate) :
    (purifyGate g).eval emptyOracle x prev = g.eval emptyOracle x prev := by
  cases g <;> rfl

/-- Purifying all gates does not change sequential evaluation under the empty oracle. -/
theorem evalGates_purify (x : Word) :
    ∀ (gs : List OracleCircuit.Gate) (acc : Word),
      evalGates emptyOracle x (gs.map purifyGate) acc = evalGates emptyOracle x gs acc
  | [], _ => rfl
  | g :: gs, acc => by
      simp only [List.map_cons, evalGates, purifyGate_eval]
      exact evalGates_purify x gs _

/-- The oracle-free circuit obtained by purifying every gate of `C`. -/
def purifyCircuit (C : OracleCircuit.Circuit) : OracleCircuit.Circuit :=
  { C with gates := C.gates.map purifyGate }

/-- A purified circuit is oracle-free. -/
theorem purifyCircuit_isPure (C : OracleCircuit.Circuit) : IsPureCircuit (purifyCircuit C) := by
  intro g hg
  obtain ⟨g₀, _, rfl⟩ := List.mem_map.mp hg
  cases g₀ <;> rfl

/-- Purification preserves well-formedness. -/
theorem purifyCircuit_wellFormed {C : OracleCircuit.Circuit} (h : C.WellFormed) :
    (purifyCircuit C).WellFormed := by
  refine ⟨by simpa [purifyCircuit] using h.1, fun i => ?_⟩
  have hi : i.val < C.gates.length := by simpa [purifyCircuit] using i.isLt
  have hv := h.2 ⟨i.val, hi⟩
  simp only [purifyCircuit, List.getElem_map]
  revert hv
  cases C.gates[i.val] <;> intro hv <;> first | exact hv | rfl

/-- Purification preserves the truth table of a circuit. -/
theorem circuitTable_purify (k : Nat) (C : OracleCircuit.Circuit) :
    circuitTable k (purifyCircuit C) = circuitTable k C := by
  unfold circuitTable
  refine List.map_congr_left fun z _ => ?_
  simp only [evalPure, OracleCircuit.evaluate, purifyCircuit, evalGates_purify]

/-- The truth table of a well-formed circuit with at most `s` gates is not `s`-hard. -/
theorem circuitTable_not_hard {k s : Nat} {C : OracleCircuit.Circuit} (hwf : C.WellFormed)
    (hvar : C.varCount = k) (hsize : C.gates.length ≤ s) :
    ¬ HardTruthTable k s (circuitTable k C) := fun hhard =>
  hhard ⟨purifyCircuit C, purifyCircuit_isPure C, purifyCircuit_wellFormed hwf, hvar,
    by simpa [purifyCircuit] using hsize, circuitTable_purify k C⟩

/-- **`D` certifies circuit lower bounds in `P`:** every `2 ^ n`-bit truth table accepted by
`D` has a `P`-refutation of the formula `τ(tt_{n, s n})_T` stating its `s n`-gate lower bound. -/
def CertifiesCircuitLB (P : CNFProofSystem) (s : Nat → Nat) (D : TruthTableProperty) : Prop :=
  ∀ (n : Nat) (T : Word), T.length = 2 ^ n → D n T = true →
    Nonempty (P.Proof (tauCNF (universalTTGen n (s n)) T))

/-- **Provability implies usefulness:** a property certifying `s`-gate circuit lower bounds in
a sound proof system rejects the truth table of every circuit of encoded bit-size at most `s n`
(with threshold `n₀ = 0`). -/
theorem certified_property_useful (P : CNFProofSystem) (s : Nat → Nat) (hs : ∀ n, 1 ≤ s n)
    (D : TruthTableProperty) (hD : CertifiesCircuitLB P s D) : UsefulAgainstBitSize D s := by
  refine ⟨0, fun n _ C hwf hvar hsize => ?_⟩
  cases hDn : D n (circuitTable n C) with
  | false => rfl
  | true =>
      exfalso
      have hlen : (circuitTable n C).length = 2 ^ n :=
        PNP.ConstructiveKarpLipton.circuitTable_length n C
      obtain ⟨π⟩ := hD n _ hlen hDn
      have hout : (circuitTable n C).length = (universalTTGen n (s n)).outputs.length := by
        rw [universalTTGen_outputs_length]; exact hlen
      have havoid := (tauCNF_unsat_iff_avoid _ hout).mp (P.sound π)
      have hhard :=
        ((AvoidAndIntuitionisticBounds.universalTTGen_avoid_iff_hard_truth_table n (s n) (hs n)
          _).mp havoid).2
      exact circuitTable_not_hard hwf hvar
        (Nat.le_trans (OracleCircuit.gateCount_le_length C) hsize) hhard

/-- **`ef_short_tau_ttGen_yields_distinguisher`:** if Extended Frege refutes `τ(tt_{n, s n})_T`
for every truth table accepted by a property `D` of density at least `1 / invDenom`, then `D`
accepts no member of any pseudorandom function ensemble `F` of bit-size `s` and therefore
distinguishes `F` from uniformly random truth tables with advantage at least `1 / invDenom`. -/
theorem ef_short_tau_ttGen_yields_distinguisher {s invDenom : Nat → Nat} (hs : ∀ n, 1 ≤ s n)
    (F : PRFEnsemble s) (D : TruthTableProperty) (hD : CertifiesCircuitLB efSystem s D)
    (hLarge : LargeDensity D invDenom) :
    ∃ n₀ : Nat, ∀ n ≥ n₀,
      prfHits F D n = 0 ∧ 2 ^ (2 ^ n) ≤ invDenom n * uniformHits D n ∧
        DistinguishesPRFWithInvAdvantage F D invDenom n :=
  NaturalProofsBarrier.useful_and_large_distinguishes_prf_with_zero_false_positives F
    (certified_property_useful efSystem s hs D hD) hLarge

/-- **`razborov_krajicek_natural_proofs_vs_ef_ttGen`:** let `F` be a pseudorandom function
ensemble of bit-size `s` that no property in the class `IsEasy` distinguishes with advantage
`1 / invDenom`. Then no property in `IsEasy` of density `1 / invDenom` certifies `s`-gate
circuit lower bounds in a sound proof system `P`; in particular, not in Extended Frege. -/
theorem razborov_krajicek_natural_proofs_vs_ef_ttGen {s invDenom : Nat → Nat}
    (hs : ∀ n, 1 ≤ s n) (F : PRFEnsemble s) (IsEasy : TruthTableProperty → Prop)
    (hSec : ∀ D : TruthTableProperty, IsEasy D →
      ¬ ∃ n₀ : Nat, ∀ n ≥ n₀, DistinguishesPRFWithInvAdvantage F D invDenom n)
    (P : CNFProofSystem) (D : TruthTableProperty) :
    ¬ (IsEasy D ∧ LargeDensity D invDenom ∧ CertifiesCircuitLB P s D) := by
  rintro ⟨hEasy, hLarge, hCert⟩
  exact NaturalProofsBarrier.razborov_rudich_barrier F IsEasy hSec D
    ⟨hEasy, hLarge, certified_property_useful P s hs D hCert⟩

/-- Polynomial-time version: against a pseudorandom function ensemble secure against
distinguishers running in time polynomial in the truth-table length, no polynomial-time
decidable property of density `1 / invDenom` certifies `s`-gate circuit lower bounds in
Extended Frege. -/
theorem no_constructive_ef_circuit_lb_certifier {s invDenom : Nat → Nat} (hs : ∀ n, 1 ≤ s n)
    (F : PRFEnsemble s) (hSec : PRFSecure F invDenom) (D : TruthTableProperty) :
    ¬ (ConstructiveProperty D ∧ LargeDensity D invDenom ∧ CertifiesCircuitLB efSystem s D) := by
  rintro ⟨hCons, hLarge, hCert⟩
  exact NaturalProofsBarrier.razborov_rudich_natural_proofs_barrier F hSec D
    ⟨hCons, hLarge, certified_property_useful efSystem s hs D hCert⟩

/-- The truth-table property accepting exactly the tables listed in `L n`. -/
def listedProperty (L : Nat → List Word) : TruthTableProperty :=
  fun n T => decide (T ∈ L n)

/-- **Many provable lower bounds form a natural property:** if for every `n` the duplicate-free
list `L n` contains at least a `1 / invDenom n` fraction of all `2 ^ n`-bit truth tables and `P`
refutes `τ(tt_{n, s n})_T` for each listed `T`, then membership in `L` is a property that is
both useful against bit-size `s` and of density `1 / invDenom`. -/
theorem provable_lower_bounds_yield_natural_property (P : CNFProofSystem) {s invDenom : Nat → Nat}
    (hs : ∀ n, 1 ≤ s n) (L : Nat → List Word) (hnodup : ∀ n, (L n).Nodup)
    (hL : ∀ n, ∀ T ∈ L n,
      T.length = 2 ^ n ∧ Nonempty (P.Proof (tauCNF (universalTTGen n (s n)) T)))
    (hdense : ∀ n, 2 ^ (2 ^ n) ≤ invDenom n * (L n).length) :
    UsefulAgainstBitSize (listedProperty L) s ∧ LargeDensity (listedProperty L) invDenom := by
  refine ⟨certified_property_useful P s hs _ fun n T _ hT => ?_, fun n => ?_⟩
  · exact (hL n T (of_decide_eq_true hT)).2
  · refine Nat.le_trans (hdense n) (Nat.mul_le_mul_left _ ?_)
    have hsub : L n ⊆ (allTruthTables n).filter (listedProperty L n) := by
      intro T hT
      exact List.mem_filter.mpr ⟨(mem_allTruthTables_iff n T).mpr (hL n T hT).1,
        decide_eq_true hT⟩
    exact (List.subperm_of_subset (hnodup n) hsub).length_le

/-! ## Section 3: Range Avoidance, Student–Teacher Witnessing, and `PV₁` / `APC₁`

### 3A. `τ`-formulas, `dWPHP`, and `AVOID` -/

/-- **`krajicek_dwphp_avoid_equivalence`:** for a pure well-formed circuit `M` stretching by one
bit and a string `b` of output length, the following are equivalent: `b` solves the dual weak
pigeonhole instance `dWPHP(M)`; `b` solves the range-avoidance instance `M`; `τ(M)_b` is a
tautology; Extended Frege refutes the CNF `M(x) = b`; the constant Student `b` wins the
one-round Student–Teacher game. -/
theorem krajicek_dwphp_avoid_equivalence (M : MultiOutputCircuit) (hwf : M.WellFormed)
    (hpure : M.IsPure) (heq : M.outputs.length = M.inLen + 1) {b : Word}
    (hb : b.length = M.outputs.length) :
    (dwphpSearchProblem.rel (encodeMultiCircuit M) b ↔
        avoidSearchProblem.rel (encodeMultiCircuit M) b) ∧
      (avoidSearchProblem.rel (encodeMultiCircuit M) b ↔ FregeTautology (tauFormula M b)) ∧
      (FregeTautology (tauFormula M b) ↔ Nonempty (EFProof (tauCNF M b))) ∧
      (Nonempty (EFProof (tauCNF M b)) ↔
        KPTWins M 1 ((constStudent b).strategy M.inLen M.outputs.length)) := by
  have hstretch : IsStretchingGenerator M := by
    show M.inLen < M.outputs.length
    omega
  have h1 := (tau_dwphp_iff_avoid_instance M hwf hpure heq b).2
  have h2 := avoidSearchProblem_spec M hwf hpure hstretch b
  have h3 := tauFormula_tautology_iff_avoid M hb
  have h4 := tau_efProof_iff_non_image M hb
  have h5 := kptWins_one_const_iff M hb
  exact ⟨h1, h2.trans h3.symm, h3.trans h4.symm, h4.trans h5.symm⟩

/-- Every non-image search for a stretching generator is an `AVOID` instance: the solutions of
the `AVOID` instance `g_n` are exactly the strings whose `τ`-formula is a tautology. -/
theorem pcGen_tau_search_is_avoid (g : PCGen) (n : Nat) (hwf : (g.circ n).WellFormed)
    (hpure : (g.circ n).IsPure) (b : Word) :
    avoidSearchProblem.rel (encodeMultiCircuit (g.circ n)) b ↔
      (b.length = (g.circ n).outputs.length ∧ FregeTautology (tauFormula (g.circ n) b)) :=
  tau_avoid_instance_iff (g.circ n) hwf hpure (g.stretch n) b

/-! ### 3B. The Student–Teacher game against Teacher strategies and inverters -/

/-- Every member of a list of words is its entry at some in-range position. -/
theorem exists_getD_of_mem {l : List Word} {x : Word} (hx : x ∈ l) :
    ∃ i, i < l.length ∧ l.getD i [] = x := by
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hx
  exact ⟨i, hi, by rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]; rfl⟩

/-- A Teacher strategy: from the answers given so far and the current candidate, the next
answer. -/
abbrev Teacher := List Word → Word → Word

/-- The Teacher answers produced in the first `i` rounds of the play of `S` against `T`. -/
def playAnswers (S : List Word → Word) (T : Teacher) : Nat → List Word
  | 0 => []
  | i + 1 => playAnswers S T i ++ [T (playAnswers S T i) (S (playAnswers S T i))]

/-- After `i` rounds exactly `i` answers have been given. -/
@[simp] theorem playAnswers_length (S : List Word → Word) (T : Teacher) (i : Nat) :
    (playAnswers S T i).length = i := by
  induction i with
  | zero => rfl
  | succ i ih => rw [playAnswers, List.length_append, List.length_singleton, ih]

/-- The play after `j ≥ i` rounds extends the play after `i` rounds. -/
theorem playAnswers_take (S : List Word → Word) (T : Teacher) {i j : Nat} (hij : i ≤ j) :
    (playAnswers S T j).take i = playAnswers S T i := by
  induction j with
  | zero =>
      have hi : i = 0 := Nat.le_zero.mp hij
      subst hi
      rfl
  | succ j ih =>
      rcases Nat.lt_succ_iff_lt_or_eq.mp (Nat.lt_succ_of_le hij) with h | h
      · rw [playAnswers, List.take_append_of_le_length (by rw [playAnswers_length]; omega)]
        exact ih (Nat.le_of_lt_succ h)
      · subst h
        rw [List.take_of_length_le (by rw [playAnswers_length])]

/-- The answer of round `i < j` in the play after `j` rounds. -/
theorem playAnswers_getD (S : List Word → Word) (T : Teacher) {i j : Nat} (hij : i < j) :
    (playAnswers S T j).getD i [] =
      T (playAnswers S T i) (S (playAnswers S T i)) := by
  induction j with
  | zero => exact absurd hij (Nat.not_lt_zero _)
  | succ j ih =>
      rw [playAnswers, List.getD_eq_getElem?_getD]
      rcases Nat.lt_succ_iff_lt_or_eq.mp hij with h | h
      · rw [List.getElem?_append_left (by rw [playAnswers_length]; exact h),
          ← List.getD_eq_getElem?_getD]
        exact ih h
      · subst h
        rw [List.getElem?_append_right (by rw [playAnswers_length]), playAnswers_length,
          Nat.sub_self]
        rfl

/-- The answer `x` refutes the candidate `b`: it is a seed of the right length mapped to `b`. -/
def Refutes (G : MultiOutputCircuit) (x b : Word) : Prop :=
  x.length = G.inLen ∧ evalMulti G x = b

/-- Refutation of a candidate by an answer is decidable. -/
instance instDecidableRefutes (G : MultiOutputCircuit) (x b : Word) :
    Decidable (Refutes G x b) := by
  unfold Refutes
  infer_instance

/-- The Student `S` beats the Teacher `T` within `k` rounds: some answer fails to refute the
candidate it responds to. -/
def StudentBeats (G : MultiOutputCircuit) (k : Nat) (S : List Word → Word) (T : Teacher) :
    Prop :=
  ∃ i, i < k ∧
    ¬ Refutes G (T (playAnswers S T i) (S (playAnswers S T i))) (S (playAnswers S T i))

/-- **Game form versus Herbrand form:** the Herbrand-style condition `KPTWins` holds iff the
Student beats every (history-dependent) Teacher strategy within `k` rounds. -/
theorem kptWins_iff_beats_every_teacher (G : MultiOutputCircuit) (k : Nat)
    (S : List Word → Word) : KPTWins G k S ↔ ∀ T : Teacher, StudentBeats G k S T := by
  constructor
  · intro hwin T
    have hnot : ¬ ∀ i, i < k →
        Refutes G (T (playAnswers S T i) (S (playAnswers S T i))) (S (playAnswers S T i)) := by
      intro hall
      have hlens : ∀ x ∈ playAnswers S T k, x.length = G.inLen := by
        intro x hx
        obtain ⟨i, hi, rfl⟩ := exists_getD_of_mem hx
        have hik : i < k := by simpa using hi
        rw [playAnswers_getD S T hik]
        exact (hall i hik).1
      obtain ⟨i, hi, hne⟩ := hwin (playAnswers S T k) (playAnswers_length S T k) hlens
      rw [playAnswers_getD S T hi, playAnswers_take S T (Nat.le_of_lt hi)] at hne
      exact hne (hall i hi).2
    exact exists_lt_not_of_not_forall_lt k hnot
  · intro hbeat xs hlen hxs
    have hplay : ∀ i, i ≤ k → playAnswers S (fun pre _ => xs.getD pre.length []) i = xs.take i := by
      intro i
      induction i with
      | zero => intro _; rfl
      | succ i ih =>
          intro hi
          have hi' : i < xs.length := by rw [hlen]; exact hi
          rw [playAnswers, ih (Nat.le_of_succ_le hi), List.take_add_one,
            List.getElem?_eq_getElem hi']
          simp only [List.length_take, Nat.min_eq_left (Nat.le_of_lt hi'),
            List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi', Option.getD_some,
            Option.toList_some]
    obtain ⟨i, hi, hnr⟩ := hbeat (fun pre _ => xs.getD pre.length [])
    rw [hplay i (Nat.le_of_lt hi)] at hnr
    have htake : (xs.take i).length = i := by
      rw [List.length_take, hlen]; exact Nat.min_eq_left (Nat.le_of_lt hi)
    simp only [htake] at hnr
    refine ⟨i, hi, fun heq => hnr ⟨hxs _ ?_, heq⟩⟩
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by rw [hlen]; exact hi)]
    exact List.getElem_mem _

/-- **Winning Students solve the retraction search:** against any memoryless Teacher
`T : candidate ↦ answer` (a purported right inverse of `G`), a Student winning the `k`-round
game proposes within `k` rounds a candidate `y` that `T(y)` fails to refute, i.e. with
`G(T(y)) ≠ y` or `T(y)` of the wrong length. -/
theorem kptWins_beats_memoryless_teacher {G : MultiOutputCircuit} {k : Nat}
    {S : List Word → Word} (hwin : KPTWins G k S) (T : Word → Word) :
    ∃ i, i < k ∧
      ¬ Refutes G (T (S (playAnswers S (fun _ b => T b) i)))
        (S (playAnswers S (fun _ b => T b) i)) :=
  (kptWins_iff_beats_every_teacher G k S).mp hwin (fun _ b => T b)

/-- A sound and complete inverter (perfect Teacher) for `G`: on a candidate it returns a
preimage whenever one exists. -/
structure IsInverter (G : MultiOutputCircuit) (inv : Word → Option Word) : Prop where
  sound : ∀ b x, inv b = some x → x.length = G.inLen ∧ evalMulti G x = b
  complete : ∀ b, inv b = none → ∀ x : Word, x.length = G.inLen → evalMulti G x ≠ b

/-- Run the Student `S` against an inverter for at most `r` further rounds after the answers
`pre`, returning the first candidate for which the inverter finds no preimage. -/
def runWithInverter (S : List Word → Word) (inv : Word → Option Word) :
    Nat → List Word → Option Word
  | 0, _ => none
  | r + 1, pre =>
      match inv (S pre) with
      | none => some (S pre)
      | some x => runWithInverter S inv r (pre ++ [x])

/-- Any candidate returned by `runWithInverter` has no preimage. -/
theorem runWithInverter_some_non_image {G : MultiOutputCircuit} {S : List Word → Word}
    {inv : Word → Option Word} (hinv : IsInverter G inv) :
    ∀ (r : Nat) (pre : List Word) (b : Word), runWithInverter S inv r pre = some b →
      ∀ x : Word, x.length = G.inLen → evalMulti G x ≠ b
  | 0, _, _, h => nomatch h
  | r + 1, pre, b, h => by
      unfold runWithInverter at h
      cases hc : inv (S pre) with
      | none =>
          rw [hc] at h
          have hb : S pre = b := Option.some.inj h
          rw [← hb]
          exact hinv.complete _ hc
      | some x =>
          rw [hc] at h
          exact runWithInverter_some_non_image hinv r _ b h

/-- If `runWithInverter` returns nothing, the inverter's answers form a transcript refuting
every candidate of the Student. -/
theorem runWithInverter_none_transcript {G : MultiOutputCircuit} {S : List Word → Word}
    {inv : Word → Option Word} (hinv : IsInverter G inv) :
    ∀ (r : Nat) (pre : List Word), runWithInverter S inv r pre = none →
      ∃ ext : List Word, ext.length = r ∧ (∀ x ∈ ext, x.length = G.inLen) ∧
        ∀ i, i < r → evalMulti G (ext.getD i []) = S (pre ++ ext.take i)
  | 0, _, _ => ⟨[], rfl, (fun _ h => nomatch h), fun _ h => absurd h (Nat.not_lt_zero _)⟩
  | r + 1, pre, h => by
      unfold runWithInverter at h
      cases hc : inv (S pre) with
      | none => rw [hc] at h; exact nomatch h
      | some x =>
          rw [hc] at h
          obtain ⟨ext, hlen, hlens, href⟩ := runWithInverter_none_transcript hinv r _ h
          have hx := hinv.sound _ _ hc
          refine ⟨x :: ext, by rw [List.length_cons, hlen], ?_, ?_⟩
          · intro y hy
            rcases List.mem_cons.mp hy with rfl | hy'
            · exact hx.1
            · exact hlens y hy'
          · intro i hi
            cases i with
            | zero =>
                simp only [List.getD_cons_zero, List.take_zero, List.append_nil]
                exact hx.2
            | succ i =>
                have h1 := href i (Nat.lt_of_succ_lt_succ hi)
                simp only [List.getD_cons_succ, List.take_succ_cons]
                rw [h1, List.append_assoc]
                rfl

/-- **`kpt_student_extracts_non_image_with_inverter`:** a Student winning the `k`-round game,
run against any sound and complete inverter, outputs within `k` inverter queries a string with
no preimage under `G`. Any Student–Teacher solver thus extracts a non-image. -/
theorem kpt_student_extracts_non_image_with_inverter {G : MultiOutputCircuit} {k : Nat}
    {S : List Word → Word} {inv : Word → Option Word} (hwin : KPTWins G k S)
    (hinv : IsInverter G inv) :
    ∃ b : Word, runWithInverter S inv k [] = some b ∧
      ∀ x : Word, x.length = G.inLen → evalMulti G x ≠ b := by
  cases hrun : runWithInverter S inv k [] with
  | some b => exact ⟨b, rfl, runWithInverter_some_non_image hinv k [] b hrun⟩
  | none =>
      exfalso
      obtain ⟨ext, hlen, hlens, href⟩ := runWithInverter_none_transcript hinv k [] hrun
      obtain ⟨i, hi, hne⟩ := hwin ext hlen hlens
      apply hne
      rw [href i hi, List.nil_append]

/-! ### 3C. `PV₁(α)` witnessing of the dual weak pigeonhole principle

In the relativized setting of `PNP.PV1BoundedArithmetic`, an oracle family `α` supplies for each
length `n` a generator `f_n : {0,1}^n → {0,1}^{n+1}` together with a Teacher
`g_n : {0,1}^{n+1} → {0,1}^n`, and the open formula `pv1RwphpBody` states that the candidate
`y` is not refuted by the Teacher's answer: `f(g(y)) ≠ y`. A `PV₁(α)` function witnessing this
formula is a polynomial-time Student with oracle access to the generator and the Teacher. -/

section PV1Bridge

open PNP.ProbabilisticBoundedArithmeticAPX1 (BitWord RWPHPInstance RWPHPDecisionTree
  bitWordToTTWord ttWordToNat bitWordToTTWord_length ttWordToNat_lt_two_pow
  ttWordToNat_bitWordToTTWord)
open PNP.PV1BoundedArithmetic (OracleFamily PV1Func PV1Term PV1QFFormula PV1SeqProof PolyBound
  evalQF evalPV1 evalTerm consEnv pv1RwphpBody substOne evalQF_substOne evalPV1_termToFunc
  pv1_herbrand_witnessing bitLen onesWord bitLen_onesWord evalOracleF evalOracleG
  evalTerm_oracleFTerm evalTerm_oracleGTerm evalQF_inLargeDom_iff inLargeDom oracleFTerm
  oracleGTerm patchOracle patchOracle_self patchOracle_ne pv1ToRWPHPTree pv1_func_to_rwphp_tree
  queryPoly stepsPV1 stepPoly pv1_rel_poly_steps maxBitLen no_pv1_witness_for_rwphp
  pv1_unprovable_rwphp pv1_apc1_proves_rwphp PV1APC1Proof)

/-- **`PV₁(α)` Student–Teacher witness on a class of oracle families:** the unary `PV₁(α)`
function `w` outputs, on every admissible family and every length parameter `a`, a candidate
that the Teacher oracle fails to refute. -/
def PV1KPTWitness (Adm : OracleFamily → Prop) (w : PV1Func true 1) : Prop :=
  ∀ α : OracleFamily, Adm α → ∀ a : Nat,
    evalQF α (consEnv (evalPV1 α w (fun _ => a)) (fun _ => a)) pv1RwphpBody = true

/-- **Provability of the dual weak pigeonhole principle over a class of oracle families:**
`PV₁(α)` with binary-length induction proves `∃ y, f(g(y)) ≠ y` from some list of open
formulas that are true in every admissible family (a fragment of the true universal theory of
the class). -/
def PV1ProvesDWPHPOn (Adm : OracleFamily → Prop) : Prop :=
  ∃ Γ : List (PV1QFFormula true 1),
    (∀ α : OracleFamily, Adm α → ∀ ρ : Fin 1 → Nat, ∀ γ ∈ Γ, evalQF α ρ γ = true) ∧
      PV1SeqProof true Γ [] pv1RwphpBody

/-- **Pseudo-surjectivity in `PV₁`:** the dual weak pigeonhole principle of the oracle
generator is not provable in `PV₁(α)` from any true universal axioms of the class. -/
def PseudoSurjectiveInPV1 (Adm : OracleFamily → Prop) : Prop :=
  ¬ PV1ProvesDWPHPOn Adm

/-- Semantic reading of `pv1RwphpBody`: the candidate `y` lies in `{0,1}^{|a|+1}` and the
Teacher's answer `g(y)` is not a preimage of `y` under the generator. -/
theorem evalQF_pv1RwphpBody_iff (α : OracleFamily) (y a : Nat) :
    evalQF α (consEnv y (fun _ : Fin 1 => a)) pv1RwphpBody = true ↔
      y < 2 ^ (bitLen a + 1) ∧ evalOracleF α a (evalOracleG α a y) ≠ y := by
  have h0 : evalTerm α (consEnv y (fun _ : Fin 1 => a)) (.var 0 : PV1Term true 2) = y := rfl
  have h1 : evalTerm α (consEnv y (fun _ : Fin 1 => a)) (.var 1 : PV1Term true 2) = a := rfl
  have hdom := evalQF_inLargeDom_iff (b := true) α (consEnv y (fun _ : Fin 1 => a))
    (.var 0) (.var 1)
  rw [h0, h1] at hdom
  simp only [pv1RwphpBody, evalQF, Bool.and_eq_true, Bool.not_eq_true', evalTerm_oracleFTerm,
    evalTerm_oracleGTerm, h0, h1, decide_eq_false_iff_not]
  rw [hdom]

/-- **`pv1_kpt_witnesses_tau_iff_poly_non_image_oracle`:** a `PV₁(α)` function `w` is a
Student–Teacher witness on a class of oracle families iff it is a non-image oracle machine: on
every admissible family and parameter `a` it outputs `y ∈ {0,1}^{|a|+1}` with `f(g(y)) ≠ y`.
Every such `w` runs within a fixed polynomial number of steps in `|a|`. -/
theorem pv1_kpt_witnesses_tau_iff_poly_non_image_oracle (Adm : OracleFamily → Prop)
    (w : PV1Func true 1) :
    (PV1KPTWitness Adm w ↔
        ∀ α : OracleFamily, Adm α → ∀ a : Nat,
          evalPV1 α w (fun _ => a) < 2 ^ (bitLen a + 1) ∧
            evalOracleF α a (evalOracleG α a (evalPV1 α w (fun _ => a))) ≠
              evalPV1 α w (fun _ => a)) ∧
      ∃ p : PolyBound, ∀ (α : OracleFamily) (a : Nat),
        stepsPV1 α w (fun _ => a) ≤ p.eval (bitLen a) := by
  refine ⟨⟨fun h α hα a => (evalQF_pv1RwphpBody_iff α _ a).mp (h α hα a),
    fun h α hα a => (evalQF_pv1RwphpBody_iff α _ a).mpr (h α hα a)⟩, stepPoly w, fun α a => ?_⟩
  have h := pv1_rel_poly_steps α w (fun _ : Fin 1 => a)
  have hmax : maxBitLen (fun _ : Fin 1 => a) = bitLen a := by
    simp only [maxBitLen, Nat.max_zero]
  rwa [hmax] at h

/-- **Witnessing theorem for the dual weak pigeonhole principle:** `PV₁(α)` proves
`∃ y, f(g(y)) ≠ y` from true universal axioms of a class of oracle families iff some `PV₁(α)`
function is a Student–Teacher witness on that class. -/
theorem pv1_proves_dwphp_iff_kpt_witness (Adm : OracleFamily → Prop) :
    PV1ProvesDWPHPOn Adm ↔ ∃ w : PV1Func true 1, PV1KPTWitness Adm w := by
  constructor
  · rintro ⟨Γ, hΓ, π⟩
    obtain ⟨t, ht⟩ := pv1_herbrand_witnessing π
    refine ⟨t.toFunc, fun α hα a => ?_⟩
    rw [evalPV1_termToFunc]
    exact ht α (fun _ => a) (hΓ α hα _) (fun _ h => nomatch h)
  · rintro ⟨w, hw⟩
    let t : PV1Term true 1 := .app w (fun _ => .var 0)
    refine ⟨[pv1RwphpBody.subst (substOne t)], fun α hα ρ γ hγ => ?_,
      .exR t (.ax (φ := pv1RwphpBody.subst (substOne t)) List.mem_cons_self List.mem_cons_self)⟩
    obtain rfl := List.mem_singleton.mp hγ
    have hρ : ρ = fun _ => ρ 0 := funext fun i => by rw [Fin.fin_one_eq_zero i]
    have ht : evalTerm α ρ t = evalPV1 α w (fun _ => ρ 0) := rfl
    have key : consEnv (evalPV1 α w (fun _ => ρ 0)) ρ =
        consEnv (evalPV1 α w (fun _ => ρ 0)) (fun _ => ρ 0) := congrArg (consEnv _) hρ
    rw [evalQF_substOne, ht, key]
    exact hw α hα (ρ 0)

/-- **`pcGen_pseudo_surjective_in_pv1_iff_no_kpt_witness`:** over any class of oracle
generator–Teacher families, the generator is pseudo-surjective in `PV₁` (its dual weak
pigeonhole principle is unprovable from true universal axioms) iff no `PV₁(α)` Student wins the
Student–Teacher game on the class. -/
theorem pcGen_pseudo_surjective_in_pv1_iff_no_kpt_witness (Adm : OracleFamily → Prop) :
    PseudoSurjectiveInPV1 Adm ↔ ¬ ∃ w : PV1Func true 1, PV1KPTWitness Adm w :=
  not_congr (pv1_proves_dwphp_iff_kpt_witness Adm)

/-- **The generic oracle generator is pseudo-surjective in `PV₁`:** over the class of all
oracle families no `PV₁(α)` Student wins, by the exponential query lower bound for the
retraction weak pigeonhole principle. -/
theorem generic_generator_pseudo_surjective_in_pv1 : PseudoSurjectiveInPV1 (fun _ => True) :=
  (pcGen_pseudo_surjective_in_pv1_iff_no_kpt_witness _).mpr fun ⟨w, hw⟩ =>
    no_pv1_witness_for_rwphp w fun α a => hw α trivial a

/-- Patching a family with its own slice leaves it unchanged. -/
theorem patchOracle_self_eq (n : Nat) (α : OracleFamily) :
    patchOracle n α (α.inst n) = α := by
  have hinst : ∀ k, (patchOracle n α (α.inst n)).inst k = α.inst k := by
    intro k
    by_cases hk : k = n
    · subst hk
      exact patchOracle_self k α (α.inst k)
    · exact patchOracle_ne hk α (α.inst n)
  cases α with
  | mk inst =>
      have hfun : (patchOracle n ⟨inst⟩ (inst n)).inst = inst := funext hinst
      cases hp : patchOracle n ⟨inst⟩ (inst n) with
      | mk inst' =>
          rw [hp] at hfun
          exact congrArg OracleFamily.mk hfun

/-- On the length parameter `1^n`, the generator oracle reads slice `n` of the family. -/
theorem evalOracleF_onesWord_eq (α : OracleFamily) (n x : Nat) (hx : x < 2 ^ n) :
    evalOracleF α (onesWord n) x = ((α.inst n).f ⟨x, hx⟩).val := by
  have hgen : ∀ k : Nat, k = n →
      ((α.inst k).f ⟨x % 2 ^ k, Nat.mod_lt x (Nat.two_pow_pos k)⟩).val =
        ((α.inst n).f ⟨x, hx⟩).val := by
    intro k hk
    subst hk
    exact congrArg (fun u => ((α.inst k).f u).val) (Fin.ext (Nat.mod_eq_of_lt hx))
  exact hgen (bitLen (onesWord n)) (bitLen_onesWord n)

/-- On the length parameter `1^n`, the Teacher oracle reads slice `n` of the family. -/
theorem evalOracleG_onesWord_eq (α : OracleFamily) (n y : Nat) (hy : y < 2 ^ (n + 1)) :
    evalOracleG α (onesWord n) y = ((α.inst n).g ⟨y, hy⟩).val := by
  have hgen : ∀ k : Nat, k = n →
      ((α.inst k).g ⟨y % 2 ^ (k + 1), Nat.mod_lt y (Nat.two_pow_pos (k + 1))⟩).val =
        ((α.inst n).g ⟨y, hy⟩).val := by
    intro k hk
    subst hk
    exact congrArg (fun u => ((α.inst k).g u).val) (Fin.ext (Nat.mod_eq_of_lt hy))
  exact hgen (bitLen (onesWord n)) (bitLen_onesWord n)

/-- On the length parameter `1^n`, a `PV₁(α)` Student–Teacher witness outputs a candidate
`y ∈ {0,1}^{n+1}` that slice `n` of the Teacher fails to refute. -/
theorem pv1KPTWitness_slice {Adm : OracleFamily → Prop} {w : PV1Func true 1}
    (hw : PV1KPTWitness Adm w) {α : OracleFamily} (hα : Adm α) (n : Nat) :
    ∃ hy : evalPV1 α w (fun _ => onesWord n) < 2 ^ (n + 1),
      (α.inst n).f ((α.inst n).g ⟨evalPV1 α w (fun _ => onesWord n), hy⟩) ≠
        ⟨evalPV1 α w (fun _ => onesWord n), hy⟩ := by
  obtain ⟨hdom, hne⟩ := (evalQF_pv1RwphpBody_iff α _ (onesWord n)).mp (hw α hα (onesWord n))
  rw [bitLen_onesWord] at hdom
  refine ⟨hdom, fun heq => hne ?_⟩
  rw [evalOracleG_onesWord_eq α n _ hdom,
    evalOracleF_onesWord_eq α n _ ((α.inst n).g ⟨_, hdom⟩).isLt]
  exact congrArg Fin.val heq

/-- **`PV₁(α)` witnesses compile to polynomial-depth query trees:** for a Student–Teacher
witness `w` there is a polynomial `p` such that, for every admissible family `α` and length
`n`, the adaptive oracle query tree `pv1ToRWPHPTree n α w` has depth at most `p(n)` and outputs
on slice `n` a candidate that the Teacher fails to refute. -/
theorem pv1_kpt_witness_yields_poly_query_trees {Adm : OracleFamily → Prop}
    {w : PV1Func true 1} (hw : PV1KPTWitness Adm w) :
    ∃ p : PolyBound, ∀ (n : Nat) (α : OracleFamily), Adm α →
      (pv1ToRWPHPTree n α w).depth ≤ p.eval n ∧
        (α.inst n).f ((α.inst n).g ((pv1ToRWPHPTree n α w).run (α.inst n))) ≠
          (pv1ToRWPHPTree n α w).run (α.inst n) := by
  refine ⟨queryPoly w, fun n α hα => ?_⟩
  obtain ⟨hdepth, hrun⟩ := pv1_func_to_rwphp_tree n α w
  refine ⟨hdepth, ?_⟩
  obtain ⟨hy, hne⟩ := pv1KPTWitness_slice hw hα n
  have hval : ((pv1ToRWPHPTree n α w).run (α.inst n)).val =
      evalPV1 α w (fun _ => onesWord n) := by
    rw [hrun (α.inst n), patchOracle_self_eq, Nat.mod_eq_of_lt hy]
  have hfin : (pv1ToRWPHPTree n α w).run (α.inst n) =
      ⟨evalPV1 α w (fun _ => onesWord n), hy⟩ := Fin.ext hval
  rw [hfin]
  exact hne

/-- The generator `{0,1}^n → {0,1}^{n+1}` on numerically encoded words induced by a circuit with
`n + 1` outputs. -/
def circuitBitFn (G : MultiOutputCircuit) {n : Nat} (hout : G.outputs.length = n + 1) :
    BitWord n → BitWord (n + 1) :=
  fun x => ⟨ttWordToNat (evalMulti G (bitWordToTTWord n x)), by
    have h := ttWordToNat_lt_two_pow (evalMulti G (bitWordToTTWord n x))
    rwa [evalMulti_length, hout] at h⟩

/-- **Oracle families of a circuit generator:** the families whose generator slice at every
length `n` is computed by the circuit `g.circ n` (the Teacher slices are arbitrary). -/
def GenFamilies (g : PCGen) (hout : ∀ n, (g.circ n).outputs.length = n + 1)
    (α : OracleFamily) : Prop :=
  ∀ n, (α.inst n).f = circuitBitFn (g.circ n) (hout n)

/-- Every `n`-bit word is the bit encoding of a number below `2 ^ n`. -/
theorem exists_bitWord_of_word : ∀ (w : Word) (n : Nat), w.length = n →
    ∃ x : BitWord n, bitWordToTTWord n x = w
  | [], n, h => by
      subst h
      exact ⟨⟨0, Nat.one_pos⟩, rfl⟩
  | b :: w, n, h => by
      cases n with
      | zero => exact nomatch h
      | succ n =>
          obtain ⟨x, hx⟩ := exists_bitWord_of_word w n (Nat.succ.inj h)
          have hxlt : x.val < 2 ^ n := x.isLt
          have hlt : (if b then 1 else 0) + 2 * x.val < 2 ^ (n + 1) := by
            rw [Nat.pow_succ]
            cases b
            · simp only [Bool.false_eq_true, ↓reduceIte]; omega
            · simp only [↓reduceIte]; omega
          refine ⟨⟨(if b then 1 else 0) + 2 * x.val, hlt⟩, ?_⟩
          have hmod : decide (((if b then 1 else 0) + 2 * x.val) % 2 = 1) = b := by
            cases b
            · simp only [Bool.false_eq_true, ↓reduceIte]; exact decide_eq_false (by omega)
            · simp only [↓reduceIte]; exact decide_eq_true (by omega)
          have hdiv : ((if b then 1 else 0) + 2 * x.val) / 2 = x.val := by
            cases b
            · simp only [Bool.false_eq_true, ↓reduceIte]; omega
            · simp only [↓reduceIte]; omega
          have hfin : (⟨((if b then 1 else 0) + 2 * x.val) / 2, by rw [hdiv]; exact hxlt⟩ :
              BitWord n) = x := Fin.ext hdiv
          simp only [bitWordToTTWord, hmod, hfin, hx]

/-- **A `PV₁` Student with a perfect Teacher extracts a `τ`-tautology:** let `g` be a circuit
generator with `n ↦ n + 1` stretch, `w` a `PV₁(α)` Student–Teacher witness on the oracle
families of `g`, and `α` such a family whose Teacher returns a preimage whenever one exists.
Then for every `n` the Student's output on `1^n` encodes a string `b` outside the range of
`g_n`, i.e. `τ(g_n)_b` is a tautology. -/
theorem pv1_kpt_witness_extracts_tau_tautology (g : PCGen)
    (hin : ∀ n, (g.circ n).inLen = n) (hout : ∀ n, (g.circ n).outputs.length = n + 1)
    {w : PV1Func true 1} (hw : PV1KPTWitness (GenFamilies g hout) w) {α : OracleFamily}
    (hα : GenFamilies g hout α)
    (hperfect : ∀ (n : Nat) (y : BitWord (n + 1)),
      (∃ x, (α.inst n).f x = y) → (α.inst n).f ((α.inst n).g y) = y) (n : Nat) :
    ∃ hy : evalPV1 α w (fun _ => onesWord n) < 2 ^ (n + 1),
      FregeTautology (tauFormula (g.circ n)
        (bitWordToTTWord (n + 1) ⟨evalPV1 α w (fun _ => onesWord n), hy⟩)) := by
  obtain ⟨hy, hne⟩ := pv1KPTWitness_slice hw hα n
  refine ⟨hy, (tauFormula_tautology_iff_not_in_range _ ?_).mpr fun x hx hev => ?_⟩
  · rw [bitWordToTTWord_length, hout]
  · rw [hin n] at hx
    obtain ⟨xb, rfl⟩ := exists_bitWord_of_word x n hx
    apply hne
    apply hperfect n _ ⟨xb, ?_⟩
    rw [hα n]
    apply Fin.ext
    simp only [circuitBitFn, hev, ttWordToNat_bitWordToTTWord]

end PV1Bridge

/-! ## Section 4: Composition, Iteration, and Hardness Amplification

### 4A. Composition with an output projection preserves hardness

Composing a generator with the projection onto its first `m'` output bits yields a generator
whose `τ`-formulas are sub-CNFs of the original `τ`-formulas, so hardness is inherited by every
proof system in which refutations survive the addition of clauses. -/

/-- A proof system is monotone if a refutation of a CNF yields a refutation, of no larger
size, of every CNF containing all of its clauses. -/
def MonotoneSystem (P : CNFProofSystem) : Prop :=
  ∀ {N : Nat} (c₁ c₂ : CNF N), (∀ c ∈ c₁, c ∈ c₂) →
    ∀ π : P.Proof c₁, ∃ π' : P.Proof c₂, P.size π' ≤ P.size π

/-- Extended Frege is monotone: unused hypotheses can be added to a derivation for free. -/
theorem efSystem_monotone : MonotoneSystem efSystem := by
  intro N c₁ c₂ hsub π
  refine ⟨efDeriv_weaken (fun φ hφ => ?_) π, Nat.le_refl _⟩
  obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hφ
  exact List.mem_map.mpr ⟨c, hsub c hc, rfl⟩

/-- Composition of a circuit map with the projection onto its first `m'` output bits. -/
def truncCircuit (G : MultiOutputCircuit) (m' : Nat) : MultiOutputCircuit :=
  { G with outputs := G.outputs.take m' }

/-- The truncated circuit outputs the first `m'` bits of the original output. -/
theorem evalMulti_truncCircuit (G : MultiOutputCircuit) (m' : Nat) (x : Word) :
    evalMulti (truncCircuit G m') x = (evalMulti G x).take m' := by
  simp only [evalMulti, truncCircuit, List.map_take]

/-- The output-equality clauses of a constant candidate on a prefix of the outputs are among
those of any constant candidate agreeing on that prefix. -/
theorem outClauses_const_take_subset (N : Nat) (G : MultiOutputCircuit) (m' : Nat)
    (b b' : Word) (i : Nat) :
    ∀ (os : List Nat) (t j : Nat), (∀ q, q < t → lookup b' (j + q) = lookup b (j + q)) →
      ∀ c ∈ outClauses N (truncCircuit G m') (constStudent b') i j (os.take t),
        c ∈ outClauses N G (constStudent b) i j os
  | [], t, j, _, c, hc => by
      rw [List.take_nil] at hc
      exact absurd hc List.not_mem_nil
  | o :: os, 0, j, _, c, hc => by
      rw [List.take_zero] at hc
      exact absurd hc List.not_mem_nil
  | o :: os, t + 1, j, hag, c, hc => by
      have h0 : lookup b' j = lookup b j := by
        have h := hag 0 (Nat.succ_pos t)
        rwa [Nat.add_zero] at h
      have hrest : ∀ q, q < t → lookup b' (j + 1 + q) = lookup b (j + 1 + q) := by
        intro q hq
        have h := hag (q + 1) (Nat.succ_lt_succ hq)
        have harith : j + (q + 1) = j + 1 + q := by omega
        rwa [harith] at h
      have ih := outClauses_const_take_subset N G m' b b' i os t (j + 1) hrest
      have hunfold : outClauses N (truncCircuit G m') (constStudent b') i j (o :: os.take t) =
          termsToClauses [refTerm N (genIdx G (constStudent b) i) G.gates.length o false,
              TseitinTerm.const (lookup b' j == true)] ++
            (termsToClauses [refTerm N (genIdx G (constStudent b) i) G.gates.length o true,
                TseitinTerm.const (lookup b' j == false)] ++
              outClauses N (truncCircuit G m') (constStudent b') i (j + 1) (os.take t)) := rfl
      have hunfold' : outClauses N G (constStudent b) i j (o :: os) =
          termsToClauses [refTerm N (genIdx G (constStudent b) i) G.gates.length o false,
              TseitinTerm.const (lookup b j == true)] ++
            (termsToClauses [refTerm N (genIdx G (constStudent b) i) G.gates.length o true,
                TseitinTerm.const (lookup b j == false)] ++
              outClauses N G (constStudent b) i (j + 1) os) := rfl
      rw [List.take_succ_cons, hunfold, h0] at hc
      rw [hunfold']
      rcases List.mem_append.mp hc with h | h
      · exact List.mem_append_left _ h
      · rcases List.mem_append.mp h with h | h
        · exact List.mem_append_right _ (List.mem_append_left _ h)
        · exact List.mem_append_right _ (List.mem_append_right _ (ih c h))

/-- **`τ`-formulas of a projected generator are sub-CNFs:** if `b'` agrees with `b` on the
first `m'` bits, every clause of `τ(π ∘ G)_{b'}` is a clause of `τ(G)_b`. -/
theorem tauCNF_trunc_subset (G : MultiOutputCircuit) (m' : Nat) (b b' : Word)
    (hag : ∀ q, q < m' → lookup b' q = lookup b q) :
    ∀ c ∈ tauCNF (truncCircuit G m') b', c ∈ tauCNF G b := by
  intro c hc
  have hsplit : tauCNF (truncCircuit G m') b' =
      gatesCNF (G.inLen + G.gates.length)
          (genInIdx (G.inLen + G.gates.length) G (constStudent b) 0)
          (genIdx G (constStudent b) 0) 0 G.gates ++
        outClauses (G.inLen + G.gates.length) (truncCircuit G m') (constStudent b') 0 0
          (G.outputs.take m') := rfl
  have hsplit' : tauCNF G b =
      gatesCNF (G.inLen + G.gates.length)
          (genInIdx (G.inLen + G.gates.length) G (constStudent b) 0)
          (genIdx G (constStudent b) 0) 0 G.gates ++
        outClauses (G.inLen + G.gates.length) G (constStudent b) 0 0 G.outputs := rfl
  rw [hsplit] at hc
  rw [hsplit']
  rcases List.mem_append.mp hc with h | h
  · exact List.mem_append_left _ h
  · exact List.mem_append_right _
      (outClauses_const_take_subset _ G m' b b' 0 G.outputs m' 0
        (fun q hq => by rw [Nat.zero_add]; exact hag q hq) c h)

/-- **The projected generator family:** keep the first `m' n` output bits of `g.circ n`, where
`inLen < m' n ≤ outLen`. -/
def truncGen (g : PCGen) (m' : Nat → Nat) (h1 : ∀ n, (g.circ n).inLen < m' n)
    (h2 : ∀ n, m' n ≤ (g.circ n).outputs.length) : PCGen where
  circ := fun n => truncCircuit (g.circ n) (m' n)
  stretch := fun n => by
    show (g.circ n).inLen < ((g.circ n).outputs.take (m' n)).length
    rw [List.length_take, Nat.min_eq_left (h2 n)]
    exact h1 n

/-- **`pcGen_compose_preserves_hardness`:** for a monotone proof system `P`, composing a
generator that is hard for `P` with the projection onto a prefix of its output bits (still
longer than the seed) yields a generator that is hard for `P`. -/
theorem pcGen_compose_preserves_hardness {P : CNFProofSystem} (hmono : MonotoneSystem P)
    (g : PCGen) (m' : Nat → Nat) (h1 : ∀ n, (g.circ n).inLen < m' n)
    (h2 : ∀ n, m' n ≤ (g.circ n).outputs.length) (h : HardFor P g) :
    HardFor P (truncGen g m' h1 h2) := by
  intro c d
  obtain ⟨n₀, hn₀⟩ := h c d
  refine ⟨n₀, fun n hn b' hb' π' => ?_⟩
  have hb'len : b'.length = m' n := by
    have hl := hb'.1
    change b'.length = ((g.circ n).outputs.take (m' n)).length at hl
    rwa [List.length_take, Nat.min_eq_left (h2 n)] at hl
  let b : Word := b' ++ List.replicate ((g.circ n).outputs.length - m' n) false
  have hblen : b.length = (g.circ n).outputs.length := by
    simp only [b, List.length_append, List.length_replicate, hb'len]
    have := h2 n
    omega
  have htake : b.take (m' n) = b' := by
    simp only [b]
    rw [← hb'len, List.take_left']
    rfl
  have hb : IsAvoidSolution (g.circ n) b := by
    refine ⟨hblen, fun x hx hev => hb'.2 x hx ?_⟩
    show evalMulti (truncCircuit (g.circ n) (m' n)) x = b'
    rw [evalMulti_truncCircuit, hev, htake]
  have hag : ∀ q, q < m' n → lookup b' q = lookup b q := by
    intro q hq
    simp only [b]
    exact (lookup_append_left_lt (by rw [hb'len]; exact hq)).symm
  obtain ⟨π, hπ⟩ := hmono (tauCNF (truncCircuit (g.circ n) (m' n)) b') (tauCNF (g.circ n) b)
    (tauCNF_trunc_subset (g.circ n) (m' n) b b' hag) π'
  have hsize : (truncGen g m' h1 h2).tauSize n ≤ g.tauSize n := by
    show (g.circ n).inLen + (g.circ n).gates.length + ((g.circ n).outputs.take (m' n)).length ≤
      (g.circ n).inLen + (g.circ n).gates.length + (g.circ n).outputs.length
    rw [List.length_take, Nat.min_eq_left (h2 n)]
    exact Nat.add_le_add_left (h2 n) _
  calc c * ((truncGen g m' h1 h2).tauSize n + 1) ^ d
      ≤ c * (g.tauSize n + 1) ^ d :=
        Nat.mul_le_mul_left c (Nat.pow_le_pow_left (Nat.succ_le_succ hsize) d)
    _ < P.size π := hn₀ n hn b hb π
    _ ≤ P.size π' := hπ

/-- Extended Frege instance: a generator hard for `EF` remains hard for `EF` after projection
onto any prefix of its output bits that is longer than the seed. -/
theorem ef_truncation_preserves_hardness (g : PCGen) (m' : Nat → Nat)
    (h1 : ∀ n, (g.circ n).inLen < m' n) (h2 : ∀ n, m' n ≤ (g.circ n).outputs.length)
    (h : HardFor efSystem g) : HardFor efSystem (truncGen g m' h1 h2) :=
  pcGen_compose_preserves_hardness efSystem_monotone g m' h1 h2 h

/-! ### 4B. Iterating a generator and the Student–Teacher game

For a generator `G : {0,1}^n → {0,1}^{e+n}`, the `k`-fold iterate keeps `e` output bits per
application and feeds the remaining `n` bits back as the next seed, stretching `n` bits to
`k * e + n` bits. A string `b` lies outside the range of the iterate exactly when the
"projection Student" for `b` wins the `k`-round game for `G`; consequently iterated hardness of
`G` yields hardness of the formulas expressing non-membership in the range of every iterate. -/

/-- The `k`-fold iterate of `G` with per-round stretch `e`: the output is `c₁ ++ ⋯ ++ c_k ++ z`
with `c_j` the `e` bits kept in round `j` and `z` the final `n`-bit state. -/
def iterMap (G : MultiOutputCircuit) (e : Nat) : Nat → Word → Word
  | 0, x => x
  | k + 1, x =>
      (iterMap G e k x).take (k * e) ++ evalMulti G ((iterMap G e k x).drop (k * e))

/-- The `k`-fold iterate maps `n` bits to `k * e + n` bits. -/
theorem iterMap_length (G : MultiOutputCircuit) (e n : Nat) (hout : G.outputs.length = e + n) :
    ∀ (k : Nat) (x : Word), x.length = n → (iterMap G e k x).length = k * e + n
  | 0, x, hx => by rw [iterMap, hx, Nat.zero_mul, Nat.zero_add]
  | k + 1, x, hx => by
      have ih := iterMap_length G e n hout k x hx
      rw [iterMap, List.length_append, List.length_take, ih, evalMulti_length, hout,
        Nat.add_one_mul]
      omega

/-- Last element of a list of words, with default `d` for the empty list. -/
def lastOr (d : Word) : List Word → Word
  | [] => d
  | x :: xs => lastOr x xs

/-- The last element of a list of `n`-bit words (or an `n`-bit default) has `n` bits. -/
theorem lastOr_length {n : Nat} : ∀ (pre : List Word) (d : Word), d.length = n →
    (∀ x ∈ pre, x.length = n) → (lastOr d pre).length = n
  | [], _, hd, _ => hd
  | x :: xs, _, _, h =>
      lastOr_length xs x (h x List.mem_cons_self) (fun y hy => h y (List.mem_cons_of_mem x hy))

/-- On a non-empty list, `lastOr` returns the entry at the last position. -/
theorem lastOr_eq_getD : ∀ (pre : List Word) (d : Word), pre ≠ [] →
    lastOr d pre = pre.getD (pre.length - 1) []
  | [], _, h => absurd rfl h
  | [x], _, _ => rfl
  | x :: y :: ys, _, _ => by
      have ih := lastOr_eq_getD (y :: ys) x (List.cons_ne_nil y ys)
      rw [lastOr, ih]
      simp only [List.length_cons, Nat.add_sub_cancel, List.getD_cons_succ]

/-- **The projection strategy for a target `b` of the `k`-fold iterate:** after the answers
`pre` (so in round `i = pre.length`), propose the block `c_{k-i}` of `b` followed by the
previous answer (or by the final state `z` of `b` in round `0`). -/
def iterStrategy (e : Nat) (b : Word) (k : Nat) (pre : List Word) : Word :=
  (b.drop ((k - 1 - pre.length) * e)).take e ++ lastOr (b.drop (k * e)) pre

/-- In round `0` the projection strategy proposes the last `e + n` bits of the target. -/
theorem iterStrategy_nil (e : Nat) (b : Word) (k : Nat) :
    iterStrategy e b (k + 1) [] = b.drop (k * e) := by
  have h1 : b.drop ((k + 1) * e) = (b.drop (k * e)).drop e := by
    rw [List.drop_drop, Nat.add_one_mul]
  simp only [iterStrategy, List.length_nil, Nat.add_sub_cancel, Nat.sub_zero, lastOr]
  rw [h1, List.take_append_drop]

/-- A window of a list that lies inside its first `N` entries is a window of that prefix. -/
theorem take_drop_take_window : ∀ (a : Nat) (u : Word) (N e : Nat), a + e ≤ N →
    ((u.take N).drop a).take e = (u.drop a).take e
  | 0, u, N, e, h => by
      rw [List.drop_zero, List.drop_zero, List.take_take, Nat.min_eq_left (by omega)]
  | a + 1, [], N, e, _ => by simp only [List.take_nil, List.drop_nil]
  | a + 1, x :: xs, 0, e, h => by omega
  | a + 1, x :: xs, N + 1, e, h => by
      rw [List.take_succ_cons, List.drop_succ_cons, List.drop_succ_cons]
      exact take_drop_take_window a xs N e (by omega)

/-- Two lists agreeing on their first `N` entries agree on every window inside that prefix. -/
theorem drop_take_window {l l' : Word} {a e N : Nat} (h : l.take N = l'.take N)
    (hae : a + e ≤ N) : (l.drop a).take e = (l'.drop a).take e := by
  rw [← take_drop_take_window a l N e hae, ← take_drop_take_window a l' N e hae, h]

/-- **Peeling one round:** the `(k+1)`-round projection strategy for `b` after a first answer
`y` coincides with the `k`-round projection strategy for the target `b'` that agrees with `b`
on the first `k * e` bits and ends with `y`. -/
theorem iterStrategy_cons (e : Nat) (b b' y : Word) (k : Nat) (pre : List Word)
    (hpre : pre.length < k) (htake : b.take (k * e) = b'.take (k * e))
    (hdrop : b'.drop (k * e) = y) :
    iterStrategy e b (k + 1) (y :: pre) = iterStrategy e b' k pre := by
  have hidx : k + 1 - 1 - (pre.length + 1) = k - 1 - pre.length := by omega
  have hwin : (k - 1 - pre.length) * e + e ≤ k * e := by
    have h1 : (k - 1 - pre.length) * e + e = (k - 1 - pre.length + 1) * e :=
      (Nat.add_one_mul _ _).symm
    rw [h1]
    exact Nat.mul_le_mul_right e (by omega)
  simp only [iterStrategy, List.length_cons, hidx, lastOr]
  rw [drop_take_window htake hwin, hdrop]

/-- `xs` is a transcript of `k` Teacher answers refuting every candidate of the strategy `S`. -/
def RefutingTranscript (G : MultiOutputCircuit) (k : Nat) (S : List Word → Word)
    (xs : List Word) : Prop :=
  xs.length = k ∧ (∀ x ∈ xs, x.length = G.inLen) ∧
    ∀ i, i < k → evalMulti G (xs.getD i []) = S (xs.take i)

/-- The Student wins iff no transcript refutes all of its candidates. -/
theorem kptWins_iff_no_refuting_transcript (G : MultiOutputCircuit) (k : Nat)
    (S : List Word → Word) : KPTWins G k S ↔ ¬ ∃ xs, RefutingTranscript G k S xs := by
  constructor
  · rintro hwin ⟨xs, hlen, hlens, href⟩
    obtain ⟨i, hi, hne⟩ := hwin xs hlen hlens
    exact hne (href i hi)
  · intro hno xs hlen hlens
    exact exists_lt_not_of_not_forall_lt k fun hall => hno ⟨xs, hlen, hlens, hall⟩

/-- Winning only depends on the strategy on prefixes of fewer than `k` well-formed answers. -/
theorem kptWins_congr {G : MultiOutputCircuit} {k : Nat} {S S' : List Word → Word}
    (h : ∀ pre : List Word, pre.length < k → (∀ x ∈ pre, x.length = G.inLen) → S pre = S' pre)
    (hwin : KPTWins G k S) : KPTWins G k S' := by
  intro xs hlen hlens
  obtain ⟨i, hi, hne⟩ := hwin xs hlen hlens
  refine ⟨i, hi, ?_⟩
  rw [← h (xs.take i) (by rw [List.length_take, hlen]; omega)
    (fun x hx => hlens x (List.mem_of_mem_take hx))]
  exact hne

/-- **Range of the iterate versus refuting transcripts:** a string `b` of length `k * e + n` is
in the range of the `k`-fold iterate of `G` iff some transcript of `k` Teacher answers refutes
every candidate of the projection strategy for `b`. -/
theorem iterMap_image_iff_refuting_transcript (G : MultiOutputCircuit) (e n : Nat)
    (hin : G.inLen = n) (hout : G.outputs.length = e + n) :
    ∀ (k : Nat) (b : Word), b.length = k * e + n →
      ((∃ x : Word, x.length = n ∧ iterMap G e k x = b) ↔
        ∃ xs, RefutingTranscript G k (iterStrategy e b k) xs)
  | 0, b, hb => by
      constructor
      · intro _
        exact ⟨[], rfl, (fun _ h => nomatch h), fun _ h => absurd h (Nat.not_lt_zero _)⟩
      · intro _
        exact ⟨b, by rw [hb, Nat.zero_mul, Nat.zero_add], rfl⟩
  | k + 1, b, hb => by
      have hble : k * e ≤ b.length := by rw [hb, Nat.add_one_mul]; omega
      have hbtake : (b.take (k * e)).length = k * e := by
        rw [List.length_take, Nat.min_eq_left hble]
      constructor
      · rintro ⟨x, hx, hxb⟩
        have hw := iterMap_length G e n hout k x hx
        have hwtake : ((iterMap G e k x).take (k * e)).length = k * e := by
          rw [List.length_take, hw]; omega
        have hy : ((iterMap G e k x).drop (k * e)).length = n := by
          rw [List.length_drop, hw]; omega
        rw [iterMap] at hxb
        obtain ⟨xs', hlen', hlens', href'⟩ :=
          (iterMap_image_iff_refuting_transcript G e n hin hout k (iterMap G e k x) hw).mp
            ⟨x, hx, rfl⟩
        have hbdrop : b.drop (k * e) = evalMulti G ((iterMap G e k x).drop (k * e)) := by
          rw [← hxb, List.drop_left' hwtake]
        have hbtk : b.take (k * e) = (iterMap G e k x).take (k * e) := by
          rw [← hxb, List.take_left' hwtake]
        refine ⟨(iterMap G e k x).drop (k * e) :: xs', by rw [List.length_cons, hlen'], ?_, ?_⟩
        · intro z hz
          rcases List.mem_cons.mp hz with rfl | hz'
          · rw [hin]; exact hy
          · exact hlens' z hz'
        · intro i hi
          cases i with
          | zero =>
              simp only [List.getD_cons_zero, List.take_zero]
              rw [iterStrategy_nil, hbdrop]
          | succ i =>
              have hik : i < k := Nat.lt_of_succ_lt_succ hi
              simp only [List.getD_cons_succ, List.take_succ_cons]
              rw [href' i hik, iterStrategy_cons e b (iterMap G e k x) _ k (xs'.take i)
                (by rw [List.length_take, hlen']; omega) hbtk rfl]
      · rintro ⟨xs, hlen, hlens, href⟩
        match xs, hlen, hlens, href with
        | y :: xs', hlen, hlens, href =>
            have hlen' : xs'.length = k := Nat.succ.inj hlen
            have hy : y.length = n := by
              rw [← hin]; exact hlens y List.mem_cons_self
            have h0 : evalMulti G y = b.drop (k * e) := by
              have h := href 0 (Nat.succ_pos k)
              simp only [List.getD_cons_zero, List.take_zero] at h
              rw [h, iterStrategy_nil]
            have hwlen : (b.take (k * e) ++ y).length = k * e + n := by
              rw [List.length_append, hbtake, hy]
            have href' : RefutingTranscript G k (iterStrategy e (b.take (k * e) ++ y) k) xs' := by
              refine ⟨hlen', fun z hz => hlens z (List.mem_cons_of_mem y hz), fun i hi => ?_⟩
              have h := href (i + 1) (Nat.succ_lt_succ hi)
              simp only [List.getD_cons_succ, List.take_succ_cons] at h
              rw [h, iterStrategy_cons e b (b.take (k * e) ++ y) y k (xs'.take i)
                (by rw [List.length_take, hlen']; omega)
                (by rw [List.take_left' hbtake]) (List.drop_left' hbtake)]
            obtain ⟨x, hx, hxw⟩ :=
              (iterMap_image_iff_refuting_transcript G e n hin hout k _ hwlen).mpr ⟨xs', href'⟩
            refine ⟨x, hx, ?_⟩
            rw [iterMap, hxw, List.take_left' hbtake, List.drop_left' hbtake, h0,
              List.take_append_drop]

/-- **`iterMap_non_image_iff_kptWins`:** a string `b` of length `k * e + n` lies outside the
range of the `k`-fold iterate of `G` iff the projection strategy for `b` wins the `k`-round
Student–Teacher game for `G`. -/
theorem iterMap_non_image_iff_kptWins (G : MultiOutputCircuit) (e n : Nat) (hin : G.inLen = n)
    (hout : G.outputs.length = e + n) (k : Nat) {b : Word} (hb : b.length = k * e + n) :
    (∀ x : Word, x.length = n → iterMap G e k x ≠ b) ↔ KPTWins G k (iterStrategy e b k) := by
  rw [kptWins_iff_no_refuting_transcript,
    ← iterMap_image_iff_refuting_transcript G e n hin hout k b hb]
  exact ⟨fun h ⟨x, hx, hxb⟩ => h x hx hxb, fun h x hx hxb => h ⟨x, hx, hxb⟩⟩

/-- Strict monotonicity of powers of two. -/
theorem two_pow_lt_two_pow {a b : Nat} (h : a < b) : 2 ^ a < 2 ^ b := by
  have hle : 2 ^ (a + 1) ≤ 2 ^ b := Nat.pow_le_pow_right (by decide) h
  have hpos : 0 < 2 ^ a := Nat.pow_pos (by decide)
  rw [Nat.pow_succ] at hle
  omega

/-- Every iterate with positive total stretch misses some string, by counting. -/
theorem iterMap_exists_non_image (G : MultiOutputCircuit) (e n k : Nat) (hpos : 0 < k * e) :
    ∃ b : Word, b.length = k * e + n ∧ ∀ x : Word, x.length = n → iterMap G e k x ≠ b := by
  have hlt : ((wordsOfLen n).map (iterMap G e k)).length < (wordsOfLen (k * e + n)).length := by
    rw [List.length_map, PNP.ConstructiveKarpLipton.wordsOfLen_length,
      PNP.ConstructiveKarpLipton.wordsOfLen_length]
    exact two_pow_lt_two_pow (by omega)
  obtain ⟨b, hb, hnot⟩ := PNP.ConstructiveKarpLipton.exists_not_mem_of_nodup_length_lt
    (PNP.ConstructiveKarpLipton.wordsOfLen_nodup (k * e + n)) hlt
  refine ⟨b, (PNP.ConstructiveKarpLipton.mem_wordsOfLen_iff _ b).mp hb, fun x hx hxb => ?_⟩
  exact hnot (List.mem_map.mpr
    ⟨x, (PNP.ConstructiveKarpLipton.mem_wordsOfLen_iff n x).mpr hx, hxb⟩)

/-! ### 4C. The projection Student as a circuit, and hardness of iterates -/

/-- Reading inside a prefix does not depend on the cut. -/
theorem lookup_take_of_lt {l : Word} {t j : Nat} (h : j < t) :
    lookup (l.take t) j = lookup l j := by
  simp only [lookup, List.getElem?_take, h, ↓reduceIte]

/-- Reading a suffix is reading the list at a shifted position. -/
theorem lookup_drop (l : Word) (a j : Nat) : lookup (l.drop a) j = lookup l (a + j) := by
  simp only [lookup, List.getElem?_drop]

/-- Two words of equal length with equal bits at all positions are equal. -/
theorem word_ext_lookup {u v : Word} (hlen : u.length = v.length)
    (h : ∀ j, j < u.length → lookup u j = lookup v j) : u = v := by
  refine List.ext_getElem hlen fun j h1 h2 => ?_
  rw [← lookup_eq_getElem h1, ← lookup_eq_getElem h2]
  exact h j h1

/-- Bit `j` of a Student candidate is the value of the wire `move i j`. -/
theorem lookup_candidate (St : Student) (m i : Nat) (xw : Word) {j : Nat} (hj : j < m) :
    lookup (St.candidate m i xw) j = St.wireVal xw (St.move i j) := by
  rw [lookup_eq_getElem (by rw [Student.candidate_length]; exact hj)]
  simp only [Student.candidate, List.getElem_map, List.getElem_range]

/-- **The projection Student:** a gate-free circuit Student whose round-`i` candidate consists
of `e` constant bits of the target `b` followed by the `n` bits of the previous Teacher answer
(or, in round `0`, by the last `n` bits of `b`). -/
def iterStudent (n e : Nat) (b : Word) (k : Nat) : Student where
  gates := []
  move := fun i j =>
    if j < e then .const (lookup b ((k - 1 - i) * e + j))
    else if i = 0 then .const (lookup b (k * e + (j - e)))
    else .answer ((i - 1) * n + (j - e))

/-- On fewer than `k` well-formed answers, the projection Student computes the projection
strategy. -/
theorem iterStudent_strategy (n e : Nat) (b : Word) (k : Nat) (hb : b.length = k * e + n)
    (pre : List Word) (hpre : pre.length < k) (hlens : ∀ x ∈ pre, x.length = n) :
    (iterStudent n e b k).strategy n (e + n) pre = iterStrategy e b k pre := by
  have hwin : (k - 1 - pre.length) * e + e ≤ k * e := by
    have h1 : (k - 1 - pre.length) * e + e = (k - 1 - pre.length + 1) * e :=
      (Nat.add_one_mul _ _).symm
    rw [h1]
    exact Nat.mul_le_mul_right e (by omega)
  have hA : ((b.drop ((k - 1 - pre.length) * e)).take e).length = e := by
    rw [List.length_take, List.length_drop, hb]; omega
  have hL : (lastOr (b.drop (k * e)) pre).length = n :=
    lastOr_length pre _ (by rw [List.length_drop, hb]; omega) hlens
  refine word_ext_lookup ?_ fun j hj => ?_
  · rw [Student.strategy, Student.candidate_length, iterStrategy, List.length_append, hA, hL]
  · have hj' : j < e + n := by rwa [Student.strategy, Student.candidate_length] at hj
    rw [Student.strategy, lookup_candidate _ _ _ _ hj', iterStrategy]
    by_cases hje : j < e
    · have hmove : (iterStudent n e b k).move pre.length j =
          .const (lookup b ((k - 1 - pre.length) * e + j)) := by
        simp only [iterStudent, hje, ↓reduceIte]
      rw [hmove, lookup_append_left_lt (by rw [hA]; exact hje), lookup_take_of_lt hje,
        lookup_drop]
      rfl
    · have hr : j - e < n := by omega
      have hR : lookup ((b.drop ((k - 1 - pre.length) * e)).take e ++
          lastOr (b.drop (k * e)) pre) j = lookup (lastOr (b.drop (k * e)) pre) (j - e) := by
        have h := lookup_append_right_add ((b.drop ((k - 1 - pre.length) * e)).take e)
          (lastOr (b.drop (k * e)) pre) (j - e)
        rw [hA] at h
        have hje' : e + (j - e) = j := by omega
        rwa [hje'] at h
      rw [hR]
      by_cases hp : pre.length = 0
      · have hnil : pre = [] := List.length_eq_zero_iff.mp hp
        subst hnil
        have hmove : (iterStudent n e b k).move 0 j = .const (lookup b (k * e + (j - e))) := by
          simp only [iterStudent, hje, ↓reduceIte]
        rw [List.length_nil, hmove, lastOr, lookup_drop]
        rfl
      · have hne : pre ≠ [] := fun h => hp (by rw [h]; rfl)
        have hmove : (iterStudent n e b k).move pre.length j =
            .answer ((pre.length - 1) * n + (j - e)) := by
          simp only [iterStudent, hje, hp, ↓reduceIte]
        have hlt : (pre.length - 1) * n + (j - e) < pre.length * n :=
          block_lt (by omega) hr
        rw [hmove, lastOr_eq_getD pre _ hne]
        show lookup (transcriptWord n pre) ((pre.length - 1) * n + (j - e)) = _
        rw [lookup_transcriptWord, block_div hr, block_mod hr]
        simp only [hlt, decide_true, Bool.true_and]

/-- **The projection Student wins iff the target is outside the range of the iterate.** -/
theorem iterStudent_wins_iff (G : MultiOutputCircuit) (e n : Nat) (hin : G.inLen = n)
    (hout : G.outputs.length = e + n) (k : Nat) {b : Word} (hb : b.length = k * e + n) :
    KPTWins G k ((iterStudent n e b k).strategy G.inLen G.outputs.length) ↔
      ∀ x : Word, x.length = n → iterMap G e k x ≠ b := by
  rw [iterMap_non_image_iff_kptWins G e n hin hout k hb, hin, hout]
  constructor
  · exact kptWins_congr fun pre hpre hlens =>
      iterStudent_strategy n e b k hb pre hpre (fun x hx => by rw [← hin]; exact hlens x hx)
  · exact kptWins_congr fun pre hpre hlens =>
      (iterStudent_strategy n e b k hb pre hpre
        (fun x hx => by rw [← hin]; exact hlens x hx)).symm

/-- **The `τ`-formula of the `k`-fold iterate in game form:** the game formula of the projection
Student for `b`, asserting the existence of intermediate states `x₀, …, x_{k-1}` linking the
blocks of `b` through `k` applications of `G`. -/
def iterTauCNF (G : MultiOutputCircuit) (e : Nat) (b : Word) (k : Nat) :
    CNF (k * blockWidth G (iterStudent G.inLen e b k)) :=
  gameCNF (k * blockWidth G (iterStudent G.inLen e b k)) G (iterStudent G.inLen e b k) k

/-- `iterTauCNF` is unsatisfiable iff `b` lies outside the range of the `k`-fold iterate. -/
theorem iterTauCNF_unsat_iff (G : MultiOutputCircuit) (e : Nat)
    (hout : G.outputs.length = e + G.inLen) (k : Nat) {b : Word}
    (hb : b.length = k * e + G.inLen) :
    (iterTauCNF G e b k).Unsatisfiable ↔
      ∀ x : Word, x.length = G.inLen → iterMap G e k x ≠ b :=
  (gameCNF_unsat_iff_kptWins G _ rfl).trans (iterStudent_wins_iff G e G.inLen rfl hout k hb)

/-- **`iterated_generator_hardness_amplification`:** if `g` with stretch `n ↦ e + n` is
iteratively hard for `P`, then for every constant `k` the game-form formulas `iterTauCNF`
(with explicit variables for the intermediate seeds) stating that a string of length
`k * e + n` lies outside the range of the `k`-fold iterate of `g_n` have no polynomial-size
`P`-refutations: iterated hardness amplifies the stretch from `e` to `k * e`. -/
theorem iterated_generator_hardness_amplification {P : CNFProofSystem} {g : PCGen}
    (e : Nat → Nat) (hout : ∀ n, (g.circ n).outputs.length = e n + (g.circ n).inLen)
    (h : IterHardFor P g) (k : Nat) :
    ∀ c d : Nat, ∃ n₀ : Nat, ∀ n, n₀ ≤ n → ∀ b : Word,
      b.length = k * e n + (g.circ n).inLen →
      (∀ x : Word, x.length = (g.circ n).inLen → iterMap (g.circ n) (e n) k x ≠ b) →
      ∀ π : P.Proof (iterTauCNF (g.circ n) (e n) b k),
        c * (g.tauSize n + 1) ^ d < P.size π := by
  intro c d
  obtain ⟨n₀, hn₀⟩ := h k c d
  refine ⟨n₀, fun n hn b hb hnon π => ?_⟩
  exact hn₀ n hn (iterStudent (g.circ n).inLen (e n) b k) _ rfl (Nat.zero_le _)
    ((iterStudent_wins_iff (g.circ n) (e n) _ rfl (hout n) k hb).mpr hnon) π

/-- **`iterated_nw_stretch_bounds`:** iterating the Nisan–Wigderson circuit `d ↦ m` (with
`d < m`) for `k` rounds maps `d` seed bits to `k * (m - d) + d` output bits, which exceeds `d`
as soon as `k ≥ 1`, and then misses some string of that length. -/
theorem iterated_nw_stretch_bounds {m d : Nat} (ℓ : Nat) (S : Fin m → Finset (Fin d))
    (C : OracleCircuit.Circuit) (hdm : d < m) (k : Nat) :
    (∀ x : Word, x.length = d →
        (iterMap (nwCircuit ℓ S C) (m - d) k x).length = k * (m - d) + d) ∧
      (1 ≤ k → d < k * (m - d) + d) ∧
      (1 ≤ k → ∃ b : Word, b.length = k * (m - d) + d ∧
        ∀ x : Word, x.length = d → iterMap (nwCircuit ℓ S C) (m - d) k x ≠ b) := by
  have hout : (nwCircuit ℓ S C).outputs.length = (m - d) + d := by
    rw [(nwGen_circuit_size_poly ℓ S C).2.1]; omega
  have hpos : ∀ hk : 1 ≤ k, 0 < k * (m - d) := fun hk => Nat.mul_pos hk (by omega)
  refine ⟨fun x hx => iterMap_length _ (m - d) d hout k x hx, fun hk => ?_, fun hk => ?_⟩
  · have := hpos hk
    omega
  · exact iterMap_exists_non_image _ (m - d) d k (hpos hk)

/-! ### 4D. Hardness transfers down along polynomial simulations -/

/-- `Q` polynomially simulates `P`: every `P`-refutation converts into a `Q`-refutation of the
same CNF with polynomial size overhead. -/
def PSimulates (Q P : CNFProofSystem) : Prop :=
  ∃ c d : Nat, ∀ (N : Nat) (cnf : CNF N) (π : P.Proof cnf),
    ∃ π' : Q.Proof cnf, Q.size π' ≤ c * (P.size π + 1) ^ d

/-- **A generator hard for a proof system is hard for every system it simulates.** -/
theorem hardFor_of_pSimulates {Q P : CNFProofSystem} (hsim : PSimulates Q P) {g : PCGen}
    (h : HardFor Q g) : HardFor P g := by
  obtain ⟨c, d, hsim⟩ := hsim
  intro c₀ d₀
  obtain ⟨n₀, hn₀⟩ := h (c * (c₀ + 1) ^ d) (d₀ * d)
  refine ⟨n₀, fun n hn b hb π => Nat.lt_of_not_le fun hle => ?_⟩
  obtain ⟨π', hπ'⟩ := hsim _ _ π
  have hlt := hn₀ n hn b hb π'
  have hT : 1 ≤ (g.tauSize n + 1) ^ d₀ := Nat.one_le_pow _ _ (Nat.succ_pos _)
  have h1 : P.size π + 1 ≤ (c₀ + 1) * (g.tauSize n + 1) ^ d₀ := by
    rw [Nat.add_one_mul]; omega
  have h2 : (P.size π + 1) ^ d ≤ (c₀ + 1) ^ d * (g.tauSize n + 1) ^ (d₀ * d) :=
    calc (P.size π + 1) ^ d ≤ ((c₀ + 1) * (g.tauSize n + 1) ^ d₀) ^ d :=
          Nat.pow_le_pow_left h1 d
      _ = (c₀ + 1) ^ d * (g.tauSize n + 1) ^ (d₀ * d) := by rw [Nat.mul_pow, ← Nat.pow_mul]
  have h3 : Q.size π' ≤ c * (c₀ + 1) ^ d * (g.tauSize n + 1) ^ (d₀ * d) :=
    calc Q.size π' ≤ c * (P.size π + 1) ^ d := hπ'
      _ ≤ c * ((c₀ + 1) ^ d * (g.tauSize n + 1) ^ (d₀ * d)) := Nat.mul_le_mul_left c h2
      _ = c * (c₀ + 1) ^ d * (g.tauSize n + 1) ^ (d₀ * d) := (Nat.mul_assoc _ _ _).symm
  exact absurd hlt (Nat.not_lt.mpr h3)

/-- Extended Frege simulates Frege with no overhead. -/
theorem ef_pSimulates_frege : PSimulates efSystem fregeSystem :=
  ⟨1, 1, fun _ _ π => ⟨fregeToEF π, by
    have h := ef_p_simulates_frege π
    show (fregeToEF π).size ≤ 1 * (π.size + 1) ^ 1
    rw [h, Nat.pow_one]; omega⟩⟩

/-- Any generator hard for Extended Frege is hard for Frege. -/
theorem ef_hard_implies_frege_hard {g : PCGen} (h : HardFor efSystem g) :
    HardFor fregeSystem g :=
  hardFor_of_pSimulates ef_pSimulates_frege h

/-! ## Section 5: Synthesis -/

section Synthesis

open PNP.PV1BoundedArithmetic (OracleFamily PV1Func pv1RwphpBody pv1_apc1_proves_rwphp
  PV1APC1Proof)
open PNP.NaturalProofsBarrier (TruthTableProperty UsefulAgainstBitSize)

/-- **`proof_complexity_generators_synthesis`:** the core results on proof complexity
generators in one statement.

1. `τ(G)_b` is a tautology iff `b` is outside the range of `G`, and every stretching `G` has
   such a `b`.
2. Extended Frege refutes `G(x) = b` exactly for non-images `b`.
3. `τ(tt_{k,s})_f` is a tautology iff the truth table `f` has circuit complexity above `s`.
4. The `k`-round game formula is unsatisfiable iff the circuit Student wins the game.
5. A generator hard for `P` shows `P` is not polynomially bounded; a generator hard for every
   Cook–Reckhow system shows `NP` is not closed under complement.
6. Iterated hardness implies hardness, and hardness for Extended Frege implies hardness for
   Frege.
7. A property certifying circuit lower bounds in Extended Frege is useful in the sense of
   natural proofs.
8. Pseudo-surjectivity in `PV₁` is equivalent to the absence of a `PV₁(α)` Student–Teacher
   witness; it holds for the generic oracle generator, while `APC₁(α)` proves the principle.
9. Non-membership in the range of the `k`-fold iterate is equivalent to a win of the projection
   Student in the `k`-round game. -/
theorem proof_complexity_generators_synthesis :
    (∀ (G : MultiOutputCircuit) (b : Word), b.length = G.outputs.length →
      (FregeTautology (tauFormula G b) ↔
        ∀ x : Word, x.length = G.inLen → evalMulti G x ≠ b)) ∧
    (∀ G : MultiOutputCircuit, IsStretchingGenerator G →
      ∃ b : Word, b.length = G.outputs.length ∧ FregeTautology (tauFormula G b)) ∧
    (∀ (G : MultiOutputCircuit) (b : Word), b.length = G.outputs.length →
      (Nonempty (EFProof (tauCNF G b)) ↔ IsAvoidSolution G b)) ∧
    (∀ (k s : Nat), 1 ≤ s → ∀ f : Word, f.length = 2 ^ k →
      (FregeTautology (tauFormula (universalTTGen k s) f) ↔ HardTruthTable k s f)) ∧
    (∀ (G : MultiOutputCircuit) (St : Student) (k : Nat),
      (gameCNF (k * blockWidth G St) G St k).Unsatisfiable ↔
        KPTWins G k (St.strategy G.inLen G.outputs.length)) ∧
    (∀ (P : CNFProofSystem) (g : PCGen), HardFor P g → ¬ PolyBoundedSystem P) ∧
    (∀ g : PCGen, (∀ S : OptimalProofSystems.CookReckhowSystem, HardForVerifier S g) →
      ¬ (∀ L : Word → Bool, SATCertificate.InNP L → SATCertificate.InNP (fun x => !L x))) ∧
    (∀ (P : CNFProofSystem) (g : PCGen), IterHardFor P g → HardFor P g) ∧
    (∀ g : PCGen, HardFor efSystem g → HardFor fregeSystem g) ∧
    (∀ (s : Nat → Nat), (∀ n, 1 ≤ s n) → ∀ D : TruthTableProperty,
      CertifiesCircuitLB efSystem s D → UsefulAgainstBitSize D s) ∧
    (∀ Adm : OracleFamily → Prop,
      PseudoSurjectiveInPV1 Adm ↔ ¬ ∃ w : PV1Func true 1, PV1KPTWitness Adm w) ∧
    PseudoSurjectiveInPV1 (fun _ => True) ∧
    PV1APC1Proof [] [] pv1RwphpBody ∧
    (∀ (G : MultiOutputCircuit) (e n : Nat), G.inLen = n → G.outputs.length = e + n →
      ∀ (k : Nat) (b : Word), b.length = k * e + n →
        ((∀ x : Word, x.length = n → iterMap G e k x ≠ b) ↔
          KPTWins G k (iterStrategy e b k))) :=
  ⟨fun G _ hb => tauFormula_tautology_iff_not_in_range G hb,
    fun G hG => by
      obtain ⟨b, hb, _, ht⟩ := exists_non_image_tau_tautology G hG
      exact ⟨b, hb, ht⟩,
    fun G _ hb => tau_efProof_iff_non_image G hb,
    fun k s hs _ hf => tau_ttGen_iff_circuit_lower_bound k s hs hf,
    fun G St _ => gameCNF_unsat_iff_kptWins G St rfl,
    fun _ _ h => hard_generator_implies_not_poly_bounded h,
    fun g h => (krajicek_hard_generator_implies_np_ne_conp g h).2.2,
    fun _ _ h => iterHardFor_implies_hardFor h,
    fun _ h => ef_hard_implies_frege_hard h,
    fun s hs D hD => certified_property_useful efSystem s hs D hD,
    pcGen_pseudo_surjective_in_pv1_iff_no_kpt_witness,
    generic_generator_pseudo_surjective_in_pv1,
    pv1_apc1_proves_rwphp,
    fun G e n hin hout k _ hb => iterMap_non_image_iff_kptWins G e n hin hout k hb⟩

end Synthesis

end PNP.ProofComplexityGenerators
