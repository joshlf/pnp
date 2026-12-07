/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.KrajicekDWPHPStudentTeacherEngine
import PNP.ABKMRGeneratorDistinguisherFromRK

/-!
# Krajíček's `dWPHP` Hardness Theorems: `τ(g)` Proof Complexity, Circuit Lower Bounds, and `NW`

This module proves the proof-complexity and derandomization consequences of pseudo-surjectivity
from Jan Krajíček, *Dual weak pigeonhole principle, pseudo-surjective functions, and provability
of circuit lower bounds*, *J. Symbolic Logic* 69(1):265–286 (2004), and *Dual weak pigeonhole
principle, Boolean complexity, and derandomization*, *Ann. Pure Appl. Logic* 126(1–3):13–23
(2004).

## Contents

1. **Short proofs break pseudo-surjectivity (`short_proofs_break_pseudoSurjectivity`):** by the
   soundness of a propositional proof system `P`, a `P`-refutation of `τ(G)_b` makes the constant
   Student `b` a winner of the Student–Teacher game; likewise a refutation of the game formula of
   a circuit Student makes that Student a winner (`game_refutation_breaks_pseudoSurjectivity`).
   Pseudo-surjectivity against `P`-certified Students is *equivalent* to the absence of short
   `P`-refutations (`isPseudoSurjective_certified_iff`), and hardness of a generator family for
   `P` is equivalent to eventual pseudo-surjectivity against `P`-certified Students
   (`hardFor_iff_pseudoSurjective_certified`).
2. **Conditional hardness (`pseudoSurjective_implies_tau_hard`, `hardFor_of_pseudoSurjective`):**
   if `P` has Student–Teacher witnessing into a Student class `C` (`HasSTWitnessing`) and the
   generator is pseudo-surjective against `C`, then `τ(g)` has no short `P`-refutations. For the
   truth-table generator this says that `P` has no short proofs of circuit lower bounds
   (`circuit_lb_unprovable_of_pseudoSurjective`); contrapositively, short `P`-proofs of a circuit
   lower bound break the pseudo-surjectivity of `ttGen` (`short_lb_proof_breaks_ttGen`).
3. **`APC₁` proofs of hardness statements (`apc1_hard_truth_table_witnessing`):** an `APC₁`
   witnessing proof of a search problem whose solutions are hard truth tables yields a `PV₁`
   protocol in which every `dWPHP` query is resolved by a Student–Teacher game and every run
   constructs a hard truth table.
4. **Non-pseudo-surjectivity of `NW` (`nw_student_yields_oracle_predictor`,
   `nw_range_oracle_reconstruction`):** a Student that finds a non-output of a Nisan–Wigderson
   generator gives a point test with advantage `1/2^m`; the range test of `NW` always has advantage
   at least `1/2` when the seed is shorter than the output; and via Nisan–Wigderson
   reconstruction each test yields a one-query oracle predictor approximating the base function.

Scope note: Student–Teacher witnessing for concrete proof systems (Krajíček's theorem that
theories such as `S¹₂` or `PV₁` witness their proofs of `τ(g)` by bounded-round games) is taken as
the explicit hypothesis `HasSTWitnessing`; the theorems here are the unconditional implications
around it. The predictor obtained from a single non-output has advantage only `1/(2^m · m)`.
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

namespace PNP.KrajicekDWPHPCircuitLBAndHardness

open Finset
open PNP.KrajicekPseudoSurjectiveCore
open PNP.KrajicekDWPHPStudentTeacherEngine
open PNP.RangeAvoidanceAndNktAsymmetry (MultiOutputCircuit evalMulti IsAvoidSolution
  universalTTGen universalTTGen_outputs_length genInLen)
open PNP.HardnessVsRandomnessNW (finVecToWord wordToFinVec finVecToWord_length
  wordToFinVec_finVecToWord finVecToWord_wordToFinVec IsNWDesign nwGen acceptCount genAcceptCount
  distinguishGap DistinguishesWithInvAdv agreeCount allFinVecs allFinVecs_nodup mem_allFinVecs)
open PNP.BoundedDepthFregeAndInterpolation (CNFProofSystem)
open PNP.ProofComplexityGenerators (tauCNF tauCNF_unsat_iff_avoid PCGen HardFor HardTruthTable
  ttGen ttGen_hard_for_P_iff_circuit_lb_unprovable_in_P gameCNF blockWidth)
open PNP.TFNPBoundedArithLattice (PV1SearchProblem)
open PNP.APC1WitnessingCore (DWPHPQueryTree APC1WitnessProof)

/-- The vector of an output-length word. -/
abbrev outVec (G : MultiOutputCircuit) (b : List Bool) : Fin G.outputs.length → Bool :=
  wordToFinVec G.outputs.length b

/-! ## Section 1: Short Proofs Break Pseudo-Surjectivity -/

/-- **A refutation of `τ(G)_b` certifies a non-output:** by soundness of `P`, the vector of `b` is
not in the range of `circGen G`. -/
theorem refutation_tau_gives_nonOutput (P : CNFProofSystem) (G : MultiOutputCircuit)
    {b : List Bool} (hb : b.length = G.outputs.length) (π : P.Proof (tauCNF G b)) :
    ¬ InRange (circGen G) (outVec G b) :=
  (isAvoidSolution_iff_nonOutput G hb).mp ((tauCNF_unsat_iff_avoid G hb).mp (P.sound π))

/-- **`P`-certified constant Students:** constant Students whose candidate `b` has a
`P`-refutation of `τ(G)_b` of size at most `B`. -/
def ProofCertifiedConst (P : CNFProofSystem) (G : MultiOutputCircuit) (B : Nat)
    (S : Student (Fin G.inLen → Bool) (Fin G.outputs.length → Bool)) : Prop :=
  ∃ b : List Bool, b.length = G.outputs.length ∧
    (∃ π : P.Proof (tauCNF G b), P.size π ≤ B) ∧ S = constStudent (outVec G b)

/-- **Short proofs break pseudo-surjectivity (`short_proofs_break_pseudoSurjectivity`):** a
`P`-refutation of size at most `B` of some `τ(G)_b` shows that `circGen G` is not
pseudo-surjective against `P`-certified Students, for every positive number of rounds. -/
theorem short_proofs_break_pseudoSurjectivity (P : CNFProofSystem) (G : MultiOutputCircuit)
    {B : Nat} {b : List Bool} (hb : b.length = G.outputs.length) (π : P.Proof (tauCNF G b))
    (hπ : P.size π ≤ B) (k : Nat) :
    ¬ IsPseudoSurjective (circGen G) (ProofCertifiedConst P G B) (k + 1) :=
  not_isPseudoSurjective_of_const (refutation_tau_gives_nonOutput P G hb π)
    ⟨b, hb, ⟨π, hπ⟩, rfl⟩ k

/-- **Exact characterization (`isPseudoSurjective_certified_iff`):** `circGen G` is
pseudo-surjective against `P`-certified Students iff no `τ(G)_b` has a `P`-refutation of size at
most `B`. -/
theorem isPseudoSurjective_certified_iff (P : CNFProofSystem) (G : MultiOutputCircuit) (B k : Nat) :
    IsPseudoSurjective (circGen G) (ProofCertifiedConst P G B) (k + 1) ↔
      ∀ b : List Bool, b.length = G.outputs.length → ∀ π : P.Proof (tauCNF G b), B < P.size π := by
  constructor
  · intro h b hb π
    by_contra hle
    exact short_proofs_break_pseudoSurjectivity P G hb π (Nat.le_of_not_lt hle) k h
  · rintro h S ⟨b, hb, ⟨π, hπ⟩, rfl⟩ _
    exact absurd hπ (Nat.not_le_of_lt (h b hb π))

/-- **Game formulas (`game_refutation_breaks_pseudoSurjectivity`):** a `P`-refutation of the
`k`-round game formula of a circuit Student `St` shows that `circGen G` is not pseudo-surjective
against any class containing the tree Student of `St`. -/
theorem game_refutation_breaks_pseudoSurjectivity (P : CNFProofSystem) {N k : Nat}
    (G : MultiOutputCircuit) (St : ProofComplexityGenerators.Student) (hN : N = k * blockWidth G St)
    (π : P.Proof (gameCNF N G St k))
    {C : Student (Fin G.inLen → Bool) (Fin G.outputs.length → Bool) → Prop}
    (hC : C (treeOfStrategy G (St.strategy G.inLen G.outputs.length) k)) :
    ¬ IsPseudoSurjective (circGen G) C k :=
  fun h => h _ hC ((gameCNF_unsat_iff_winsIn G St hN).mp (P.sound π))

/-! ## Section 2: Student–Teacher Witnessing and Conditional Hardness -/

/-- **Student–Teacher witnessing (`HasSTWitnessing P G C k B`):** every `P`-refutation of size at
most `B` of a formula `τ(G)_b` yields a Student from the class `C` winning the `k`-round game for
`circGen G`. -/
def HasSTWitnessing (P : CNFProofSystem) (G : MultiOutputCircuit)
    (C : Student (Fin G.inLen → Bool) (Fin G.outputs.length → Bool) → Prop) (k B : Nat) : Prop :=
  ∀ b : List Bool, b.length = G.outputs.length → ∀ π : P.Proof (tauCNF G b), P.size π ≤ B →
    ∃ S, C S ∧ WinsIn (circGen G) k S

/-- Every proof system has Student–Teacher witnessing into its own certified constant Students. -/
theorem hasSTWitnessing_certified (P : CNFProofSystem) (G : MultiOutputCircuit) (B k : Nat) :
    HasSTWitnessing P G (ProofCertifiedConst P G B) (k + 1) B :=
  fun b hb π hπ => ⟨_, ⟨b, hb, ⟨π, hπ⟩, rfl⟩,
    (winsIn_const_iff _ k _).mpr (refutation_tau_gives_nonOutput P G hb π)⟩

/-- Witnessing is monotone in the Student class. -/
theorem hasSTWitnessing_mono_class {P : CNFProofSystem} {G : MultiOutputCircuit}
    {C C' : Student (Fin G.inLen → Bool) (Fin G.outputs.length → Bool) → Prop} {k B : Nat}
    (hCC' : ∀ S, C S → C' S) (h : HasSTWitnessing P G C k B) : HasSTWitnessing P G C' k B :=
  fun b hb π hπ => (h b hb π hπ).imp fun S hS => ⟨hCC' S hS.1, hS.2⟩

/-- **Pseudo-surjectivity implies hardness of `τ(g)` (`pseudoSurjective_implies_tau_hard`):** if
`P` has Student–Teacher witnessing into `C` at size `B` and `circGen G` is pseudo-surjective
against `C`, then every `P`-refutation of every `τ(G)_b` has size greater than `B`. -/
theorem pseudoSurjective_implies_tau_hard {P : CNFProofSystem} {G : MultiOutputCircuit}
    {C : Student (Fin G.inLen → Bool) (Fin G.outputs.length → Bool) → Prop} {k B : Nat}
    (hW : HasSTWitnessing P G C k B) (hPS : IsPseudoSurjective (circGen G) C k) :
    ∀ b : List Bool, b.length = G.outputs.length → ∀ π : P.Proof (tauCNF G b), B < P.size π := by
  intro b hb π
  by_contra hle
  obtain ⟨S, hS, hw⟩ := hW b hb π (Nat.le_of_not_lt hle)
  exact hPS S hS hw

/-- **Family version (`hardFor_of_pseudoSurjective`):** if for every polynomial bound `P`
eventually has Student–Teacher witnessing into classes `C n` against which the members of `g` are
pseudo-surjective, then `g` is hard for `P`. -/
theorem hardFor_of_pseudoSurjective (P : CNFProofSystem) (g : PCGen)
    (C : ∀ n, Student (Fin (g.circ n).inLen → Bool) (Fin (g.circ n).outputs.length → Bool) → Prop)
    (k : Nat)
    (hW : ∀ c d : Nat, ∃ n₀, ∀ n, n₀ ≤ n →
      HasSTWitnessing P (g.circ n) (C n) k (c * (g.tauSize n + 1) ^ d))
    (hPS : ∀ n, IsPseudoSurjective (circGen (g.circ n)) (C n) k) : HardFor P g := by
  intro c d
  obtain ⟨n₀, hn₀⟩ := hW c d
  exact ⟨n₀, fun n hn b hb π =>
    pseudoSurjective_implies_tau_hard (hn₀ n hn) (hPS n) b hb.1 π⟩

/-- **Hardness as pseudo-surjectivity (`hardFor_iff_pseudoSurjective_certified`):** a generator
family is hard for `P` iff for every polynomial bound its members are eventually
pseudo-surjective against `P`-certified Students within the bound. -/
theorem hardFor_iff_pseudoSurjective_certified (P : CNFProofSystem) (g : PCGen) (k : Nat) :
    HardFor P g ↔ ∀ c d : Nat, ∃ n₀, ∀ n, n₀ ≤ n →
      IsPseudoSurjective (circGen (g.circ n))
        (ProofCertifiedConst P (g.circ n) (c * (g.tauSize n + 1) ^ d)) (k + 1) := by
  constructor
  · intro h c d
    obtain ⟨n₀, hn₀⟩ := h c d
    refine ⟨n₀, fun n hn => (isPseudoSurjective_certified_iff P _ _ k).mpr fun b hb π => ?_⟩
    exact hn₀ n hn b ((tauCNF_unsat_iff_avoid _ hb).mp (P.sound π)) π
  · intro h c d
    obtain ⟨n₀, hn₀⟩ := h c d
    exact ⟨n₀, fun n hn b hb π =>
      (isPseudoSurjective_certified_iff P _ _ k).mp (hn₀ n hn) b hb.1 π⟩

/-- **Unprovability of circuit lower bounds (`circuit_lb_unprovable_of_pseudoSurjective`):** if
`P` eventually has Student–Teacher witnessing into classes against which the truth-table generator
is pseudo-surjective, then for every polynomial bound, from some `k` on, no truth table of circuit
complexity above `s k` has a short `P`-proof of its circuit lower bound. -/
theorem circuit_lb_unprovable_of_pseudoSurjective (P : CNFProofSystem) (s : Nat → Nat)
    (hs : ∀ k, 1 ≤ s k) (hstretch : ∀ k, genInLen k (s k) < 2 ^ k)
    (C : ∀ k, Student (Fin (universalTTGen k (s k)).inLen → Bool)
      (Fin (universalTTGen k (s k)).outputs.length → Bool) → Prop) (r : Nat)
    (hW : ∀ c d : Nat, ∃ k₀, ∀ k, k₀ ≤ k →
      HasSTWitnessing P (universalTTGen k (s k)) (C k) r
        (c * ((ttGen s hstretch).tauSize k + 1) ^ d))
    (hPS : ∀ k, IsPseudoSurjective (ttGenBits k (s k)) (C k) r) :
    ∀ c d : Nat, ∃ k₀ : Nat, ∀ k, k₀ ≤ k → ∀ f : List Bool, f.length = 2 ^ k →
      HardTruthTable k (s k) f →
      ∀ π : P.Proof (tauCNF (universalTTGen k (s k)) f),
        c * ((ttGen s hstretch).tauSize k + 1) ^ d < P.size π :=
  (ttGen_hard_for_P_iff_circuit_lb_unprovable_in_P P s hs hstretch).mp
    (hardFor_of_pseudoSurjective P (ttGen s hstretch) C r hW hPS)

/-- **Short lower-bound proofs break `ttGen` (`short_lb_proof_breaks_ttGen`):** if `P` has
witnessing into `C` at size `B` and some hard truth table has a `P`-proof of size at most `B` of
its circuit lower bound, then `ttGenBits k s` is not pseudo-surjective against `C`. -/
theorem short_lb_proof_breaks_ttGen {P : CNFProofSystem} {k s r B : Nat}
    {C : Student (Fin (universalTTGen k s).inLen → Bool)
      (Fin (universalTTGen k s).outputs.length → Bool) → Prop}
    (hW : HasSTWitnessing P (universalTTGen k s) C r B) {f : List Bool} (hf : f.length = 2 ^ k)
    (π : P.Proof (tauCNF (universalTTGen k s) f)) (hπ : P.size π ≤ B) :
    ¬ IsPseudoSurjective (ttGenBits k s) C r := by
  intro hPS
  have hlen : f.length = (universalTTGen k s).outputs.length := by
    rw [hf, universalTTGen_outputs_length]
  exact absurd hπ (Nat.not_le_of_lt (pseudoSurjective_implies_tau_hard hW hPS f hlen π))

/-! ## Section 3: `APC₁` Proofs of Hardness Statements -/

/-- **`APC₁` witnessing for hard truth tables (`apc1_hard_truth_table_witnessing`):** if every
solution `y` of the search problem `R` on input `ρ` decodes to a truth table of circuit complexity
above `s ρ` on `k ρ` inputs, then an `APC₁` witnessing proof of `R` yields a `PV₁` query tree with
at most `π.dwphpDepth` dual weak pigeonhole queries such that, with every query resolved by a
Student–Teacher game, every run constructs a hard truth table, and such runs exist on every
input. -/
theorem apc1_hard_truth_table_witnessing {ctx : Nat} (R : PV1SearchProblem ctx)
    (π : APC1WitnessProof [] [R.toSigma1b] []) (decode : (Fin ctx → Nat) → Nat → List Bool)
    (k s : (Fin ctx → Nat) → Nat)
    (hR : ∀ ρ y, R.IsSolution ρ y → HardTruthTable (k ρ) (s ρ) (decode ρ y)) (r : Nat) :
    ∃ T : DWPHPQueryTree ctx, T.maxQueries ≤ π.dwphpDepth ∧
      ∀ ρ : Fin ctx → Nat, ∃ y, STEval (r + 1) T ρ y ∧ HardTruthTable (k ρ) (s ρ) (decode ρ y) := by
  obtain ⟨T, hq, hsol, htot⟩ := krajicek_dwphp_kpt_witnessing R π r
  refine ⟨T, hq, fun ρ => ?_⟩
  obtain ⟨y, hy⟩ := htot ρ
  exact ⟨y, hy, hR ρ y (hsol ρ y hy)⟩

/-! ## Section 4: Non-Pseudo-Surjectivity of Nisan–Wigderson Generators -/

/-- The list count `acceptCount` is the cardinality of the accepted set. -/
theorem acceptCount_eq_card (n : Nat) (D : (Fin n → Bool) → Bool) :
    acceptCount n D = (univ.filter (fun v => D v = true)).card := by
  unfold acceptCount
  rw [← List.toFinset_card_of_nodup ((allFinVecs_nodup n).filter D)]
  congr 1
  ext v
  simp [List.mem_filter, mem_allFinVecs]

/-- The list count `genAcceptCount` is the seed count `genAccept`. -/
theorem genAcceptCount_eq_genAccept {d m : Nat} (G : (Fin d → Bool) → (Fin m → Bool))
    (D : (Fin m → Bool) → Bool) : genAcceptCount d m G D = genAccept G D := by
  unfold genAcceptCount genAccept
  rw [← List.toFinset_card_of_nodup ((allFinVecs_nodup d).filter _)]
  congr 1
  ext z
  simp [List.mem_filter, mem_allFinVecs]

/-- **Bridge to the cross-multiplied advantage (`distinguishes_of_advantageAtLeast`):** a one-sided
advantage of at least `1 / inv` is a distinguishing advantage of at least `1 / inv`. -/
theorem distinguishes_of_advantageAtLeast {d m : Nat} {G : (Fin d → Bool) → (Fin m → Bool)}
    {D : (Fin m → Bool) → Bool} {inv : Nat} (h : AdvantageAtLeast G D inv) :
    DistinguishesWithInvAdv d m G D inv := by
  unfold AdvantageAtLeast at h
  rw [card_bits, card_bits] at h
  unfold DistinguishesWithInvAdv distinguishGap
  rw [acceptCount_eq_card, genAcceptCount_eq_genAccept]
  unfold unifAccept at h
  have hpos : 0 < 2 ^ d * 2 ^ m := Nat.mul_pos (Nat.two_pow_pos d) (Nat.two_pow_pos m)
  dsimp only
  split_ifs with hle
  · exact h
  · have hz : genAccept G D * 2 ^ m - (univ.filter (fun v => D v = true)).card * 2 ^ d = 0 :=
      Nat.sub_eq_zero_of_le (Nat.le_of_lt (Nat.lt_of_not_le hle))
    rw [hz, Nat.mul_zero] at h
    omega

/-- **The range test of `NW` has advantage at least `1/2` (`nw_range_test_half`):** when the seed
is shorter than the output, the test "`y` is an output of `NW_{S,f}`" distinguishes
`NW_{S,f}(U_d)` from `U_m` with advantage at least `1/2`. -/
theorem nw_range_test_half {m d ℓ : Nat} (S : Fin m → Finset (Fin d))
    (f : (Fin ℓ → Bool) → Bool) (hdm : d < m) :
    DistinguishesWithInvAdv d m (nwGen S f) (rangeTest (nwGen S f)) 2 := by
  apply distinguishes_of_advantageAtLeast
  apply rangeTest_advantage
  rw [card_bits, card_bits, ← Nat.pow_succ']
  exact Nat.pow_le_pow_right (by norm_num) hdm

/-- **A non-output of `NW` gives a point distinguisher (`nw_nonOutput_point_distinguisher`):** the
point test of a non-output `b` distinguishes `NW_{S,f}(U_d)` from `U_m` with advantage `1/2^m`. -/
theorem nw_nonOutput_point_distinguisher {m d ℓ : Nat} (S : Fin m → Finset (Fin d))
    (f : (Fin ℓ → Bool) → Bool) {b : Fin m → Bool} (hb : ¬ InRange (nwGen S f) b) :
    DistinguishesWithInvAdv d m (nwGen S f) (avoidTest b) (2 ^ m) := by
  have h := avoidTest_advantage hb
  rw [card_bits] at h
  exact distinguishes_of_advantageAtLeast h

/-- **NW reconstruction from the range oracle (`nw_range_oracle_reconstruction`):** for an
`(ℓ, a)`-design with `d < m`, the one-query predictor built from the range oracle of `NW_{S,f}`
computes `f` on at least a `1/2 + 1/(2m)` fraction of `{0,1}^ℓ`. -/
theorem nw_range_oracle_reconstruction {m d ℓ a : Nat} (hm : 1 ≤ m)
    {S : Fin m → Finset (Fin d)} (hDes : IsNWDesign m d ℓ a S) (f : (Fin ℓ → Bool) → Bool)
    (hdm : d < m) :
    ∃ (i : Fin m) (flip : Bool) (r₀ : Fin m → Bool) (z₀ : Fin d → Bool),
      (2 * m) * 2 ^ ℓ + 2 * 2 ^ ℓ ≤ 2 * (2 * m) * agreeCount ℓ
        (ABKMRGeneratorDistinguisherFromRK.oracleNWPredictor S f (rangeTest (nwGen S f))
          flip i r₀ z₀) f :=
  ABKMRGeneratorDistinguisherFromRK.abkmr_nw_oracle_nextBit_reconstruction hm hDes f _
    (nw_range_test_half S f hdm)

/-- **Derandomization from non-pseudo-surjectivity of `NW`
(`nw_student_yields_oracle_predictor`):** if a Student wins the `r`-round game against
`NW_{S,f}` for an `(ℓ, a)`-design, then it proposes a teacher-consistent non-output `b` whose point
test distinguishes `NW_{S,f}` with advantage `1/2^m`, and the one-query predictor built from that
point test computes `f` on at least a `1/2 + 1/(2^m · m)` fraction of `{0,1}^ℓ`. -/
theorem nw_student_yields_oracle_predictor {m d ℓ a : Nat} (hm : 1 ≤ m)
    {S : Fin m → Finset (Fin d)} (hDes : IsNWDesign m d ℓ a S) (f : (Fin ℓ → Bool) → Bool)
    {r : Nat} {St : Student (Fin d → Bool) (Fin m → Bool)} (hw : WinsIn (nwGen S f) r St) :
    ∃ b, ConsistentQuery (nwGen S f) St b ∧ ¬ InRange (nwGen S f) b ∧
      DistinguishesWithInvAdv d m (nwGen S f) (avoidTest b) (2 ^ m) ∧
      ∃ (i : Fin m) (flip : Bool) (r₀ : Fin m → Bool) (z₀ : Fin d → Bool),
        (2 ^ m * m) * 2 ^ ℓ + 2 * 2 ^ ℓ ≤ 2 * (2 ^ m * m) * agreeCount ℓ
          (ABKMRGeneratorDistinguisherFromRK.oracleNWPredictor S f (avoidTest b) flip i r₀ z₀)
          f := by
  obtain ⟨b, hq, hb⟩ := exists_nonOutput_consistentQuery (nwGen S f) r St hw
  have hdist := nw_nonOutput_point_distinguisher S f hb
  exact ⟨b, hq, hb, hdist,
    ABKMRGeneratorDistinguisherFromRK.abkmr_nw_oracle_nextBit_reconstruction hm hDes f _ hdist⟩

/-- **Every stretching `NW` generator is broken by a constant Student:** for `d < m` some constant
Student wins the one-round game against `NW_{S,f}`, so `NW_{S,f}` is never pseudo-surjective
against a class containing all constant Students. -/
theorem nw_not_pseudoSurjective_const {m d ℓ : Nat} (S : Fin m → Finset (Fin d))
    (f : (Fin ℓ → Bool) → Bool) (hdm : d < m)
    {C : Student (Fin d → Bool) (Fin m → Bool) → Prop} (hC : ∀ b, C (constStudent b)) (r : Nat) :
    ¬ IsPseudoSurjective (nwGen S f) C (r + 1) := by
  obtain ⟨b, hb⟩ := exists_nonOutput_bits hdm (nwGen S f)
  exact not_isPseudoSurjective_of_const hb (hC b) r

end PNP.KrajicekDWPHPCircuitLBAndHardness
