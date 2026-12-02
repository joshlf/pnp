/-
Copyright (c) 2026 Josh Liebow-Feeser.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import PNP.BFNWPublishableProofsCollapse
import PNP.SanthanamMA1LowerBound
import PNP.PowerFromRandomStringsAtlas
import PNP.EasyWitnessWilliamsBridge

/-!
# Atlas: BPP Simulations versus Publishable Proofs (Babai–Fortnow–Nisan–Wigderson)

This atlas collects the formalization of Babai, Fortnow, Nisan, and Wigderson,
*BPP has subexponential time simulations unless EXPTIME has publishable proofs*
(Computational Complexity 3(4):307–318, 1993; Structures in Complexity Theory 1991), and
connects it to neighbouring developments in the repository.

## Pillars

1. **Low-degree extensions (`bfnw_lde_pillar`).** From `PNP.BFNWLowDegreeExtensionCore`:
   the multilinear extension of a Boolean function agrees with it on the cube, is the unique
   multiaffine extension, has degree `≤ n` on lines, and an oracle wrong on at most a
   `1 / (8 (n + 1))` fraction of points can be corrected everywhere on the cube with
   `2 (n + 1)` fixed random lines.
2. **Subexponential derandomization (`bfnw_derandomization_pillar`).** From
   `PNP.BFNWSubexpDerandomizationCore`: infinitely-often average-case hardness at the
   `BFNWHardAt` parameters gives, for each `k ≥ 1`, infinitely-often simulations of
   size-bounded randomized circuits with seed length the `k`-th root of the block length.
3. **Publishable proofs (`bfnw_collapse_pillar`).** From `PNP.BFNWPublishableProofsCollapse`:
   an instance checker plus small circuits gives a Merlin–Arthur protocol whose proofs are the
   circuits; with an `EXP`-complete checkable language, `EXP ⊆ P/poly` collapses the class
   into polynomially bounded `CircuitMA`.
4. **The dichotomy (`bfnw_dichotomy_pillar`).** Either the class has publishable proofs, or for
   every `k ≥ 1` randomized circuits have infinitely-often subexponential simulations.

## Concrete instance: `PSPACE` and the Shamir checker

The repository already contains an unconditional, explicit instance checker for the
`PSPACE`-complete language `tvQBF` (`SanthanamMA1LowerBound.tvQBF_instanceCheckable`, an
arithmetized sumcheck in the style of `IP = PSPACE`). Instantiating the publishable-proof
argument with it gives a fully mechanized `PSPACE ⊆ P/poly ⇒ PSPACE ⊆ MA` statement for that
language (`inPPoly_tvQBF_implies_inPolyMA`) with an explicit verifier
(`tvQBFPublishedVerifier`: parse Merlin's circuit, run the Shamir self-check), together with
its pseudorandom derandomized form (`tvQBF_derandomized_publishable_proofs`, via
`ABKMRPSPACEAndNEXPInRK.prg_derandomizes_shamirSelfCheck`).

## Bridges

* `SanthanamMA1LowerBound`: `MA/1 ⊄ SIZE(n^k)` for every `k` (`bridge_santhanam_ma1`), whose
  easy branch uses the same `tvQBF` instance checker.
* `ConstructiveKarpLipton`: existence of languages outside `P/poly`
  (`bridge_exists_not_inPPoly`), the non-uniform side of the dichotomy.
* `EasyWitnessWilliamsBridge`: the Impagliazzo–Kabanets–Wigderson easy-witness dichotomy
  (`bridge_ikw_easy_witness`), a later strengthening of the same hardness-versus-collapse
  pattern.

**Scope.** See the module documentation of the three core modules. In brief: circuits and
counting are explicit and exact; running time is not modeled; the existence of an instance
checker for an `EXP`-complete language and the worst-case-to-`1/2 + ε` hardness amplification
are hypotheses (`HasExpCompleteChecker`, `BFNWAmplifier`), while the low-degree-extension
self-correction step is proved at the oracle level and the `tvQBF` checker is proved
outright.
-/

namespace PNP.PublishableProofsBFNWAtlas

open PNP.OracleCircuit (Word)
open PNP.ConstructiveKarpLipton (wordsOfLen wordsOfLen_length wordsUpTo InPPoly evalPure
  circuitTable exists_not_inPPoly)
open PNP.SanthanamMA1LowerBound (tvQBF shamirSelfCheck InPolyMA InFixedPolySize
  santhanam_ma_advice1_circuit_lower_bound inPolyMA_implies_inPolyMA_Advice1)
open PNP.ObliviousSymmetricKannan (InPolyMA_Advice1)
open PNP.ABKMRPSPACEAndNEXPInRK (tvQBF_shamirSelfCheck_gap derandShamirCheck
  prg_derandomizes_shamirSelfCheck)
open PNP.EasyWitnessWilliamsBridge (SuccinctTableVerifier AcceptsTable
  ikw_easy_witness_dichotomy)
open PNP.HardnessVsRandomnessNW (IsNWDesign DistinguishesWithInvAdv finVecToWord)
open PNP.NearMaxCircuitAndLinearBounds (HasB2Size)
open PNP.BFNWLowDegreeExtensionCore (lde cubePoint boolToZMod IsMultiaffine linePoly disagree
  majCorrect bfnw_lde_core_summary lde_far_of_worst_case_hard)
open PNP.BFNWSubexpDerandomizationCore (truncDesign bfnwDesign BFNWHardAt
  IoSubexpDerandomizes bfnw_subexp_core_summary)
open PNP.BFNWPublishableProofsCollapse (InstanceChecker CircuitMA InCircuitMA SizeAE
  checkerVerifier totalSize HasExpCompleteChecker ClassInPPolyAE BFNWAmplifier
  instanceChecker_and_ppoly_implies_ma exp_in_ppoly_implies_exp_in_ma bfnw_dichotomy
  bfnw_main_dichotomy_all_roots)

/-! ## Section 1: The four BFNW pillars -/

section Pillars

/-- **Pillar 1: low-degree extensions.** For every prime `p > n + 1` and Boolean `f` on `n`
bits: cube agreement, multiaffinity, uniqueness, degree `≤ n` on lines, and worst-case
recovery from any oracle wrong on at most a `1 / (8 (n + 1))` fraction of points; in
contrapositive form, worst-case hardness of `f` against the corrector forces every oracle to
be far from `lde f`. -/
theorem bfnw_lde_pillar :
    (∀ (p n : ℕ) [Fact p.Prime], n + 1 < p → ∀ f : (Fin n → Bool) → Bool,
      (∀ c, lde f (cubePoint p c) = boolToZMod p (f c)) ∧
      IsMultiaffine (lde (p := p) f) ∧
      (∀ g : (Fin n → ZMod p) → ZMod p, IsMultiaffine g →
        (∀ c, g (cubePoint p c) = boolToZMod p (f c)) → g = lde f) ∧
      (∀ x y : Fin n → ZMod p, (linePoly f x y).natDegree ≤ n) ∧
      (∀ C : (Fin n → ZMod p) → ZMod p, 8 * ((n + 1) * (disagree f C).card) ≤ p ^ n →
        ∃ ys : Fin (2 * (n + 1)) → Fin n → ZMod p,
          ∀ b, majCorrect C ys (cubePoint p b) = f b)) ∧
    (∀ (p n : ℕ) [Fact p.Prime], n + 1 < p → ∀ (f : (Fin n → Bool) → Bool)
      (C : (Fin n → ZMod p) → ZMod p),
      (∀ ys : Fin (2 * (n + 1)) → Fin n → ZMod p,
        ∃ b : Fin n → Bool, majCorrect C ys (cubePoint p b) ≠ f b) →
      p ^ n < 8 * ((n + 1) * (disagree f C).card)) :=
  ⟨fun _ _ _ hp f => bfnw_lde_core_summary hp f,
    fun _ _ _ hp f C h => lde_far_of_worst_case_hard hp f C h⟩

/-- **Pillar 2: subexponential derandomization.** For every `k ≥ 1`, size bound `sz`, and
family `g`: truncated polynomial designs are designs, the seed length `q^2` is the `k`-th
root of the block length `q^{2k}`, and infinitely-often hardness at the `BFNWHardAt`
parameters gives `IoSubexpDerandomizes k sz`. -/
theorem bfnw_derandomization_pillar :
    ∀ (k : ℕ), 1 ≤ k → ∀ (sz : ℕ → ℕ) (g : (q : ℕ) → (Fin q → Bool) → Bool),
      (∀ q a (hq : q.Prime) m' (h : m' ≤ q ^ (a + 1)),
        IsNWDesign m' (q ^ 2) q a (truncDesign (bfnwDesign q a hq) h)) ∧
      (∀ q : ℕ, (q ^ 2) ^ k = q ^ (2 * k)) ∧
      ((∀ q₀ : ℕ, ∃ q : ℕ, q₀ ≤ q ∧ q.Prime ∧ BFNWHardAt k sz q (g q)) →
        IoSubexpDerandomizes k sz) :=
  fun k hk sz g => bfnw_subexp_core_summary k hk sz g

/-- **Pillar 3: publishable proofs.** An instance checker together with circuits of size
`S m` at almost every length gives a circuit Merlin–Arthur protocol with the checker's coins,
proofs of total size `∑_{m ≤ queryLen n} S m`, the checker as Arthur, and perfect
completeness; with an `EXP`-complete checkable language, `EXP ⊆ P/poly` puts the class into
polynomially bounded `CircuitMA`. -/
theorem bfnw_collapse_pillar :
    (∀ (L : Word → Bool) (IC : InstanceChecker L) (S : ℕ → ℕ) (n₀ : ℕ),
      (∀ m : ℕ, n₀ ≤ m → HasB2Size L m (S m)) →
      ∃ M : CircuitMA L,
        M.coins = IC.coins ∧
        M.proofSize = (fun n => ∑ m ∈ Finset.range (IC.queryLen n + 1), S m) ∧
        M.verify = checkerVerifier IC n₀ ∧
        ∀ x : Word, L x = true → ∃ π,
          totalSize π ≤ M.proofSize x.length ∧ ∀ r : Word, M.verify x π r = true) ∧
    (∀ (EXP : (Word → Bool) → Prop), HasExpCompleteChecker EXP → ClassInPPolyAE EXP →
      ∀ K : Word → Bool, EXP K → InCircuitMA K) :=
  ⟨fun _ IC _ _ hS => instanceChecker_and_ppoly_implies_ma IC hS,
    fun _ H hP => exp_in_ppoly_implies_exp_in_ma H hP⟩

/-- **Pillar 4: the BFNW dichotomy.** For a single language with an amplifier: circuits at
almost every length, or infinitely-often subexponential derandomization. For an
`EXP`-complete checkable language with amplifiers for every root parameter: either the class
has publishable proofs, or for every `k ≥ 1` randomized circuits have infinitely-often
simulations with seed length the `k`-th root of the block length. -/
theorem bfnw_dichotomy_pillar :
    (∀ (L : Word → Bool) (k : ℕ), 1 ≤ k → ∀ (sz S : ℕ → ℕ), BFNWAmplifier L k sz S →
      SizeAE L S ∨ IoSubexpDerandomizes k sz) ∧
    (∀ (EXP : (Word → Bool) → Prop) (H : HasExpCompleteChecker EXP) (sz : ℕ → ℕ → ℕ)
      (c e : ℕ → ℕ),
      (∀ k, 1 ≤ k → BFNWAmplifier H.L k (sz k) (fun m => c k * (m + 1) ^ e k)) →
      (∀ K : Word → Bool, EXP K → InCircuitMA K) ∨
        ∀ k, 1 ≤ k → IoSubexpDerandomizes k (sz k)) :=
  ⟨fun _ _ hk _ _ A => bfnw_dichotomy hk A,
    fun _ H sz c e A => bfnw_main_dichotomy_all_roots H sz c e A⟩

end Pillars

/-! ## Section 2: `PSPACE ⊆ P/poly ⇒ PSPACE ⊆ MA` for `tvQBF` -/

section PSpaceInstance

/-- **Arthur's verifier for `tvQBF` from a published circuit.** Parse Merlin's proof as a
circuit and run the Shamir self-check on it; reject unparsable proofs. -/
def tvQBFPublishedVerifier (x u r : Word) : Bool :=
  match OracleCircuit.parse u with
  | some C => shamirSelfCheck x C r
  | none => false

/-- **Publishable proofs for `tvQBF`.** If the `PSPACE`-complete language `tvQBF` has
polynomial-size circuits, then for every input `x` in the language some well-formed circuit
of polynomial encoded size makes the Shamir self-check accept on every coin string, and for
every input outside the language every circuit is accepted on at most a third of the
`20 (|x| + 1)^3`-bit coin strings. -/
theorem tvQBF_publishable_proofs (hP : InPPoly tvQBF) :
    ∃ c k : ℕ, ∀ x : Word,
      (tvQBF x = true → ∃ C : OracleCircuit.Circuit, C.WellFormed ∧
        (OracleCircuit.encode C).length ≤ c * (x.length + 1) ^ k ∧
        ∀ r ∈ wordsOfLen (20 * (x.length + 1) ^ 3), shamirSelfCheck x C r = true) ∧
      (tvQBF x = false → ∀ C : OracleCircuit.Circuit,
        3 * ((wordsOfLen (20 * (x.length + 1) ^ 3)).filter (shamirSelfCheck x C)).length ≤
          2 ^ (20 * (x.length + 1) ^ 3)) := by
  obtain ⟨c, k, hC⟩ := hP
  refine ⟨c, k, fun x => ⟨fun hx => ?_, fun hx C => (tvQBF_shamirSelfCheck_gap x).2 hx C⟩⟩
  obtain ⟨C, hsz, hwf, hvc, hev⟩ := hC x.length
  exact ⟨C, hwf, hsz, (tvQBF_shamirSelfCheck_gap x).1 hx C hwf hvc hev⟩

/-- **`PSPACE ⊆ P/poly ⇒ PSPACE ⊆ MA`, instantiated at `tvQBF`.** If `tvQBF` has
polynomial-size circuits then it is in `MA` (`InPolyMA`), with Arthur's verifier
`tvQBFPublishedVerifier` using `20 (|x| + 1)^3` coins. -/
theorem inPPoly_tvQBF_implies_inPolyMA (hP : InPPoly tvQBF) : InPolyMA tvQBF := by
  obtain ⟨c, k, hpub⟩ := tvQBF_publishable_proofs hP
  refine ⟨tvQBFPublishedVerifier, c, k, 20, 3, fun x => ?_⟩
  refine ⟨fun hx => ?_, fun hx u _ => ?_⟩
  · obtain ⟨C, hwf, hsz, hall⟩ := (hpub x).1 hx
    refine ⟨OracleCircuit.encode C, hsz, ?_⟩
    have hfilt : (wordsOfLen (20 * (x.length + 1) ^ 3)).filter
        (fun r => tvQBFPublishedVerifier x (OracleCircuit.encode C) r) =
          wordsOfLen (20 * (x.length + 1) ^ 3) := by
      refine List.filter_eq_self.mpr fun r hr => ?_
      simp only [tvQBFPublishedVerifier, OracleCircuit.parse_encode C hwf]
      exact hall r hr
    show 2 * 2 ^ (20 * (x.length + 1) ^ 3) ≤ 3 * ((wordsOfLen (20 * (x.length + 1) ^ 3)).filter
        (fun r => tvQBFPublishedVerifier x (OracleCircuit.encode C) r)).length
    rw [hfilt, wordsOfLen_length]
    omega
  · show 3 * ((wordsOfLen (20 * (x.length + 1) ^ 3)).filter
        (fun r => tvQBFPublishedVerifier x u r)).length ≤ 2 ^ (20 * (x.length + 1) ^ 3)
    cases hu : OracleCircuit.parse u with
    | none =>
        have hfilt : (wordsOfLen (20 * (x.length + 1) ^ 3)).filter
            (fun r => tvQBFPublishedVerifier x u r) = [] := by
          refine List.filter_eq_nil_iff.mpr fun r _ => ?_
          simp only [tvQBFPublishedVerifier, hu, Bool.false_eq_true, not_false_eq_true]
        rw [hfilt, List.length_nil, Nat.mul_zero]
        exact Nat.zero_le _
    | some C =>
        have hfun : (fun r => tvQBFPublishedVerifier x u r) = shamirSelfCheck x C := by
          funext r
          simp only [tvQBFPublishedVerifier, hu]
        rw [hfun]
        exact (hpub x).2 hx C

/-- `PSPACE ⊆ P/poly` for `tvQBF` also places it in `MA/1`. -/
theorem inPPoly_tvQBF_implies_inPolyMA_Advice1 (hP : InPPoly tvQBF) :
    InPolyMA_Advice1 tvQBF :=
  inPolyMA_implies_inPolyMA_Advice1 (inPPoly_tvQBF_implies_inPolyMA hP)

/-- **Derandomized publishable proofs for `tvQBF`.** If `tvQBF` has polynomial-size
circuits, then for `x ∈ tvQBF` some small well-formed circuit is accepted by the
seed-enumerating check `derandShamirCheck G` for *every* generator `G`, while for
`x ∉ tvQBF` every circuit is rejected by `derandShamirCheck G` for every generator `G` that
fools the Shamir test on that circuit to within `1/6`. -/
theorem tvQBF_derandomized_publishable_proofs (hP : InPPoly tvQBF) :
    ∃ c k : ℕ, ∀ x : Word,
      (tvQBF x = true → ∃ C : OracleCircuit.Circuit,
        (OracleCircuit.encode C).length ≤ c * (x.length + 1) ^ k ∧
        ∀ (d : ℕ) (G : (Fin d → Bool) → (Fin (20 * (x.length + 1) ^ 3) → Bool)),
          derandShamirCheck G x C = true) ∧
      (tvQBF x = false → ∀ (C : OracleCircuit.Circuit) (d : ℕ)
        (G : (Fin d → Bool) → (Fin (20 * (x.length + 1) ^ 3) → Bool)),
        ¬ DistinguishesWithInvAdv d (20 * (x.length + 1) ^ 3) G
          (fun r => shamirSelfCheck x C (finVecToWord r)) 6 →
        derandShamirCheck G x C = false) := by
  obtain ⟨c, k, hC⟩ := hP
  refine ⟨c, k, fun x => ⟨fun hx => ?_, fun hx C d G hfool =>
    (prg_derandomizes_shamirSelfCheck x C G).2 hx hfool⟩⟩
  obtain ⟨C, hsz, hwf, hvc, hev⟩ := hC x.length
  exact ⟨C, hsz, fun d G => (prg_derandomizes_shamirSelfCheck x C G).1 hx hwf hvc hev⟩

end PSpaceInstance

/-! ## Section 3: Bridges to neighbouring developments -/

section Bridges

/-- **Bridge to Santhanam's lower bound.** For every `k` some language in `MA/1` has no
circuits of size `O(n^k)`; its easy branch rests on the same `tvQBF` instance checker. -/
theorem bridge_santhanam_ma1 (k : ℕ) :
    ∃ L : Word → Bool, InPolyMA_Advice1 L ∧ ¬ InFixedPolySize L k :=
  santhanam_ma_advice1_circuit_lower_bound k

/-- **Bridge to the non-uniform side.** Some language is not in `P/poly`. -/
theorem bridge_exists_not_inPPoly : ∃ L : Word → Bool, ¬ InPPoly L :=
  exists_not_inPPoly

/-- **Bridge to the easy-witness dichotomy (Impagliazzo–Kabanets–Wigderson).** For every
succinct verifier `V` and size bound `S`: either some accepted exponential witness has no
small-circuit description, or witness acceptance collapses to a search over small circuits. -/
theorem bridge_ikw_easy_witness (V : SuccinctTableVerifier) (S : ℕ → ℕ) :
    (∃ x : Word, (∃ W : Word, AcceptsTable V x W = true) ∧
      ∀ C : OracleCircuit.Circuit,
        C.WellFormed → C.varCount = x.length → (OracleCircuit.encode C).length ≤ S x.length →
          AcceptsTable V x (circuitTable x.length C) = false) ∨
    (∀ x : Word, (∃ W : Word, AcceptsTable V x W = true) ↔
      ∃ xs ∈ wordsUpTo (S x.length), ∃ C : OracleCircuit.Circuit,
        OracleCircuit.parse xs = some C ∧ C.varCount = x.length ∧
        ∀ q ∈ wordsOfLen x.length, V.check x q (evalPure C) = true) :=
  ikw_easy_witness_dichotomy V S

end Bridges

/-! ## Section 4: Grand atlas -/

/-- **Grand atlas for BFNW (1993).** The low-degree-extension worst-case recovery, the
infinitely-often subexponential derandomization from hardness, the publishable-proof collapse
`EXP ⊆ P/poly ⇒ EXP ⊆ CircuitMA` (given a checkable complete language), the all-roots
dichotomy, and its unconditional-checker instance `PSPACE ⊆ P/poly ⇒ PSPACE ⊆ MA` for
`tvQBF`, together with the `MA/1` circuit lower bound of Santhanam. -/
theorem publishable_proofs_bfnw_grand_atlas :
    (∀ (p n : ℕ) [Fact p.Prime], n + 1 < p → ∀ (f : (Fin n → Bool) → Bool)
      (C : (Fin n → ZMod p) → ZMod p), 8 * ((n + 1) * (disagree f C).card) ≤ p ^ n →
        ∃ ys : Fin (2 * (n + 1)) → Fin n → ZMod p,
          ∀ b, majCorrect C ys (cubePoint p b) = f b) ∧
    (∀ (k : ℕ), 1 ≤ k → ∀ (sz : ℕ → ℕ) (g : (q : ℕ) → (Fin q → Bool) → Bool),
      (∀ q₀ : ℕ, ∃ q : ℕ, q₀ ≤ q ∧ q.Prime ∧ BFNWHardAt k sz q (g q)) →
        IoSubexpDerandomizes k sz) ∧
    (∀ (EXP : (Word → Bool) → Prop), HasExpCompleteChecker EXP → ClassInPPolyAE EXP →
      ∀ K : Word → Bool, EXP K → InCircuitMA K) ∧
    (∀ (EXP : (Word → Bool) → Prop) (H : HasExpCompleteChecker EXP) (sz : ℕ → ℕ → ℕ)
      (c e : ℕ → ℕ),
      (∀ k, 1 ≤ k → BFNWAmplifier H.L k (sz k) (fun m => c k * (m + 1) ^ e k)) →
      (∀ K : Word → Bool, EXP K → InCircuitMA K) ∨
        ∀ k, 1 ≤ k → IoSubexpDerandomizes k (sz k)) ∧
    (InPPoly tvQBF → InPolyMA tvQBF) ∧
    (∀ k : ℕ, ∃ L : Word → Bool, InPolyMA_Advice1 L ∧ ¬ InFixedPolySize L k) :=
  ⟨fun _ _ _ hp f C hC => ((bfnw_lde_pillar.1 _ _ hp f).2.2.2.2) C hC,
    fun k hk sz g => (bfnw_derandomization_pillar k hk sz g).2.2,
    bfnw_collapse_pillar.2,
    bfnw_dichotomy_pillar.2,
    inPPoly_tvQBF_implies_inPolyMA,
    bridge_santhanam_ma1⟩

end PNP.PublishableProofsBFNWAtlas
