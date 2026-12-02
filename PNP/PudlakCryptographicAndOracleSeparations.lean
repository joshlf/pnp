/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.PudlakFiniteConsistencyTower
import PNP.GrandBarrierSynthesis

/-!
# Cryptographic Bridges, Weak-System Incompleteness, and the Open Boundary of Pudlák's Conjectures

This module connects the conjectures of `PNP.FiniteDomainIncompletenessConjecturesCore` to
cryptographic hardness, to concrete separations between weak proof systems, and to the known
barriers, following the discussion in Pudlák's *Incompleteness in the Finite Domain*
(*Bull. Symbolic Logic* 23(4), 2017).

## Main results

1. **Injective functions with hard-core predicates give hard disjoint `NP` pairs
   (`owf_implies_hard_disjoint_np_pair`):** for a polynomial-time, length-honest, injective `f`
   with a polynomial-time predicate `b` that no polynomial-size circuit family computes from
   `f(x)` (worst-case hard-core hardness), the pair
   `({f(x) : b(x) = 1}, {f(x) : b(x) = 0})` is a disjoint `NP` pair that is not separable in
   `P/poly`, hence not in `P`.
2. **Hard pairs and automatizability (`hard_pair_not_weaklyAutomatizable`,
   `owf_optimal_not_weaklyAutomatizable`):** any Cook–Reckhow system whose canonical pair a hard
   pair reduces to (for instance a system with short proofs of the pair's disjointness) is not
   weakly automatizable and has no `P/poly` canonical separator; under the hard-core hypothesis
   no optimal proof system is weakly automatizable, and `P ≠ NP` (`owf_implies_conjNE`).
3. **One-way permutations give hard total search problems (`owp_implies_hard_tfnp`):** inverting a
   length-preserving polynomial-time permutation that no polynomial-time algorithm inverts is a
   total `NP` search problem outside `FP`, so `TFNP ⊄ FP`.
4. **Weak-system finite incompleteness (`resK_reflection_incompleteness`,
   `ac0Frege_reflection_incompleteness`):** the unconditional separations `Res(k) ⊊ Res(k + 1)`
   and `Res(k) ⊊ AC⁰-Frege_d` imply that `Res(k)` has no polynomial-size proofs of any
   instantiable reflection principle of the stronger system, while the reflection extension
   `Res(k) + Ref` proves it and is strictly stronger: the finite-domain pattern of Gödel's
   theorem, realized by concrete lower bounds.
5. **The open boundary (`pudlak_conjectures_open_boundary`):** each conjecture is a universal
   statement over all proof systems, pairs, or problems (`conjCON_iff_forall_not_optimal` and
   its relatives), while every known weak-system lower bound refutes optimality of one specific
   system. The module records, beside this, the relativization and natural-proofs barriers
   proved in `PNP.GrandBarrierSynthesis`.

## Scope

The cryptographic hypotheses are worst-case forms (no algorithm or circuit family succeeds on all
inputs); they are implied by the usual average-case definitions. None of the hypotheses is proved,
and no conjecture is claimed.
-/

set_option autoImplicit false

namespace PNP.PudlakCryptographicAndOracleSeparations

open PNP.OptimalProofSystems
open PNP.HeytingRefutationLattice (fstWord sndWord pairWord isPairWord fstWord_pairWord
  sndWord_pairWord isPairWord_pairWord PolyTimeFn InFP polyTimeFn_eq polyTimeFn_comp
  polyTimeFn_fst polyTimeFn_snd)
open PNP.HeytingFPBinaryBridge (CorePolyTimeFn core_const core_comp core_eq core_iteBool core_fst
  core_snd corePolyTimeFn_iff_bmPolyTimeFn bmPolyTimeFn_isPairWord)
open PNP.PolyTimeTransducerBridge (pairWord_eq_pairProof)
open PNP.ConstructiveKarpLipton (InPPoly)
open PNP.DisjointNPPairsCore (DisjNPPair DisjNPReduces IsSeparableInP IsSeparableInPPoly
  Separates isSeparableInPPoly_of_isSeparableInP isSeparableInPPoly_of_reduces
  p_eq_np_implies_all_disjNP_separable)
open PNP.CanonicalPairsAndOptimalSystems (canonicalPair inBM_NP_of_polyCheck IsWeaklyAutomatizable
  HasPPolyCanonicalSeparator hasPPolyCanonicalSeparator_of_weaklyAutomatizable
  optimal_proofSystem_implies_complete_for_all_disjNP)
open PNP.FiniteDomainIncompletenessConjecturesCore
open PNP.FinitisticConsistencyAndRefCore
open PNP.FinitisticConsistencyAndRefCore.ProofRel
open PNP.KrajicekDiagonalizationHierarchy (addRef addRef_strict polyProvesRef_addRef
  simulates_addRef_base resK_succ_strict resK_below_ac0Frege ofCNFSystem cnfLang)
open PNP.ResKCoreAndHierarchy (resKSystem)
open PNP.ParisWilkieAC0FregeIndependence (ac0PKFregeSystem)

/-! ## Section 1: Injective Functions With Hard-Core Predicates -/

/-- A polynomial-time, length-honest, injective function `f` with a polynomial-time predicate
`hc` on its inputs. -/
structure InjectiveWithPredicate where
  -- The function.
  f : Word → Word
  -- The predicate on inputs.
  hc : Word → Bool
  -- `f` is polynomial-time.
  poly_f : CorePolyTimeFn f
  -- `hc` is polynomial-time.
  poly_hc : CorePolyTimeFn (fun x => [hc x])
  -- `f` is injective.
  injective : Function.Injective f
  -- `f` is length-honest: inputs are polynomially bounded by output length.
  honest : ∃ c k : Nat, ∀ x : Word, x.length ≤ c * ((f x).length + 1) ^ k

/-- **Worst-case hard-core hardness:** no polynomial-size circuit family computes `hc x` from
`f x` on every input. -/
def HardcoreHard (F : InjectiveWithPredicate) : Prop :=
  ¬ ∃ S : Word → Bool, InPPoly S ∧ ∀ x : Word, S (F.f x) = F.hc x

/-- The image of the inputs with predicate value `b`. -/
noncomputable def owfLang (F : InjectiveWithPredicate) (b : Bool) (y : Word) : Bool := by
  classical
  exact decide (∃ x : Word, F.f x = y ∧ F.hc x = b)

/-- Characterization of `owfLang`. -/
theorem owfLang_eq_true_iff (F : InjectiveWithPredicate) (b : Bool) (y : Word) :
    owfLang F b y = true ↔ ∃ x : Word, F.f x = y ∧ F.hc x = b := by
  unfold owfLang
  simp only [decide_eq_true_eq]

/-- The witness check `f(pf) = y ∧ hc(pf) = b` on paired inputs. -/
def owfCheck (F : InjectiveWithPredicate) (b : Bool) (w : Word) : Bool :=
  isPairWord w && (F.f (sndWord w) == fstWord w) && (F.hc (sndWord w) == b)

private theorem core_and' {p q : Word → Bool} (hp : CorePolyTimeFn (fun x => [p x]))
    (hq : CorePolyTimeFn (fun x => [q x])) : CorePolyTimeFn (fun x => [p x && q x]) :=
  (core_iteBool hp hq (core_const [false])).of_eq fun x => by cases p x <;> rfl

private theorem core_beq_const {p : Word → Bool} (hp : CorePolyTimeFn (fun x => [p x]))
    (b : Bool) : CorePolyTimeFn (fun x => [p x == b]) :=
  (core_iteBool hp (core_const [b]) (core_const [!b])).of_eq fun x => by
    cases p x <;> cases b <;> rfl

/-- The witness check is polynomial-time. -/
theorem core_owfCheck (F : InjectiveWithPredicate) (b : Bool) :
    CorePolyTimeFn (fun w => [owfCheck F b w]) := by
  have h1 : CorePolyTimeFn (fun u : Word => [isPairWord u]) :=
    (corePolyTimeFn_iff_bmPolyTimeFn _).mpr bmPolyTimeFn_isPairWord
  have h2 : CorePolyTimeFn (fun w : Word => [F.f (sndWord w) == fstWord w]) :=
    core_eq (core_comp F.poly_f core_snd) core_fst
  have h3 : CorePolyTimeFn (fun w : Word => [F.hc (sndWord w) == b]) :=
    core_beq_const (p := fun w => F.hc (sndWord w)) (core_comp F.poly_hc core_snd) b
  exact core_and' (core_and' h1 h2) h3

/-- Each image language `owfLang F b` lies in `NP`, with the preimage as witness. -/
theorem inBM_NP_owfLang (F : InjectiveWithPredicate) (b : Bool) :
    UniversalMachineNKt.InBM_NP (owfLang F b) := by
  obtain ⟨c, k, hhon⟩ := F.honest
  refine inBM_NP_of_polyCheck (owfCheck F b) (core_owfCheck F b) c k (fun y pf h => ?_)
    (fun y hy => ?_)
  · rw [← pairWord_eq_pairProof] at h
    simp only [owfCheck, fstWord_pairWord, sndWord_pairWord, Bool.and_eq_true, beq_iff_eq] at h
    exact (owfLang_eq_true_iff F b y).mpr ⟨pf, h.1.2, h.2⟩
  · obtain ⟨x, hfx, hcx⟩ := (owfLang_eq_true_iff F b y).mp hy
    refine ⟨x, hfx ▸ hhon x, ?_⟩
    rw [← pairWord_eq_pairProof]
    simp [owfCheck, isPairWord_pairWord, hfx, hcx]

/-- Injectivity makes the two image languages disjoint. -/
theorem owfLang_disjoint (F : InjectiveWithPredicate) (y : Word)
    (h : owfLang F true y = true) : owfLang F false y = false := by
  cases h' : owfLang F false y with
  | false => rfl
  | true =>
      obtain ⟨x, hfx, hcx⟩ := (owfLang_eq_true_iff F true y).mp h
      obtain ⟨x', hfx', hcx'⟩ := (owfLang_eq_true_iff F false y).mp h'
      have hxx : x = x' := F.injective (hfx.trans hfx'.symm)
      rw [hxx, hcx'] at hcx
      cases hcx

/-- The disjoint `NP` pair `({f(x) : hc(x) = 1}, {f(x) : hc(x) = 0})`. -/
noncomputable def owfPair (F : InjectiveWithPredicate) : DisjNPPair where
  L₀ := owfLang F true
  L₁ := owfLang F false
  np₀ := inBM_NP_owfLang F true
  np₁ := inBM_NP_owfLang F false
  disjoint := owfLang_disjoint F

/-- A separator of `owfPair F` computes the predicate from the image. -/
theorem separates_owfPair_computes_hc {F : InjectiveWithPredicate} {S : Word → Bool}
    (hS : Separates (owfPair F) S) (x : Word) : S (F.f x) = F.hc x := by
  cases hcx : F.hc x
  · exact hS.2 _ ((owfLang_eq_true_iff F false _).mpr ⟨x, rfl, hcx⟩)
  · exact hS.1 _ ((owfLang_eq_true_iff F true _).mpr ⟨x, rfl, hcx⟩)

/-- **Hard-core hardness gives a hard disjoint `NP` pair:** `owfPair F` is separable neither in
`P/poly` nor in `P`. -/
theorem owf_implies_hard_disjoint_np_pair {F : InjectiveWithPredicate} (hF : HardcoreHard F) :
    ¬ IsSeparableInPPoly (owfPair F) ∧ ¬ IsSeparableInP (owfPair F) := by
  have hP : ¬ IsSeparableInPPoly (owfPair F) := fun ⟨S, hS, hsep⟩ =>
    hF ⟨S, hS, separates_owfPair_computes_hc hsep⟩
  exact ⟨hP, fun h => hP (isSeparableInPPoly_of_isSeparableInP h)⟩

/-- A hard disjoint `NP` pair exists under hard-core hardness. -/
theorem owf_exists_hard_pair {F : InjectiveWithPredicate} (hF : HardcoreHard F) :
    ∃ P : DisjNPPair, ¬ IsSeparableInPPoly P ∧ ¬ IsSeparableInP P :=
  ⟨owfPair F, owf_implies_hard_disjoint_np_pair hF⟩

/-! ## Section 2: Hard Pairs, Automatizability, and `P ≠ NP` -/

/-- **Hard pairs block weak automatizability:** if a pair that is not `P/poly`-separable reduces
to the canonical pair of `V`, then `V` has no `P/poly` canonical separator and is not weakly
automatizable. -/
theorem hard_pair_not_weaklyAutomatizable {P : DisjNPPair} (hP : ¬ IsSeparableInPPoly P)
    {V : CookReckhowVerifier} (hred : DisjNPReduces P (canonicalPair V)) :
    ¬ HasPPolyCanonicalSeparator V ∧ ¬ IsWeaklyAutomatizable V := by
  have h1 : ¬ HasPPolyCanonicalSeparator V := fun hS => hP (isSeparableInPPoly_of_reduces hred hS)
  exact ⟨h1, fun hW => h1 (hasPPolyCanonicalSeparator_of_weaklyAutomatizable hW)⟩

/-- A pair that is not `P`-separable refutes `P = NP`. -/
theorem hard_pair_implies_conjNE {P : DisjNPPair} (hP : ¬ IsSeparableInP P) : ConjNE :=
  fun hPNP => hP (p_eq_np_implies_all_disjNP_separable hPNP P)

/-- Under hard-core hardness, no optimal proof system is weakly automatizable or has a `P/poly`
canonical separator. -/
theorem owf_optimal_not_weaklyAutomatizable {F : InjectiveWithPredicate} (hF : HardcoreHard F)
    {U : CookReckhowVerifier} (hU : IsOptimalProofSystem U) :
    ¬ HasPPolyCanonicalSeparator U ∧ ¬ IsWeaklyAutomatizable U :=
  hard_pair_not_weaklyAutomatizable (owf_implies_hard_disjoint_np_pair hF).1
    (optimal_proofSystem_implies_complete_for_all_disjNP hU _)

/-- Under hard-core hardness, `P ≠ NP`. -/
theorem owf_implies_conjNE {F : InjectiveWithPredicate} (hF : HardcoreHard F) : ConjNE :=
  hard_pair_implies_conjNE (owf_implies_hard_disjoint_np_pair hF).2

/-- Under hard-core hardness, every proof system to whose canonical pair `owfPair F` reduces
(for instance one with polynomial-size proofs of the disjointness of the pair) fails to be weakly
automatizable. -/
theorem owf_short_disjointness_proofs_not_weaklyAutomatizable {F : InjectiveWithPredicate}
    (hF : HardcoreHard F) {V : CookReckhowVerifier}
    (hred : DisjNPReduces (owfPair F) (canonicalPair V)) :
    ¬ HasPPolyCanonicalSeparator V ∧ ¬ IsWeaklyAutomatizable V :=
  hard_pair_not_weaklyAutomatizable (owf_implies_hard_disjoint_np_pair hF).1 hred

/-! ## Section 3: One-Way Permutations and Total Search Problems -/

/-- A length-preserving polynomial-time permutation of binary words. -/
structure LengthPreservingPermutation where
  -- The permutation.
  f : Word → Word
  -- `f` is polynomial-time.
  poly_f : PolyTimeFn f
  -- `f` is a bijection.
  bijective : Function.Bijective f
  -- `f` preserves length.
  length_preserving : ∀ x : Word, (f x).length = x.length

/-- **Worst-case one-wayness:** no polynomial-time algorithm inverts `f` on every input. -/
def OneWay (F : LengthPreservingPermutation) : Prop :=
  ¬ ∃ g : Word → Word, PolyTimeFn g ∧ ∀ y : Word, F.f (g y) = y

/-- The total search problem of inverting `f`: given `y`, find `x` with `f x = y`. -/
def invertTFNP (F : LengthPreservingPermutation) : TFNPProblem where
  rel y x := F.f x = y
  verify y x := F.f x == y
  verify_poly := polyTimeFn_eq (polyTimeFn_comp F.poly_f polyTimeFn_snd) polyTimeFn_fst
  verify_spec := fun _ _ => beq_iff_eq.symm
  polyBound := ⟨1, 1, fun y x (h : F.f x = y) => by
    rw [← h, F.length_preserving]; simp only [Nat.pow_one, Nat.one_mul]; omega⟩
  total := fun y => F.bijective.2 y

/-- Solving `invertTFNP F` in polynomial time is exactly inverting `f` in polynomial time. -/
theorem invertTFNP_inFP_iff (F : LengthPreservingPermutation) :
    InFP (invertTFNP F).search ↔ ∃ g : Word → Word, PolyTimeFn g ∧ ∀ y : Word, F.f (g y) = y :=
  Iff.rfl

/-- **One-way permutations give hard total search problems:** `invertTFNP F` is outside `FP`,
so `TFNP ⊄ FP` and `botTFNP` is not complete. -/
theorem owp_implies_hard_tfnp {F : LengthPreservingPermutation} (hF : OneWay F) :
    ¬ InFP (invertTFNP F).search ∧ ¬ TFNPInFP ∧ ¬ IsCompleteTFNP botTFNP :=
  have h1 : ¬ InFP (invertTFNP F).search := fun h => hF ((invertTFNP_inFP_iff F).mp h)
  have h2 : ¬ TFNPInFP := fun h => h1 (h _)
  ⟨h1, h2, fun h => h2 (botTFNP_complete_iff_tfnpInFP.mp h)⟩

/-- Under the search-to-decision interface, a one-way permutation refutes `P = NP`. -/
theorem owp_implies_conjNE_of_bridge (hB : SearchToDecisionBridge)
    {F : LengthPreservingPermutation} (hF : OneWay F) : ConjNE :=
  fun hP => (owp_implies_hard_tfnp hF).2.1 (hB hP)

/-! ## Section 4: Weak-System Finite Incompleteness -/

/-- **Reflection incompleteness from a separation:** if `P` does not simulate `Q`, then `P` has no
polynomial-size proofs of any reflection principle of `Q` that `P` can instantiate, while the
reflection extension `P + Ref_Q` proves it polynomially and is strictly stronger than `P`. -/
theorem reflection_incompleteness_of_not_simulates {L : PropLanguage} {P Q : ProofRel L}
    (hns : ¬ Simulates P Q) (R : RefData Q) (hInst : Instantiates P R) :
    ¬ PolyProvesRef P R ∧ PolyProvesRef (addRef P R) R ∧
      Simulates (addRef P R) P ∧ ¬ Simulates P (addRef P R) := by
  have hR : ¬ PolyProvesRef P R := fun h => hns (simulates_of_polyProvesRef h hInst)
  exact ⟨hR, polyProvesRef_addRef P R, addRef_strict hR⟩

/-- **`Res(k)` cannot reflect `Res(k + 1)`:** for every `k ≥ 1` and every reflection principle of
`Res(k + 1)` that `Res(k)` can instantiate, `Res(k)` has no polynomial-size proofs of it, while
`Res(k) + Ref_{Res(k+1)}` does and is strictly stronger than `Res(k)`. -/
theorem resK_reflection_incompleteness (k : Nat) (hk : 1 ≤ k)
    (R : RefData (ofCNFSystem (resKSystem (k + 1))))
    (hInst : Instantiates (ofCNFSystem (resKSystem k)) R) :
    ¬ PolyProvesRef (ofCNFSystem (resKSystem k)) R ∧
      PolyProvesRef (addRef (ofCNFSystem (resKSystem k)) R) R ∧
      Simulates (addRef (ofCNFSystem (resKSystem k)) R) (ofCNFSystem (resKSystem k)) ∧
      ¬ Simulates (ofCNFSystem (resKSystem k)) (addRef (ofCNFSystem (resKSystem k)) R) :=
  reflection_incompleteness_of_not_simulates (resK_succ_strict k hk).2 R hInst

/-- **`Res(k)` cannot reflect `AC⁰-Frege_d`:** for `k, d ≥ 1` and every reflection principle of
depth-`d` `AC⁰`-Frege that `Res(k)` can instantiate, `Res(k)` has no polynomial-size proofs of
it. -/
theorem ac0Frege_reflection_incompleteness (k d : Nat) (hk : 1 ≤ k) (hd : 1 ≤ d)
    (R : RefData (ofCNFSystem (ac0PKFregeSystem d)))
    (hInst : Instantiates (ofCNFSystem (resKSystem k)) R) :
    ¬ PolyProvesRef (ofCNFSystem (resKSystem k)) R ∧
      ¬ Simulates (ofCNFSystem (resKSystem k)) (addRef (ofCNFSystem (resKSystem k)) R) :=
  let h := reflection_incompleteness_of_not_simulates (resK_below_ac0Frege k d hk hd).2 R hInst
  ⟨h.1, h.2.2.2⟩

/-- No member of the `Res(k)` hierarchy is optimal for the hierarchy: `Res(k)` fails to simulate
`Res(k + 1)`. -/
theorem resK_not_optimal_in_hierarchy (k : Nat) (hk : 1 ≤ k) :
    ¬ OptimalIn (fun P : ProofRel cnfLang => ∃ j : Nat, 1 ≤ j ∧ P = ofCNFSystem (resKSystem j))
      (ofCNFSystem (resKSystem k)) :=
  fun h => (resK_succ_strict k hk).2 (h _ ⟨k + 1, by omega, rfl⟩)

/-! ## Section 5: The Open Boundary -/

/-- `CON` is the universal statement that every proof system fails to simulate some proof
system. -/
theorem conjCON_iff_forall_not_optimal :
    ConjCON ↔ ∀ U : CookReckhowVerifier, ∃ V : CookReckhowVerifier, ¬ optimalSimulates U V := by
  constructor
  · intro h U
    exact Classical.byContradiction fun hne =>
      h ⟨U, fun V => Classical.byContradiction fun hs => hne ⟨V, hs⟩⟩
  · rintro h ⟨U, hU⟩
    obtain ⟨V, hV⟩ := h U
    exact hV (hU V)

/-- `CON_p` is the universal statement that every proof system fails to `p`-simulate some proof
system. -/
theorem conjCONp_iff_forall_not_pOptimal :
    ConjCONp ↔ ∀ U : CookReckhowVerifier, ∃ V : CookReckhowVerifier, ¬ pSimulates U V := by
  constructor
  · intro h U
    exact Classical.byContradiction fun hne =>
      h ⟨U, fun V => Classical.byContradiction fun hs => hne ⟨V, hs⟩⟩
  · rintro h ⟨U, hU⟩
    obtain ⟨V, hV⟩ := h U
    exact hV (hU V)

/-- `DISJ` is the universal statement that every disjoint `NP` pair misses some reduction. -/
theorem conjDISJ_iff_forall_not_complete :
    ConjDISJ ↔ ∀ P : DisjNPPair, ∃ Q : DisjNPPair, ¬ DisjNPReduces Q P := by
  constructor
  · intro h P
    exact Classical.byContradiction fun hne =>
      h ⟨P, fun Q => Classical.byContradiction fun hs => hne ⟨Q, hs⟩⟩
  · rintro h ⟨P, hP⟩
    obtain ⟨Q, hQ⟩ := h P
    exact hQ (hP Q)

/-- `TFNP` is the universal statement that every total `NP` search problem misses some
reduction. -/
theorem conjTFNP_iff_forall_not_complete :
    ConjTFNP ↔ ∀ R : TFNPProblem, ∃ S : TFNPProblem, ¬ PNP.HeytingRefutationLattice.PolyReduces
      S.search R.search := by
  constructor
  · intro h R
    exact Classical.byContradiction fun hne =>
      h ⟨R, fun S => Classical.byContradiction fun hs => hne ⟨S, hs⟩⟩
  · rintro h ⟨R, hR⟩
    obtain ⟨S, hS⟩ := h R
    exact hS (hR S)

/-- `SAT` (`NP ≠ coNP`) is the universal statement that no proof system is polynomially
bounded. -/
theorem conjSAT_iff_forall_not_polyBounded :
    ConjSAT ↔ ∀ V : CookReckhowVerifier, ¬ PolyBoundedProofs V :=
  ⟨fun h V hV => h ⟨V, hV⟩, fun h ⟨V, hV⟩ => h V hV⟩

/-- A single non-simulated system refutes the optimality of one specific system only: this is
what each concrete weak-system separation provides. -/
theorem single_separation_refutes_one_system {U V : CookReckhowVerifier}
    (h : ¬ optimalSimulates U V) : ¬ IsOptimalProofSystem U :=
  fun hU => h (hU V)

open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic in
/-- **The open boundary of Pudlák's conjectures.** Each conjecture is a universal statement over
all proof systems, pairs, or problems; concrete separations refute optimality one system at a
time (as for `Res(k)` within its hierarchy); and the relativization and natural-proofs barriers
of `PNP.GrandBarrierSynthesis` hold: a concrete oracle relative to which the four `SAT` questions
of the repository fail, and the Razborov–Rudich barrier against natural properties under secure
pseudorandom function ensembles. -/
theorem pudlak_conjectures_open_boundary [Entailment.Consistent Peano] :
    (ConjCON ↔ ∀ U : CookReckhowVerifier, ∃ V : CookReckhowVerifier, ¬ optimalSimulates U V)
    ∧ (ConjCONp ↔ ∀ U : CookReckhowVerifier, ∃ V : CookReckhowVerifier, ¬ pSimulates U V)
    ∧ (ConjDISJ ↔ ∀ P : DisjNPPair, ∃ Q : DisjNPPair, ¬ DisjNPReduces Q P)
    ∧ (ConjSAT ↔ ∀ V : CookReckhowVerifier, ¬ PolyBoundedProofs V)
    ∧ (∀ k : Nat, 1 ≤ k → ¬ OptimalIn
        (fun P : ProofRel cnfLang => ∃ j : Nat, 1 ≤ j ∧ P = ofCNFSystem (resKSystem j))
        (ofCNFSystem (resKSystem k)))
    ∧ (¬ PNP.OracleCounterexample.RelativizedQ1 ∧ ¬ PNP.OracleCounterexample.RelativizedQ2 ∧
        ¬ PNP.OracleCounterexample.RelativizedQ3 ∧ ¬ PNP.OracleCounterexample.RelativizedQ4)
    ∧ (∀ {S invDenom : Nat → Nat} (F : PNP.NaturalProofsBarrier.PRFEnsemble S),
        PNP.NaturalProofsBarrier.PRFSecure F invDenom →
        ∀ P : PNP.NaturalProofsBarrier.TruthTableProperty,
          ¬ (PNP.NaturalProofsBarrier.ConstructiveProperty P ∧
            PNP.NaturalProofsBarrier.LargeDensity P invDenom ∧
            PNP.NaturalProofsBarrier.UsefulAgainstBitSize P S)) := by
  obtain ⟨⟨⟨_, h1, h2, h3, h4, _⟩, _⟩, ⟨hnat, _⟩, _⟩ :=
    PNP.GrandBarrierSynthesis.four_barrier_and_escape_route_synthesis
  exact ⟨conjCON_iff_forall_not_optimal, conjCONp_iff_forall_not_pOptimal,
    conjDISJ_iff_forall_not_complete, conjSAT_iff_forall_not_polyBounded,
    resK_not_optimal_in_hierarchy, ⟨h1, h2, h3, h4⟩, hnat⟩

end PNP.PudlakCryptographicAndOracleSeparations
