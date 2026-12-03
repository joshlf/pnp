/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.FS11CoNPPolyCollapseAndPCPTheorem
import PNP.ConstructiveKarpLipton

/-!
# Atlas: Infeasibility of Instance Compression and Succinct `PCP`s (Fortnow–Santhanam 2011)

This capstone bundles the four-module development of

> Lance Fortnow and Rahul Santhanam, *Infeasibility of instance compression and succinct PCPs for
> NP*, Journal of Computer and System Sciences 77(1):91–106, 2011
> (doi:10.1016/j.jcss.2010.06.007; preliminary version in STOC 2008, pp. 133–142).

## Pillars

1. `PNP.FS11InstanceCompressionCore`: block-tuple encoding, `OR`/`AND`-compressors and
   distillations, randomized distillation, parameterized compression, kernelization, and the
   Bodlaender–Downey–Fellows–Hermelin `OR`-composition, with non-vacuity witnesses.
2. `PNP.FS11ORDistillationCoverCore`: the heavy-fiber / covered-set halving argument and the greedy
   cover by at most `n + 1` advice strings outside the target set.
3. `PNP.FS11CoNPPolyCollapseAndPCPTheorem`: an explicit polynomial-time verifier proving
   `OR`-distillation ⇒ `coNP/poly`, the third-level collapse via
   `PNP.YapThirdLevelCollapseCore`, and the succinct `PCP` theorem.
4. This atlas: the bundled statement `fs11Atlas`, the contrapositive "infeasibility" forms, and the
   comparison with the second-level Karp–Lipton collapse of `PNP.ConstructiveKarpLipton`.

## Scope and caveats

* **Complexity model.** "Polynomial time" means `PNP.HeytingFPBinaryBridge.BMPolyTimeFn` (clocked
  `BinaryMachine` transducers), and `coNP/poly`, `Σ₃ᵖ`, `Π₃ᵖ` are the classes `InCoNPPoly`,
  `InBM_Sigma3`, `InBM_Pi3` of the imported modules. The covering lemma itself is purely
  combinatorial and holds for every distillation map and every target set, computable or not.
* **`OR` versus `AND`.** The covering argument handles `OR`-distillations (and, dually,
  `AND`-distillations of complements, giving `NP/poly`). That `AND`-distillations of `NP`-complete
  problems also collapse the hierarchy is a later theorem of Drucker (SIAM J. Comput. 2015) and is
  not formalized here.
* **Succinct `PCP` model.** The verifier is non-adaptive with perfect completeness and soundness
  `1/2`; its proof length depends only on the witness-length parameter. The witness-preserving
  `OR`-composition (for `SAT`: disjunction over shared variables) and polynomial-time computability
  of the composed map are hypotheses.
* **Randomized distillation.** Defined, with deterministic distillations as instances; the
  randomized version of the `coNP/poly` theorem is not formalized.
* **Open problem.** Non-collapse of the polynomial hierarchy is a conjecture. The infeasibility
  results below are conditional on it (`Σ₃ᵖ ≠ Π₃ᵖ`), exactly as in the paper.
-/

namespace PNP.InstanceCompressionFS11Atlas

open PNP.FS11InstanceCompressionCore
open PNP.FS11ORDistillationCoverCore
open PNP.FS11CoNPPolyCollapseAndPCPTheorem
open PNP.HeytingFPBinaryBridge (BMPolyTimeFn)
open PNP.BogdanovTrevisanAMDerandCore (InNPPoly InCoNPPoly)

/-- The clocked third level of the polynomial hierarchy collapses: `Σ₃ᵖ = Π₃ᵖ`. -/
def ThirdLevelCollapse : Prop :=
  ∀ L : Word → Bool, ClockedAlternationCore.InBM_Sigma3 L ↔ YapThirdLevelCollapseCore.InBM_Pi3 L

/-- The bundled Fortnow–Santhanam (2011) development. -/
structure FS11Atlas : Prop where
  -- Covering lemma: an `OR`-distillation yields at most `n + 1` advice strings outside `B`
  -- covering all no-instances of length `n`.
  cover : ∀ {L : Word → Bool} {B : Word → Prop} {f : Word → Word} {p : ℕ → ℕ},
    IsORDistillation L B f p → ∀ n : ℕ,
      ∃ ys : List Word, ys.length ≤ n + 1 ∧ (∀ y ∈ ys, y.length ≤ p n ∧ ¬B y) ∧
        ∀ x : Word, x.length = n → L x = false →
          ∃ zs : List Word, BlockTuple n zs ∧ zs.length = p n + 1 ∧ x ∈ zs ∧
            f (tupleWord n zs) ∈ ys
  -- Theorem 1: polynomial-time `OR`-distillation ⇒ `coNP/poly`.
  coNPPoly : ∀ L : Word → Bool, HasPolyORDistillation L → InCoNPPoly L
  -- Dual: polynomial-time `AND`-distillation ⇒ `NP/poly`.
  npPoly : ∀ L : Word → Bool, HasPolyANDDistillation L → InNPPoly L
  -- Theorem 2: an `OR`-distillation of `SAT` collapses the hierarchy to the third level.
  satCollapse : HasPolyORDistillation SATCertificate.satWord → ThirdLevelCollapse
  -- Kernel form: `OR`-composition plus polynomial kernel (both polynomial-time) ⇒ `coNP/poly`.
  kernel : ∀ {L : Word → Bool} {κ : Word → ℕ} {g K : Word → Word} {c a d b : ℕ},
    LengthBoundedParam κ → IsORComposition L κ g (polyBound d b) → BMPolyTimeFn g →
      IsKernelization L κ K (polyBound c a) → BMPolyTimeFn K → InCoNPPoly L
  -- Theorem 3: succinct `PCP` plus witness-preserving `OR`-composition ⇒ `OR`-distillation.
  pcp : ∀ {L : Word → Bool} {wit : Word → ℕ} {q : ℕ} {ℓ : ℕ → ℕ} {c k : ℕ}
    (P : SuccinctPCP L wit q ℓ), LengthBoundedParam wit → ∀ {g : Word → Word},
      IsORComposition L wit g (fun k => k) → (∀ w, ℓ w ≤ polyBound c k w) →
        IsORDistillation L (CSPWord q) (fun e => pcpCompress P (g e))
          (polyBound (c + 1 + c ^ q * 2 ^ 2 ^ q) (k * (q + 1)))
  -- Non-vacuity: every language has a non-uniform constant-size `OR`-distillation, and the
  -- trivial languages have polynomial-time ones.
  nonvacuous : (∀ L : Word → Bool, ∃ (B : Word → Prop) (f : Word → Word),
      IsORDistillation L B f (polyBound 1 0)) ∧
    HasPolyORDistillation (fun _ => false) ∧ HasPolyORDistillation (fun _ => true)

/-- **The Fortnow–Santhanam atlas holds.** -/
theorem fs11Atlas : FS11Atlas where
  cover := fun hf n => orDistillation_advice hf n
  coNPPoly := fun _ h => hasPolyORDistillation_implies_inCoNPPoly h
  npPoly := fun _ h => hasPolyANDDistillation_implies_inNPPoly h
  satCollapse := fun h L => satWord_hasPolyORDistillation_sigma3_iff_pi3 h L
  kernel := fun hκ hg hgp hK hKp => orComposition_kernel_implies_inCoNPPoly hκ hg hgp hK hKp
  pcp := fun P hκ _ hg hℓ => succinctPCP_orComposition_isORDistillation P hκ hg hℓ
  nonvacuous := ⟨exists_orDistillation_const, hasPolyORDistillation_false,
    hasPolyORDistillation_true⟩

/-! ## Infeasibility forms (conditional on non-collapse) -/

/-- **Infeasibility of `OR`-distillation for `SAT`.** If some clocked `Π₃ᵖ` language is not in
`Σ₃ᵖ`, then `SAT` has no polynomial-time `OR`-distillation into any target set. -/
theorem no_polyORDistillation_satWord
    (hsep : ∃ L : Word → Bool, YapThirdLevelCollapseCore.InBM_Pi3 L ∧
      ¬ClockedAlternationCore.InBM_Sigma3 L) :
    ¬HasPolyORDistillation SATCertificate.satWord := by
  intro h
  obtain ⟨L, hpi, hsig⟩ := hsep
  exact hsig (satWord_hasPolyORDistillation_pi3_subset_sigma3 h hpi)

/-- If `SAT` is not in `coNP/poly`, then `SAT` has no polynomial-time `OR`-distillation. -/
theorem no_polyORDistillation_of_not_inCoNPPoly {L : Word → Bool} (h : ¬InCoNPPoly L) :
    ¬HasPolyORDistillation L :=
  fun hd => h (hasPolyORDistillation_implies_inCoNPPoly hd)

/-- **No polynomial kernels for `OR`-compositional `SAT` parameterizations.** Under `Σ₃ᵖ ≠ Π₃ᵖ`,
no length-bounded parameterization of `SAT` has both a polynomial-time `OR`-composition and a
polynomial-time polynomial kernel. -/
theorem no_poly_kernel_satWord
    (hsep : ∃ L : Word → Bool, YapThirdLevelCollapseCore.InBM_Pi3 L ∧
      ¬ClockedAlternationCore.InBM_Sigma3 L)
    {κ : Word → ℕ} {g K : Word → Word} {c a d b : ℕ} (hκ : LengthBoundedParam κ)
    (hg : IsORComposition SATCertificate.satWord κ g (polyBound d b)) (hgp : BMPolyTimeFn g)
    (hKp : BMPolyTimeFn K) : ¬IsKernelization SATCertificate.satWord κ K (polyBound c a) :=
  fun hK => no_polyORDistillation_satWord hsep (hasPolyORDistillation_of_kernel hκ hg hgp hK hKp)

/-- **No polynomial compressions for `OR`-compositional `SAT` parameterizations** (into any target
set), under `Σ₃ᵖ ≠ Π₃ᵖ`. -/
theorem no_poly_compression_satWord
    (hsep : ∃ L : Word → Bool, YapThirdLevelCollapseCore.InBM_Pi3 L ∧
      ¬ClockedAlternationCore.InBM_Sigma3 L)
    {κ : Word → ℕ} {B : Word → Prop} {g C : Word → Word} {c a d b : ℕ}
    (hκ : LengthBoundedParam κ)
    (hg : IsORComposition SATCertificate.satWord κ g (polyBound d b)) (hgp : BMPolyTimeFn g)
    (hCp : BMPolyTimeFn C) : ¬IsCompression SATCertificate.satWord κ B C (polyBound c a) :=
  fun hC =>
    no_polyORDistillation_satWord hsep (hasPolyORDistillation_of_composition hκ hg hgp hC hCp)

/-- **Infeasibility of succinct `PCP`s for `SAT`.** Under `Σ₃ᵖ ≠ Π₃ᵖ`, there is no polynomial-time
succinct `PCP` for `SAT` with polynomial proof length in the witness length, given a
witness-preserving `OR`-composition. -/
theorem no_succinctPCP_satWord
    (hsep : ∃ L : Word → Bool, YapThirdLevelCollapseCore.InBM_Pi3 L ∧
      ¬ClockedAlternationCore.InBM_Sigma3 L)
    {wit : Word → ℕ} {q : ℕ} {ℓ : ℕ → ℕ} {c k : ℕ} (P : SuccinctPCP SATCertificate.satWord wit q ℓ)
    (hκ : LengthBoundedParam wit) {g : Word → Word}
    (hg : IsORComposition SATCertificate.satWord wit g (fun k => k))
    (hℓ : ∀ w, ℓ w ≤ polyBound c k w) : ¬BMPolyTimeFn (fun e => pcpCompress P (g e)) := by
  intro hpoly
  obtain ⟨L, hpi, hsig⟩ := hsep
  exact hsig ((satWord_succinctPCP_sigma3_iff_pi3 P hκ hg hℓ hpoly L).mpr hpi)

/-! ## Comparison with the Karp–Lipton collapse -/

/-- **Advice-collapse ladder.** Two advice hypotheses on `SAT` and the levels they collapse:
`SAT ∈ P/poly` gives the self-reducible `Π₂ ↔ Σ₂` normal form of `PNP.ConstructiveKarpLipton`,
while an `OR`-distillation of `SAT` (which only yields `SAT ∈ coNP/poly`) gives `Σ₃ᵖ = Π₃ᵖ`. -/
theorem advice_collapse_ladder :
    (ConstructiveKarpLipton.InPPoly SATCertificate.satWord →
      ∃ c k : ℕ, ∀ (n₁ n₂ : ℕ) (φ : FiniteSearch.Formula (n₁ + n₂)),
        ConstructiveKarpLipton.evalPi2 n₁ n₂ φ = true ↔
          ∃ Cs : List OracleCircuit.Circuit,
            Cs.length = (SATCertificate.encodeFormula φ).length + 1 ∧
            (∀ (m : ℕ) (hm : m < Cs.length),
              (OracleCircuit.encode Cs[m]).length ≤ c * (m + 1) ^ k) ∧
            ∀ (u : Word) (hu : u.length = n₁),
              (ConstructiveKarpLipton.restrictMany φ u hu).eval
                (fun i => OracleCircuit.lookup
                  (ConstructiveKarpLipton.circuitSelfReduce Cs
                    (ConstructiveKarpLipton.restrictMany φ u hu)) i) = true) ∧
    (HasPolyORDistillation SATCertificate.satWord → ThirdLevelCollapse) :=
  ⟨ConstructiveKarpLipton.inPPoly_satWord_imp_pi2_iff_sigma2,
    fun h L => satWord_hasPolyORDistillation_sigma3_iff_pi3 h L⟩

/-- The advice used by the Fortnow–Santhanam verifier is drawn from the explicit enumeration
`ConstructiveKarpLipton.wordsUpTo` of short words: every advice string has length at most the
distillation's output length, so it occurs in `wordsUpTo (p n)`. -/
theorem advice_mem_wordsUpTo {L : Word → Bool} {B : Word → Prop} {f : Word → Word} {p : ℕ → ℕ}
    (hf : IsORDistillation L B f p) (n : ℕ) :
    ∀ y ∈ fs11Advice hf n, y ∈ ConstructiveKarpLipton.wordsUpTo (p n) := fun y hy =>
  (ConstructiveKarpLipton.mem_wordsUpTo_iff _ _).mpr ((fs11Advice_spec hf n).2.1 y hy).1

end PNP.InstanceCompressionFS11Atlas
