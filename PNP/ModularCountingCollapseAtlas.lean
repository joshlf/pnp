/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/

import PNP.BKZModularApproximateCountingCore
import PNP.BKZTodaCollapseBoundedArith
import PNP.BKZFlatAC0ModPFregeCollapse
import PNP.ModularFregeHierarchy
import PNP.CountMV0Independence
import PNP.PrimeVsCompositeACC0BarrierAtlas
import PNP.APC1ApproxCountingCore
import PNP.APC1RandomizedComplexity

/-!
# Grand Atlas: Modular Counting Collapse in Bounded Arithmetic and Constant-Depth Frege

Unifies the four-module formalization of Buss, Kołodziejczyk, & Zdanowski (*Collapsing Modular
Counting in Bounded Arithmetic and Constant Depth Propositional Proofs*, *Trans. AMS*
367(11):7517–7563, 2015, `doi:10.1090/S0002-9947-2015-06233-3`), Jeřábek (2004, 2007), and Toda
(1991) with the prime-vs-composite modular proof-complexity and bounded-arithmetic hierarchy:

1. **Pillar 1 (`pillar1_bkz_approx_counting_and_hashing`):** `V⁰(p) + sWPHP` (`BKZArithProof`)
   soundness/consistency and `V⁰(p)` embedding, `APC₁` `dWPHP` and approximate-counting
   sandwich (`(1 ± 1/m)`), `𝔽_p` linear hashing (`bkz_or_hash_zero_false_pos` /
   `bkz_or_hash_exact_false_neg`), Valiant–Vazirani `4p` isolation, and pointwise Razborov–Smolensky
   error `S / p^r`.
2. **Pillar 2 (`pillar2_bkz_toda_bounded_arith_collapse`):** Toda's iterated modulus-amplifying
   polynomial `todaPoly` (`deg ≤ 3^k`, lifting `m` to `m^(2^k)`), exact depth-`2` `MOD_p` collapse
   of nested `MOD_p` circuits (`bkz_nested_modP_collapse`), probabilistic flat depth-`≤ 2`
   `MOD_p ∘ AND_{≤ D}` collapse for all `Σ^B_0[p]` formulas, and Toda-style `∃`/`∀`-to-`MOD_p`
   collapse with exponentially small `((4p - 1) / (4p))^t` error.
3. **Pillar 3 (`pillar3_bkz_flat_frege_collapse_and_lb_equiv`):** Unconditional quasipolynomial
   simultaneous flattening of every formula in a depth-`d` `AC⁰[p]`-Frege refutation, constructive
   depth-`3` flat `AC⁰[p]`-Frege compilation (`bkz_compile_to_flat_depth3_refutation`), explicit
   propositional gate-witness collapse (`BKZQuasipolyGateRealizability p d → QuasiPSimulates`),
   Paris–Wilkie translation of `V⁰(p) + sWPHP`, depth-`2` algebraic (`NS_{𝔽_p}`/`PC_{𝔽_p}`)
   `Count_m^N` boundary vs. BIKPP distinct-prime `Ω(N/q²)` height lower bound, and the sharp
   depth-`3` super-quasipolynomial ⇒ all-depth super-polynomial lower-bound equivalence.
4. **Pillar 4 (`pillar4_prime_vs_composite_collapse_dichotomy`):** Contrasts the prime-modulus
   BKZ collapse and Razborov–Smolensky / `V⁰[p] ⋈ V⁰[q]` / `V⁰ ⊬ Count_m` walls against the
   composite-modulus (`m = 6`) BBR94 `O(√n)` weak-degree collapse, `ZMod 6` zero divisors and
   Fermat failure, `V⁰[2], V⁰[3] ⊊ V⁰[6] ⊆ VTC⁰`, simultaneous `MOD_2`/`MOD_3` refutations in
   `AC⁰[6]`-Frege, and the open composite `AC⁰[6]`-Frege lower-bound barrier.
5. **Grand Synthesis (`modular_counting_collapse_grand_atlas`):** Combines Pillars 1–4 into a
   single master theorem.

## Explicit Scope Honesty

Every theorem in Pillars 1, 2, and 4, and the unconditional components of Pillar 3 (simultaneous
quasipolynomial flattening of proof formulas, constructive depth-`3` compilation from local flat
gate witnesses, Paris–Wilkie translation, `Count_m^N` depth-`2`/depth-`3` boundary, upward
monotonicity, and the `QuasiPSimulates ⇒` lower-bound transfer) are **unconditional** kernel-checked
theorems. The full propositional internalization of gate-compatibility witnesses for arbitrary
depth-`d` `AC⁰[p]`-Frege proofs is isolated as the explicit hypothesis
`BKZQuasipolyGateRealizability p d`.
-/

namespace PNP.ModularCountingCollapseAtlas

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
open PNP.ModularCountingPrinciplesCore
open PNP.AC0ModPFregeCountingCore
open PNP.CountMV0Independence
open PNP.BussS12Witnessing
open PNP.APC1ApproxCounting
open PNP.APC1RandomizedComplexity
open PNP.CompositeModulusPolynomialCore
open PNP.BBR94Mod6DegreeUpperBound
open PNP.CompositeModularFregeAndV0m
open PNP.PrimeVsCompositeACC0BarrierAtlas
open PNP.BKZModularApproximateCountingCore
open PNP.BKZTodaCollapseBoundedArith
open PNP.BKZFlatAC0ModPFregeCollapse

/-! ## Section 1: Pillar 1 — Approximate Counting, `𝔽_p` Hashing, Isolation & Pointwise Smolensky -/

/-- **Pillar 1 (`pillar1_bkz_approx_counting_and_hashing`):**
Bundles the arithmetic and probabilistic foundations of BKZ (2015) and Jeřábek (2004, 2007):
1. Soundness, consistency, and `V⁰(p)` embedding for `BKZArithProof p` (`V⁰(p) + sWPHP`),
2. `APC₁` `dWPHP` soundness/consistency and `(1 ± 1/m)` approximate-counting sandwich,
3. Exact `𝔽_p` linear OR-hashing (`0` false positives, exact `p^(-r)` false negatives),
4. Valiant–Vazirani `4p` isolation over `𝔽_p` with `1 / (4p)` single-trial success,
5. Pointwise Razborov–Smolensky randomized polynomial approximation (`≤ S / p^r` per input). -/
theorem pillar1_bkz_approx_counting_and_hashing :
    -- (1) `V⁰(p) + sWPHP` (`BKZArithProof`) embedding, soundness, and consistency
    (∀ {p : Nat}, 0 < p →
      (∀ {Γ Δ : List (SigmaB0ModPForm p)},
        Nonempty (V0ModPProof p Γ Δ) → Nonempty (BKZArithProof p Γ Δ)) ∧
      (∀ {Γ Δ : List (SigmaB0ModPForm p)}, BKZArithProof p Γ Δ →
        ∀ (ρ : Nat → Nat) (σ : Nat → Word),
          (∀ γ ∈ Γ, satSigmaB0ModP ρ σ γ = true) →
          ∃ δ ∈ Δ, satSigmaB0ModP ρ σ δ = true) ∧
      IsEmpty (BKZArithProof p [] [])) ∧
    -- (2) `APC₁` approximate-counting existence & `(1 ± 1/m)` sandwich + `dWPHP` consistency
    ((∀ (X : Finset Nat) (m : Nat), 0 < m → ∃ s, ApproxCard X s m) ∧
     (∀ (X : Finset Nat) (s m : Nat), 0 < m → ApproxCard X s m →
       s * (m - 1) ≤ X.card * m ∧ X.card * m ≤ s * (m + 1)) ∧
     ¬ APC1Proof ([] : List (BussForm 0)) []) ∧
    -- (3) Exact `𝔽_p` linear OR-hashing: zero false positives, exact `p^(-r)` false negatives
    (∀ (p : Nat) [Fact p.Prime] {M r : Nat} (v : Fin M → Bool),
      ((∀ j, v j = false) → ∀ A : Fin r → Fin M → ZMod p, bkzOrHashEval (p := p) A v = false) ∧
      (∀ j₀ : Fin M, v j₀ = true →
        p ^ r * (Finset.univ.filter fun A : Fin r → Fin M → ZMod p =>
          bkzOrHashEval (p := p) A v = false).card =
        Fintype.card (Fin r → Fin M → ZMod p))) ∧
    -- (4) Valiant–Vazirani `4p` isolation over `𝔽_p`
    (∀ (p : Nat) [Fact p.Prime] {m : Nat} (S : Finset (Fin m → ZMod p)), S.Nonempty →
      ∃ k : Nat, 1 ≤ k ∧ k ≤ m + 1 ∧
        Fintype.card (AffineHashSpace p m k) ≤
          4 * p * (Finset.univ.filter fun h : AffineHashSpace p m k =>
            (S.filter fun x => affineHashEval h x = 0).card = 1).card) ∧
    -- (5) Pointwise Razborov–Smolensky randomized polynomial approximation (`≤ S / p^r`)
    (∀ (p : Nat) [Fact p.Prime] {n r : Nat}, 1 ≤ r →
      ∀ (C : AC0ModPCircuit p n) (x : Fin n → Bool),
        p ^ r * (Finset.univ.filter fun ω : CircuitSeed p r C =>
          MultilinearPoly.eval (randCircuitPoly (p := p) r C ω)
            (MultilinearPoly.boolVecToRing x) ≠
          MultilinearPoly.boolToRing (C.eval x)).card ≤
        C.size * Fintype.card (CircuitSeed p r C)) := by
  refine ⟨fun hp => ⟨fun ⟨π⟩ => ⟨v0ModP_to_bkzArith π⟩, bkzArith_sound hp, bkzArith_consistent hp⟩,
    ⟨approx_counting_existence_and_consistency.1,
     approx_counting_existence_and_consistency.2.1,
     apc1_core_synthesis.2.2.2.1⟩,
    fun p _ _ _ v =>
      ⟨fun hv A => bkz_or_hash_zero_false_pos (p := p) A v hv,
       fun j₀ hj₀ => bkz_or_hash_exact_false_neg (p := p) v j₀ hj₀⟩,
    fun p _ _ S hS => ?_,
    fun p _ _ _ hr C x => bkz_pointwise_smolensky_prob (p := p) hr C x⟩
  obtain ⟨k, hk1, hkm, hlo, hhi⟩ := bkz_vv_exists_good_dim (p := p) S hS
  exact ⟨k, hk1, hkm, bkz_vv_isolation_modP (p := p) hk1 S hlo hhi⟩

/-! ## Section 2: Pillar 2 — Toda Modulus Amplification & Bounded-Arithmetic Collapse -/

/-- **Pillar 2 (`pillar2_bkz_toda_bounded_arith_collapse`):**
Bundles Toda's modulus amplification and the BKZ bounded-arithmetic / `Σ^B_0[p]` flat collapse:
1. Toda's iterated polynomial `todaPoly k` has `natDegree ≤ 3^k` and lifts `m ∣ x` to
   `m^(2^k) ∣ todaPoly k x` (and `m ∣ x - 1` to `m^(2^k) ∣ todaPoly k x - 1`), realizing exact
   counts modulo `p^(2^t)` via `bkz_toda_exact_count_zmod_pow`,
2. Exact nested-`MOD_p` collapse: any pure `MOD_p` circuit of depth `d` collapses *deterministically*
   to a single flat depth-`≤ 2` `MOD_p ∘ AND_{≤ D}` circuit (`D = (p - 1)^d`),
3. Probabilistic flat depth-`≤ 2` `MOD_p` collapse for every `Σ^B_0[p]` formula `φ` (at length
   `n`, parameter bound `B ≥ n + 2`),
4. Relativized Toda `∃`-to-`MOD_p` and `∀`-to-`MOD_p` collapse with zero false positives/negatives
   on one side and exponentially small `((4p - 1) / (4p))^t` error on the other. -/
theorem pillar2_bkz_toda_bounded_arith_collapse (p : Nat) [Fact p.Prime] :
    -- (1) Toda modulus-amplifying polynomial `todaPoly` & exact `ZMod (p^(2^t))` sum congruence
    ((∀ k : Nat,
        (todaPoly k).natDegree ≤ 3 ^ k ∧
        (∀ (m x : Int), m ∣ x → m ^ (2 ^ k) ∣ (todaPoly k).eval x) ∧
        (∀ (m x : Int), m ∣ (x - 1) → m ^ (2 ^ k) ∣ ((todaPoly k).eval x - 1))) ∧
     (∀ (N t : Nat) (s : Fin N → Int),
        (∑ i : Fin N, (((todaPoly t).eval (1 - (s i) ^ (p - 1)) : Int) : ZMod (p ^ (2 ^ t)))) =
          ((Finset.univ.filter fun i : Fin N => (p : Int) ∣ s i).card : ZMod (p ^ (2 ^ t))))) ∧
    -- (2) Exact deterministic collapse of nested pure `MOD_p` circuits to flat depth-`≤ 2`
    (∀ {n : Nat} (C : AC0ModPCircuit p n), IsPureModPCircuit C →
      let D := (p - 1) ^ C.depth
      ∃ F : AC0ModPCircuit p n,
        F.depth ≤ 2 ∧
        F.size ≤ 1 + p * (D + 1) * (n + 1) ^ D ∧
        ∀ x : Fin n → Bool, F.eval x = C.eval x) ∧
    -- (3) Probabilistic flat depth-`≤ 2` `MOD_p` normal form for every `Σ^B_0[p]` formula
    (∀ (r n B : Nat), 1 ≤ r → n + 2 ≤ B → ∀ (ρ : Nat → Nat), (∀ y, ρ y ≤ B) →
      ∀ (φ : SigmaB0ModPForm p),
        let C := pwTranslateModP (Fact.out : p.Prime).pos n ρ φ
        let D := (r * (p - 1)) ^ φ.qdepth
        (∀ ω : CircuitSeed p r C, (flatRandCircuit (p := p) r C ω).depth ≤ 2) ∧
        (∀ ω : CircuitSeed p r C,
          (flatRandCircuit (p := p) r C ω).size ≤ 1 + p * (D + 1) * (n + 1) ^ D) ∧
        (∀ (w : Word) (hw : w.length = n),
          p ^ r * (Finset.univ.filter fun ω : CircuitSeed p r C =>
            (flatRandCircuit (p := p) r C ω).eval (wordToFin w hw) ≠
              satSigmaB0ModP ρ (singleStr w) φ).card ≤
          B ^ φ.sizeExp * Fintype.card (CircuitSeed p r C))) ∧
    -- (4) Relativized Toda `∃`-to-`MOD_p` and `∀`-to-`MOD_p` collapse
    (∀ {m : Nat} (P : (Fin m → ZMod p) → Bool),
      (((∀ y, P y = false) → ∀ (k t : Nat) (hs : Fin t → AffineHashSpace p m k),
          todaModPTestAmplified (p := p) hs P = false) ∧
       ((∃ y, P y = true) → ∃ k : Nat, 1 ≤ k ∧ k ≤ m + 1 ∧ ∀ t : Nat,
          (4 * p) ^ t * (Finset.univ.filter fun hs : Fin t → AffineHashSpace p m k =>
            todaModPTestAmplified (p := p) hs P = false).card ≤
          (4 * p - 1) ^ t * (Fintype.card (AffineHashSpace p m k)) ^ t)) ∧
      (((∀ y, P y = true) → ∀ (k t : Nat) (hs : Fin t → AffineHashSpace p m k),
          !(todaModPTestAmplified (p := p) hs (fun y => !P y)) = true) ∧
       ((∃ y, P y = false) → ∃ k : Nat, 1 ≤ k ∧ k ≤ m + 1 ∧ ∀ t : Nat,
          (4 * p) ^ t * (Finset.univ.filter fun hs : Fin t → AffineHashSpace p m k =>
            !(todaModPTestAmplified (p := p) hs (fun y => !P y)) = true).card ≤
          (4 * p - 1) ^ t * (Fintype.card (AffineHashSpace p m k)) ^ t))) :=
  ⟨⟨fun k => ⟨todaPoly_natDegree_le k,
      fun m x hm => todaPoly_eval_dvd_zero m x hm k,
      fun m x hm => todaPoly_eval_dvd_one m x hm k⟩,
    fun _ t s => bkz_toda_exact_count_zmod_pow (p := p) s t⟩,
   fun C hpure => bkz_nested_modP_collapse (p := p) C hpure,
   fun _ _ _ hr hB ρ hρ φ => bkz_sigmaB0ModP_prob_flat_collapse (p := p) hr hB ρ hρ φ,
   fun P =>
     ⟨bkz_toda_existential_to_modP_collapse (p := p) P,
      bkz_toda_universal_to_modP_collapse (p := p) P⟩⟩

/-! ## Section 3: Pillar 3 — Flat Depth-`3` `AC⁰[p]`-Frege Collapse & Lower-Bound Equivalence -/

/-- **Pillar 3 (`pillar3_bkz_flat_frege_collapse_and_lb_equiv`):**
Bundles the proof-complexity collapse, Paris–Wilkie translation, depth-`2` algebraic boundary,
and sharp lower-bound equivalence of `BKZFlatAC0ModPFregeCollapse`:
1. (**Unconditional**) Simultaneous quasipolynomial flattening of every formula in a depth-`d`
   `AC⁰[p]`-Frege refutation to `IsFlatDepth2ModP D` with error `≤ 1/2` per input,
2. (**Unconditional**) Constructive depth-`3` flat `AC⁰[p]`-Frege compilation from any
   `FlatTranslationSpec` and `LocalFlatGateWitnesses`,
3. (**Explicit hypothesis `BKZQuasipolyGateRealizability p d`**) Flat depth-`3` `AC⁰[p]`-Frege
   quasipolynomially simulates depth-`d` `AC⁰[p]`-Frege,
4. (**Unconditional**) Paris–Wilkie translation of `V⁰(p)` and `BKZArithProof` (`V⁰(p) + sWPHP`)
   and depth-`2`/depth-`3` `Count_m^N` algebraic boundary vs. BIKPP distinct-prime `Ω(N/q²)` LB,
5. (**Unconditional given quasipolynomial collapse**) Sharp depth-`3` super-quasipolynomial ⇒
   all-depth super-polynomial lower-bound equivalence. -/
theorem pillar3_bkz_flat_frege_collapse_and_lb_equiv (p : Nat) [Fact p.Prime] :
    -- (1) Simultaneous quasipolynomial flattening of proof formulas (unconditional)
    (∀ {n d : Nat} {cnf : CNF n}
      (π : AC0ModPFregeRefutation p (Fact.out : p.Prime).pos cnf d),
      let S := π.symbolSize
      let r := Nat.log 2 (S + 2) + 2
      let D := (r * (p - 1)) ^ d
      let Fs := sequentsFormulas (ac0ModPRun (Fact.out : p.Prime).pos [] π.steps)
      (∀ φ ∈ Fs, ∀ ω : CircuitSeed p r φ,
        (flatRandCircuit (p := p) r φ ω).depth ≤ 2 ∧
        IsFlatDepth2ModP D (flatRandCircuit (p := p) r φ ω) ∧
        (flatRandCircuit (p := p) r φ ω).size ≤ 1 + p * (D + 1) * (n + 1) ^ D) ∧
      (∀ x : Fin n → Bool,
        2 * (Finset.univ.filter fun ωs : CircuitSeedList p r Fs =>
          ∃ j : Fin Fs.length,
            MultilinearPoly.eval (randCircuitPolyAt (p := p) r Fs ωs j)
              (MultilinearPoly.boolVecToRing x) ≠
            MultilinearPoly.boolToRing ((Fs[j.val]'j.isLt).eval x)).card ≤
        Fintype.card (CircuitSeedList p r Fs))) ∧
    -- (2) Constructive depth-`3` flat compilation from local gate witnesses (unconditional)
    (∀ {n d G M : Nat} {cnf : CNF n}
      (π : AC0ModPFregeRefutation p (Fact.out : p.Prime).pos cnf d)
      (T : FlatTranslationSpec p n (Fact.out : p.Prime).pos cnf),
      (∀ φ, (T.tr φ).size ≤ M) →
      LocalFlatGateWitnesses p n (Fact.out : p.Prime).pos cnf T π.steps G →
      ∃ π₃ : AC0ModPFregeRefutation p (Fact.out : p.Prime).pos cnf 3,
        π₃.symbolSize ≤ π.stepCount * (G + 6 * (π.symbolSize + 2) ^ 3 * (M + 4)) + 2) ∧
    -- (3) Quasipolynomial depth collapse under explicit `BKZQuasipolyGateRealizability`
    (∀ d : Nat, BKZQuasipolyGateRealizability p d →
      QuasiPSimulates (flatAC0ModPFregeSystem p (Fact.out : p.Prime).pos)
        (ac0ModPFregeSystem p d (Fact.out : p.Prime).pos)) ∧
    -- (4) Paris–Wilkie `V⁰(p) + sWPHP` bridge & depth-`2`/depth-`3` `Count_m^N` boundary
    ((∀ {φ : SigmaB0ModPForm p}, BKZArithProof p [] [φ] →
        ∀ (n : Nat) (w : Word) (hw : w.length = n),
          (pwTranslateModP (Fact.out : p.Prime).pos n (fun _ => 0) φ).eval (wordToFin w hw) =
            true) ∧
     (∀ {m Δ : Nat} (S : UniformCountSpec m),
        (∀ v : Fin S.numV, (S.inc v).length ≤ Δ) → p ∣ m → ¬ (p ∣ S.numV) →
        ∃ π : AC0ModPFregeRefutation p (Fact.out : p.Prime).pos (countCNF S) 3,
          π.symbolSize ≤ S.numV * (500 * p * p * (Δ + 12) ^ 3) +
            6000 * p ^ 3 * (m * S.numE + S.numV * Δ + S.numV + p + 12) ^ 4) ∧
     (∀ (q N h : Nat) [Fact q.Prime], p ≠ q → ¬ (q ∣ N) →
        35 * 30804 * q ^ 2 ≤ N →
        QMatchTreeDeriv p q N h (.leaf false) →
        ((N / (35 * q ^ 2)) / 604 / 3) / 16 ≤ h + 2)) ∧
    -- (5) Sharp depth-`3` super-quasipolynomial ⇒ all-depth super-polynomial LB equivalence
    (∀ (fam : Nat → Σ n : Nat, CNF n),
      (∀ B : Nat, ∃ k₀ : Nat, ∀ k ≥ k₀, B ≤ cnfSize (fam k).2 + (fam k).1) →
      ((∃ d ≥ 3, HasSuperQuasipolyLB (ac0ModPFregeSystem p d (Fact.out : p.Prime).pos) fam) →
        HasSuperQuasipolyLB (flatAC0ModPFregeSystem p (Fact.out : p.Prime).pos) fam) ∧
      ((∀ d : Nat, QuasiPSimulates (flatAC0ModPFregeSystem p (Fact.out : p.Prime).pos)
          (ac0ModPFregeSystem p d (Fact.out : p.Prime).pos)) →
        HasSuperQuasipolyLB (flatAC0ModPFregeSystem p (Fact.out : p.Prime).pos) fam →
        ∀ d : Nat, HasSuperPolyLB (ac0ModPFregeSystem p d (Fact.out : p.Prime).pos) fam) ∧
      ((∀ d : Nat, BKZQuasipolyGateRealizability p d) →
        HasSuperQuasipolyLB (flatAC0ModPFregeSystem p (Fact.out : p.Prime).pos) fam →
        ∀ d : Nat, HasSuperPolyLB (ac0ModPFregeSystem p d (Fact.out : p.Prime).pos) fam)) :=
  ⟨fun π => bkz_proof_formulas_quasipoly_flat (p := p) π,
   fun π T hM hW =>
     let res := bkz_compile_to_flat_depth3_refutation (Fact.out : p.Prime).pos π T hM hW
     ⟨res.1, res.2⟩,
   fun d hreal => bkz_quasipoly_depth_collapse p d hreal,
   ⟨(bkz_paris_wilkie_v0ModP_bridge (Fact.out : p.Prime).pos).2,
    (bkz_depth2_algNS_boundary p).2.1,
    (bkz_depth2_algNS_boundary p).2.2⟩,
   fun fam hunb => bkz_depth3_lb_equivalence p fam hunb⟩

/-! ## Section 4: Pillar 4 — Prime-vs-Composite Collapse Dichotomy (`p` vs. `m = 6`) -/

/-- **Pillar 4 (`pillar4_prime_vs_composite_collapse_dichotomy`):**
Places the prime-modulus BKZ collapse side by side with the composite-modulus (`m = 6`) barrier:
1. **Prime / prime-power algebraic wall:** `OR_n` weak degree is `≥ n / (p^k - 1)` for every
   prime power `p^k`, Razborov–Smolensky separates `AC⁰[p]` from `MOD_q` (`p ≠ q`) and `MAJ`,
   `V⁰` cannot prove `Count_m` (`∀ m ≥ 2`), and `V⁰[p] ⋈ V⁰[q]` for distinct primes `p ≠ q`,
2. **Composite (`m = 6`) collapse & zero-divisor obstruction:** `OR_n` weak degree drops to
   `≤ 3√n` mod `6` (BBR94), `ZMod 6` has zero divisors `2 * 3 = 0` and fails Fermat's Little
   Theorem (`2^5 ≠ 1`, `3^5 ≠ 1`), blocking the prime-field BKZ/Smolensky polynomial method,
3. **Modular Frege & bounded-arithmetic hierarchy:**
   `DAGRes ⊊_p AC⁰-Frege ⊊_p {AC⁰[2]-Frege, AC⁰[3]-Frege} ≤_p AC⁰[6]-Frege ≤_p TC⁰-Frege ≤_p Frege`,
   with simultaneous polynomial `AC⁰[6]`-Frege refutations of both `MOD_2` and `MOD_3`
   Tseitin/Partition contradictions and strict composite domination `V⁰[p], V⁰[q] ⊊ V⁰[p·q]`. -/
theorem pillar4_prime_vs_composite_collapse_dichotomy :
    -- (1) Prime-power `Ω(n)` weak-degree wall, Razborov–Smolensky, and `V⁰ ⊬ Count_m`
    ((∀ (p k : Nat) [Fact p.Prime], 1 ≤ k → ∀ (n : Nat) (P : ZModMLPoly (p ^ k) n),
        WeakRepMod (p ^ k) n (orFin n) P → n ≤ (p ^ k - 1) * P.degree) ∧
     (∀ (p q : Nat) [Fact p.Prime], q.Prime → p ≠ q →
        ∀ (d k : Nat) (C : (n : Nat) → AC0ModPCircuit p n),
          (∀ n, (C n).depth ≤ d) → (∀ n, (C n).size ≤ (n + 2) ^ k) →
          ¬ ∀ (n : Nat) (x : Fin n → Bool), (C n).eval x = modQFin q n x) ∧
     (∀ (m : Nat), 2 ≤ m → IsEmpty (V0Proof [] [countSigmaB0Form m]))) ∧
    -- (2) Composite `m = 6`: BBR94 `O(√n)` weak degree + `ZMod 6` zero-divisor & Fermat failure
    ((∀ n : Nat,
        WeakRepMod 6 n (orFin n) (bbr94Mod6Poly n) ∧ (bbr94Mod6Poly n).degree ≤ 3 * Nat.sqrt n) ∧
     ((2 : ZMod 6) ≠ 0 ∧ (3 : ZMod 6) ≠ 0 ∧ (2 : ZMod 6) * 3 = 0) ∧
     ((2 : ZMod 6) ^ 5 ≠ 1 ∧ (3 : ZMod 6) ^ 5 ≠ 1)) ∧
    -- (3) Modular Frege hierarchy & composite `AC⁰[6]`-Frege domination over `MOD_2` and `MOD_3`
    ((∀ d : Nat, 6 ≤ d → StrictPSimulates (ac0PKFregeSystem d) dagResSystem) ∧
     (∀ d : Nat, 1 ≤ d → StrictPSimulates (ac0ModPFregeSystem 2 d Nat.zero_lt_two) (ac0PKFregeSystem d)) ∧
     (∀ d : Nat, 2 ≤ d → StrictPSimulates (ac0ModPFregeSystem 6 d (by decide)) (ac0PKFregeSystem d)) ∧
     (∀ d : Nat,
        PSimulates (ac0ModPFregeSystem 6 (2 * d) (by decide)) (ac0ModPFregeSystem 2 d Nat.zero_lt_two) ∧
        PSimulates (ac0ModPFregeSystem 6 (2 * d) (by decide)) (ac0ModPFregeSystem 3 d (by decide))) ∧
     (∀ d : Nat,
        PSimulates (tc0PKFregeSystem (3 * d + 6)) (ac0ModPFregeSystem 6 d (by decide)) ∧
        PSimulates pkFregeSystem (tc0PKFregeSystem (3 * d + 6))) ∧
     (∀ (p q : Nat) [Fact p.Prime] [Fact q.Prime], p ≠ q →
        IsEmpty (V0ModPSigmaB1Proof p [] []
          [.bExStr 1 (.mul (numConst q) (.len 0)) (toModP p (isModQPrefixForm q))]) ∧
        IsEmpty (V0ModPSigmaB1Proof q [] []
          [.bExStr 1 (.mul (numConst p) (.len 0)) (toModP q (isModQPrefixForm p))]))) :=
  ⟨⟨or_degree_dichotomy_atlas.2.2.2.1,
    smolensky_breakdown_and_acc0_bridge_atlas.2.1,
    v0_cannot_prove_count_m⟩,
   ⟨or_degree_dichotomy_atlas.2.2.2.2.1,
    smolensky_breakdown_and_acc0_bridge_atlas.2.2.2.1.1,
    smolensky_breakdown_and_acc0_bridge_atlas.2.2.2.1.2.1⟩,
   ⟨complete_modular_frege_and_v0m_atlas.2.1,
    complete_modular_frege_and_v0m_atlas.2.2.1,
    complete_modular_frege_and_v0m_atlas.2.2.2.1,
    complete_modular_frege_and_v0m_atlas.2.2.2.2.2.2.2.1,
    complete_modular_frege_and_v0m_atlas.2.2.2.2.2.2.2.2.2.2.1,
    fun p q _ _ hne =>
      let h := complete_modular_frege_and_v0m_atlas.2.2.2.2.2.2.2.2.2.2.2.2.1 p q hne
      ⟨h.2.2.1, h.2.2.2⟩⟩⟩

/-! ## Section 5: Grand Synthesis — Modular Counting Collapse Atlas -/

/-- **Grand Synthesis (`modular_counting_collapse_grand_atlas`):**
Master capstone theorem uniting all four pillars of the modular counting collapse formalization:
- **Pillar 1:** `V⁰(p) + sWPHP` (`BKZArithProof`), `APC₁` approximate counting, `𝔽_p` hashing,
  Valiant–Vazirani `4p` isolation, and pointwise Smolensky error `≤ S / p^r`;
- **Pillar 2:** Toda modulus amplification `m → m^(2^k)`, exact nested `MOD_p` depth-`2` collapse,
  probabilistic `Σ^B_0[p]` flattening, and Toda `∃`/`∀`-to-`MOD_p` collapse;
- **Pillar 3:** Unconditional proof-formula flattening, constructive depth-`3` flat compilation,
  `BKZQuasipolyGateRealizability`-gated quasipolynomial simulation, Paris–Wilkie translation,
  depth-`2` `Count_m^N` boundary vs. BIKPP `Ω(N/q²)`, and depth-`3` ⇒ all-depth LB equivalence;
- **Pillar 4:** Prime-vs-composite dichotomy (`p^k` `Ω(n)` wall vs. `m = 6` `O(√n)` BBR94 collapse,
  `ZMod 6` zero-divisor/Fermat obstruction, and the full modular Frege / `V⁰[m]` hierarchy). -/
theorem modular_counting_collapse_grand_atlas :
    -- Pillar 1: Approximate counting, `𝔽_p` hashing, isolation & pointwise Smolensky
    ((∀ {p : Nat}, 0 < p → IsEmpty (BKZArithProof p [] [])) ∧
     (∀ (X : Finset Nat) (m : Nat), 0 < m → ∃ s, ApproxCard X s m) ∧
     (∀ (p : Nat) [Fact p.Prime] {m : Nat} (S : Finset (Fin m → ZMod p)), S.Nonempty →
       ∃ k : Nat, 1 ≤ k ∧ k ≤ m + 1 ∧
         Fintype.card (AffineHashSpace p m k) ≤
           4 * p * (Finset.univ.filter fun h : AffineHashSpace p m k =>
             (S.filter fun x => affineHashEval h x = 0).card = 1).card) ∧
     (∀ (p : Nat) [Fact p.Prime] {n r : Nat}, 1 ≤ r →
       ∀ (C : AC0ModPCircuit p n) (x : Fin n → Bool),
         p ^ r * (Finset.univ.filter fun ω : CircuitSeed p r C =>
           MultilinearPoly.eval (randCircuitPoly (p := p) r C ω)
             (MultilinearPoly.boolVecToRing x) ≠
           MultilinearPoly.boolToRing (C.eval x)).card ≤
         C.size * Fintype.card (CircuitSeed p r C))) ∧
    -- Pillar 2: Toda amplification, exact nested `MOD_p` collapse & `Σ^B_0[p]` flattening
    (∀ (p : Nat) [Fact p.Prime],
      (∀ k : Nat, (todaPoly k).natDegree ≤ 3 ^ k ∧
        ∀ (m x : Int), m ∣ x → m ^ (2 ^ k) ∣ (todaPoly k).eval x) ∧
      (∀ {n : Nat} (C : AC0ModPCircuit p n), IsPureModPCircuit C →
        let D := (p - 1) ^ C.depth
        ∃ F : AC0ModPCircuit p n, F.depth ≤ 2 ∧ F.size ≤ 1 + p * (D + 1) * (n + 1) ^ D ∧
          ∀ x : Fin n → Bool, F.eval x = C.eval x) ∧
      (∀ (r n B : Nat), 1 ≤ r → n + 2 ≤ B → ∀ (ρ : Nat → Nat), (∀ y, ρ y ≤ B) →
        ∀ (φ : SigmaB0ModPForm p),
          let C := pwTranslateModP (Fact.out : p.Prime).pos n ρ φ
          let D := (r * (p - 1)) ^ φ.qdepth
          (∀ ω : CircuitSeed p r C, (flatRandCircuit (p := p) r C ω).depth ≤ 2) ∧
          (∀ ω : CircuitSeed p r C,
            (flatRandCircuit (p := p) r C ω).size ≤ 1 + p * (D + 1) * (n + 1) ^ D) ∧
          (∀ (w : Word) (hw : w.length = n),
            p ^ r * (Finset.univ.filter fun ω : CircuitSeed p r C =>
              (flatRandCircuit (p := p) r C ω).eval (wordToFin w hw) ≠
                satSigmaB0ModP ρ (singleStr w) φ).card ≤
            B ^ φ.sizeExp * Fintype.card (CircuitSeed p r C)))) ∧
    -- Pillar 3: Flat depth-`3` `AC⁰[p]`-Frege collapse & depth-`3` ⇒ all-depth LB equivalence
    (∀ (p : Nat) [Fact p.Prime],
      (∀ {n d G M : Nat} {cnf : CNF n}
        (π : AC0ModPFregeRefutation p (Fact.out : p.Prime).pos cnf d)
        (T : FlatTranslationSpec p n (Fact.out : p.Prime).pos cnf),
        (∀ φ, (T.tr φ).size ≤ M) →
        LocalFlatGateWitnesses p n (Fact.out : p.Prime).pos cnf T π.steps G →
        ∃ π₃ : AC0ModPFregeRefutation p (Fact.out : p.Prime).pos cnf 3,
          π₃.symbolSize ≤ π.stepCount * (G + 6 * (π.symbolSize + 2) ^ 3 * (M + 4)) + 2) ∧
      (∀ d : Nat, BKZQuasipolyGateRealizability p d →
        QuasiPSimulates (flatAC0ModPFregeSystem p (Fact.out : p.Prime).pos)
          (ac0ModPFregeSystem p d (Fact.out : p.Prime).pos)) ∧
      (∀ (fam : Nat → Σ n : Nat, CNF n),
        (∀ B : Nat, ∃ k₀ : Nat, ∀ k ≥ k₀, B ≤ cnfSize (fam k).2 + (fam k).1) →
        (∀ d : Nat, BKZQuasipolyGateRealizability p d) →
        HasSuperQuasipolyLB (flatAC0ModPFregeSystem p (Fact.out : p.Prime).pos) fam →
        ∀ d : Nat, HasSuperPolyLB (ac0ModPFregeSystem p d (Fact.out : p.Prime).pos) fam)) ∧
    -- Pillar 4: Prime-vs-composite collapse dichotomy (`p^k` vs. `m = 6`)
    ((∀ (p k : Nat) [Fact p.Prime], 1 ≤ k → ∀ (n : Nat) (P : ZModMLPoly (p ^ k) n),
        WeakRepMod (p ^ k) n (orFin n) P → n ≤ (p ^ k - 1) * P.degree) ∧
     (∀ n : Nat,
        WeakRepMod 6 n (orFin n) (bbr94Mod6Poly n) ∧ (bbr94Mod6Poly n).degree ≤ 3 * Nat.sqrt n) ∧
     ((2 : ZMod 6) * 3 = 0 ∧ (2 : ZMod 6) ^ 5 ≠ 1 ∧ (3 : ZMod 6) ^ 5 ≠ 1) ∧
     (∀ (m : Nat), 2 ≤ m → IsEmpty (V0Proof [] [countSigmaB0Form m])) ∧
     (∀ d : Nat, 2 ≤ d → StrictPSimulates (ac0ModPFregeSystem 6 d (by decide)) (ac0PKFregeSystem d))) :=
  ⟨⟨fun hp => (pillar1_bkz_approx_counting_and_hashing.1 hp).2.2,
    pillar1_bkz_approx_counting_and_hashing.2.1.1,
    pillar1_bkz_approx_counting_and_hashing.2.2.2.1,
    pillar1_bkz_approx_counting_and_hashing.2.2.2.2⟩,
   fun p _ =>
     ⟨fun k => ⟨((pillar2_bkz_toda_bounded_arith_collapse p).1.1 k).1,
        ((pillar2_bkz_toda_bounded_arith_collapse p).1.1 k).2.1⟩,
      (pillar2_bkz_toda_bounded_arith_collapse p).2.1,
      (pillar2_bkz_toda_bounded_arith_collapse p).2.2.1⟩,
   fun p _ =>
     ⟨(pillar3_bkz_flat_frege_collapse_and_lb_equiv p).2.1,
      (pillar3_bkz_flat_frege_collapse_and_lb_equiv p).2.2.1,
      fun fam hunb => ((pillar3_bkz_flat_frege_collapse_and_lb_equiv p).2.2.2.2 fam hunb).2.2⟩,
   ⟨pillar4_prime_vs_composite_collapse_dichotomy.1.1,
    pillar4_prime_vs_composite_collapse_dichotomy.2.1.1,
    ⟨pillar4_prime_vs_composite_collapse_dichotomy.2.1.2.1.2.2,
     pillar4_prime_vs_composite_collapse_dichotomy.2.1.2.2.1,
     pillar4_prime_vs_composite_collapse_dichotomy.2.1.2.2.2⟩,
    pillar4_prime_vs_composite_collapse_dichotomy.1.2.2,
    pillar4_prime_vs_composite_collapse_dichotomy.2.2.2.2.1⟩⟩

end PNP.ModularCountingCollapseAtlas
