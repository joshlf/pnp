/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import Init.Data.Rat.Lemmas
import PNP.Kamiyama10QuasiAdditiveLPDualityCore
import PNP.Kavitha16PopularMatchingBaseCore
import PNP.Kavitha16PopularMatchingAndDualCore
import PNP.Kavitha16BellmanFordWitnessCore
import PNP.Kavitha16Figure1SeparationCore
import PNP.Kavitha16CloneGraphAndSoundnessCore
import PNP.Kavitha16StarSoundnessCore
import PNP.Kavitha16SurjectivityCore
import PNP.Kavitha16SurjectivityStabilityCore
import PNP.Kavitha16RothblumSweepCore
import PNP.Kavitha16PopularHalfIntEFTheorem

/-!
# Atlas of Popular Half-Integral Matchings (`Kavitha 2016`, `Q_full(G)`, `0`-Mathlib)

This top-level Atlas integrates the complete zero-Mathlib (`ml = 0`, `Real = 0`) formalization of
Telikepalli Kavitha, *"Popular Half-Integral Matchings"*, 43rd ICALP 2016, LIPIcs Vol. 55 Art. 22,
pp. 22:1-22:13 (`doi:10.4230/LIPIcs.ICALP.2016.22`), scoped honestly to `Q_full(G)`:

1. **Dual Witnesses, `No-Even-Path`, & `Figure 1` Non-Integrality (`Section 1`):**
   - Constructive integer Bellman-Ford duals (`bfDualA`, `bfDualB`) satisfying `IsPopWitness`,
     tightness (`Claim 4`), ternary values `{±1, 0}` (`Lemma 3`), impossibility of even
     alternating cycles/paths (`no_even_halfInt_path`), and the explicit `5 × 5` `Figure 1`
     separation placing `fig1P` strictly outside the convex hull of popular integral matchings.
2. **Clone Graph `G*`, Soundness (`Theorem 2`), & Surjectivity (`Theorem 5`, `Section 2`):**
   - Zero-black-box Gale-Shapley (`galeShapley_stable`), Rural Hospitals Theorem
     (`rural_hospitals`), `star_stable_is_perfect`, soundness `starProj` / `starProjFull`
     (`thm2_starStable_popular`), Pairing Rules 1-2, `Lemma 6`, `Lemmas 7-8`, and
     `thm5_fullPopHalfInt_surjective`.
3. **Rothblum-Teo-Sethuraman & `Theorem 9` on `Q_full(G)` (`Section 3`):**
   - `0`-BB threshold-sweep decomposition (`rts_convex_decomp`), exact extended formulation
     `Q_full(G) = π(P_Rothblum(G*))` + min-cost equivalence (`thm9_Qfull_EF_and_minCost`), and
     the `value_p(u, ⊥) = -1/2` separation (`nonfull_last_eval_neg_half`) showing why `Q_full(G)`
     is the exact hypothesis boundary (omitting the unproved `p. 22:12` non-full remark).
-/

set_option autoImplicit false

namespace PNP.PopularHalfIntegralMatchingKavitha16Atlas

open PNP.Kavitha16

/-! ## Section 1: Bellman-Ford Witnesses (`Lemma 3`, `Claim 4`), `No-Even-Path`, & `Figure 1` -/

/-- **Bellman-Ford Witness Synthesis (`Lemma 3` & `Claim 4`, `Kavitha 2016`):**
Every full half-integral popular matching `p` admits an integral dual certificate
`(bfDualA p, bfDualB p)` satisfying `IsPopWitness`, tightness on matched edges (`Claim 4`), and
ternary bounds `{-1, 0, 1}` (`Lemma 3`). -/
theorem lemma3_and_claim4_bellmanFord {α β : Type} [DecidableEq α] [DecidableEq β]
    {G : MarriageInstance α β} (p : FullHalfIntMatching G) :
    IsPopWitness G p.toFrac (fun a => ((bfDualA p a : Int) : Rat))
      (fun b => ((bfDualB p b : Int) : Rat)) ∧
    ((∀ a b, (p.M₁.partnerA a = some b ∨ p.M₂.partnerA a = some b) →
      bfDualA p a + bfDualB p b = intValueP G p.M₁ p.M₂ a b) ∧
      (∀ a, p.M₁.partnerA a = none → bfDualA p a = 0) ∧
      (∀ b, p.M₁.partnerB b = none → bfDualB p b = 0)) ∧
    ((∀ a, bfDualA p a = -1 ∨ bfDualA p a = 0 ∨ bfDualA p a = 1) ∧
      (∀ b, bfDualB p b = -1 ∨ bfDualB p b = 0 ∨ bfDualB p b = 1)) :=
  ⟨bfDual_isPopWitness p, claim4_tight_on_support p, lemma3_witness_ternary p⟩

/-- **`No-Even-Path` Lemma (`Kavitha 2016`, Section 2):**
No popular half-integral matching `FracMatching.halfInt M₁ M₂` can contain an alternating cycle or
maximal path `EvenAltPath` of positive even length. -/
theorem no_even_alternating_path {α β : Type} [DecidableEq α] [DecidableEq β]
    {G : MarriageInstance α β} {M₁ M₂ : Matching G} {k : Nat}
    (hpop : IsPopularFrac G (FracMatching.halfInt M₁ M₂))
    (P : EvenAltPath M₁ M₂ k) : False :=
  no_even_halfInt_path hpop P

/-- **`Figure 1` Non-Integrality Separation (`Kavitha 2016`, Section 1):**
The `5 × 5` instance `fig1G` has a full half-integral popular matching `fig1P` certified by
`fig1_witness`, while neither constituent matching `fig1M1`, `fig1M2` is popular and `fig1P`
lies strictly outside the convex hull of popular integral matchings. -/
theorem figure1_nonintegrality_separation :
    IsPopWitness fig1G (FracMatching.halfInt fig1M1 fig1M2)
      (fun a => ((fig1AlphaA a : Int) : Rat))
      (fun b => ((fig1AlphaB b : Int) : Rat)) ∧
    IsPopularFrac fig1G fig1P.toFrac ∧
    ¬ IsPopularMatching fig1G fig1M1 ∧
    ¬ IsPopularMatching fig1G fig1M2 ∧
    (∀ (ms : List (Rat × Matching fig1G)),
      (∀ e ∈ ms, 0 < e.1) →
      Kamiyama10QuasiAdditiveLPDualityCore.ratListSum ms Prod.fst = 1 →
      (∀ e ∈ ms, IsPopularMatching fig1G e.2) →
      (∀ a b : Fin 5,
        Kamiyama10QuasiAdditiveLPDualityCore.ratListSum ms
          (fun e => e.1 * (FracMatching.ofMatching e.2).x a b) = fig1P.toFrac.x a b) →
      False) :=
  ⟨fig1_witness, fig1P.isPopularFrac, fig1M1_not_popular, fig1M2_not_popular,
    fun ms hpos hsum1 hpop hconv => fig1_not_in_integral_hull ms hpos hsum1 hpop hconv⟩

/-! ## Section 2: Clone Graph `G*`, Soundness (`Theorem 2`), & Surjectivity (`Theorem 5`) -/

/-- **Stable Matchings, Rural Hospitals, & Perfectness on `G*`:**
Constructive Gale-Shapley produces a stable matching, all stable matchings match identical
vertex sets (`rural_hospitals`), and hence every stable matching in `starGraph G` is perfect. -/
theorem cloneGraph_stable_perfect_and_ruralHospitals {α β : Type} [DecidableEq α] [DecidableEq β]
    (G : MarriageInstance α β) :
    IsStableMatching G (galeShapley G) ∧
    (∀ (H : MarriageInstance α β) (S₁ S₂ : Matching H),
      IsStableMatching H S₁ → IsStableMatching H S₂ →
      (∀ a, (S₁.partnerA a).isSome = (S₂.partnerA a).isSome) ∧
      (∀ b, (S₁.partnerB b).isSome = (S₂.partnerB b).isSome)) ∧
    (∀ (S : Matching (starGraph G)),
      IsStableMatching (starGraph G) S → IsPerfectMatching (starGraph G) S) :=
  ⟨galeShapley_stable G, fun H _ _ h₁ h₂ => rural_hospitals H h₁ h₂,
    fun _ hS => star_stable_is_perfect G hS⟩

/-- **Theorem 2 (`Kavitha 2016`, Soundness):**
Every stable matching `S` of `starGraph G` yields an integral `IsPopWitness` `(starAlphaA S,
starAlphaB S)` and projects via `starProj` to a popular fractional matching in `G`. -/
theorem thm2_soundness {α β : Type} [DecidableEq α] [DecidableEq β]
    {G : MarriageInstance α β} {S : Matching (starGraph G)}
    (hS : IsStableMatching (starGraph G) S) :
    let hperf := star_stable_is_perfect G hS
    IsPopWitness G (starProj hperf)
      (fun a => ((starAlphaA S a : Int) : Rat))
      (fun b => ((starAlphaB S b : Int) : Rat)) ∧
    IsPopularFrac G (starProj hperf) :=
  ⟨starAlpha_isPopWitness hS, thm2_starStable_popular hS⟩

/-- **`Lemmas 6-8` & Theorem 5 (`Kavitha 2016`, Surjectivity):**
Pairing Rules 1-2 produce level-compatible matches (`Lemma 6`) with zero blocking edges in `H'`
and `H''` (`Lemmas 7-8`), lifting every `p : FullHalfIntMatching G` to a stable matching
`surjLift p` of `starGraph G` projecting back to `p.toFrac` (`Theorem 5`). -/
theorem lemmas6_7_8_and_thm5_surjectivity {α β : Type} [DecidableEq α] [DecidableEq β]
    {G : MarriageInstance α β} (p : FullHalfIntMatching G) :
    ((∀ a b, pickA' p a = some b → pickB' p b = some a ∧ levelPrimeA p a = levelPrimeB p b) ∧
      (∀ a b, pickA'' p a = some b → pickB'' p b = some a ∧ levelDoubleA p a = levelDoubleB p b)) ∧
    (∀ a b, G.hasEdge a b = true →
      ¬ ((starGraph G).voteA (LStar.man0 a) (some (RStar.womanB b))
          ((surjLift p).partnerA (LStar.man0 a)) = 1 ∧
         (starGraph G).voteB (RStar.womanB b) (some (LStar.man0 a))
          ((surjLift p).partnerB (RStar.womanB b)) = 1) ∧
      ¬ ((starGraph G).voteA (LStar.man1 a) (some (RStar.womanB b))
          ((surjLift p).partnerA (LStar.man1 a)) = 1 ∧
         (starGraph G).voteB (RStar.womanB b) (some (LStar.man1 a))
          ((surjLift p).partnerB (RStar.womanB b)) = 1)) ∧
    (∀ a b, G.hasEdge a b = true →
      ¬ ((starGraph G).voteA (LStar.woman0 b) (some (RStar.manA a))
          ((surjLift p).partnerA (LStar.woman0 b)) = 1 ∧
         (starGraph G).voteB (RStar.manA a) (some (LStar.woman0 b))
          ((surjLift p).partnerB (RStar.manA a)) = 1) ∧
      ¬ ((starGraph G).voteA (LStar.woman1 b) (some (RStar.manA a))
          ((surjLift p).partnerA (LStar.woman1 b)) = 1 ∧
         (starGraph G).voteB (RStar.manA a) (some (LStar.woman1 b))
          ((surjLift p).partnerB (RStar.manA a)) = 1)) ∧
    IsStableMatching (starGraph G) (surjLift p) ∧
    IsPerfectMatching (starGraph G) (surjLift p) ∧
    starProj (surjLift_perfect p) = p.toFrac ∧
    (∃ (S : Matching (starGraph G)) (hS : IsStableMatching (starGraph G) S),
      starProj (star_stable_is_perfect G hS) = p.toFrac) :=
  ⟨lemma6_level_compatible p,
    fun a b hadj => lemma7_8_Hprime_no_block p a b hadj,
    fun a b hadj => lemma7_8_Hdouble_no_block p a b hadj,
    surjLift_stable p,
    surjLift_perfect p,
    surjLift_proj p,
    thm5_fullPopHalfInt_surjective p⟩

/-! ## Section 3: Rothblum-Teo-Sethuraman, `Theorem 9` (`Q_full(G)`), & Boundary -/

/-- **Zero-Black-Box Rothblum-Teo-Sethuraman Polytope Characterization:**
Every stable matching induces a point of `IsFracStable`, any `y ∈ IsFracStable` satisfies
support tightness (`F_l + G_r = 1`), and rational threshold sweeps `sweepMatching H y hy t`
decompose `y` into a convex combination of integral stable matchings (`rts_convex_decomp`). -/
theorem rothblum_polytope_and_sweep_decomp {γ δ : Type} [DecidableEq γ] [DecidableEq δ]
    (H : MarriageInstance γ δ) :
    (∀ (S : Matching H), IsStableMatching H S → IsPerfectMatching H S →
      IsFracStable H (FracMatching.ofMatching S)) ∧
    (∀ (y : FracMatching H), IsFracStable H y →
      ∀ l r, 0 < y.x l r → prefixPrefA H y l r + strictPrefB H y l r = 1) ∧
    (∀ (y : FracMatching H) (hy : IsFracStable H y) (t : Rat),
      0 ≤ t → t < 1 →
      IsPerfectMatching H (sweepMatching H y hy t) ∧
      IsStableMatching H (sweepMatching H y hy t)) ∧
    (∀ (y : FracMatching H), IsFracStable H y →
      ∃ comb : List (Rat × Matching H),
        (∀ e ∈ comb, 0 < e.1) ∧
        Kamiyama10QuasiAdditiveLPDualityCore.ratListSum comb Prod.fst = 1 ∧
        (∀ e ∈ comb, IsStableMatching H e.2) ∧
        ∀ l r, y.x l r = Kamiyama10QuasiAdditiveLPDualityCore.ratListSum comb
          (fun e => e.1 * (FracMatching.ofMatching e.2).x l r)) :=
  ⟨fun _ hS hp => stableMatching_isFracStable hS hp,
    fun _ hy _ _ hpos => rothblum_tight_on_support hy hpos,
    fun _ hy _ ht0 ht1 => ⟨sweepMatching_perfect hy ht0 ht1, sweepMatching_stable hy ht0 ht1⟩,
    fun _ hy => rts_convex_decomp hy⟩

/-- **Theorem 9 (`Kavitha 2016`, `Q_full(G)` Extended Formulation & Min-Cost):**
Exact equality `Q_full(G) = π(P_Rothblum(G*))`, soundness into `IsPopularFrac G`, and
minimum-cost equivalence via `starCost c`. (Scoped strictly to `Q_full(G)`; the unproved
`p. 22:12` non-full extension remark is honestly omitted.) -/
theorem thm9_extended_formulation_and_minCost {α β : Type} [DecidableEq α] [DecidableEq β]
    (G : MarriageInstance α β) :
    (∀ (y : FracMatching (starGraph G)) (hy : IsFracStable (starGraph G) y),
      IsFullHalfIntConvexCombo G (starToBaseFrac y hy.degB_eq) ∧
      IsPopularFrac G (starToBaseFrac y hy.degB_eq)) ∧
    (∀ x, IsFullHalfIntConvexCombo G x ↔
      ∃ (y : FracMatching (starGraph G)) (hy : IsFracStable (starGraph G) y),
        starToBaseFrac y hy.degB_eq = x) ∧
    (∀ (c : α → β → Rat) (k : Rat),
      (∃ x, IsFullHalfIntConvexCombo G x ∧ fracCost G c x ≤ k) ↔
      (∃ (y : FracMatching (starGraph G)) (_hy : IsFracStable (starGraph G) y),
        fracCost (starGraph G) (starCost c) y ≤ k)) :=
  thm9_Qfull_EF_and_minCost G

/-- **Non-Full `-1/2` Boundary Guard (`Lemma 3` / `Theorem 9` Scope):**
Whenever a half-integral matching matches `a` to `b` in `M₁` and leaves `a` unmatched in `M₂`,
`manEval` evaluates `a`'s last-resort term to `-(1 : Rat) / 2 ∉ ℤ`. -/
theorem nonfull_boundary_neg_half {α β : Type} [DecidableEq α] [DecidableEq β]
    {G : MarriageInstance α β} (M₁ M₂ : Matching G) {a : α} {b : β}
    (h1 : M₁.partnerA a = some b) (h2 : M₂.partnerA a = none) :
    manEval G (FracMatching.halfInt M₁ M₂) a (fun z => (G.voteA a none z : Rat)) =
      -(1 : Rat) / 2 :=
  nonfull_last_eval_neg_half M₁ M₂ h1 h2

/-! ## Section 4: Master `Kavitha 2016` Synthesis -/

/-- **Master `Kavitha 2016` Synthesis (`Q_full(G)`, `0`-Mathlib):**
Bundles `Figure 1` separation, `Lemma 3` & `Claim 4` integral Bellman-Ford duals,
`No-Even-Path`, `Gale-Shapley` & `Rural Hospitals`, `Theorem 2` soundness, `Lemmas 6-8` &
`Theorem 5` surjectivity, `Rothblum-Teo-Sethuraman` sweep decomposition, `Theorem 9` EF +
min-cost on `Q_full(G)`, and the `-1/2` non-full separation boundary in one zero-Mathlib theorem. -/
theorem kavitha16_popularHalfIntEF_atlas :
    (IsPopularFrac fig1G fig1P.toFrac ∧ ¬ IsPopularMatching fig1G fig1M1 ∧
      ¬ IsPopularMatching fig1G fig1M2) ∧
    (∀ {α β : Type} [DecidableEq α] [DecidableEq β] (G : MarriageInstance α β),
      (∀ p : FullHalfIntMatching G,
        IsPopWitness G p.toFrac (fun a => ((bfDualA p a : Int) : Rat))
          (fun b => ((bfDualB p b : Int) : Rat)) ∧
        ((∀ a, bfDualA p a = -1 ∨ bfDualA p a = 0 ∨ bfDualA p a = 1) ∧
         (∀ b, bfDualB p b = -1 ∨ bfDualB p b = 0 ∨ bfDualB p b = 1))) ∧
      (∀ {M₁ M₂ : Matching G} {k : Nat},
        IsPopularFrac G (FracMatching.halfInt M₁ M₂) → EvenAltPath M₁ M₂ k → False) ∧
      (∀ (S : Matching (starGraph G)) (hS : IsStableMatching (starGraph G) S),
        IsPopularFrac G (starProj (star_stable_is_perfect G hS))) ∧
      (∀ (p : FullHalfIntMatching G),
        ∃ (S : Matching (starGraph G)) (hS : IsStableMatching (starGraph G) S),
          starProj (star_stable_is_perfect G hS) = p.toFrac) ∧
      (∀ x, IsFullHalfIntConvexCombo G x ↔
        ∃ (y : FracMatching (starGraph G)) (hy : IsFracStable (starGraph G) y),
          starToBaseFrac y hy.degB_eq = x) ∧
      (∀ (c : α → β → Rat) (k : Rat),
        (∃ x, IsFullHalfIntConvexCombo G x ∧ fracCost G c x ≤ k) ↔
        (∃ (y : FracMatching (starGraph G)) (_hy : IsFracStable (starGraph G) y),
          fracCost (starGraph G) (starCost c) y ≤ k)) ∧
      (∀ (M₁ M₂ : Matching G) (a : α) (b : β),
        M₁.partnerA a = some b → M₂.partnerA a = none →
        manEval G (FracMatching.halfInt M₁ M₂) a (fun z => (G.voteA a none z : Rat)) =
          -(1 : Rat) / 2)) :=
  ⟨⟨fig1P.isPopularFrac, fig1M1_not_popular, fig1M2_not_popular⟩,
    fun G => ⟨fun p => ⟨bfDual_isPopWitness p, lemma3_witness_ternary p⟩,
      fun hpop P => no_even_halfInt_path hpop P,
      fun _ hS => thm2_starStable_popular hS,
      fun p => thm5_fullPopHalfInt_surjective p,
      fun x => qfull_iff_star_rothblum x,
      fun c k => (thm9_Qfull_EF_and_minCost G).2.2 c k,
      fun M₁ M₂ _ _ h1 h2 => nonfull_last_eval_neg_half M₁ M₂ h1 h2⟩⟩

end PNP.PopularHalfIntegralMatchingKavitha16Atlas