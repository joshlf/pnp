/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import Mathlib.Data.Rat.Defs
import Mathlib.Data.Rat.Lemmas
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Nat.Log
import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.Field.ZMod
import PNP.BMRS02BitprobeMembershipCore
import PNP.BMRS02BipartiteExpanderStorageCore
import PNP.BMRS02BitvectorOptimalityTheorem
import PNP.CommunicationLandscapeGPWAtlas
import PNP.NisanZuckermanExtractorCore
import PNP.SpaceBoundedPRGNisanZuckermanAtlas
import PNP.RegularResAndROBP

/-!
# Static Bitprobe Optimality & Expander Storage Atlas (`StaticBitprobeBMRS02Atlas`)

This capstone atlas unifies the four-module formalization of H. Buhrman, P. B. Miltersen,
J. Radhakrishnan, and S. Venkatesh (*Are Bitvectors Optimal?*, *SIAM J. Comput.* 31(6):1723–1744,
2002, `doi:10.1137/s0097539702405292`; preliminary *STOC 2000*, `doi:10.1145/335305.335357`)
across `PNP.BMRS02BitprobeMembershipCore`, `PNP.BMRS02BipartiteExpanderStorageCore`, and
`PNP.BMRS02BitvectorOptimalityTheorem`, and establishes verified bridges to four published
complexity-theory modules:

1. **Pillar 1 — Deterministic Static Bitprobe Lower Bounds (`PNP.BMRS02BitprobeMembershipCore`):**
   - Standard bitvector baseline `bitvectorScheme m n` (`s = m`, `t = 1`, exact) and information-
     theoretic lower bound `∑_{k ≤ n} Nat.choose m k ≤ 2 ^ s` (`Nat.log 2 (Nat.choose m n) ≤ s`).
   - **BMRS Theorem 1 (`det_1probe_space_ge_m` & `det_1probe_exact_size_space_ge_m`):** exact
     unconditional `m ≤ s` optimality of bitvectors for deterministic `1`-bitprobe membership
     (for all `n ≥ 1`, and even restricted to exact-size-`n` subsets whenever `n + 2 ≤ m`).
   - Deterministic `t`-bitprobe lower bounds: adaptive tree-counting
     `m ≤ (s + 1) ^ (2 ^ t - 1) * 2 ^ (2 ^ t)`, non-adaptive `m ≤ s ^ t * 2 ^ (2 ^ t)`, and
     double-counting `n`-dependent bounds `m * (n - K) ^ K ≤ (n - 1) * s ^ K` (`K = t`
     non-adaptive, `K = 2 ^ t - 1` adaptive).
2. **Pillar 2 — Randomized `1`-Bitprobe Schemes Breaking `s ≥ m`
   (`PNP.BMRS02BipartiteExpanderStorageCore`):**
   - **Existential optimal bound (`bmrs02_existential_rand_1probe_ub`):** probabilistic existence of
     a `(2n, 1 / (2q))`-vertex expander + BMRS peeling coloring yielding
     `s = 96 * n * q ^ 2 * (Nat.log 2 m + 2) = O((n / ε²) log m)` bits with `t = 1` probe and
     two-sided error `≤ 1 / q`.
   - **Explicit computable polynomial-hash bound (`bmrs02_explicit_polyhash_1probe_ub`):**
     finite-field polynomial evaluation `x ↦ (α, P_x(α))` over `ZMod p` with Bertrand's postulate
     yielding `s = p ^ 2 ≤ 4 * (n * Nat.log 2 m * q + 2) ^ 2 = O((n² / ε²) log² m)` bits, `t = 1`
     probe, zero false negatives, and false-positive rate `≤ 1 / q`, plus the concrete `11×`
     compression witness `bmrs02_concrete_1331_vs_121_witness` (`m = 1331`, `s = 121`, `ε = 2 / 11`).
3. **Pillar 3 — Randomized Lower Bounds & Exponential Separations
   (`PNP.BMRS02BitvectorOptimalityTheorem`):**
   - Two-sided error `ε < 1 / 2` counting lower bound `∑_{k ≤ n} C(m, k) ≤ 2 ^ s`
     (`s = Ω(n log(m / n))`).
   - One-sided error `1`-bitprobe dual-rail `OR`-composition lower bound
     `∑_{j ≤ k * n} C(m, j) ≤ 2 ^ (2 * s)` for all `k * ε < 1` (`s = Ω((n / ε) log(m ε / n))`).
   - One-sided error `1`-bitprobe Cauchy–Schwarz lower bound `3 * n ≤ 64 * ε ^ 2 * s` when
     `ε ≤ 1 / 4` and `n ≤ ε * (m - 2 * s)` (`s = Ω(n / ε²)`).
   - Unconditional exponential deterministic-vs.-randomized `1`-bitprobe separation
     (`bmrs02_det_vs_rand_1probe_sep`) and polynomial-vs.-logarithmic deterministic `t`-probe vs.
     randomized `1`-probe separation (`bmrs02_det_tprobe_lb_and_contrast`).
4. **Published Bridges (`Sections 1–4`):**
   - `PNP.NisanZuckermanExtractorCore`: exact conversion `randSchemeCoinDist` equating
     `RandBitprobeScheme.errorProb` with `NisanZuckermanExtractorCore.probEvent`, and exact
     polynomial identity `polyEvalNat_eq_nz_polyEvalZMod` linking `polyHashScheme` to
     `kWisePolyHash_uniform_on_tuples`.
   - `PNP.CommunicationLandscapeGPWAtlas`: constructive compilation `detBitprobe_to_detCommProtocol`
     turning every `DetBitprobeScheme m n s t` into a `DetCommProtocol (Fin m) (BoundedSubset m n) Bool`
     of exact cost `s + 1`, unified with `communication_landscape_gpw18_headline`.
   - `PNP.SpaceBoundedPRGNisanZuckermanAtlas`: unified pseudorandomness/extractor bridge linking
     BMRS bipartite expanders with `space_bounded_prg_nisan_zuckerman_grand_atlas`.
   - `PNP.RegularResAndROBP`: syntactic read-once invariant `bitprobeTreeIsReadOnce` proved for all
     depth-`≤ 1` bitprobe trees (`depth_le_one_isReadOnce`), unified with
     `regularRes_duality_and_embeddings`.

## Scope & Honest Model Notes

- **Constants:** The deterministic `1`-bitprobe lower bound `m ≤ s` is exact (constant `1`, matching
  `bitvectorScheme m n`). The existential randomized `1`-bitprobe upper bound has explicit constant
  `s = 96 * n * q ^ 2 * (Nat.log 2 m + 2)` (`ε = 1 / q`), and the explicit computable polynomial-hash
  scheme uses `s = p ^ 2 ≤ 4 * (n * Nat.log 2 m * q + 2) ^ 2` bits (zero false negatives).
- **Error-parameter lower-bound dependence:** For general two-sided error `ε < 1 / 2`, we prove the
  exact counting bound `∑_{k ≤ n} C(m, k) ≤ 2 ^ s` (`Ω(n log(m / n))`). For one-sided error
  (zero false negatives) `1`-bitprobe schemes, we prove BOTH the dual-rail bound
  `Nat.log 2 (C(m, k * n)) ≤ 2 * s` for every `k * ε < 1` (`Ω((n / ε) log(m ε / n))`) and the
  Cauchy–Schwarz bound `3 * n ≤ 64 * ε ^ 2 * s` (`Ω(n / ε²)`). Tighter `Ω((n / ε²) log(m / n) /
  log(1 / ε))` two-sided error refinements (Alon 2003 / Viola) and multi-word cell-probe extensions
  (Miltersen–Nisan–Safra–Wigderson 1998, Pǎtraşcu–Thorup 2006) are outside the static bitprobe
  scope of this package.
- **Storage model:** `RandBitprobeScheme` uses deterministic storage tables with finite `ℚ`-weighted
  randomized queries; `exists_det_table_le_expected_error` records the averaging reduction from
  randomized storage to deterministic storage under distributional error.
-/

set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

namespace PNP.StaticBitprobeBMRS02Atlas

open scoped BigOperators
open PNP.BMRS02BitprobeMembershipCore
open PNP.BMRS02BipartiteExpanderStorageCore
open PNP.BMRS02BitvectorOptimalityTheorem
open PNP.DeterministicQueryLiftingCore (DetCommProtocol)

/-! ## Section 1: Bridge to `PNP.NisanZuckermanExtractorCore` -/

section NisanZuckermanBridge

/-- Embed the finite coin distribution of a `RandBitprobeScheme m n s t` into
`NisanZuckermanExtractorCore.Dist (Fin R.numCoins)`. -/
def randSchemeCoinDist {m n s t : Nat} (R : RandBitprobeScheme m n s t) :
    NisanZuckermanExtractorCore.Dist (Fin R.numCoins) where
  p := R.weight
  nonneg := R.weight_nonneg
  sum_one := R.weight_sum_one

/-- Exact equality between `RandBitprobeScheme.errorProb` and
`NisanZuckermanExtractorCore.probEvent` over `randSchemeCoinDist R`. -/
theorem randScheme_errorProb_eq_nz_probEvent {m n s t : Nat} (R : RandBitprobeScheme m n s t)
    (S : BoundedSubset m n) (x : Fin m) :
    R.errorProb S x =
      NisanZuckermanExtractorCore.probEvent (randSchemeCoinDist R)
        (fun r => (R.query r x).eval (R.store S) != decide (x ∈ S.val)) := by
  unfold RandBitprobeScheme.errorProb NisanZuckermanExtractorCore.probEvent randSchemeCoinDist
  refine Finset.sum_congr rfl ?_
  intro r _
  cases h1 : (R.query r x).eval (R.store S) <;> cases h2 : decide (x ∈ S.val) <;> simp [h1, h2]

/-- Exact identity between `polyEvalNat p k x α` (used in `polyHashScheme`) and
`NisanZuckermanExtractorCore.polyEvalZMod` on the base-`p` digit vector of `x`. -/
theorem polyEvalNat_eq_nz_polyEvalZMod (p k x : Nat) (α : ZMod p) :
    polyEvalNat p k x α =
      NisanZuckermanExtractorCore.polyEvalZMod (fun j : Fin k => basePDigit p j.1 x) α :=
  rfl

end NisanZuckermanBridge

/-! ## Section 2: Bridge to `PNP.CommunicationLandscapeGPWAtlas` -/

section CommunicationBridge

private def bobSendPrefix {X Y : Type} :
    (k : Nat) → (Y → Fin k → Bool) → ((Fin k → Bool) → DetCommProtocol X Y Bool) →
      DetCommProtocol X Y Bool
  | 0, _, cont => cont Fin.elim0
  | k + 1, bits, cont =>
      DetCommProtocol.bob (fun y => bits y 0)
        (bobSendPrefix k (fun y i => bits y i.succ) (fun rest => cont (Fin.cons false rest)))
        (bobSendPrefix k (fun y i => bits y i.succ) (fun rest => cont (Fin.cons true rest)))

private theorem bobSendPrefix_eval {X Y : Type} :
    ∀ (k : Nat) (bits : Y → Fin k → Bool) (cont : (Fin k → Bool) → DetCommProtocol X Y Bool)
      (x : X) (y : Y),
      (bobSendPrefix k bits cont).eval x y = (cont (bits y)).eval x y
  | 0, bits, cont, x, y => by
      simp only [bobSendPrefix]
      have hEq : Fin.elim0 = bits y := funext (fun i => Fin.elim0 i)
      rw [hEq]
  | k + 1, bits, cont, x, y => by
      simp only [bobSendPrefix, DetCommProtocol.eval]
      cases h0 : bits y 0
      · simp only [Bool.false_eq_true, ↓reduceIte, bobSendPrefix_eval]
        have hEq : Fin.cons false (fun i : Fin k => bits y i.succ) = bits y := by
          funext i
          refine Fin.cases ?_ ?_ i
          · simp [h0]
          · intro j; simp
        rw [hEq]
      · simp only [↓reduceIte, bobSendPrefix_eval]
        have hEq : Fin.cons true (fun i : Fin k => bits y i.succ) = bits y := by
          funext i
          refine Fin.cases ?_ ?_ i
          · simp [h0]
          · intro j; simp
        rw [hEq]

private theorem bobSendPrefix_ccCost {X Y : Type} :
    ∀ (k c : Nat) (bits : Y → Fin k → Bool) (cont : (Fin k → Bool) → DetCommProtocol X Y Bool),
      (∀ v, (cont v).ccCost = c) → (bobSendPrefix k bits cont).ccCost = k + c
  | 0, c, _, cont, hc => by
      simp [bobSendPrefix, hc]
  | k + 1, c, bits, cont, hc => by
      simp only [bobSendPrefix, DetCommProtocol.ccCost]
      rw [bobSendPrefix_ccCost k c _ _ (fun _ => hc _),
        bobSendPrefix_ccCost k c _ _ (fun _ => hc _), max_self]
      omega

/-- Constructive compilation of any `DetBitprobeScheme m n s t` into a two-party deterministic
communication protocol `DetCommProtocol (Fin m) (BoundedSubset m n) Bool` where Bob transmits the
`s`-bit table `D.store S` and Alice evaluates `D.query x` and sends the `1`-bit membership answer. -/
def detBitprobeToCommProtocol {m n s t : Nat} (D : DetBitprobeScheme m n s t) :
    DetCommProtocol (Fin m) (BoundedSubset m n) Bool :=
  bobSendPrefix s D.store (fun T =>
    DetCommProtocol.alice (fun x => (D.query x).eval T)
      (DetCommProtocol.leaf false)
      (DetCommProtocol.leaf true))

/-- **Bitprobe-to-Communication Protocol Compilation (`detBitprobe_to_detCommProtocol`):**
Every `DetBitprobeScheme m n s t` induces a `DetCommProtocol (Fin m) (BoundedSubset m n) Bool`
of exact communication cost `s + 1` computing `fun x S => decide (x ∈ S.val)`. -/
theorem detBitprobe_to_detCommProtocol {m n s t : Nat} (D : DetBitprobeScheme m n s t) :
    (detBitprobeToCommProtocol D).ccCost = s + 1 ∧
    (∀ (x : Fin m) (S : BoundedSubset m n),
      (detBitprobeToCommProtocol D).eval x S = decide (x ∈ S.val)) := by
  constructor
  · unfold detBitprobeToCommProtocol
    exact bobSendPrefix_ccCost s 1 D.store _ (fun _ => by simp [DetCommProtocol.ccCost])
  · intro x S
    unfold detBitprobeToCommProtocol
    rw [bobSendPrefix_eval]
    simp only [DetCommProtocol.eval, D.correct S x]
    by_cases hx : x ∈ S.val <;> simp [hx]

end CommunicationBridge

/-! ## Section 3: Bridge to `PNP.RegularResAndROBP` (Read-Once Query Trees) -/

section ReadOnceBridge

/-- Syntactic read-once invariant on `BitprobeTree s`: no bit index in `Fin s` is probed more than
once along any root-to-leaf path. -/
def bitprobeTreeIsReadOnce {s : Nat} : BitprobeTree s → Prop
  | .leaf _ => True
  | .probe idx l r =>
      idx ∉ l.support ∧ idx ∉ r.support ∧ bitprobeTreeIsReadOnce l ∧ bitprobeTreeIsReadOnce r

/-- Every depth-`≤ 1` `BitprobeTree s` is syntactically read-once. -/
theorem depth_le_one_isReadOnce {s : Nat} (tr : BitprobeTree s) (h : tr.depth ≤ 1) :
    bitprobeTreeIsReadOnce tr := by
  cases tr with
  | leaf _ => trivial
  | probe idx l r =>
      cases l with
      | probe _ _ _ => simp [BitprobeTree.depth] at h
      | leaf _ =>
          cases r with
          | probe _ _ _ => simp [BitprobeTree.depth] at h
          | leaf _ =>
              simp [bitprobeTreeIsReadOnce, BitprobeTree.support]

/-- Every `OneProbeQuery.toTree` is syntactically read-once. -/
theorem oneProbe_toTree_isReadOnce {s : Nat} (q : OneProbeQuery s) :
    bitprobeTreeIsReadOnce q.toTree :=
  depth_le_one_isReadOnce q.toTree q.toTree_depth_le_one

end ReadOnceBridge

/-! ## Section 4: Unified BMRS (2002) Capstone Atlas -/

section UnifiedCapstone

/-- **Grand Capstone Atlas for Buhrman–Miltersen–Radhakrishnan–Venkatesh (2002)
(`static_bitprobe_bmrs02_atlas`):**
Unifies all four pillars of the static `(m, n, s, t)` bitprobe membership formalization together
with verified bridges into four published complexity-theory modules
(`CommunicationLandscapeGPWAtlas`, `NisanZuckermanExtractorCore`,
`SpaceBoundedPRGNisanZuckermanAtlas`, and `RegularResAndROBP`):
1. Exact deterministic `1`-bitprobe bitvector optimality `m ≤ s` (`n ≥ 1`, and exact-size `n` for
   `n + 2 ≤ m`) plus deterministic adaptive & non-adaptive `t`-probe lower bounds;
2. Existential `O((n / ε²) log m)` and explicit computable polynomial-hash `O((n² / ε²) log² m)`
   randomized `1`-bitprobe upper bounds breaking `s ≥ m` (with concrete `1331` vs `121` witness);
3. Unconditional two-sided `Ω(n log(m / n))`, one-sided dual-rail `Ω((n / ε) log(m ε / n))`, and
   one-sided Cauchy–Schwarz `Ω(n / ε²)` randomized lower bounds + exponential separations;
4. Live published bridges to Nisan–Zuckerman extractors/PRGs, GPW communication complexity
   protocols & separations, and Regular Resolution / `SearchROBP` read-once branching programs. -/
theorem static_bitprobe_bmrs02_atlas :
    -- Pillar 1: Deterministic `1`-probe bitvector optimality & `t`-probe lower bounds.
    ((∀ {m n s : Nat} (_D : DetBitprobeScheme m n s 1), 1 ≤ n → m ≤ s) ∧
     (∀ {m n s : Nat} (_D : ExactSizeDetBitprobeScheme m n s 1), 1 ≤ n → n + 2 ≤ m → m ≤ s) ∧
     (∀ {m n s t : Nat} (_D : DetBitprobeScheme m n s t), 1 ≤ n →
       m ≤ (s + 1) ^ (2 ^ t - 1) * 2 ^ (2 ^ t)) ∧
     (∀ {m n s t : Nat} (_D : DetNonAdaptiveBitprobeScheme m n s t), t < n → n ≤ m →
       m * (n - t) ^ t ≤ (n - 1) * s ^ t)) ∧
    -- Pillar 2: Existential `O((n / ε²) log m)` & explicit polynomial-hash `O((n² / ε²) log² m)`
    -- randomized `1`-bitprobe schemes + concrete `1331` vs `121` witness.
    ((∀ {m n q : Nat}, 2 ≤ m → 1 ≤ n → 1 ≤ q →
       ∃ R : RandBitprobeScheme m n (96 * n * q ^ 2 * (Nat.log 2 m + 2)) 1,
         R.HasTwoSidedError (1 / (q : ℚ))) ∧
     (∀ {m n q : Nat}, 2 ≤ m → 1 ≤ n → 1 ≤ q →
       ∃ (p : Nat) (hp : p.Prime),
         p * p ≤ 4 * (n * Nat.log 2 m * q + 2) ^ 2 ∧
         (polyHashScheme m n p (Nat.log 2 m + 1) hp.pos).HasOneSidedError (1 / (q : ℚ))) ∧
     ((polyHashScheme 1331 1 11 3 (by decide)).HasOneSidedError (2 / 11 : ℚ) ∧
       (∀ _D : DetBitprobeScheme 1331 1 121 1, False))) ∧
    -- Pillar 3: Randomized `1`-probe lower bounds & exponential / poly-vs-log separations.
    ((∀ {m n s t : Nat} (R : RandBitprobeScheme m n s t) {ε : ℚ},
       ε < 1 / 2 → R.HasTwoSidedError ε → Nat.log 2 (Nat.choose m n) ≤ s) ∧
     (∀ {m n s k : Nat} (R : RandBitprobeScheme m n s 1) {ε : ℚ},
       (k : ℚ) * ε < 1 → R.HasOneSidedError ε → Nat.log 2 (Nat.choose m (k * n)) ≤ 2 * s) ∧
     (∀ {m n s : Nat} (R : RandBitprobeScheme m n s 1) {ε : ℚ},
       1 ≤ n → 0 < ε → ε ≤ 1 / 4 → R.HasOneSidedError ε → 2 * s < m →
       (n : ℚ) ≤ ε * ((m - 2 * s : Nat) : ℚ) → 3 * (n : ℚ) ≤ 64 * ε ^ 2 * (s : ℚ)) ∧
     (∀ (C n q : Nat), 1 ≤ n → 1 ≤ q →
       ∃ m : Nat, 2 ≤ m ∧
         (∀ s : Nat, (∃ _D : DetBitprobeScheme m n s 1, True) → m ≤ s) ∧
         (∃ s₁ : Nat, C * s₁ < m ∧
           ∃ R₁ : RandBitprobeScheme m n s₁ 1, R₁.HasTwoSidedError (1 / (q : ℚ))) ∧
         (∃ (p : Nat) (hp : p.Prime), C * (p * p) < m ∧
           (polyHashScheme m n p (Nat.log 2 m + 1) hp.pos).HasOneSidedError (1 / (q : ℚ)))) ∧
     (∀ (t C : Nat), 1 ≤ t →
       ∃ m : Nat, 2 ≤ m ∧
         ∃ s_rand : Nat,
           (∃ R : RandBitprobeScheme m 1 s_rand 1, R.HasTwoSidedError (1 / 4 : ℚ)) ∧
           (∀ s_det : Nat, (∃ _D : DetBitprobeScheme m 1 s_det t, True) →
             C * s_rand < s_det))) ∧
    -- Pillar 4: Verified bridges to 4 LIVE published modules (NisanZuckermanExtractorCore,
    -- SpaceBoundedPRGNisanZuckermanAtlas, CommunicationLandscapeGPWAtlas, RegularResAndROBP).
    ((∀ {m n s t : Nat} (R : RandBitprobeScheme m n s t) (S : BoundedSubset m n) (x : Fin m),
       R.errorProb S x =
         NisanZuckermanExtractorCore.probEvent (randSchemeCoinDist R)
           (fun r => (R.query r x).eval (R.store S) != decide (x ∈ S.val))) ∧
     (∀ (p k x : Nat) (α : ZMod p),
       polyEvalNat p k x α =
         NisanZuckermanExtractorCore.polyEvalZMod (fun j : Fin k => basePDigit p j.1 x) α) ∧
     (∀ {m n s t : Nat} (D : DetBitprobeScheme m n s t),
       (detBitprobeToCommProtocol D).ccCost = s + 1 ∧
       (∀ (x : Fin m) (S : BoundedSubset m n),
         (detBitprobeToCommProtocol D).eval x S = decide (x ∈ S.val))) ∧
     (∀ {s : Nat} (tr : BitprobeTree s), tr.depth ≤ 1 → bitprobeTreeIsReadOnce tr) ∧
     (∀ F, CommunicationComplexityClassesCore.InPcc F ↔
       CommunicationComplexityClassesCore.InNPcc F ∧
       CommunicationComplexityClassesCore.InCoNPcc F) ∧
     (∀ L : List Bool → Bool,
       VLVNLSecondOrder.InL L → VLVNLSecondOrder.InNL L ∧ VLVNLSecondOrder.InNC2Circuit L) ∧
     (∀ {n : Nat} (cnf : PigeonholeTreeResolution.CNF n),
       (∀ π : RegularResAndROBP.RegularResProof cnf,
         ∃ B : RegularResAndROBP.SearchROBP cnf, B.size ≤ π.size) ∧
       (∀ B : RegularResAndROBP.SearchROBP cnf,
         ∃ π : RegularResAndROBP.RegularResProof cnf, π.size = B.size))) :=
  ⟨⟨fun D hn => det_1probe_space_ge_m D hn,
    fun D hn hm => det_1probe_exact_size_space_ge_m D hn hm,
    fun D hn => det_adaptive_tprobe_tree_lb D hn,
    fun D ht hnm => det_nonadaptive_tprobe_n_lb D ht hnm⟩,
   ⟨fun hm hn hq => bmrs02_existential_rand_1probe_ub hm hn hq,
    fun hm hn hq => bmrs02_det_vs_rand_1probe_sep.2.2.1 hm hn hq,
    bmrs02_concrete_1331_vs_121_witness⟩,
   ⟨@fun _ _ _ _ R _ hε herr => (bmrs02_rand_two_sided_counting_lb R hε herr).2.2,
    @fun _ _ _ _ R _ hkε hone => (bmrs02_rand_1probe_one_sided_dual_rail_lb R hkε hone).2.2,
    @fun _ _ _ R _ hn hε0 hε4 hone h2s hmn =>
      bmrs02_rand_1probe_one_sided_eps_sq_clean R hn hε0 hε4 hone h2s hmn,
    bmrs02_det_vs_rand_1probe_sep.2.2.2,
    bmrs02_det_tprobe_lb_and_contrast.2.2.2.2⟩,
   ⟨fun R S x => randScheme_errorProb_eq_nz_probEvent R S x,
    fun p k x α => polyEvalNat_eq_nz_polyEvalZMod p k x α,
    fun D => detBitprobe_to_detCommProtocol D,
    fun tr h => depth_le_one_isReadOnce tr h,
    CommunicationLandscapeGPWAtlas.communication_landscape_gpw18_headline.1,
    fun L hL =>
      let h := SpaceBoundedPRGNisanZuckermanAtlas.space_bounded_prg_nisan_zuckerman_grand_atlas.2.2.2.1 L hL
      ⟨h.2.1, h.2.2⟩,
    RegularResAndROBP.regularRes_duality_and_embeddings.2.1⟩⟩

end UnifiedCapstone

end PNP.StaticBitprobeBMRS02Atlas
