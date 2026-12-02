/-
Copyright (c) 2026 Josh Liebow-Feeser.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Josh Liebow-Feeser
-/
import PNP.AC0ParityLowerBound
import PNP.RossmanAC0GraphPatternCore
import PNP.RossmanBoundedDepthSensitivityCore
import PNP.RossmanAC0KCliqueLowerBound

/-!
# Atlas: Constant-Depth Complexity of `k`-Clique (Rossman, STOC 2008)

This atlas packages a four-module Lean 4 development around Benjamin Rossman,
*"On the Constant-Depth Complexity of `k`-Clique"*, *Proceedings of the 40th Annual ACM
Symposium on Theory of Computing (STOC 2008)*, pp. 721–730, `doi:10.1145/1374376.1374480`,
and sets it beside the unconditional `PARITY ∉ AC⁰` theorem of `PNP.AC0ParityLowerBound`.

## Architecture

1. `PNP.RossmanAC0GraphPatternCore`: graphs on `Fin n`, the finite model `G(n, p)` with exact
   containment formulas, the planted distribution `X ∪ K_A`, superset counting, the threshold
   potential `Φ_k(v, e) = v - 2e / (k - 1)`, non-monotone unbounded fan-in circuits, and the
   exact depth-2 brute-force circuit with `C(n, k) + 1 ≤ n^k + 1` gates.
2. `PNP.RossmanBoundedDepthSensitivityCore`: the locality bound
   `disagreeProb ≤ wires · C(k, 2) / C(n, 2)`, advantage-versus-sensitivity, two-sided
   approximation accounting, the single-pattern barrier for `k`-clique-free patterns, and the
   bounded-pattern discrimination barrier for non-monotone pattern DNFs and CNFs.
3. `PNP.RossmanAC0KCliqueLowerBound`: the threshold first moment, average-case solvers, the
   unconditional `Ω(n²)` wire bound for every depth, Rossman's `ω(n^{k/4})` size bound relative
   to the named invisibility hypothesis, a check that the hypothesis is not vacuous, and the
   conditional clique hierarchy inside `AC⁰`.
4. `PNP.AC0KCliqueLowerBoundAtlas` (this module): the bundled statement
   `RossmanAC0KCliqueAtlas`, its proof `rossman_ac0_kclique_atlas`, and the concrete `k = 4`
   instances `four_clique_potential` and `four_clique_wire_bound`.

## Honest Scope Notes

- **What is unconditional.** Everything in the atlas except the field `rossman_conditional`
  is proved outright, using only the standard axioms `propext`, `Classical.choice`, and
  `Quot.sound`. This includes the depth-2 upper bound, all potential arithmetic, the
  locality bound, the bounded-pattern barrier, and the `Ω(n²)` wire lower bound for
  non-monotone circuits of every depth at the threshold `p = c n^{-2/(k-1)}`.
- **What is conditional.** Rossman's invisibility theorem (constant-depth circuits of size
  `O(n^{k/4})` almost never change their output when a random `k`-clique is planted at the
  threshold) is not proved here. The field `rossman_conditional` derives the `ω(n^{k/4})`
  gate lower bound from the hypothesis `RossmanInvisibility k d c c₁`, and the field
  `invisibility_not_vacuous` shows that the analogous hypothesis is false at size
  `C(n, k) + 1`, so it carries real content.
- **Exponents.** The unconditional bound counts wires and is quadratic in `n`; Rossman's bound
  counts gates and grows like `n^{k/4}`, so it is the stronger statement exactly when `k ≥ 8`.
  The general `(t, α)` trade-off of Rossman's invisibility theorem is not reproduced; only its
  specialization at size `c₁ n^{k/4}` and edge probability `c n^{-2/(k-1)}` appears.
- **Contrast with parity.** `PARITY` needs exponential-size `AC⁰` circuits
  (`parity_contrast`), and Håstad-style restrictions are the classical tool for it. For
  `k`-clique near its threshold, the relevant measure is the planting sensitivity, which the
  locality bound shows is tiny for any circuit reading few edges. The gap between `n^{k/4}`
  and the `O(n^k)` brute force is polynomial, not exponential.
-/

namespace PNP.RossmanAC0

open Finset
open PNP.AC0ParityLowerBound PNP.ConstructiveKarpLipton

/-- The bundled statement of the atlas. Each field is a self-contained proposition; see the
module documentation for which fields are unconditional. -/
structure RossmanAC0KCliqueAtlas : Prop where
  -- Exact depth-2 upper bound with at most `n^k + 1` gates.
  upper_bound : ∀ n k : ℕ, (bruteForceCircuit n k).depth ≤ 2 ∧
    (bruteForceCircuit n k).size ≤ n ^ k + 1 ∧
    ∀ G : Graph n, (bruteForceCircuit n k).eval G = true ↔ HasKClique k G
  -- The `k`-clique has threshold potential zero.
  clique_potential_zero : ∀ k : ℕ, 2 ≤ k → potential k k (k.choose 2) = 0
  -- Every proper nonempty sub-pattern of `K_k` has potential at least `2 / (k - 1)`.
  proper_potential_pos : ∀ k v e : ℕ, 3 ≤ k → 1 ≤ v → v ≤ k → e ≤ v.choose 2 →
    (v = k → e < k.choose 2) → 2 / ((k : ℝ) - 1) ≤ potential k v e
  -- Locality: planting sensitivity of any circuit is at most `wires · C(k, 2) / C(n, 2)`.
  locality : ∀ n k : ℕ, 2 ≤ k → k ≤ n → ∀ p : ℝ, 0 ≤ p → p ≤ 1 → ∀ C : Circuit n,
    disagreeProb k p C.eval ≤ (C.wires : ℝ) * (k.choose 2 : ℝ) / (n.choose 2 : ℝ)
  -- Bounded-pattern discrimination barrier for non-monotone pattern DNFs.
  pattern_barrier : ∀ n k : ℕ, 3 ≤ k → k ≤ n → ∀ c p : ℝ, 0 < c → p ≤ 1 →
    p = c * (n : ℝ) ^ (-(2 : ℝ) / ((k : ℝ) - 1)) → ∀ F : Finset (PatternTerm n),
    (∀ t ∈ F, ∀ S ∈ kSets n k, ¬ cliqueEdges S ⊆ t.pos) →
    disagreeProb k p (patternDNF F) ≤ ∑ t ∈ F, p ^ t.pos.card *
      (2 ^ t.pos.card * patternConst k c t.pos.card * (n : ℝ) ^ (-(2 / ((k : ℝ) - 1))) +
        (t.neg.card : ℝ) * (k.choose 2 : ℝ) / (n.choose 2 : ℝ))
  -- Unconditional `Ω(n²)` wire lower bound at the threshold, for every depth.
  unconditional_threshold : ∀ n k : ℕ, 2 ≤ k → k ≤ n → ∀ c p δ : ℝ, 0 ≤ c → p ≤ 1 →
    p = c * (n : ℝ) ^ (-(2 : ℝ) / ((k : ℝ) - 1)) → ∀ C : Circuit n,
    SolvesKCliqueOnAverage k p δ C.eval →
    (1 - 2 * δ - c ^ k.choose 2 / k.factorial) * (n.choose 2 : ℝ) ≤
      (C.wires : ℝ) * (k.choose 2 : ℝ)
  -- Rossman's `ω(n^{k/4})` gate lower bound, relative to the invisibility hypothesis.
  rossman_conditional : ∀ k d : ℕ, 2 ≤ k → ∀ c c₁ δ : ℝ, 0 ≤ c → c ≤ 1 →
    2 * δ + c ^ k.choose 2 / k.factorial < 1 → RossmanInvisibility k d c c₁ →
    ∃ N : ℕ, ∀ n ≥ N, ∀ C : Circuit n, C.depth ≤ d →
      SolvesKCliqueOnAverage k (c * (n : ℝ) ^ (-(2 : ℝ) / ((k : ℝ) - 1))) δ C.eval →
        c₁ * (n : ℝ) ^ ((k : ℝ) / 4) < C.size
  -- The invisibility hypothesis fails at size `C(n, k) + 1`, so it is not vacuous.
  invisibility_not_vacuous : ∀ n k d : ℕ, k ≤ n → 2 ≤ d → ∀ p s η : ℝ, 0 ≤ p → p ≤ 1 →
    ((n.choose k + 1 : ℕ) : ℝ) ≤ s → η < 1 - (n.choose k : ℝ) * p ^ k.choose 2 →
    ¬ PlantingInvisible n k d p s η
  -- Contrast: `PARITY` has no polynomial-size constant-depth circuits.
  parity_contrast : ∀ (d A k : ℕ) (C : ℕ → AC0Circuit), (∀ n, (C n).WellFormed) →
    (∀ n, (C n).varCount = n) → (∀ n, (C n).depth ≤ d) →
    (∀ n, (C n).gates.length ≤ A * (n + 2) ^ k) →
    ¬ (∀ n, ∀ x ∈ wordsOfLen n, (C n).eval x = parityWord x)

/-- **The atlas theorem.** All fields of `RossmanAC0KCliqueAtlas` hold; only
`rossman_conditional` depends on an assumption, which appears in its own statement. -/
theorem rossman_ac0_kclique_atlas : RossmanAC0KCliqueAtlas where
  upper_bound n k := ⟨bruteForceCircuit_depth_le n k, bruteForceCircuit_size_le n k,
    fun G => bruteForceCircuit_eval G⟩
  clique_potential_zero _ hk := potential_clique hk
  proper_potential_pos _ _ _ hk hv1 hvk he hfull := potential_proper_ge hk hv1 hvk he hfull
  locality _ _ hk2 hkn _ hp0 hp1 C := C.disagreeProb_le_wires hk2 hkn hp0 hp1
  pattern_barrier _ _ hk3 hkn _ _ hc hp1 hp F hfree :=
    patternDNF_disagreeProb_le hk3 hkn hc hp1 hp F hfree
  unconditional_threshold _ _ hk2 hkn _ _ _ hc hp1 hp C h :=
    kclique_wire_lower_bound_threshold hk2 hkn hc hp1 hp C h
  rossman_conditional _ _ hk2 _ _ _ hc0 hc1 hδ hinv := rossman_kclique_omega_nk4 hk2 hc0 hc1 hδ hinv
  invisibility_not_vacuous _ _ _ hkn hd _ _ _ hp0 hp1 hs hη :=
    not_plantingInvisible_of_large hkn hd hp0 hp1 hs hη
  parity_contrast d A k C hwf hvc hdepth hsize := parity_not_in_AC0 d A k C hwf hvc hdepth hsize

/-! ## Concrete Instances for `k = 4` -/

/-- Potential values for `k = 4`: `Φ_4(K_4) = 0`, and `K_4` minus one edge has `Φ_4 = 2 / 3`. -/
theorem four_clique_potential : potential 4 4 6 = 0 ∧ potential 4 4 5 = 2 / 3 := by
  refine ⟨potential_clique (k := 4) (by norm_num), ?_⟩
  unfold potential
  norm_num

/-- **Unconditional `4`-clique bound.** At `p = n^{-2/3}`, every non-monotone circuit of any
depth that solves `4`-clique on average with error at most `1 / 4` on both distributions has
`6 · wires ≥ (11 / 24) · C(n, 2)`. -/
theorem four_clique_wire_bound {n : ℕ} (hn : 4 ≤ n) {p δ : ℝ}
    (hp : p = (n : ℝ) ^ (-(2 : ℝ) / 3)) (hδ : δ ≤ 1 / 4) (C : Circuit n)
    (h : SolvesKCliqueOnAverage 4 p δ C.eval) :
    11 / 24 * (n.choose 2 : ℝ) ≤ 6 * (C.wires : ℝ) := by
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
  have hp' : p = 1 * (n : ℝ) ^ (-(2 : ℝ) / (((4 : ℕ) : ℝ) - 1)) := by
    rw [hp]; norm_num
  have hp1 : p ≤ 1 := by
    rw [hp]
    exact Real.rpow_le_one_of_one_le_of_nonpos hn1 (by norm_num)
  have hmain := kclique_wire_lower_bound_threshold (k := 4) (c := 1) (by norm_num) hn
    (by norm_num) hp1 hp' C h
  have hc4 : (4 : ℕ).choose 2 = 6 := by decide
  have hf4 : (4 : ℕ).factorial = 24 := by decide
  rw [hc4, hf4] at hmain
  have hn2 : (0 : ℝ) ≤ n.choose 2 := Nat.cast_nonneg _
  push_cast at hmain
  nlinarith

end PNP.RossmanAC0
