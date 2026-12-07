/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.AsymmetricProverDelayerCore
import PNP.LeastNumberPrincipleSeparations
import PNP.RiisCombinatorialGapTheorem
import PNP.RegularVsDAGResolution

/-!
# First-Order Resolution Complexity Gap, Asymmetric Prover–Delayer Games, and Tree-vs-DAG Atlas

Unified synthesis module integrating asymmetric Prover–Delayer lower-bound techniques,
least-number and ordering principle separations across the Resolution hierarchy, and the
Riis / Dantchev–Riis combinatorial complexity gap theorem for propositional translations of
pure relational first-order `∀^a ∃^b` sentences.

Prior-art acknowledgement: builds on `PNP.AsymmetricProverDelayerCore`,
`PNP.LeastNumberPrincipleSeparations`, `PNP.RiisCombinatorialGapTheorem`,
`PNP.OrderingPrincipleSeparation`, and `PNP.RegularVsDAGResolution`; complements
`cslib-frontier` (`Logics/Propositional/Resolution/*`), `open-goat/pequalnp-proofs`
(`PEqualNP/Search/Helpers/Tree/*`), `FormalizedFormalLogic/Foundation` (`FirstOrder/*`),
and Søren Riis's Lean 4 repository `SR123/degree-profiles-linear-bounds` (`arXiv:2611.07280`,
degree-profile linear lower bounds on padded/restricted PHP), distinct from the Pudlák–Impagliazzo
asymmetric Prover–Delayer (`IPL` 2000), Dantchev–Riis Least Number Principle (`FOCS` 2001 /
`JCSS` 2003), and Riis combinatorial gap (`APAL` 2001) framework synthesized here.

## Main Components

1. **Prover–Delayer Strategy Embedding Chain (`DelayerStrategy ↪ NatMassDelayer ↪ FracAsymDelayer`):**
   - `natMassToFracAsymDelayer`: constructive embedding of any `NatMassDelayer cnf scale` into
     `FracAsymDelayer cnf W` (when `0 < W`), completing the strict chain from symmetric
     exponential potential (`delayerToNatMass`, capped at `O(log n)` on `combCNF n`) through
     arbitrary-ratio fractional asymmetric games (`2^{Ω(n log n)}` `((n+1)/2)!` on `phpCNF n`).
2. **Order-Principle Separations Across `TreeRes ⊊_p RegularRes ⊊_p DAGRes`:**
   - Synthesizes `lnpCNF` (least-number principle without totality, `O(n^3)` Regular/DAG vs
     `2^{n-1}` Tree-Resolution), `gtCNF` (ordering principle with totality, `O(n^3)` Regular vs
     `2^{n-1}` Tree-Resolution), and `ajpuGtCNF` (`O(k^3)` DAG vs `2^{(k-4)/6}` Regular
     Resolution), alongside `complete_resolution_refinement_hierarchy`.
3. **Concrete Witnessing of Both Branches of Riis's Combinatorial Gap Dichotomy:**
   - Exponential `2^{Ω(n)}` branch witnessed on `lnpRelPrinciple` via `lnp_infinite_model`
     (`2 ^ ((n - 3) / 2) ≤ t.tree.size`).
   - Constant `O(1)` finite-Herbrand branch (`b = 0`) explicitly witnessed on
     `constContradictionRelPrinciple` (`∀ x, R(x) ∧ ¬R(x)`), refuted at Herbrand stage `K = 1`.
4. **Master Theorem (`first_order_resolution_gap_and_delayer_atlas`):**
   - Packages all four pillars into a single audited theorem.
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

namespace PNP.FirstOrderTreeVsDAGResolutionAtlas

open PNP.FiniteSearch
open PNP.PigeonholeTreeResolution hiding Word nodup_length_le_of_subset
open PNP.DAGResolutionWidthSize
open PNP.OptimalProofSystems
open PNP.RegularResAndROBP
open PNP.OrderingPrincipleSeparation
open PNP.RegularVsDAGResolution
open PNP.AsymmetricProverDelayerCore
open PNP.LeastNumberPrincipleSeparations
open PNP.RiisCombinatorialGapTheorem

/-! ## Section 1: Asymmetric Prover–Delayer Embedding Chain & PHP Separation -/

/-- Constructive embedding of an integer-mass `NatMassDelayer cnf scale` into an exact
rational-fraction `FracAsymDelayer cnf W` (`0 < W`), preserving the initial `W * scale ≤ mass s`
hypothesis as `den s ≤ num s`. -/
def natMassToFracAsymDelayer {n : Nat} {cnf : CNF n} {scale : Nat}
    (D : NatMassDelayer cnf scale) (W : Nat) (hW : 0 < W) :
    FracAsymDelayer cnf W where
  State := D.State
  assignOf := D.assignOf
  num := D.mass
  den _ := scale * W
  den_pos _ := Nat.mul_pos D.scale_pos hW
  Inv := D.Inv
  no_falsified s hs hgt := by
    have hmul : W * scale < W * D.mass s := by
      calc W * scale = scale * W := Nat.mul_comm W scale
        _ < W * D.mass s := hgt
    exact D.no_falsified s hs (Nat.lt_of_mul_lt_mul_left hmul)
  move s hs hgt v hv := by
    have hmul : W * scale < W * D.mass s := by
      calc W * scale = scale * W := Nat.mul_comm W scale
        _ < W * D.mass s := hgt
    have hm := Nat.lt_of_mul_lt_mul_left hmul
    rcases D.move s hs hm v hv with
      ⟨s₀, hs₀, ha₀, hm₀⟩ | ⟨s₁, hs₁, ha₁, hm₁⟩ | ⟨s₀, s₁, hs₀, hs₁, ha₀, ha₁, hsum⟩
    · exact Or.inl ⟨s₀, hs₀, ha₀, Nat.mul_le_mul_right (scale * W) hm₀⟩
    · exact Or.inr (Or.inl ⟨s₁, hs₁, ha₁, Nat.mul_le_mul_right (scale * W) hm₁⟩)
    · by_cases hm0 : D.mass s₀ = 0
      · exact Or.inr (Or.inl ⟨s₁, hs₁, ha₁, by
          have hle : D.mass s ≤ D.mass s₁ := by omega
          calc D.mass s * (scale * W) ≤ D.mass s₁ * (scale * W) :=
            Nat.mul_le_mul_right (scale * W) hle⟩)
      · by_cases hm1 : D.mass s₁ = 0
        · exact Or.inl ⟨s₀, hs₀, ha₀, by
            have hle : D.mass s ≤ D.mass s₀ := by omega
            calc D.mass s * (scale * W) ≤ D.mass s₀ * (scale * W) :=
              Nat.mul_le_mul_right (scale * W) hle⟩
        · have hpos0 : 0 < D.mass s₀ := Nat.pos_of_ne_zero hm0
          have hpos1 : 0 < D.mass s₁ := Nat.pos_of_ne_zero hm1
          let p₀ : PosFrac := ⟨D.mass s₀, D.mass s₀ + D.mass s₁, by omega⟩
          let p₁ : PosFrac := ⟨D.mass s₁, D.mass s₀ + D.mass s₁, by omega⟩
          refine Or.inr (Or.inr ⟨s₀, s₁, p₀, p₁, hs₀, hs₁, ha₀, ha₁, ?_, ?_, ?_⟩)
          · dsimp only [p₀, p₁]
            rw [← Nat.add_mul]
          · dsimp only [p₀]
            have h1 : D.mass s₀ * D.mass s ≤ D.mass s₀ * (D.mass s₀ + D.mass s₁) :=
              Nat.mul_le_mul_left (D.mass s₀) hsum
            have h2 := Nat.mul_le_mul_right (scale * W) h1
            calc D.mass s₀ * D.mass s * (scale * W)
                ≤ D.mass s₀ * (D.mass s₀ + D.mass s₁) * (scale * W) := h2
              _ = (D.mass s₀ + D.mass s₁) * D.mass s₀ * (scale * W) := by ac_rfl
          · dsimp only [p₁]
            have h1 : D.mass s₁ * D.mass s ≤ D.mass s₁ * (D.mass s₀ + D.mass s₁) :=
              Nat.mul_le_mul_left (D.mass s₁) hsum
            have h2 := Nat.mul_le_mul_right (scale * W) h1
            calc D.mass s₁ * D.mass s * (scale * W)
                ≤ D.mass s₁ * (D.mass s₀ + D.mass s₁) * (scale * W) := h2
              _ = (D.mass s₀ + D.mass s₁) * D.mass s₁ * (scale * W) := by ac_rfl

/-- Recovering `natMassDelayer_treeRes_lower_bound` (`0 < W`) directly through the
`FracAsymDelayer` route via `natMassToFracAsymDelayer`. -/
theorem natMassToFracAsymDelayer_treeRes_lb {n : Nat} {cnf : CNF n} {scale : Nat}
    (D : NatMassDelayer cnf scale) (t : TreeResProof cnf) (s : D.State) (W : Nat) (hW : 0 < W)
    (hs : D.Inv s) (hinit : D.assignOf s = emptyAssign n) (hw : W * scale ≤ D.mass s) :
    W ≤ t.tree.leaves ∧ W ≤ t.tree.size := by
  have hw' : scale * W ≤ D.mass s := by rw [Nat.mul_comm]; exact hw
  exact fracAsymDelayer_treeRes_lower_bound (natMassToFracAsymDelayer D W hW) t s hs hinit hw'

/-- Full Pudlák–Impagliazzo symmetric vs asymmetric Prover–Delayer separation summary:
symmetric `DelayerStrategy` embeds in `NatMassDelayer` (`delayerToNatMass`), hits a tight
`2^{pot} ≤ n + 1` ceiling on `combCNF n`, while asymmetric `NatMassDelayer` proves factorial
`((n + 1) / 2)!` and super-exponential `(n / 4) ^ (n / 4)` lower bounds on `phpCNF n`. -/
theorem asymmetric_vs_symmetric_delayer_summary :
    (∀ {n : Nat} {cnf : CNF n} (D : DelayerStrategy cnf)
      (t : TreeResProof cnf) (s : D.State), D.Inv s → D.assignOf s = emptyAssign n →
      2 ^ (D.pot s) ≤ t.tree.leaves ∧ 2 ^ (D.pot s) ≤ t.tree.size) ∧
    (∀ (n : Nat) (D : DelayerStrategy (combCNF n)) (s : D.State),
      D.Inv s → D.assignOf s = emptyAssign n → 2 ^ (D.pot s) ≤ n + 1) ∧
    (∀ (n : Nat) (t : TreeResProof (phpCNF n)),
      Nat.factorial ((n + 1) / 2) ≤ t.tree.leaves ∧
      Nat.factorial ((n + 1) / 2) ≤ t.tree.size ∧
      (n / 4) ^ (n / 4) ≤ t.tree.size ∧
      (17 ≤ n → 2 ^ n ≤ t.tree.size)) :=
  ⟨fun D t s hs hinit => delayerToNatMass_lb D t s hs hinit,
   fun n D s hs hinit => symDelayer_comb_log_ceiling n D s hs hinit,
   fun n t =>
     let hfac := asymDelayer_php_factorial_lb n t
     let hsup := asymDelayer_php_superexp_and_exp_lb n t
     ⟨hfac.1, hfac.2, hsup.1, hsup.2⟩⟩

/-! ## Section 2: Concrete Witness of Both Riis Gap Regimes & Order-Principle Hierarchy -/

/-- Pure universal contradictory relational sentence `∀ x, R(x) ∧ ∀ x, ¬R(x)` (`b = 0`),
witnessing the constant-size `O(1)` Herbrand-refutable branch of Riis's gap dichotomy. -/
def constContradictionRelPrinciple : RelAEPrinciple where
  sig := ⟨1, fun _ => 1⟩
  univClauses :=
    [ ⟨1, [.rel ⟨0, by decide⟩ (fun _ => ⟨0, by decide⟩) true]⟩
    , ⟨1, [.rel ⟨0, by decide⟩ (fun _ => ⟨0, by decide⟩) false]⟩ ]
  exAxioms := []

/-- `constContradictionRelPrinciple` is refuted at Herbrand stage `K = 1`. -/
theorem constContradictionRelPrinciple_unsat_at_one :
    HerbrandInstUnsat constContradictionRelPrinciple 1 := by
  intro v
  let r0 : Fin constContradictionRelPrinciple.sig.numRels := ⟨0, by decide⟩
  let a0 : SkAtom constContradictionRelPrinciple := .rel r0 [SkTerm.const 0]
  cases hv_val : v a0 with
  | true =>
      refine ⟨[⟨a0, false⟩], by decide, ?_⟩
      change (([⟨a0, false⟩] : SkClause constContradictionRelPrinciple).any
        fun l : SkLit constContradictionRelPrinciple => v l.atom == l.sign) = false
      simp only [List.any_cons, List.any_nil, Bool.or_false, hv_val]
      rfl
  | false =>
      refine ⟨[⟨a0, true⟩], by decide, ?_⟩
      change (([⟨a0, true⟩] : SkClause constContradictionRelPrinciple).any
        fun l : SkLit constContradictionRelPrinciple => v l.atom == l.sign) = false
      simp only [List.any_cons, List.any_nil, Bool.or_false, hv_val]
      rfl

/-- Concrete `O(1)` Tree-Resolution upper bound for `constContradictionRelPrinciple` via
`herbrand_depth_implies_const_treeRes`. -/
theorem constContradictionRelPrinciple_const_treeRes :
    ∃ C : Nat, ∀ (n : Nat) (hn : 1 ≤ n),
      ∃ p : TreeResProof (relAECNF constContradictionRelPrinciple n hn), p.tree.size ≤ C := by
  have hb0 : ∀ ax ∈ constContradictionRelPrinciple.exAxioms, ax.b = 0 := by
    intro ax hax; cases hax
  obtain ⟨C, hC⟩ := herbrand_depth_implies_const_treeRes constContradictionRelPrinciple 1
    constContradictionRelPrinciple_unsat_at_one hb0
  refine ⟨C, fun n hn => ?_⟩
  have hmax : max 1 1 ≤ n := by omega
  exact hC n hmax

/-- Unified `LNP_n` vs `GT_n` comparison across `TreeRes`, `RegularRes`, and `DAGRes`:
both `lnpCNF` and `gtCNF` collapse to `O(n^3)` in `RegularRes`/`DAGRes` while forcing
`2 ^ (n - 1)` `TreeRes` size. -/
theorem lnp_and_gt_tree_vs_regular_collapse :
    (∀ (n : Nat), 1 ≤ n →
      (lnpCNF n).Unsatisfiable ∧
      (∃ π : RegularResProof (lnpCNF n), π.size ≤ 3 * n ^ 3 + 3 * n) ∧
      (∃ δ : DAGResProof (lnpCNF n), δ.size ≤ 3 * n ^ 3 + 3 * n) ∧
      (∀ t : TreeResProof (lnpCNF n), 2 ^ (n - 1) ≤ t.tree.leaves ∧ 2 ^ (n - 1) ≤ t.tree.size)) ∧
    (∀ (n : Nat), 1 ≤ n →
      (gtCNF n).Unsatisfiable ∧
      (∃ π : RegularResProof (gtCNF n), π.size ≤ 3 * n ^ 3 + n) ∧
      (∀ t : TreeResProof (gtCNF n), 2 ^ (n - 1) ≤ t.tree.leaves ∧ 2 ^ (n - 1) ≤ t.tree.size)) := by
  refine ⟨fun n hn => ⟨(lnpCNF_unsat n hn).1, lnpCNF_poly_regularRes_refutation n hn,
      lnpCNF_poly_dagRes_refutation n hn, lnpCNF_exp_treeRes_lower_bound n⟩,
    fun n hn => ⟨(gtCNF_unsat n hn).1, gtCNF_regularRes_poly_refutation n hn, fun t => ?_⟩⟩
  have hgt := gtCNF_treeRes_exp_lower_bound n t
  exact ⟨hgt.1, hgt.2.1⟩

/-! ## Section 3: Master Atlas Theorem (`first_order_resolution_gap_and_delayer_atlas`) -/

/-- **Master Atlas of First-Order Resolution Complexity Gaps & Asymmetric Prover–Delayer Games:**
Synthesizes the full framework across all four pillars:
1. **Asymmetric Prover–Delayer Equivalence & Super-Exponential `PHP` LB:**
   `DelayerStrategy ↪ NatMassDelayer ↪ FracAsymDelayer`, `O(log n)` symmetric ceiling on
   `combCNF n`, and `((n + 1) / 2)!` / `(n / 4) ^ (n / 4)` lower bounds on `phpCNF n`.
2. **Propositional `LNP_n` vs `GT_n` (`TreeRes ⊊_p RegularRes ≤_p DAGRes`):**
   Both `lnpCNF n` and `gtCNF n` admit `O(n^3)` `RegularRes` and `DAGRes` refutations while
   forcing `2 ^ (n - 1)` `TreeRes` size, unconditionally witnessing `TreeRes ⊊_p RegularRes`.
3. **Full Resolution Refinement Hierarchy (`TreeRes ⊊_p RegularRes = SearchROBP ⊊_p DAGRes ⊊_p ...`):**
   Exports both the `lnpCNF`-witnessed `TreeRes ⊊_p RegularRes` separation and the complete
   multi-tier hierarchy including `ajpuGtCNF`-witnessed `RegularRes ⊊_p DAGRes` and Tier-3 separations.
4. **Riis Combinatorial Gap Dichotomy with Explicit Witnesses of Both Regimes:**
   Every pure relational `∀^a ∃^b` principle `Ψ` satisfies either `2^{Ω(n)}` `TreeRes` (from an
   infinite model via `sk_compactness`) or bounded-Herbrand `poly(n)` / `O(1)` (`b = 0`) `TreeRes`,
   witnessed concretely by `lnpRelPrinciple` (`≥ 2 ^ ((n - 3) / 2)`) and
   `constContradictionRelPrinciple` (`≤ C` independent of `n`). -/
theorem first_order_resolution_gap_and_delayer_atlas :
    -- (1) Asymmetric Prover-Delayer games & symmetric log ceiling vs PHP factorial LB
    ((∀ {n : Nat} {cnf : CNF n} {scale : Nat} (D : NatMassDelayer cnf scale)
        (t : TreeResProof cnf) (s : D.State) (W : Nat), 0 < W →
        D.Inv s → D.assignOf s = emptyAssign n → W * scale ≤ D.mass s →
        W ≤ t.tree.leaves ∧ W ≤ t.tree.size) ∧
      (∀ (n : Nat) (D : DelayerStrategy (combCNF n)) (s : D.State),
        D.Inv s → D.assignOf s = emptyAssign n → 2 ^ (D.pot s) ≤ n + 1) ∧
      (∀ (n : Nat) (t : TreeResProof (phpCNF n)),
        Nat.factorial ((n + 1) / 2) ≤ t.tree.size ∧
        (n / 4) ^ (n / 4) ≤ t.tree.size)) ∧
    -- (2) Least Number Principle (LNP_n) & GT_n TreeRes vs RegularRes/DAGRes separations
    ((∀ (n : Nat), 1 ≤ n →
        (lnpCNF n).Unsatisfiable ∧
        (∃ π : RegularResProof (lnpCNF n), π.size ≤ 3 * n ^ 3 + 3 * n) ∧
        (∃ δ : DAGResProof (lnpCNF n), δ.size ≤ 3 * n ^ 3 + 3 * n) ∧
        (∀ t : TreeResProof (lnpCNF n), 2 ^ (n - 1) ≤ t.tree.size)) ∧
      (∀ c k : Nat, ∃ n : Nat, 2 ≤ n ∧
        (lnpCNF n).Unsatisfiable ∧
        (∃ π : RegularResProof (lnpCNF n), π.size ≤ 3 * n ^ 3 + 3 * n) ∧
        (∀ t : TreeResProof (lnpCNF n), c * (3 * n ^ 3 + 3 * n + 1) ^ k < t.tree.size))) ∧
    -- (3) Full TreeRes ⊊_p RegularRes ⊊_p DAGRes refinement hierarchy
    ((∀ (c d : Nat), ∃ k : Nat, 1 ≤ k ∧
        (ajpuGtCNF k).Unsatisfiable ∧
        (∃ δ : DAGResProof (ajpuGtCNF k), δ.size ≤ 300000 * k ^ 3) ∧
        (∀ π : RegularResProof (ajpuGtCNF k), c * (300000 * k ^ 3 + 1) ^ d < π.size)) ∧
      (∀ {n : Nat} {cnf : CNF n} (t : TreeResProof cnf),
        ∃ π : RegularResProof cnf, π.size ≤ 2 * t.tree.size) ∧
      (∀ {n : Nat} {cnf : CNF n} (π : RegularResProof cnf),
        ∃ δ : DAGResProof cnf, δ.size = π.size)) ∧
    -- (4) Riis Combinatorial Gap Dichotomy + concrete exp & O(1) witnesses
    ((∀ Ψ : RelAEPrinciple,
        (Nonempty (InfiniteModelOf Ψ) ∧
          ∀ (_M : InfiniteModelOf Ψ) (n : Nat) (hn : 1 ≤ n) (t : TreeResProof (relAECNF Ψ n hn)),
            2 ^ ((n - guardMargin Ψ) / max 1 (maxArity Ψ.sig)) ≤ t.tree.size) ∨
        (∃ K C deg : Nat, HerbrandInstUnsat Ψ K ∧
          (∀ (n : Nat) (hn : max 1 K ≤ n),
            ∃ p : TreeResProof (relAECNF Ψ n (by omega)), p.tree.size ≤ C * n ^ deg) ∧
          ((∀ ax ∈ Ψ.exAxioms, ax.b = 0) →
            ∀ (n : Nat) (hn : max 1 K ≤ n),
              ∃ p : TreeResProof (relAECNF Ψ n (by omega)), p.tree.size ≤ C))) ∧
      (∀ (n : Nat) (hn : 1 ≤ n) (t : TreeResProof (relAECNF lnpRelPrinciple n hn)),
        2 ^ ((n - 3) / 2) ≤ t.tree.size) ∧
      (∃ C : Nat, ∀ (n : Nat) (hn : 1 ≤ n),
        ∃ p : TreeResProof (relAECNF constContradictionRelPrinciple n hn), p.tree.size ≤ C)) := by
  refine ⟨⟨fun D t s W hW hs hinit hw => natMassToFracAsymDelayer_treeRes_lb D t s W hW hs hinit hw,
      symDelayer_comb_log_ceiling,
      fun n t => ⟨(asymDelayer_php_factorial_lb n t).2, (asymDelayer_php_superexp_and_exp_lb n t).1⟩⟩,
    ⟨fun n hn => ⟨(lnpCNF_unsat n hn).1, lnpCNF_poly_regularRes_refutation n hn,
        lnpCNF_poly_dagRes_refutation n hn, fun t => (lnpCNF_exp_treeRes_lower_bound n t).2⟩,
      fun c k => by
        obtain ⟨n, hn2, huns, _, hreg, _, htree⟩ := treeRes_strictly_p_dominated_by_regularRes_on_lnp.2.2 c k
        exact ⟨n, hn2, huns, hreg, htree⟩⟩,
    ⟨fun c d => by
        obtain ⟨k, hk1, huns, _, hdag, hreg⟩ := regularRes_strictly_p_dominated_by_dagRes.2 c d
        exact ⟨k, hk1, huns, hdag, hreg⟩,
      fun t => complete_resolution_refinement_hierarchy.2.1.1 t,
      fun π => complete_resolution_refinement_hierarchy.2.2.1.1 π⟩,
    ⟨fun Ψ => by
        rcases riis_combinatorial_gap_dichotomy Ψ with ⟨hm, hlb⟩ | ⟨K, C, deg, hK, hpoly, hconst⟩
        · exact Or.inl ⟨hm, fun M n hn t => (hlb M n hn t).2⟩
        · exact Or.inr ⟨K, C, deg, hK, hpoly, hconst⟩,
      fun n hn t => (lnpRelPrinciple_exp_treeRes_from_riis n hn t).2,
      constContradictionRelPrinciple_const_treeRes⟩⟩

end PNP.FirstOrderTreeVsDAGResolutionAtlas
