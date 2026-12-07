/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.KrajicekPudlakGiWitnessingTheorem
import PNP.EFReflectionPrinciple

/-!
# Krajíček–Pudlák Reflection Principles and the Simulation–Reflection Duality for `G_1^*`

This is the third of four modules on Krajíček and Pudlák, *Quantified propositional calculi and
fragments of bounded arithmetic* (1990). It transfers the reflection theory of Extended Frege
(`PNP.EFReflectionPrinciple`) to the quantified propositional calculus `G_1^*` along the
polynomial equivalence `G_1^* ≡_p EF` (`PNP.QuantifiedFregeGEquiv`), and records the
collapse-transfer consequences of the simulation order of `PNP.KrajicekPudlakQPCWitnessCore`.

## Reflection for `G_1^*`

For a proof system `P` presented by polynomial-size verifier circuits (`CircuitProofSystem`), the
propositional reflection formula `rfnFormula P n m` states "if `π` is an accepted `P`-proof of the
formula coded by `φ`, then every assignment satisfies `φ`". We define

* `G1StarProvesRfn P n m s`: a tree-like `G_1^*` proof of `⊢ rfnFormula P n m` of total symbol
  size `gStarSize ≤ s`;
* `G1StarProvesRfnLines P n m s`: the same with at most `s` sequent nodes (`gStarStepCount`);
* `G1StarPSimulates P`: every accepted `P`-proof of a formula `φ` yields a `G_1^*` proof of `⊢ φ`
  with polynomially many sequent nodes.

The main results are:

1. `g1Star_rfn_to_ef_rfn`: a symbol-size `G_1^*` proof of the reflection formula yields an `EF`
   proof of linear size (via `G_1^* ≤_p EF` and three extra `EF` steps).
2. `ef_rfn_to_g1Star_rfn`: an `EF` proof yields a `G_1^*` proof with linearly many nodes.
3. `g1Star_proves_own_reflection`: `G_1^*` has `O((n + m + 2)^3)`-node proofs of the reflection
   principle of (circuit-coded) Extended Frege.
4. **Simulation–reflection duality** (`kp_g1Star_simulation_reflection_duality`): for every
   polynomial-size circuit proof system `P`,
   * polynomial symbol-size `G_1^*` proofs of `RFN(P)` imply that `G_1^*` polynomially simulates
     `P`;
   * an `EF`-verifiable translation of `P` into `EF` gives polynomial-node `G_1^*` proofs of
     `RFN(P)`.
5. **Optimality criterion** (`kp_g1Star_optimality_criterion`): if `G_1^*` has polynomial
   symbol-size proofs of the reflection principle of every sound polynomial-size circuit proof
   system, then `EF` is `p`-optimal and `G_1^*` simulates every such system.

## Collapse transfer in the `G` hierarchy

`g_level_separation_transfer`: if `G_i^*` does not polynomially simulate DAG `G_i` on some class of
`Σ^q_i ∪ Π^q_i` sequents, then it does not polynomially simulate `G_{i+1}^*` there either
(contrapositive of the level collapse lemma). `g_collapse_reflection_bridge` packages the level
collapse with the witnessing theorem of `PNP.KrajicekPudlakGiWitnessingTheorem`.

## Scope

Two size measures appear: `G_1^* ≤_p EF` is stated for the symbol size `gStarSize`, while
`EF ≤_p G_1^*` is stated for the node count `gStarStepCount`, because `EFDeriv.size` counts lines.
All statements record which measure they use. The full Krajíček–Pudlák theorem relating
`G_i^*`-simulations of `G_i` to provability of `RFN(G_i)` in bounded arithmetic (`S^i_2`) for
`i ≥ 2` needs a formalized `S^i_2 → G_i^*` translation with reflection, which is not available here;
the bounded-arithmetic translations that are available (`S^1_2 → G_1^*`, `T^1_2 → G_1`, `V^i →
G_i^*`) are collected in `PNP.QuantifiedPropBoundedArithKP90Atlas`.
-/

set_option autoImplicit false

namespace PNP.KrajicekPudlakQPC

open PNP.QuantifiedFregeG
open PNP.FiniteSearch
open PNP.BoundedDepthFregeAndInterpolation hiding Word
open PNP.ExtendedFregeTFNPWitnessing
open PNP.EFReflectionPrinciple

/-! ## Section 1: `G_1^*` Provability of Reflection Formulas -/

/-- `G_1^*` proves the reflection formula of `P` at `(n, m)` with total symbol size at most `s`. -/
def G1StarProvesRfn (P : CircuitProofSystem) (n m s : Nat) : Prop :=
  ∃ p : GStarProof 1 [] [fregeToQForm (rfnFormula P n m)], gStarSize p ≤ s

/-- `G_1^*` proves the reflection formula of `P` at `(n, m)` with at most `s` sequent nodes. -/
def G1StarProvesRfnLines (P : CircuitProofSystem) (n m s : Nat) : Prop :=
  ∃ p : GStarProof 1 [] [fregeToQForm (rfnFormula P n m)], gStarStepCount p ≤ s

/-- Polynomial symbol-size `G_1^*` proofs of `RFN(P)`. -/
def HasPolyG1StarRfn (P : CircuitProofSystem) : Prop :=
  ∃ f : Nat → Nat → Nat, PolyB f ∧ ∀ n m : Nat, G1StarProvesRfn P n m (f n m)

/-- Polynomial-node `G_1^*` proofs of `RFN(P)`. -/
def HasPolyG1StarRfnLines (P : CircuitProofSystem) : Prop :=
  ∃ f : Nat → Nat → Nat, PolyB f ∧ ∀ n m : Nat, G1StarProvesRfnLines P n m (f n m)

/-- `G_1^*` polynomially simulates `P` (node count): every accepted `P`-proof of the code of a
formula `φ₀` yields a `G_1^*` proof of `⊢ φ₀` with polynomially many sequent nodes. -/
def G1StarPSimulates (P : CircuitProofSystem) : Prop :=
  ∃ f : Nat → Nat → Nat, PolyB f ∧ ∀ (n m : Nat) (φ₀ : FregeFormula n),
    fsize φ₀ ≤ n + 1 → ∀ π₀ : List Bool, P.accepts n m (encodeFormula φ₀) π₀ = true →
      ∃ p : GStarProof 1 [] [fregeToQForm φ₀], gStarStepCount p ≤ f n m

/-- Symbol size bounds node count, so symbol-size proofs are also node-count proofs. -/
theorem g1StarProvesRfn_lines {P : CircuitProofSystem} {n m s : Nat}
    (h : G1StarProvesRfn P n m s) : G1StarProvesRfnLines P n m s := by
  obtain ⟨p, hp⟩ := h
  exact ⟨p, Nat.le_trans (gStarSize_ge_seqSize p).2 hp⟩

/-! ## Section 2: From `G_1^*` Proofs of a Formula to `EF` Proofs -/

/-- The sequent translation of `⊢ φ` is `⊤ → (φ ∨ ⊥)`, i.e. `(⊥ → ⊥) → ¬¬φ`. -/
theorem qToFrege_seqToForm_single {n : Nat} (φ : FregeFormula n) :
    qToFrege n (seqToForm [] [fregeToQForm φ]) =
      .imp (FregeFormula.imp .falsum .falsum) φ.neg.neg := by
  simp only [seqToForm, qConj, qDisj, qToFrege, qToFrege_fregeToQForm]; rfl

/-- Cast of an `EFDeriv` along an equality of goals preserves size. -/
theorem efDeriv_cast_size {n : Nat} {A B : FregeFormula n} (h : A = B) (d : EFDeriv [] A) :
    (h ▸ d).size = d.size := by
  cases h; rfl

/-- From an `EF` proof of `⊤ → (φ ∨ ⊥)` (written `(⊥ → ⊥) → ¬¬φ`), an `EF` proof of `φ` with
eight more lines. -/
def efOfTopImpOrBot {n : Nat} {φ : FregeFormula n}
    (d : EFDeriv [] (.imp (FregeFormula.imp .falsum .falsum) φ.neg.neg)) : EFDeriv [] φ :=
  efDeriv_mp (efDeriv_mp (efDeriv_id [] .falsum) d) (efDeriv_axDN [] φ)

/-- Size of `efOfTopImpOrBot`. -/
theorem efOfTopImpOrBot_size {n : Nat} {φ : FregeFormula n}
    (d : EFDeriv [] (.imp (FregeFormula.imp .falsum .falsum) φ.neg.neg)) :
    (efOfTopImpOrBot d).size = d.size + 8 := by
  unfold efOfTopImpOrBot
  rw [efDeriv_mp_size, efDeriv_mp_size, efDeriv_id_size]
  show 5 + d.size + 1 + 1 + 1 = d.size + 8
  omega

/-- **`G_1^* ≤_p EF` on single formulas.** A `G_1^*` proof of `⊢ φ` of symbol size `s` yields an
`EF` proof of `φ` with at most `(33 · g1SchemaMax + 1) · s + 8` lines. -/
theorem ef_of_g1Star_formula {n : Nat} {φ : FregeFormula n}
    (p : GStarProof 1 [] [fregeToQForm φ]) :
    ∃ d : EFDeriv [] φ, d.size ≤ (33 * g1SchemaMax + 1) * gStarSize p + 8 := by
  have hΔ : allSigOrPi 0 [fregeToQForm φ] = true := by
    simp only [allSigOrPi, List.all_cons, List.all_nil, isQFree_fregeToQForm, isSigmaQ_zero,
      isPiQ_zero, Bool.or_self, Bool.and_true]
  obtain ⟨d, hd⟩ := g1Star_p_equiv_ef.2.2.1 n rfl hΔ p
  let d' := qToFrege_seqToForm_single φ ▸ d
  refine ⟨efOfTopImpOrBot d', ?_⟩
  rw [efOfTopImpOrBot_size, efDeriv_cast_size]
  omega

/-- **`EF ≤_p G_1^*` on single formulas.** An `EF` proof of `φ` of size `s` yields a `G_1^*` proof
of `⊢ φ` with at most `14 · s + 1` sequent nodes. -/
theorem g1Star_of_ef_formula {n : Nat} {φ : FregeFormula n} (d : EFDeriv [] φ) :
    ∃ p : GStarProof 1 [] [fregeToQForm φ], gStarStepCount p ≤ 14 * d.size + 1 :=
  g1Star_p_equiv_ef.1 d

/-! ## Section 3: Transfer of Reflection Proofs -/

/-- Symbol-size `G_1^*` proofs of reflection give linear-size `EF` proofs of reflection. -/
theorem g1Star_rfn_to_ef_rfn {P : CircuitProofSystem} {n m s : Nat}
    (h : G1StarProvesRfn P n m s) : EFProvesRfn P n m ((33 * g1SchemaMax + 1) * s + 8) := by
  obtain ⟨p, hp⟩ := h
  obtain ⟨d, hd⟩ := ef_of_g1Star_formula p
  exact ⟨d, Nat.le_trans hd (Nat.add_le_add_right (Nat.mul_le_mul_left _ hp) _)⟩

/-- `EF` proofs of reflection give linear-node `G_1^*` proofs of reflection. -/
theorem ef_rfn_to_g1Star_rfn {P : CircuitProofSystem} {n m s : Nat}
    (h : EFProvesRfn P n m s) : G1StarProvesRfnLines P n m (14 * s + 1) := by
  obtain ⟨d, hd⟩ := h
  obtain ⟨p, hp⟩ := g1Star_of_ef_formula d
  exact ⟨p, Nat.le_trans hp (Nat.add_le_add_right (Nat.mul_le_mul_left _ hd) _)⟩

/-- Polynomial symbol-size `G_1^*` reflection proofs give polynomial `EF` reflection proofs. -/
theorem hasPolyRfn_of_hasPolyG1StarRfn {P : CircuitProofSystem} (h : HasPolyG1StarRfn P) :
    HasPolyRfn P := by
  obtain ⟨f, hf, hP⟩ := h
  refine ⟨fun n m => (33 * g1SchemaMax + 1) * f n m + 8,
    PolyB.add (PolyB.mul (PolyB.const _) hf) (PolyB.const 8), fun n m => ?_⟩
  exact g1Star_rfn_to_ef_rfn (hP n m)

/-- Polynomial `EF` reflection proofs give polynomial-node `G_1^*` reflection proofs. -/
theorem hasPolyG1StarRfnLines_of_hasPolyRfn {P : CircuitProofSystem} (h : HasPolyRfn P) :
    HasPolyG1StarRfnLines P := by
  obtain ⟨f, hf, hP⟩ := h
  exact ⟨fun n m => 14 * f n m + 1, PolyB.add (PolyB.mul (PolyB.const 14) hf) (PolyB.const 1),
    fun n m => ef_rfn_to_g1Star_rfn (hP n m)⟩

/-- **`G_1^*` proves the reflection principle of Extended Frege** with `O((n + m + 2)^3)` sequent
nodes, by transferring Cook's and Krajíček–Pudlák's `EF` self-reflection proof. -/
theorem g1Star_proves_own_reflection (n m : Nat) :
    G1StarProvesRfnLines efCodeSystem n m (14 * (15000000 * (n + m + 2) ^ 3) + 1) :=
  ef_rfn_to_g1Star_rfn (ef_proves_own_reflection_cubic n m)

/-! ## Section 4: Simulation–Reflection Duality -/

/-- `EF` simulations of `P` transfer to `G_1^*` simulations of `P` (node count). -/
theorem g1StarPSimulates_of_efPSimulates {P : CircuitProofSystem} (h : EFPSimulates P) :
    G1StarPSimulates P := by
  obtain ⟨f, hf, hsim⟩ := h
  refine ⟨fun n m => 14 * f n m + 1, PolyB.add (PolyB.mul (PolyB.const 14) hf) (PolyB.const 1),
    fun n m φ₀ hsz π₀ hacc => ?_⟩
  obtain ⟨d, hd⟩ := hsim n m φ₀ hsz π₀ hacc
  obtain ⟨p, hp⟩ := g1Star_of_ef_formula d
  exact ⟨p, Nat.le_trans hp (Nat.add_le_add_right (Nat.mul_le_mul_left _ hd) _)⟩

/-- **Krajíček–Pudlák simulation–reflection duality for `G_1^*`.** For every polynomial-size
circuit proof system `P`:
1. polynomial symbol-size `G_1^*` proofs of `RFN(P)` imply that `G_1^*` polynomially simulates `P`;
2. an `EF`-verifiable polynomial-size translation of `P` into `EF` yields polynomial-node `G_1^*`
   proofs of `RFN(P)`;
3. polynomial symbol-size `G_1^*` proofs of `RFN(P)` also give polynomial `EF` proofs of `RFN(P)`,
   and `EF` simulates `P`. -/
theorem kp_g1Star_simulation_reflection_duality {P : CircuitProofSystem}
    (hP : PolyCircuitSystem P) :
    (HasPolyG1StarRfn P → G1StarPSimulates P) ∧
    (Nonempty (EFVerifiableTrans P) → HasPolyG1StarRfnLines P) ∧
    (HasPolyG1StarRfn P → HasPolyRfn P ∧ EFPSimulates P) := by
  refine ⟨fun h => ?_, fun hT => ?_, fun h => ?_⟩
  · exact g1StarPSimulates_of_efPSimulates
      (ef_proves_rfn_implies_ef_p_simulates hP (hasPolyRfn_of_hasPolyG1StarRfn h))
  · exact hasPolyG1StarRfnLines_of_hasPolyRfn ((ef_p_simulates_iff_ef_proves_rfn hP).2 hT)
  · have hR := hasPolyRfn_of_hasPolyG1StarRfn h
    exact ⟨hR, ef_proves_rfn_implies_ef_p_simulates hP hR⟩

/-- `G_1^*` proves all sound reflection principles in polynomial symbol size. -/
def G1StarProvesAllSoundRfn : Prop :=
  ∀ P : CircuitProofSystem, PolyCircuitSystem P → P.Sound → HasPolyG1StarRfn P

/-- **Optimality criterion transferred to `G_1^*`.** If `G_1^*` has polynomial symbol-size proofs
of the reflection principle of every sound polynomial-size circuit proof system, then `EF` is
`p`-optimal and `G_1^*` polynomially simulates every such system. Conversely, if `EF` is
`p`-optimal, then `G_1^*` has polynomial-node proofs of every sound reflection principle and
simulates every sound polynomial-size system. -/
theorem kp_g1Star_optimality_criterion :
    (G1StarProvesAllSoundRfn → EFIsPOptimal ∧
      ∀ P : CircuitProofSystem, PolyCircuitSystem P → P.Sound → G1StarPSimulates P) ∧
    (EFIsPOptimal → ∀ P : CircuitProofSystem, PolyCircuitSystem P → P.Sound →
      HasPolyG1StarRfnLines P ∧ G1StarPSimulates P) := by
  refine ⟨fun h => ⟨fun P hP hS => ?_, fun P hP hS => ?_⟩, fun h P hP hS => ⟨?_, ?_⟩⟩
  · exact ef_proves_rfn_implies_ef_p_simulates hP (hasPolyRfn_of_hasPolyG1StarRfn (h P hP hS))
  · exact (kp_g1Star_simulation_reflection_duality hP).1 (h P hP hS)
  · exact hasPolyG1StarRfnLines_of_hasPolyRfn (ef_p_optimal_iff_ef_proves_all_sound_rfn.mp h P hP hS)
  · exact g1StarPSimulates_of_efPSimulates (h P hP hS)

/-- **Reflection separations transfer to `G_1^*`.** If `EF` has no polynomial-size proofs of
`RFN(P)` for a polynomial-size circuit proof system `P`, then neither does `G_1^*` (in symbol
size). -/
theorem g1Star_rfn_lower_bound_of_ef {P : CircuitProofSystem} (h : ¬ HasPolyRfn P) :
    ¬ HasPolyG1StarRfn P :=
  fun h' => h (hasPolyRfn_of_hasPolyG1StarRfn h')

/-! ## Section 5: Collapse Transfer in the `G` Hierarchy -/

/-- **Separation transfer.** If `G_i^*` does not polynomially simulate DAG `G_i` on a class `C` of
`Σ^q_i ∪ Π^q_i` sequents, then `G_i^*` does not polynomially simulate `G_{i+1}^*` on `C`. -/
theorem g_level_separation_transfer {i : Nat} {C : List QForm → List QForm → Prop}
    (hC : ∀ Γ Δ, C Γ Δ → RankSeq i Γ Δ) (hSep : ¬ PSimOn C (gStarSys i) (gDagSys i)) :
    ¬ PSimOn C (gStarSys i) (gStarSys (i + 1)) :=
  fun h => hSep (g_level_collapse hC h).1.1

/-- If `G_i^*` polynomially simulates `G_{i+1}^*` on `Σ^q_i ∪ Π^q_i` sequents, then any
superpolynomial lower bound for `G_i^*` on such a family is also a lower bound for DAG `G_i`. -/
theorem g_collapse_transfers_lower_bounds {i : Nat}
    (h : PSimOn (RankSeq i) (gStarSys i) (gStarSys (i + 1))) :
    ∃ c k : Nat, ∀ (Γ Δ : List QForm), RankSeq i Γ Δ → ∀ L : Nat,
      (∀ π' : GStarProof i Γ Δ, L < gStarSize π') →
      ∀ π : GDAGProof i Γ Δ, L < c * (gDagSize π + 1) ^ k :=
  pSimOn_transfers_lower_bounds (g_level_collapse (fun _ _ h => h) h).1.1

/-- **Collapse and witnessing.** On `G_0^*` proofs with quantifier-free antecedents and strict
`Σ^q_1` succedents, witnesses are computed by quantifier-free decision trees of cubic size; if
moreover `G_0^*` simulated `G_1^*` on `Σ^q_0 ∪ Π^q_0` (quantifier-free) sequents, then `G_0^*`,
`G_0`, and `G_1^*` would be polynomially equivalent there. -/
theorem g_collapse_reflection_bridge :
    (∀ {Γ Δ : List QForm} (π : GStarProof 0 Γ Δ), (∀ γ ∈ Γ, IsQFree γ = true) →
      (∀ δ ∈ Δ, IsStrictSigmaQ 0 δ) → ∃ T : OracleTree,
        T.QueriesIn (fun φ => IsQFree φ = true) ∧ T.size ≤ 15 * gStarSize π ^ 3) ∧
    (PSimOn (RankSeq 0) (gStarSys 0) (gStarSys 1) →
      PEquivOn (RankSeq 0) (gStarSys 0) (gDagSys 0) ∧
      PEquivOn (RankSeq 0) (gDagSys 0) (gStarSys 1)) := by
  refine ⟨fun π hΓ hΔ => ?_, fun h => ?_⟩
  · obtain ⟨T, hq, hs, -⟩ := kp_g0Star_boolean_witnessing π hΓ hΔ
    exact ⟨T, hq, hs⟩
  · have := g_level_collapse (fun _ _ h => h) h
    exact ⟨this.1, this.2.1⟩

end PNP.KrajicekPudlakQPC
