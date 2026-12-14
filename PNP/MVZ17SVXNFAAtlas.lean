/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/

import PNP.RS59FiniteAutomataCore
import PNP.RS59DecisionAndSeparationTheorem
import PNP.MVZ17SVXNFACore
import PNP.MVZ17PrimitivePolyOrbitCore
import PNP.MVZ17SVXNFAStateCompTheorem

/-!
# Non-Unary SV-XNFA State Complexity Atlas (Marais–van Zijl 2017)

Zero-Mathlib-import unifying atlas packaging all definitions, theorems, lemmas, corollaries,
worked examples, errata controls, and Rabin–Scott (1959) bridges for:

- Laurette Marais and Lynette van Zijl, *"Descriptional Complexity of Non-Unary Self-Verifying
  Symmetric Difference Automata"*, *EPTCS* 252:157–169, 2017 (`doi:10.4204/EPTCS.252.16`,
  `https://arxiv.org/abs/1708.06466`; journal version *IJFCS* 33(06n07):667–685, 2022,
  `doi:10.1142/S0129054122410076`).

## Main Exports

1. **`MVZ17SVXNFAPackage` & `mvz17_svxnfa_package`:** End-to-end theorem bundle covering `GF(2)`
   subset-parity equivalence, general `2^n - 1` `RS59DFA` upper bound, companion-matrix
   characteristic polynomial and Lemma 1, repaired Lemma 2 and Theorem 1, inline `GF(2)` primitive
   polynomial existence in every degree `d ≥ 1`, Lemma 3, CRT ring isomorphism
   `GF(2)[X]/((X+1)φ(X)) ≃+* ZMod 2 × GaloisField 2 (n - 1)`, Theorem 2, repaired Lemma 4
   (`n ≥ 3`), Theorem 3 (`n ≥ 2`), Corollary 3.1 (`m, n ≥ 2`), the state-complexity bracket
   `2^(n-1) ≤ max sc(n) ≤ 2^n - 1`, Theorem 4 (`GL(n, Z_2)` change of basis), and exact
   `|GL(n, Z_2)| = ∏_{k=0}^{n-1} (2^n - 2^k)` family bound.
2. **`MVZ17ConcreteWitnessesPackage` & `mvz17_concrete_witnesses_package`:** Kernel-checked
   witnesses for Examples 1–3, small `|GL(n, Z_2)|` cardinalities (`1, 6, 168, 20160`), and all
   six audited errata/sharpness controls (column-vector Lemma 1 refutation, `X^n + 1` Lemma 2(1)
   refutation, `n = 2` Lemma 4 primitive-polynomial refutation, Example 2 missing `b`-2-cycle,
   Example 3 nonempty `F'^a ∩ F'^r`, and non-identity stabilizer sharpness).
3. **`mvz17_rs59_regularity_and_separation_bridge`:** Cross-paper bridge linking `SVXNFA`
   languages directly to `RS59DecisionAndSeparationTheorem`'s `1DFA = 2DFA = NFA` characterization
   and Myhill–Nerode state-complexity separation.
-/

namespace PNP.MVZ17SVXNFAAtlas

open Polynomial Matrix
open PNP.RS59FiniteAutomataCore
open PNP.RS59DecisionAndSeparationTheorem
open PNP.MVZ17SVXNFACore
open PNP.MVZ17PrimitivePolyOrbitCore
open PNP.MVZ17SVXNFAStateCompTheorem

/-! ## Section 1: Unified Theorem Package (`MVZ17SVXNFAPackage`) -/

/-- Complete formalization package of all theorems, lemmas, and corollaries of Marais and
van Zijl (2017) on non-unary self-verifying symmetric difference automata (`SV-XNFA`). -/
structure MVZ17SVXNFAPackage : Prop where
  -- Exact equivalence between symmetric-difference parity acceptance and `GF(2)` matrix weight.
  xnfa_matrix_semantics :
    ∀ {n : ℕ} {α : Type} (N : XNFA n α) (w : List α), N.accepts w ↔ N.weight w = 1
  -- General `2^n - 1` `RS59DFA` upper bound and regularity for every `n`-state `SV-XNFA`.
  svxnfa_upper_bound :
    ∀ {n : ℕ} {α : Type} (N : SVXNFA n α),
      ∃ (Q : Type) (_ : Fintype Q) (_ : DecidableEq Q) (A : RS59DFA Q α),
        (∀ w, A.accepts w ↔ N.accepts w) ∧ Fintype.card Q = 2 ^ n - 1
  -- Companion matrix characteristic polynomial `det(X I - M) = c` and determinant `c.coeff 0`.
  companion_charpoly_and_det :
    ∀ {n : ℕ} {c : (ZMod 2)[X]}, c.Monic → c.natDegree = n →
      (companionMatrix n c).charpoly = c ∧ (companionMatrix n c).det = c.coeff 0
  -- Lemma 1 (row-vector corrected): `vecToPoly (v · M_σ) = (X · vecToPoly v) %ₘ c_σ`.
  lemma1_companion_poly_map :
    ∀ {n : ℕ} (_ : 1 ≤ n) {c : (ZMod 2)[X]}, c.Monic → c.natDegree = n →
      ∀ v : Fin n → ZMod 2, vecToPoly (v ᵥ* companionMatrix n c) = (X * vecToPoly v) %ₘ c
  -- Repaired Lemma 2: odd-weight reachability, all `n` singletons reachable, and `c ≠ X^n + 1 → |Q_D| > n`.
  lemma2_repaired :
    ∀ {n : ℕ} (hn : 1 ≤ n) {c : (ZMod 2)[X]},
      c.Monic → c.natDegree = n → (X + 1 : (ZMod 2)[X]) ∣ c →
      IsUnit (companionMatrix n c).det →
      let N := XNFA.ofMatrices (fun (_ : Unit) => companionMatrix n c)
        ({⟨0, by omega⟩} : Finset (Fin n)) ∅
      (∀ d, ReachableState N d → Odd d.card) ∧
      (∀ i : Fin n, ReachableState N {i}) ∧
      (c ≠ X ^ n + 1 →
        ∃ T : Finset (Finset (Fin n)), (∀ d ∈ T, ReachableState N d) ∧ n < T.card)
  -- Theorem 1: companion matrices with `(X + 1) ∣ c_σ` preserve odd weight, cap the
  -- equivalent `XDFA` at `2^(n - 1)` states, and make every partition `F^a ⊔ F^r = Q` a valid
  -- SV-assignment.
  theorem1_odd_weight_bound :
    ∀ {n : ℕ} {α : Type} (hn : 1 ≤ n)
      (c : α → (ZMod 2)[X]) (hmonic : ∀ a, (c a).Monic) (hdeg : ∀ a, (c a).natDegree = n)
      (hdvd : ∀ a, (X + 1 : (ZMod 2)[X]) ∣ c a)
      (acceptF rejectF : Finset (Fin n))
      (hunion : acceptF ∪ rejectF = Finset.univ) (hdisj : Disjoint acceptF rejectF),
      let N := companionPartitionSVXNFA hn c hmonic hdeg hdvd acceptF rejectF hunion hdisj
      let D := companionOddWeightDFA hn c hmonic hdeg hdvd acceptF
      (∀ w, Odd (N.evalSubset w).card) ∧
      (∀ w, D.accepts w ↔ N.accepts w) ∧
      Fintype.card { S : Finset (Fin n) // Odd S.card } = 2 ^ (n - 1)
  -- Inline existence of primitive polynomials of every degree `d ≥ 1` over `ZMod 2`.
  primitive_poly_exists :
    ∀ {d : ℕ}, 1 ≤ d → ∃ φ : (ZMod 2)[X], IsPrimitivePoly d φ
  -- Lemma 3: `d_φ` is a fixed point (1-cycle) under `M_a` for `c_a = (X + 1) φ`.
  lemma3_dphi_fixed_point :
    ∀ {n : ℕ} (_ : 2 ≤ n) {φ : (ZMod 2)[X]}, φ.Monic → φ.natDegree = n - 1 →
      stateVec (dPhiSet n φ) ᵥ* companionMatrix n (witnessPolyA φ) = stateVec (dPhiSet n φ)
  -- CRT Decomposition: `GF(2)[X] / ((X + 1) φ(X)) ≃+* ZMod 2 × GaloisField 2 (n - 1)` for
  -- every `n ≥ 3` and primitive `φ` of degree `n - 1`.
  crt_quotient_nonempty :
    ∀ {n : ℕ} (_ : 3 ≤ n) {φ : (ZMod 2)[X]}, IsPrimitivePoly (n - 1) φ →
      Nonempty (((ZMod 2)[X] ⧸ Ideal.span {witnessPolyA φ}) ≃+* ZMod 2 × GaloisField 2 (n - 1))
  -- Theorem 2: for every `n ≥ 2`, an `n`-state unary `SV-XNFA` has exact reachable state
  -- count `2^(n - 1) - 1`.
  theorem2_unary_svxnfa :
    ∀ {n : ℕ}, 2 ≤ n →
      ∃ (N : SVXNFA n Unit) (Q_D : Finset (Finset (Fin n))),
        (∀ S, ReachableState N.toXNFA S ↔ S ∈ Q_D) ∧ Q_D.card = 2 ^ (n - 1) - 1
  -- Repaired Lemma 4 (`n ≥ 3`): the binary witness `SV-XNFA` has non-singular `M_a, M_b`
  -- and reaches exactly all `2^(n - 1)` odd-weight subsets.
  lemma4_witness_reachability :
    ∀ {n : ℕ} (hn : 3 ≤ n) {φ : (ZMod 2)[X]} (hφ : IsPrimitivePoly (n - 1) φ),
      let N := witnessSVXNFA n hn φ hφ
      IsUnit (N.transMatrix BinSym.a).det ∧
      IsUnit (N.transMatrix BinSym.b).det ∧
      (∀ S : Finset (Fin n), ReachableState N.toXNFA S ↔ Odd S.card) ∧
      (Finset.univ.filter (fun S : Finset (Fin n) => Odd S.card)).card = 2 ^ (n - 1)
  -- Theorem 3 (`∀ n ≥ 2`): an `n`-state binary `SV-XNFA` whose minimal `RS59DFA` has
  -- exact cardinality `2^(n - 1)`.
  theorem3_binary_state_complexity :
    ∀ {n : ℕ}, 2 ≤ n →
      ∃ (L : List BinSym → Prop) (N : SVXNFA n BinSym),
        (∀ w, N.accepts w ↔ L w) ∧
        (∃ (Q₀ : Type) (_ : Fintype Q₀) (_ : DecidableEq Q₀) (D₀ : RS59DFA Q₀ BinSym),
          (∀ w, D₀.accepts w ↔ L w) ∧ Fintype.card Q₀ = 2 ^ (n - 1)) ∧
        (∀ {Q : Type} [Fintype Q] (A : RS59DFA Q BinSym),
          (∀ w, A.accepts w ↔ L w) → 2 ^ (n - 1) ≤ Fintype.card Q)
  -- Corollary 3.1 (`∀ m, n ≥ 2`): `m`-ary extension of Theorem 3 with exact minimal
  -- `RS59DFA` size `2^(n - 1)`.
  corollary3_1_mary_state_complexity :
    ∀ {m n : ℕ}, 2 ≤ m → 2 ≤ n →
      ∃ (L' : List (Fin m) → Prop) (N' : SVXNFA n (Fin m)),
        (∀ w, N'.accepts w ↔ L' w) ∧
        (∃ (Q₀ : Type) (_ : Fintype Q₀) (_ : DecidableEq Q₀) (D₀ : RS59DFA Q₀ (Fin m)),
          (∀ w, D₀.accepts w ↔ L' w) ∧ Fintype.card Q₀ = 2 ^ (n - 1)) ∧
        (∀ {Q : Type} [Fintype Q] (A : RS59DFA Q (Fin m)),
          (∀ w, A.accepts w ↔ L' w) → 2 ^ (n - 1) ≤ Fintype.card Q)
  -- Theorem 4 (`GL(n, Z_2)` change of basis): preserves acceptance weight, rejection weight,
  -- recognized language, and `XDFA` state graph isomorphism.
  theorem4_change_of_basis :
    ∀ {n : ℕ} {α : Type} (N : SVXNFA n α) (A : GL (Fin n) (ZMod 2)),
      (∀ w, (changeOfBasis N A).acceptWeight w = N.acceptWeight w) ∧
      (∀ w, (changeOfBasis N A).rejectWeight w = N.rejectWeight w) ∧
      (∀ w, (changeOfBasis N A).accepts w ↔ N.accepts w) ∧
      (∀ w, (changeOfBasis N A).evalSubset w = vecState (stateVec (N.evalSubset w) ᵥ* A.val))
  -- Exact `GL(n, Z_2)` cardinality `∏_{k=0}^{n-1} (2^n - 2^k)`.
  card_GL_zmod2 :
    ∀ n : ℕ, Fintype.card (GL (Fin n) (ZMod 2)) = ∏ k ∈ Finset.range n, (2 ^ n - 2 ^ k)
  -- At most `|GL(n, Z_2)| - 1` distinct other equivalent `SV-XNFA`s via basis change.
  change_of_basis_other_card_le :
    ∀ {n : ℕ} {α : Type} (N : SVXNFA n α),
      letI : DecidableEq (SVXNFA n α) := Classical.decEq _
      ((Finset.univ.image (fun A : GL (Fin n) (ZMod 2) => changeOfBasis N A)).erase N).card ≤
        (∏ k ∈ Finset.range n, (2 ^ n - 2 ^ k)) - 1

/-- **Master Theorem (`mvz17_svxnfa_package`):** constructs the complete Marais–van Zijl (2017)
`SV-XNFA` formalization package with zero axioms beyond Lean's standard core. -/
theorem mvz17_svxnfa_package : MVZ17SVXNFAPackage where
  xnfa_matrix_semantics := fun N w => N.accepts_iff_weight_eq_one w
  svxnfa_upper_bound := fun N => N.mvz17_svxnfa_upper_bound_2_pow_sub_one
  companion_charpoly_and_det := fun hm hd =>
    ⟨companionMatrix_charpoly _ _ hm hd, companionMatrix_det hm hd⟩
  lemma1_companion_poly_map := fun {_} hn {_} hm hd v => mvz17_lemma1_companion_poly_map hn hm hd v
  lemma2_repaired := fun {_} hn {_} hm hd hdvd hdet => mvz17_lemma2_repaired hn hm hd hdvd hdet
  theorem1_odd_weight_bound := fun hn c hm hd hdvd fa fr hu hdisj =>
    mvz17_theorem1_odd_weight_bound hn c hm hd hdvd fa fr hu hdisj
  primitive_poly_exists := fun hd => exists_primitivePoly hd
  lemma3_dphi_fixed_point := fun {_} hn {_} hm hd => mvz17_lemma3_dphi_fixed_point hn hm hd
  crt_quotient_nonempty := fun {_} hn {_} hφ => ⟨mvz17_crt_quotient_equiv hn hφ⟩
  theorem2_unary_svxnfa := fun hn => mvz17_theorem2_unary_svxnfa hn
  lemma4_witness_reachability := fun {_} hn {_} hφ => mvz17_lemma4_witness_reachability hn hφ
  theorem3_binary_state_complexity := fun hn => mvz17_theorem3_binary_state_complexity hn
  corollary3_1_mary_state_complexity := fun hm hn => mvz17_corollary3_1_mary_state_complexity hm hn
  theorem4_change_of_basis := fun N A => mvz17_theorem4_change_of_basis N A
  card_GL_zmod2 := mvz17_card_GL_zmod2
  change_of_basis_other_card_le := fun N => mvz17_change_of_basis_other_card_le N

/-! ## Section 2: Concrete Examples 1–3 and Audited Errata / Sharpness Controls -/

/-- Package of all concrete examples (Examples 1–3), small `|GL(n, Z_2)|` counts, and audited
errata / sharpness witnesses from Marais and van Zijl (2017). -/
structure MVZ17ConcreteWitnessesPackage : Prop where
  -- Example 1 Table 1 transitions verified.
  example1_table1 :
    (vecState (stateVec ({0} : Finset (Fin 4)) ᵥ* example1MA) = {1}) ∧
    (vecState (stateVec ({3} : Finset (Fin 4)) ᵥ* example1MA) = {0, 1, 2}) ∧
    (vecState (stateVec ({0, 2, 3} : Finset (Fin 4)) ᵥ* example1MA) = {0, 2, 3}) ∧
    (vecState (stateVec ({1} : Finset (Fin 4)) ᵥ* example1MB) = {2}) ∧
    (vecState (stateVec ({0, 1, 3} : Finset (Fin 4)) ᵥ* example1MB) = {0, 2, 3}) ∧
    (vecState (stateVec ({1, 2, 3} : Finset (Fin 4)) ᵥ* example1MB) = {0, 1, 2})
  -- Lemma 1 column-vector typo refutation (`M_a · s = {q_3} ≠ {q_1} = s · M_a`).
  lemma1_column_vector_refutation :
    vecState (stateVec ({0} : Finset (Fin 4)) ᵥ* example1MA) = {1} ∧
    vecState (example1MA *ᵥ stateVec ({0} : Finset (Fin 4))) = {3} ∧
    vecState (example1MA *ᵥ stateVec ({0} : Finset (Fin 4))) ≠
      vecState (stateVec ({0} : Finset (Fin 4)) ᵥ* example1MA)
  -- Lemma 2(1) universal counterexample on `c(X) = X^n + 1` for every `n ≥ 2` (`|Q_D| = n`).
  lemma2_xn_plus_one_refutation :
    ∀ {n : ℕ} (hn : 2 ≤ n),
      let c : (ZMod 2)[X] := X ^ n + 1
      c.Monic ∧ c.natDegree = n ∧ (X + 1 : (ZMod 2)[X]) ∣ c ∧
      IsUnit (companionMatrix n c).det ∧
      let N := XNFA.ofMatrices (fun (_ : Unit) => companionMatrix n c)
        ({⟨0, by omega⟩} : Finset (Fin n)) ∅
      let Q_D : Finset (Finset (Fin n)) :=
        Finset.univ.image (fun i : Fin n => ({i} : Finset (Fin n)))
      (∀ d, ReachableState N d ↔ d ∈ Q_D) ∧ Q_D.card = n
  -- Lemma 4 `n = 2` primitive-polynomial refutation (`φ = X + 1`, even `|d_φ| = 2`).
  lemma4_n2_refutation :
    ∀ φ : (ZMod 2)[X], IsPrimitivePoly 1 φ →
      φ = X + 1 ∧ φ.eval 1 = 0 ∧
      dPhiSet 2 φ = ({0, 1} : Finset (Fin 2)) ∧ ¬ Odd (dPhiSet 2 φ).card ∧
      ¬ ((X + 1 : (ZMod 2)[X]) ∣ witnessPolyB 2 φ) ∧
      vecState (stateVec ({0} : Finset (Fin 2)) ᵥ* (companionMatrix 2 (witnessPolyB 2 φ)) ^ 2) =
        ({0, 1} : Finset (Fin 2)) ∧
      dotProduct (stateVec ({0, 1} : Finset (Fin 2))) (stateVec ({0} : Finset (Fin 2))) =
        dotProduct (stateVec ({0, 1} : Finset (Fin 2))) (stateVec ({1} : Finset (Fin 2)))
  -- Example 2 primitive polynomial, `L_4^1`/`L_4^2` verification, and missing `b`-2-cycle.
  example2_and_b_two_cycle :
    IsPrimitivePoly 3 example2Phi ∧
    example2MA = !![0, 1, 0, 0; 0, 0, 1, 0; 0, 0, 0, 1; 1, 0, 1, 1] ∧
    example2MB = !![0, 1, 0, 0; 0, 0, 1, 0; 0, 0, 0, 1; 1, 1, 0, 1] ∧
    (∀ j : Fin 7,
      ((stateVec ({0} : Finset (Fin 4)) ᵥ* example2MA ^ j.val) 0 = 1) ↔
        j.val ∈ ({0, 4, 5} : Finset ℕ)) ∧
    vecState (stateVec ({0} : Finset (Fin 4)) ᵥ* example2MB ^ 4) = {0, 1, 3} ∧
    vecState (stateVec ({0, 1, 3} : Finset (Fin 4)) ᵥ* example2MA) = {0, 1, 3} ∧
    vecState (stateVec ({0, 1, 2} : Finset (Fin 4)) ᵥ* example2MB) = {1, 2, 3} ∧
    vecState (stateVec ({1, 2, 3} : Finset (Fin 4)) ᵥ* example2MB) = {0, 1, 2}
  -- Example 3 ternary change of basis (`F'^a ∩ F'^r = {q_2}`, reject state `{q_0, q_1, q_2}`).
  example3_basis_change :
    let N' := changeOfBasis example3N example3GL
    N'.start = ({1, 2, 3} : Finset (Fin 4)) ∧
    N'.acceptF = ({0, 2} : Finset (Fin 4)) ∧
    N'.rejectF = ({2, 3} : Finset (Fin 4)) ∧
    N'.acceptF ∩ N'.rejectF = ({2} : Finset (Fin 4)) ∧
    (¬ Odd (({0, 1, 2} : Finset (Fin 4)) ∩ N'.acceptF).card ∧
      Odd (({0, 1, 2} : Finset (Fin 4)) ∩ N'.rejectF).card) ∧
    (∀ w, N'.accepts w ↔ example3N.accepts w)
  -- Small `|GL(n, Z_2)|` counts (`n = 1..4`) and non-identity stabilizer sharpness.
  gl_counts_and_stabilizer_sharpness :
    (Fintype.card (GL (Fin 1) (ZMod 2)) = 1 ∧
      Fintype.card (GL (Fin 2) (ZMod 2)) = 6 ∧
      Fintype.card (GL (Fin 3) (ZMod 2)) = 168 ∧
      Fintype.card (GL (Fin 4) (ZMod 2)) = 20160) ∧
    (swap23GL ≠ 1 ∧
      changeOfBasis stabilizerWitnessSVXNFA swap23GL = stabilizerWitnessSVXNFA ∧
      letI : DecidableEq (SVXNFA 4 Unit) := Classical.decEq _
      ((Finset.univ.image (fun A : GL (Fin 4) (ZMod 2) =>
          changeOfBasis stabilizerWitnessSVXNFA A)).erase stabilizerWitnessSVXNFA).card <
        (∏ k ∈ Finset.range 4, (2 ^ 4 - 2 ^ k)) - 1)

/-- **Concrete Witnesses & Errata Atlas (`mvz17_concrete_witnesses_package`):** certifies all
worked examples (Examples 1–3) and all audited errata and sharpness controls. -/
theorem mvz17_concrete_witnesses_package : MVZ17ConcreteWitnessesPackage where
  example1_table1 := example1_table1_verified
  lemma1_column_vector_refutation := mvz17_e3_column_vector_refutation
  lemma2_xn_plus_one_refutation := fun hn => mvz17_e2_xn_plus_one_refutation hn
  lemma4_n2_refutation := mvz17_e1_n2_primitive_poly_refutation
  example2_and_b_two_cycle := ⟨example2Phi_isPrimitive, mvz17_e4_example2_and_missing_b_two_cycle⟩
  example3_basis_change := mvz17_example3_verified
  gl_counts_and_stabilizer_sharpness :=
    ⟨mvz17_card_GL_zmod2_small, mvz17_e6_stabilizer_sharpness⟩

/-! ## Section 3: Rabin–Scott (1959) Cross-Paper Regularity and Separation Bridge -/

/-- **Cross-Paper Bridge (`SV-XNFA` ↔ `RS59`):** every `n`-state `SV-XNFA` language is regular
(recognized simultaneously by `1DFA`, `NFA`, and `2DFA` via `rs59_two_way_eq_one_way`) with
`RS59DFA` state complexity at most `2^n - 1`, and for every `n ≥ 2` and `m ≥ 2` the witness
`m`-ary `SV-XNFA` attains exact minimal `RS59DFA` state complexity `2^(n - 1)`. -/
theorem mvz17_rs59_regularity_and_separation_bridge :
    (∀ {n : ℕ} {α : Type} (N : SVXNFA n α),
      RecognizedBy1DFA N.accepts ∧ RecognizedByNFA N.accepts ∧ RecognizedBy2DFA N.accepts) ∧
    (∀ {n : ℕ}, 2 ≤ n →
      (∀ {α : Type} (N : SVXNFA n α),
        RecognizedBy1DFA N.accepts ∧
        ∃ (Q : Type) (_ : Fintype Q) (_ : DecidableEq Q) (A : RS59DFA Q α),
          (∀ w, A.accepts w ↔ N.accepts w) ∧ Fintype.card Q = 2 ^ n - 1) ∧
      (∃ (L : List BinSym → Prop) (N : SVXNFA n BinSym),
        (∀ w, N.accepts w ↔ L w) ∧
        (∀ {Q : Type} [Fintype Q] (A : RS59DFA Q BinSym),
          (∀ w, A.accepts w ↔ L w) → 2 ^ (n - 1) ≤ Fintype.card Q))) := by
  refine ⟨fun N => ?_, fun hn => mvz17_state_complexity_bracket hn⟩
  obtain ⟨Q, hF, hD, A, hA, _⟩ := N.mvz17_svxnfa_upper_bound_2_pow_sub_one
  have h1 : RecognizedBy1DFA N.accepts := ⟨Q, hF, hD, A, hA⟩
  have hiff := rs59_two_way_eq_one_way N.accepts
  exact ⟨h1, hiff.2.1.mp h1, hiff.1.mpr h1⟩

end PNP.MVZ17SVXNFAAtlas
