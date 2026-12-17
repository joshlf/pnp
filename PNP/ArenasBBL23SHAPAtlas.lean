/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.DM02KnowledgeCompilationMapCore
import PNP.Bryant86OBDDCore
import PNP.ArenasBBL23SHAPdDNNFCore
import PNP.ArenasBBL23SHAPNonBinaryCore
import PNP.ArenasBBL23SHAPNonApproxCore
import PNP.ArenasBBL23SHAPCompCore

/-!
# Arenas–Barceló–Bertossi–Lin/Monet (JMLR 2023) Unconditional `ℚ` SHAP Knowledge Compilation Atlas

Unified top-level atlas re-exporting and composing all formal results from:
- `PNP.DM02KnowledgeCompilationMapCore` (Darwiche–Marquis 2002 d-DNNF / s-d-DNNF / CNF / DNF core),
- `PNP.Bryant86OBDDCore` (Bryant 1986 ordered BDD core),
- `PNP.ArenasBBL23SHAPdDNNFCore` (Section 2–4: product & uniform SHAP, deterministic-decomposable
  circuits, `Algorithm 1`, repaired `Algorithm 2`, `Theorem 2`, `Lemma 4`, and the dummy-variable
  counterexample to published `Algorithm 2`),
- `PNP.ArenasBBL23SHAPNonBinaryCore` (Section 4.3: non-binary `Theorem 5` over finite domains),
- `PNP.ArenasBBL23SHAPNonApproxCore` (Sections 5–6: `Theorem 6`, `Lemma 7`, `Proposition 8`,
  `Theorem 9`, `Corollary 10`, and `Lemmas 11–15`),
- `PNP.ArenasBBL23SHAPCompCore` (Section 7: `Theorem 16`, `Corollary 17`, `Lemmas 18–25`,
  repaired `Lemma 24` and `Algorithm B`, pure-`ℚ` Bernoulli amplification, and unconditional
  `H := G^(n^2) ⊔ 2 K_1` reduction).
-/

namespace PNP.ArenasBBL23SHAPAtlas

open PNP.DM02KnowledgeCompilationMapCore
open PNP.Bryant86OBDDCore
open PNP.ArenasBBL23SHAPdDNNFCore
open PNP.ArenasBBL23SHAPNonBinaryCore
open PNP.ArenasBBL23SHAPNonApproxCore
open PNP.ArenasBBL23SHAPCompCore

/-! ## Section 1: Knowledge Compilation Foundation Anchors (`DM02` & `Bryant86`) -/

/-- Foundation witness package connecting `DM02` d-DNNFs and `Bryant86` OBDDs to the deterministic-
decomposable circuit semantics used throughout the SHAP tractability proofs. -/
theorem foundation_kc_anchors :
    (∀ {n : Nat} {G : NNF n}, IsDDNNF G →
      (nnfToCircuit G).IsDetDecomp ∧
      (IsSmooth G → (nnfToCircuit G).IsSmooth) ∧
      (nnfToCircuit G).size = 2 * G.size ∧
      (nnfToCircuit G).vars = varsNNF G ∧
      ∀ e : Entity n, (nnfToCircuit G).eval e = evalNNF G e) ∧
    (∀ {n : Nat} {G : NNF n}, IsDDNNF G →
      IsSDDNNF (smoothDDNNF G) ∧ ∀ x, evalNNF (smoothDDNNF G) x = evalNNF G x) ∧
    (∀ {n : Nat} (π : Equiv.Perm (Fin n)) (G : OBDD n), WellOrdered π G →
      (obddToCircuit π G).IsDetDecomp ∧
      (obddToCircuit π G).size = 10 * G.size ∧
      ∀ e : Entity n, (obddToCircuit π G).eval e = evalOBDD G e) :=
  ⟨fun h => nnfToCircuit_spec h,
   fun h => ⟨(smoothDDNNF_spec h).1, (smoothDDNNF_spec h).2.2.2⟩,
   fun π G hwo => obddToCircuit_spec π G hwo⟩

/-! ## Section 2: Sections 2–4 Tractable `ℚ`-Exact SHAP Computation -/

/-- **Tractability Atlas (`Theorem 2`, `Lemma 4`, `Theorem 5`)**: Exact polynomial-time `ℚ`-SHAP
algorithms (`alg1SHAP`, repaired `alg2SHAP`, and non-binary `nbAlg2SHAP`) agree with the
mathematical product-distribution SHAP score over deterministic-decomposable binary circuits,
`d-DNNF`s, ordered `OBDD`s, and non-binary deterministic-decomposable circuits. -/
theorem tractable_shap_atlas :
    (∀ {n : Nat} {C : Circuit n}, C.IsDetDecomp →
      ∀ (p : Fin n → ℚ) (e : Entity n) (x : Fin n),
        alg2SHAP C p e x = shapProd p C.eval e x ∧
        alg1SHAP C p e x = shapProd p C.eval e x ∧
        alg2OpCount C ≤ 4 * (n + 1) * (n + 1) * (C.edgeSize + C.size + 2) + n * n) ∧
    (∀ {n : Nat} {G : NNF n}, IsDDNNF G →
      ∀ (p : Fin n → ℚ) (e : Entity n) (x : Fin n),
        alg2SHAP (nnfToCircuit G) p e x = shapProd p (evalNNF G) e x ∧
        alg2OpCount (nnfToCircuit G) ≤
          4 * (n + 1) * (n + 1) * ((nnfToCircuit G).edgeSize + 2 * G.size + 2) + n * n) ∧
    (∀ {n : Nat} (π : Equiv.Perm (Fin n)) (G : OBDD n), WellOrdered π G →
      ∀ (p : Fin n → ℚ) (e : Entity n) (x : Fin n),
        alg2SHAP (obddToCircuit π G) p e x = shapProd p (evalOBDD G) e x) ∧
    (∀ {n : Nat} {dom : Fin n → Nat} {C : NBCircuit dom}, C.IsDetDecomp →
      ∀ (p : (x : Fin n) → Fin (dom x) → ℚ) (_hp : ∀ x, ∑ v : Fin (dom x), p x v = 1)
        (e : NBEntity dom) (x : Fin n),
        nbAlg2SHAP C p e x = nbShapProd p C.eval e x ∧
        nbAlg2OpCount dom C x ≤ 2 * dom x * (n + 1) * (n + 1) * (C.edgeSize + C.size + 1) + n * n) :=
  ⟨fun h p e x => ⟨alg2SHAP_eq h p e x, alg1SHAP_eq h p e x, alg2OpCount_le h⟩,
   fun h p e x => nnf_shap_tractable h p e x,
   fun π G hwo p e x => obdd_shap_tractable π G hwo p e x,
   fun h p hp e x => ⟨nbAlg2SHAP_eq h p hp e x, nbAlg2OpCount_le _ _ x⟩⟩

/-! ## Section 3: Sections 5–6 Circuit Tractability Limits & Non-Approximability -/

/-- **Hardness & Reduction Atlas (`Theorem 6`, `Lemma 7`, `Proposition 8`)**: Dropping either
determinism or decomposability yields intractable `#SAT` reductions (`Theorem 6`), and uniform
SHAP recovers `#SAT(M)` via efficiency (`Lemma 7`) and detects validity (`Proposition 8`). -/
theorem circuit_hardness_atlas :
    (∀ {n : Nat} {C : Circuit n}, C.WellFormed → ∀ e : Entity n,
      let C_dec := demorganCircuit true C
      C_dec.IsDecomposable ∧ C_dec.size = 3 * C.size ∧ C_dec.eval e = C.eval e ∧
      (satCount C.eval : ℚ) = (2 : ℚ) ^ n * ((if C_dec.eval e then 1 else 0) -
        ∑ x : Fin n, shapUnif C_dec.eval e x)) ∧
    (∀ {n : Nat} {C : Circuit n}, C.WellFormed → ∀ e : Entity n,
      let C_det := demorganCircuit false C
      C_det.IsDeterministic ∧ C_det.size = 3 * C.size ∧ C_det.eval e = C.eval e ∧
      (satCount C.eval : ℚ) = (2 : ℚ) ^ n * ((if C_det.eval e then 1 else 0) -
        ∑ x : Fin n, shapUnif C_det.eval e x)) ∧
    (∀ {n : Nat} (φ : DNF n) (e : Entity (n + 1)), e (Fin.last n) = true →
      ((∀ e₀ : Entity n, evalDNF φ e₀ = true) ↔
        shapUnif (evalDNF (dnfOrLastVar φ)) e (Fin.last n) = 0)) :=
  ⟨fun hwf e => by
      rcases theorem6_decomposable_reduction hwf e with ⟨_, hdec, hsize, _, heval, hsat⟩
      exact ⟨hdec, hsize, heval e, hsat⟩,
   fun hwf e => by
      rcases theorem6_deterministic_reduction hwf e with ⟨_, hdet, hsize, _, heval, hsat⟩
      exact ⟨hdet, hsize, heval e, hsat⟩,
   fun φ e he => prop8_dnf_valid_iff_shap_eq_zero φ e he⟩

/-- **Unconditional `GapClique` Non-Approximability Atlas (`Theorem 9`, `Corollary 10`,
`Lemmas 11–15`)**: No multiplicative `ε`-approximation (`0 ≤ ε < 1`) exists for uniform SHAP
over `2-POS-DNF`, `2-NEG-DNF`, `2-NEG-CNF` (Horn), or `2-POS-CNF` unless `GapClique` is tractable. -/
theorem nonapprox_atlas :
    (∀ {ε : ℚ}, 0 ≤ ε → ε < 1 → ∀ {n m : Nat} (G : UGraph n),
      gapThreshold ε ≤ n → 1 ≤ m → m ≤ n → ∀ s : ℚ,
      |s - shapUnif (evalDNF (dnfOrLastVar (thetaDNF (blowupGraph G (n ^ 2)))))
          (fun _ => true) (Fin.last (n * n ^ 2))| ≤
        ε * |shapUnif (evalDNF (dnfOrLastVar (thetaDNF (blowupGraph G (n ^ 2)))))
          (fun _ => true) (Fin.last (n * n ^ 2))| →
      let τ : ℚ := (1 + ε) * ((2 : ℚ) ^ (2 * (m / 3) * n ^ 2 + n) / (2 : ℚ) ^ (n ^ 3 + 1))
      IsKPosDNF 2 (dnfOrLastVar (thetaDNF (blowupGraph G (n ^ 2)))) ∧
      ((∀ Y : Finset (Fin n), G.IsClique Y → Y.card ≤ m / 3) → s ≤ τ) ∧
      ((∃ Y : Finset (Fin n), G.IsClique Y ∧ Y.card = m) → τ < s)) ∧
    (∀ {n : Nat} (φ : DNF n), IsKPosDNF 2 φ → ∀ (e : Entity n) (x : Fin n),
      IsKNegDNF 2 (invPolDNF φ) ∧ IsKNegCNF 2 (negateDNFToCNF φ) ∧
      IsHornCNF (negateDNFToCNF φ) ∧ IsKPosCNF 2 (invPolCNF (negateDNFToCNF φ)) ∧
      shapUnif (evalDNF (invPolDNF φ)) (invPolEntity e) x = shapUnif (evalDNF φ) e x ∧
      shapUnif (evalCNF (negateDNFToCNF φ)) e x = -shapUnif (evalDNF φ) e x ∧
      shapUnif (evalCNF (invPolCNF (negateDNFToCNF φ))) (invPolEntity e) x =
        -shapUnif (evalDNF φ) e x) :=
  ⟨fun h0 h1 _n _m G hn hm1 hmn s herr => theorem9_gapClique_to_pra h0 h1 G hn hm1 hmn s herr,
   fun φ hφ e x => corollary10_four_classes φ hφ e x⟩

/-! ## Section 4: Section 7 `CompSHAP` Hardness & Paper Errata Repairs -/

/-- **Unconditional `CompSHAP` Hardness Atlas (`Theorem 16`, `Corollary 17`, `Lemmas 18–25`)**:
Any deterministic `CompSHAP(3-POS-DNF)` oracle implements repaired `Algorithm B` within `9/10`-PRA
on all isolated-pair graphs; any bounded-error (`≤ 1/(4n)`) randomized solver succeeds with
probability `≥ (1 - 1/(4n))^(n - 1) > 3/4` and unconditionally decides `GapClique` via
`H := G^(m^2) ⊔ 2 K_1`; and `Corollary 17` transfers `CompSHAP` hardness across all four `3`-literal
formula classes. -/
theorem comphardness_atlas :
    (∀ {n : Nat} (G : UGraph n), G.HasIsolatedPair →
      ∀ (exactSmall : ℚ)
        (_hexact : exactSmall = shapUnif (evalCNF (cnfAndNotLast (negateDNFToCNF (thetaDNF G))))
          (extendLast (fun _ => true) false) (Fin.last n))
        (oracle : Nat → Bool)
        (_horacle : ∀ t : Nat, 2 ≤ t → t ≤ n - 1 →
          oracle t = decide (repairedLemma24RHS n t <
            shapUnif (evalCNF (cnfAndNotLast (negateDNFToCNF (thetaDNF G))))
              (extendLast (fun _ => true) false) (Fin.last n))),
      let v := shapUnif (evalCNF (cnfAndNotLast (negateDNFToCNF (thetaDNF G))))
        (extendLast (fun _ => true) false) (Fin.last n)
      |repairedAlgB n exactSmall oracle - v| ≤ (9 / 10 : ℚ) * |v|) ∧
    (∀ {n : Nat}, 4 ≤ n → (3 / 4 : ℚ) < (1 - 1 / (4 * (n : ℚ))) ^ (n - 1)) ∧
    (∀ {n : Nat}, 4 ≤ n → ∀ (G : UGraph n), G.HasIsolatedPair →
      ∀ (exactSmall : ℚ)
        (_hexact : exactSmall = shapUnif (evalCNF (cnfAndNotLast (negateDNFToCNF (thetaDNF G))))
          (extendLast (fun _ => true) false) (Fin.last n))
        {Coin : Type*} [Fintype Coin] [Nonempty Coin] [DecidableEq Coin]
        (trial : Nat → Coin → Bool)
        (_hstep : ∀ t : Nat, 2 ≤ t → t ≤ n - 1 →
          ((Finset.univ.filter fun c : Coin =>
              trial t c ≠ decide (shapUnif (evalDNF (algBCompDNF G t))
                (extendTwo (fun _ => true) false false) (auxVarX n) <
                shapUnif (evalDNF (algBCompDNF G t))
                (extendTwo (fun _ => true) false false) (auxVarY n))).card : ℚ) ≤
            (Fintype.card Coin : ℚ) / (4 * (n : ℚ))),
      let v := shapUnif (evalCNF (cnfAndNotLast (negateDNFToCNF (thetaDNF G))))
        (extendLast (fun _ => true) false) (Fin.last n)
      (3 / 4 : ℚ) < (1 - 1 / (4 * (n : ℚ))) ^ (n - 1) ∧
      (1 - 1 / (4 * (n : ℚ))) ^ (n - 1) ≤
        ((Finset.univ.filter fun ω : Fin n → Coin =>
          |repairedAlgB n exactSmall (vecOracle n trial ω) - v| ≤ (9 / 10 : ℚ) * |v|).card : ℚ) /
          (Fintype.card (Fin n → Coin) : ℚ)) ∧
    (∀ {n : Nat} (φ : DNF n), IsKPosDNF 3 φ → ∀ (e₁ e₂ : Entity n) (x₁ x₂ : Fin n),
      IsKNegDNF 3 (invPolDNF φ) ∧ IsKNegCNF 3 (negateDNFToCNF φ) ∧
      IsHornCNF (negateDNFToCNF φ) ∧ IsKPosCNF 3 (invPolCNF (negateDNFToCNF φ)) ∧
      (shapUnif (evalDNF φ) e₁ x₁ < shapUnif (evalDNF φ) e₂ x₂ ↔
        shapUnif (evalDNF (invPolDNF φ)) (invPolEntity e₁) x₁ <
          shapUnif (evalDNF (invPolDNF φ)) (invPolEntity e₂) x₂) ∧
      (shapUnif (evalDNF φ) e₁ x₁ < shapUnif (evalDNF φ) e₂ x₂ ↔
        shapUnif (evalCNF (negateDNFToCNF φ)) e₂ x₂ <
          shapUnif (evalCNF (negateDNFToCNF φ)) e₁ x₁) ∧
      (shapUnif (evalDNF φ) e₁ x₁ < shapUnif (evalDNF φ) e₂ x₂ ↔
        shapUnif (evalCNF (invPolCNF (negateDNFToCNF φ))) (invPolEntity e₂) x₂ <
          shapUnif (evalCNF (invPolCNF (negateDNFToCNF φ))) (invPolEntity e₁) x₁)) :=
  ⟨fun G hiso exactSmall hexact oracle horacle =>
      repairedAlgB_deterministic_pra G hiso exactSmall hexact oracle horacle,
   fun hn => bernoulli_inv4n_gt_three_quarters (by omega),
   fun hn G hiso exactSmall hexact _ _ _ _ trial hstep =>
      theorem16_repaired_algB_pra hn G hiso exactSmall hexact trial hstep,
   fun φ hφ e₁ e₂ x₁ x₂ => corollary17_four_classes φ hφ e₁ e₂ x₁ x₂⟩

/-- **Verified Paper Errata & Repaired Reduction Ledger**: Bundles the three formal paper
counterexamples/corrections (`Algorithm 2` dummy-variable normalization bug, `Lemma 24` missing
`k = 0` term causing `Algorithm B` to fail `9/10`-PRA for all `n ≥ 28`, and `Lemma 18` producing
`3-POS-DNF` rather than `3-NEG-CNF`) alongside the concrete `Example 2` sanity check and the
unconditional `H := G^(m^2) ⊔ 2 K_1` Condition (A) guarantee. -/
theorem paper_errata_and_repairs_atlas :
    (let C : Circuit 2 := ⟨[.var ⟨0, by omega⟩], 0⟩
     let p : Fin 2 → ℚ := fun _ => 1 / 2
     let e : Entity 2 := fun _ => true
     let x : Fin 2 := ⟨0, by omega⟩
     alg2SHAP C p e x = 1 / 2 ∧ shapProd p C.eval e x = 1 / 2 ∧
       alg2SHAP_published_buggy C p e x = 1 / 4 ∧
       alg2SHAP_published_buggy C p e x ≠ shapProd p C.eval e x) ∧
    (shapUnif (evalCNF (cnfAndNotLast (negateDNFToCNF (thetaDNF (gntGraph 2 2)))))
        (extendLast (fun _ => true) false) (Fin.last 2) = 5 / 24 ∧
      publishedLemma24RHS 2 2 = 1 / 8 ∧
      shapUnif (evalCNF (cnfAndNotLast (negateDNFToCNF (thetaDNF (gntGraph 2 2)))))
        (extendLast (fun _ => true) false) (Fin.last 2) ≠ publishedLemma24RHS 2 2) ∧
    (∀ n : Nat, 28 ≤ n →
      (9 / 10 : ℚ) * repairedLemma24RHS n n < repairedLemma24RHS n n - publishedLemma24RHS n n) ∧
    (∀ {n : Nat} {ψ ψ' : CNF n}, IsKNegCNF 2 ψ → IsKNegCNF 2 ψ' →
      IsKPosDNF 3 (lemma18Formula ψ ψ')) ∧
    (∀ {m : Nat} (G : UGraph m), (addTwoIsolated G).HasIsolatedPair) ∧
    (ex2Circuit.IsDetDecomp ∧ (∀ e : Entity 4, ex2Circuit.eval e = ex2Classifier e) ∧
      let p : Fin 4 → ℚ := fun _ => 1 / 2
      let e : Entity 4 := ![true, false, true, true]
      shapProd p ex2Classifier e 0 = 23 / 64 ∧ shapProd p ex2Classifier e 1 = -9 / 64 ∧
      shapProd p ex2Classifier e 2 = 15 / 64 ∧ shapProd p ex2Classifier e 3 = 15 / 64) :=
  ⟨arenas23_E1_dummy_counterexample,
   published_lemma24_false_at_n2_t2,
   fun _ hn => published_algB_violates_pra_ge_28 hn,
   fun hψ hψ' => (lemma18_distComp_2negCNF_to_comp_3posDNF hψ hψ').1,
   fun G => addTwoIsolated_hasIsolatedPair G,
   paper_example2_shap_verified⟩

end PNP.ArenasBBL23SHAPAtlas
