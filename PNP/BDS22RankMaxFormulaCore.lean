/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.BDS22DirichletFractionalCostCore

/-!
# BDS '22 Rank-Maximal Set-Multilinear Formulas & Size Upper Bounds (`MFCS '22`)

This module formalizes the constructive (upper-bound) half of C. S. Bhargav, Sagnik Dutta, and
Nitin Saxena (*Improved Lower Bound, and Proof Barrier, for Constant Depth Algebraic Circuits*,
*MFCS 2022*, LIPIcs Vol. 241, Art. 18, `https://doi.org/10.4230/LIPIcs.MFCS.2022.18`), feeding the
relative-rank lower bounds and barrier of `PNP.BDS22RelativeRankBarrierCore`:

1. **Disjoint/Cross-Polarity `(P2)–(P3)` & Set-Multilinear `BDS22Formula` Compiler (`Section 1`):**
   - Formalizes P-heavy/N-heavy `WordPairing`s, disjoint pairing union `(P2)`, cross-polarity
     pairing join `(P3)`, word negation `flipWordPairing`, set-multilinear formula AST
     `BDS22Formula R w` with verified compilation `revCompile_spec` to `SetMultilinAlgCircuit`,
     depth-`1` monomial base `rankMaxBaseFormula`, and `(P2)–(P3)` depth-`+1` combination.
2. **Upper Bounds: `Claim 12`, `Lemma 11`, `Claim 15`, & `Claim 21` (`Section 2`, `[BDS22-E4..E7]`):**
   - Proves `Claim 12` (`rankMaxWordPoly` depth-`δ` formula upper bound via `Claim 13`), `Lemma 11`
     (symmetric two-weight bound), `Claim 15` (`P_Δ` for `Δ ≥ 1`, `Q_Δ` guarded `Δ ≥ 2`), and
     `Claim 21` (base-4 bit rounding preserving imbalanced partial-derivative rank).
-/

set_option autoImplicit false

namespace PNP.BDS22RankMaxFormulaCore

open scoped BigOperators
open Matrix
open PNP.BDS22FibonacciDiophantineCore
open PNP.BDS22DirichletFractionalCostCore
open PNP.LSTSetMultilinearImbalancedCore
open PNP.PartialDerivMatrixRankBounds

/-! ## Section 1: Pairings `(P2)–(P3)`, Word Negation, & `BDS22Formula` Compiler -/

/-- Bundled P-heavy piece `(S, vp)` for list-folding `(P2)`. -/
private structure PHeavyPiece {d : Nat} (w : WordSig d) where
  S : Finset (Fin d)
  vp : WordPairing w S
  hp : WordPairingIsPHeavy vp

/-- Bundled N-heavy piece `(S, vp)` for list-folding `(P2)`. -/
private structure NHeavyPiece {d : Nat} (w : WordSig d) where
  S : Finset (Fin d)
  vp : WordPairing w S
  hn : WordPairingIsNHeavy vp

/-- **Property `(P2)` (List Product — P-heavy):**
Combine a pairwise-disjoint list of P-heavy `(Sᵢ, vpᵢ)` pieces into one P-heavy pairing on their
union whose `rankMaxWordPoly` equals the product of the piece polynomials. -/
private theorem bds22_p2_list_PHeavy (F : Type) [CommSemiring F] {d : Nat} {w : WordSig d}
    (ps : List (PHeavyPiece w)) (hpw : ps.Pairwise (fun a b => Disjoint a.S b.S)) :
    ∃ vp : WordPairing w (ps.foldr (fun a acc => a.S ∪ acc) ∅),
      WordPairingIsPHeavy vp ∧
      ∀ τ, rankMaxWordPoly F w (ps.foldr (fun a acc => a.S ∪ acc) ∅) vp τ =
        (ps.map (fun a => rankMaxWordPoly F w a.S a.vp τ)).prod := by
  induction ps with
  | nil =>
      refine ⟨emptyWordPairing w, ?_, fun τ => ?_⟩
      · change (∅ : Finset (WordBit w)) = negBitSet w ∅
        exact (negBitSet_empty w).symm
      · simp [rankMaxWordPoly_empty]
  | cons p ps ih =>
      rcases List.pairwise_cons.mp hpw with ⟨hdisj_p, hpw_ps⟩
      obtain ⟨vp_tl, hvp_tl_P, hprod_tl⟩ := ih hpw_ps
      have hdisj : Disjoint p.S (ps.foldr (fun a acc => a.S ∪ acc) ∅) :=
        disjoint_foldr_proj (fun a => a.S) p.S ps hdisj_p
      refine ⟨combineDisjointPairings hdisj p.vp vp_tl (Or.inl ⟨p.hp, hvp_tl_P⟩),
        combineDisjointPairings_isPHeavy hdisj p.vp vp_tl p.hp hvp_tl_P, fun τ => ?_⟩
      simp only [List.foldr_cons, List.map_cons, List.prod_cons]
      rw [rankMaxWordPoly_combineDisjoint, hprod_tl]

/-- **Property `(P2)` (List Product — N-heavy):**
Combine a pairwise-disjoint list of N-heavy `(Sᵢ, vpᵢ)` pieces into one N-heavy pairing on their
union whose `rankMaxWordPoly` equals the product of the piece polynomials. -/
private theorem bds22_p2_list_NHeavy (F : Type) [CommSemiring F] {d : Nat} {w : WordSig d}
    (ps : List (NHeavyPiece w)) (hpw : ps.Pairwise (fun a b => Disjoint a.S b.S)) :
    ∃ vp : WordPairing w (ps.foldr (fun a acc => a.S ∪ acc) ∅),
      WordPairingIsNHeavy vp ∧
      ∀ τ, rankMaxWordPoly F w (ps.foldr (fun a acc => a.S ∪ acc) ∅) vp τ =
        (ps.map (fun a => rankMaxWordPoly F w a.S a.vp τ)).prod := by
  induction ps with
  | nil =>
      refine ⟨emptyWordPairing w, ?_, fun τ => ?_⟩
      · change (∅ : Finset (WordBit w)) = posBitSet w ∅
        exact (posBitSet_empty w).symm
      · simp [rankMaxWordPoly_empty]
  | cons p ps ih =>
      rcases List.pairwise_cons.mp hpw with ⟨hdisj_p, hpw_ps⟩
      obtain ⟨vp_tl, hvp_tl_N, hprod_tl⟩ := ih hpw_ps
      have hdisj : Disjoint p.S (ps.foldr (fun a acc => a.S ∪ acc) ∅) :=
        disjoint_foldr_proj (fun a => a.S) p.S ps hdisj_p
      refine ⟨combineDisjointPairings hdisj p.vp vp_tl (Or.inr ⟨p.hn, hvp_tl_N⟩),
        combineDisjointPairings_isNHeavy hdisj p.vp vp_tl p.hn hvp_tl_N, fun τ => ?_⟩
      simp only [List.foldr_cons, List.map_cons, List.prod_cons]
      rw [rankMaxWordPoly_combineDisjoint, hprod_tl]

/-- Helper: a bit over block `i ∈ A` cannot lie in any `pos`/`neg` bit set over `B` when
`Disjoint A B`. -/
private theorem not_mem_of_disjoint_bit {d : Nat} {w : WordSig d} {A B : Finset (Fin d)}
    (h : Disjoint A B) {Sbits : Finset (WordBit w)}
    (hS : Sbits ⊆ posBitSet w B ∨ Sbits ⊆ negBitSet w B) {i : Fin d} (hi : i ∈ A) (j) :
    (⟨i, j⟩ : WordBit w) ∉ Sbits := fun hm =>
  Finset.disjoint_left.mp h hi <| hS.elim
    (fun hp => (Finset.mem_filter.mp ((mem_posBitSet w B _).mp (hp hm))).1)
    (fun hn => (Finset.mem_filter.mp ((mem_negBitSet w B _).mp (hn hm))).1)

/-- Unified cross-polarity `(P3)` builder on disjoint `S'` (P-heavy `vp'`) and `S''` (N-heavy
`vp''`), given excess subsets `J3p ⊆ posBitSet w S' \ vp'.Jplus` and
`J3m ⊆ negBitSet w S'' \ vp''.Jminus` of equal cardinality covering at least one side. -/
private theorem crossJoinPairings (F : Type) [CommSemiring F] {d : Nat} {w : WordSig d}
    {S' S'' : Finset (Fin d)} (hdisj : Disjoint S' S'')
    (vp' : WordPairing w S') (hvp' : WordPairingIsPHeavy vp')
    (vp'' : WordPairing w S'') (hvp'' : WordPairingIsNHeavy vp'')
    (J3p J3m : Finset (WordBit w))
    (hJ3p : J3p ⊆ posBitSet w S' \ vp'.Jplus)
    (hJ3m : J3m ⊆ negBitSet w S'' \ vp''.Jminus)
    (hcard : J3p.card = J3m.card)
    (hfull : J3m = negBitSet w S'' \ vp''.Jminus ∨ J3p = posBitSet w S' \ vp'.Jplus) :
    ∃ (vp : WordPairing w (S' ∪ S''))
      (ext : (WordBit w → Bool) → (↥J3p → Bool) → (WordBit w → Bool)),
      (∀ τ, rankMaxWordPoly F w (S' ∪ S'') vp τ =
        ∑ ψ : (↥J3p → Bool),
          rankMaxWordPoly F w S' vp' (ext τ ψ) * rankMaxWordPoly F w S'' vp'' (ext τ ψ)) := by
  classical
  have hJ3p_pos' : J3p ⊆ posBitSet w S' := hJ3p.trans Finset.sdiff_subset
  have hJ3m_neg'' : J3m ⊆ negBitSet w S'' := hJ3m.trans Finset.sdiff_subset
  have hJ3p_disj' : Disjoint vp'.Jplus J3p :=
    Finset.disjoint_right.mpr fun _ hb => (Finset.mem_sdiff.mp (hJ3p hb)).2
  have hJ3m_disj'' : Disjoint vp''.Jminus J3m :=
    Finset.disjoint_right.mpr fun _ hc => (Finset.mem_sdiff.mp (hJ3m hc)).2
  have heq_card : Fintype.card ↥J3p = Fintype.card ↥J3m := by simp [hcard]
  let e3 : ↥J3p ≃ ↥J3m := Fintype.equivOfCardEq heq_card
  let pi3 : WordBit w → WordBit w := fun b => if h : b ∈ J3p then (e3 ⟨b, h⟩).1 else b
  let pi3Inv : WordBit w → WordBit w := fun c => if h : c ∈ J3m then (e3.symm ⟨c, h⟩).1 else c
  have hJp12 : Disjoint vp'.Jplus vp''.Jplus :=
    (disjoint_posBitSet_of_disjoint w hdisj).mono vp'.hJplus_sub vp''.hJplus_sub
  have hJ3p_disj'' : Disjoint J3p vp''.Jplus :=
    (disjoint_posBitSet_of_disjoint w hdisj).mono hJ3p_pos' vp''.hJplus_sub
  have hJm12 : Disjoint vp'.Jminus vp''.Jminus :=
    (disjoint_negBitSet_of_disjoint w hdisj).mono vp'.hJminus_sub vp''.hJminus_sub
  have hJ3m_disj' : Disjoint vp'.Jminus J3m :=
    (disjoint_negBitSet_of_disjoint w hdisj).mono vp'.hJminus_sub hJ3m_neg''
  let vp : WordPairing w (S' ∪ S'') :=
    { Jplus := vp'.Jplus ∪ vp''.Jplus ∪ J3p
      Jminus := vp'.Jminus ∪ vp''.Jminus ∪ J3m
      pi := fun b => if b ∈ vp'.Jplus then vp'.pi b else if b ∈ vp''.Jplus then vp''.pi b else pi3 b
      piInv := fun c =>
        if c ∈ vp'.Jminus then vp'.piInv c else if c ∈ vp''.Jminus then vp''.piInv c else pi3Inv c
      hJplus_sub := by
        rw [posBitSet_union]
        exact Finset.union_subset (Finset.union_subset_union vp'.hJplus_sub vp''.hJplus_sub)
          (hJ3p_pos'.trans Finset.subset_union_left)
      hJminus_sub := by
        rw [negBitSet_union]
        exact Finset.union_subset (Finset.union_subset_union vp'.hJminus_sub vp''.hJminus_sub)
          (hJ3m_neg''.trans Finset.subset_union_right)
      hpi_mem := fun b hb => by
        rcases Finset.mem_union.mp hb with hb12 | hb3
        · rcases Finset.mem_union.mp hb12 with hb1 | hb2
          · rw [ite_eq_left hb1]
            exact Finset.mem_union_left _ (Finset.mem_union_left _ (vp'.hpi_mem b hb1))
          · rw [ite_eq_right (Finset.disjoint_right.mp hJp12 hb2), ite_eq_left hb2]
            exact Finset.mem_union_left _ (Finset.mem_union_right _ (vp''.hpi_mem b hb2))
        · rw [ite_eq_right (Finset.disjoint_right.mp hJ3p_disj' hb3),
            ite_eq_right (Finset.disjoint_left.mp hJ3p_disj'' hb3)]
          simp only [pi3, hb3, ↓reduceDIte]
          exact Finset.mem_union_right _ (e3 ⟨b, hb3⟩).2
      hpiInv_mem := fun c hc => by
        rcases Finset.mem_union.mp hc with hc12 | hc3
        · rcases Finset.mem_union.mp hc12 with hc1 | hc2
          · rw [ite_eq_left hc1]
            exact Finset.mem_union_left _ (Finset.mem_union_left _ (vp'.hpiInv_mem c hc1))
          · rw [ite_eq_right (Finset.disjoint_right.mp hJm12 hc2), ite_eq_left hc2]
            exact Finset.mem_union_left _ (Finset.mem_union_right _ (vp''.hpiInv_mem c hc2))
        · rw [ite_eq_right (Finset.disjoint_right.mp hJ3m_disj' hc3),
            ite_eq_right (Finset.disjoint_right.mp hJ3m_disj'' hc3)]
          simp only [pi3Inv, hc3, ↓reduceDIte]
          exact Finset.mem_union_right _ (e3.symm ⟨c, hc3⟩).2
      hpi_left := fun b hb => by
        rcases Finset.mem_union.mp hb with hb12 | hb3
        · rcases Finset.mem_union.mp hb12 with hb1 | hb2
          · rw [ite_eq_left hb1, ite_eq_left (vp'.hpi_mem b hb1), vp'.hpi_left b hb1]
          · have hc2 := vp''.hpi_mem b hb2
            rw [ite_eq_right (Finset.disjoint_right.mp hJp12 hb2), ite_eq_left hb2,
              ite_eq_right (Finset.disjoint_right.mp hJm12 hc2), ite_eq_left hc2, vp''.hpi_left b hb2]
        · have hc3 : (e3 ⟨b, hb3⟩).1 ∈ J3m := (e3 ⟨b, hb3⟩).2
          rw [ite_eq_right (Finset.disjoint_right.mp hJ3p_disj' hb3),
            ite_eq_right (Finset.disjoint_left.mp hJ3p_disj'' hb3)]
          simp only [pi3, pi3Inv, hb3, ↓reduceDIte, Finset.disjoint_right.mp hJ3m_disj' hc3,
            Finset.disjoint_right.mp hJ3m_disj'' hc3, hc3, ite_false,
            Subtype.coe_eta, Equiv.symm_apply_apply]
      hpi_right := fun c hc => by
        rcases Finset.mem_union.mp hc with hc12 | hc3
        · rcases Finset.mem_union.mp hc12 with hc1 | hc2
          · rw [ite_eq_left hc1, ite_eq_left (vp'.hpiInv_mem c hc1), vp'.hpi_right c hc1]
          · have hb2 := vp''.hpiInv_mem c hc2
            rw [ite_eq_right (Finset.disjoint_right.mp hJm12 hc2), ite_eq_left hc2,
              ite_eq_right (Finset.disjoint_right.mp hJp12 hb2), ite_eq_left hb2, vp''.hpi_right c hc2]
        · have hb3 : (e3.symm ⟨c, hc3⟩).1 ∈ J3p := (e3.symm ⟨c, hc3⟩).2
          rw [ite_eq_right (Finset.disjoint_right.mp hJ3m_disj' hc3),
            ite_eq_right (Finset.disjoint_right.mp hJ3m_disj'' hc3)]
          simp only [pi3Inv, pi3, hc3, ↓reduceDIte, Finset.disjoint_right.mp hJ3p_disj' hb3,
            Finset.disjoint_left.mp hJ3p_disj'' hb3, hb3, ite_false,
            Subtype.coe_eta, Equiv.apply_symm_apply]
      hheavy := by
        rcases hfull with hm | hp
        · left; rw [negBitSet_union, hvp', hm]
          ext x; simp only [Finset.mem_union, Finset.mem_sdiff]
          refine ⟨fun hx => hx.elim (fun h => h.elim Or.inl (fun h2 => Or.inr (vp''.hJminus_sub h2)))
              (fun h => Or.inr h.1),
            fun hx => hx.elim (fun h => Or.inl (Or.inl h)) (fun h => by
              by_cases h2 : x ∈ vp''.Jminus
              · exact Or.inl (Or.inr h2)
              · exact Or.inr ⟨h, h2⟩)⟩
        · right; rw [posBitSet_union, hvp'', hp]
          ext x; simp only [Finset.mem_union, Finset.mem_sdiff]
          refine ⟨fun hx => hx.elim (fun h => h.elim (fun h1 => Or.inl (vp'.hJplus_sub h1)) Or.inr)
              (fun h => Or.inl h.1),
            fun hx => hx.elim (fun h => by
              by_cases h1 : x ∈ vp'.Jplus
              · exact Or.inl (Or.inl h1)
              · exact Or.inr ⟨h, h1⟩) (fun h => Or.inl (Or.inr h))⟩ }
  let ext : (WordBit w → Bool) → (↥J3p → Bool) → (WordBit w → Bool) := fun τ ψ b =>
    if hb : b ∈ J3p then ψ ⟨b, hb⟩
    else if hc : b ∈ J3m then ψ (e3.symm ⟨b, hc⟩)
    else τ b
  refine ⟨vp, ext, fun τ => ?_⟩
  let e : (↥vp.Jplus → Bool) ≃ ((↥J3p → Bool) × ((↥vp'.Jplus → Bool) × (↥vp''.Jplus → Bool))) :=
    { toFun := fun φ =>
        (fun b => φ ⟨b.1, Finset.mem_union_right _ b.2⟩,
         (fun b => φ ⟨b.1, Finset.mem_union_left _ (Finset.mem_union_left _ b.2)⟩,
          fun b => φ ⟨b.1, Finset.mem_union_left _ (Finset.mem_union_right _ b.2)⟩))
      invFun := fun p b =>
        if hb1 : b.1 ∈ vp'.Jplus then p.2.1 ⟨b.1, hb1⟩
        else if hb2 : b.1 ∈ vp''.Jplus then p.2.2 ⟨b.1, hb2⟩
        else p.1 ⟨b.1, (Finset.mem_union.mp b.2).resolve_left fun h12 =>
          (Finset.mem_union.mp h12).elim hb1 hb2⟩
      left_inv := fun φ => funext fun ⟨b, hb⟩ => by
        dsimp only; split_ifs <;> rfl
      right_inv := fun ⟨ψ, φ', φ''⟩ => by
        ext ⟨b, hb⟩ <;> dsimp only
        · rw [dite_eq_right (Finset.disjoint_right.mp hJ3p_disj' hb),
            dite_eq_right (Finset.disjoint_left.mp hJ3p_disj'' hb)]
        · rw [dite_eq_left hb]
        · rw [dite_eq_right (Finset.disjoint_right.mp hJp12 hb), dite_eq_left hb] }
  unfold rankMaxWordPoly
  rw [Fintype.sum_equiv e _ (fun p =>
    bitAssignMono F w S' (pairingBitVal vp' (ext τ p.1) p.2.1) *
    bitAssignMono F w S'' (pairingBitVal vp'' (ext τ p.1) p.2.2))]
  · rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun ψ _ => ?_
    rw [Fintype.sum_prod_type, Finset.sum_mul_sum]
  · intro φ; rw [bitAssignMono_union F w hdisj]; congr 1
    · refine bitAssignMono_congr F w fun i hi j => ?_
      have hnb2 := not_mem_of_disjoint_bit hdisj (Or.inl vp''.hJplus_sub) hi j
      have hnc2 := not_mem_of_disjoint_bit hdisj (Or.inr vp''.hJminus_sub) hi j
      have hn3m := not_mem_of_disjoint_bit hdisj (Or.inr hJ3m_neg'') hi j
      by_cases hb1 : (⟨i, j⟩ : WordBit w) ∈ vp'.Jplus
      · have hbu : (⟨i, j⟩ : WordBit w) ∈ vp.Jplus :=
          Finset.mem_union_left _ (Finset.mem_union_left _ hb1)
        rw [pairingBitVal_pos hbu, pairingBitVal_pos hb1]; rfl
      · by_cases hb3 : (⟨i, j⟩ : WordBit w) ∈ J3p
        · have hbu : (⟨i, j⟩ : WordBit w) ∈ vp.Jplus := Finset.mem_union_right _ hb3
          have hnc1 : (⟨i, j⟩ : WordBit w) ∉ vp'.Jminus := fun h1 =>
            Finset.disjoint_left.mp (disjoint_posBitSet_negBitSet w S') (hJ3p_pos' hb3)
              (vp'.hJminus_sub h1)
          rw [pairingBitVal_pos hbu, pairingBitVal_none hb1 hnc1]
          dsimp only [ext]; rw [dite_eq_left hb3]; rfl
        · have hnbu : (⟨i, j⟩ : WordBit w) ∉ vp.Jplus := by simp [vp, hb1, hnb2, hb3]
          by_cases hc1 : (⟨i, j⟩ : WordBit w) ∈ vp'.Jminus
          · have hcu : (⟨i, j⟩ : WordBit w) ∈ vp.Jminus :=
              Finset.mem_union_left _ (Finset.mem_union_left _ hc1)
            rw [pairingBitVal_neg hnbu hcu, pairingBitVal_neg hb1 hc1]
            dsimp only [e]
            refine subtype_fun_congr φ _ _ ?_
            change (if (⟨i, j⟩ : WordBit w) ∈ vp'.Jminus then vp'.piInv ⟨i, j⟩
              else if (⟨i, j⟩ : WordBit w) ∈ vp''.Jminus then vp''.piInv ⟨i, j⟩ else pi3Inv ⟨i, j⟩) = _
            rw [ite_eq_left hc1]
          · have hncu : (⟨i, j⟩ : WordBit w) ∉ vp.Jminus := by simp [vp, hc1, hnc2, hn3m]
            rw [pairingBitVal_none hnbu hncu, pairingBitVal_none hb1 hc1]
            dsimp only [ext]; rw [dite_eq_right hb3, dite_eq_right hn3m]
    · refine bitAssignMono_congr F w fun i hi j => ?_
      have hnb1 := not_mem_of_disjoint_bit hdisj.symm (Or.inl vp'.hJplus_sub) hi j
      have hnc1 := not_mem_of_disjoint_bit hdisj.symm (Or.inr vp'.hJminus_sub) hi j
      have hn3p := not_mem_of_disjoint_bit hdisj.symm (Or.inl hJ3p_pos') hi j
      by_cases hb2 : (⟨i, j⟩ : WordBit w) ∈ vp''.Jplus
      · have hbu : (⟨i, j⟩ : WordBit w) ∈ vp.Jplus :=
          Finset.mem_union_left _ (Finset.mem_union_right _ hb2)
        rw [pairingBitVal_pos hbu, pairingBitVal_pos hb2]; rfl
      · have hnbu : (⟨i, j⟩ : WordBit w) ∉ vp.Jplus := by simp [vp, hnb1, hb2, hn3p]
        by_cases hc2 : (⟨i, j⟩ : WordBit w) ∈ vp''.Jminus
        · have hcu : (⟨i, j⟩ : WordBit w) ∈ vp.Jminus :=
            Finset.mem_union_left _ (Finset.mem_union_right _ hc2)
          rw [pairingBitVal_neg hnbu hcu, pairingBitVal_neg hb2 hc2]
          dsimp only [e]
          refine subtype_fun_congr φ _ _ ?_
          change (if (⟨i, j⟩ : WordBit w) ∈ vp'.Jminus then vp'.piInv ⟨i, j⟩
            else if (⟨i, j⟩ : WordBit w) ∈ vp''.Jminus then vp''.piInv ⟨i, j⟩ else pi3Inv ⟨i, j⟩) = _
          rw [ite_eq_right hnc1, ite_eq_left hc2]
        · by_cases hrm : (⟨i, j⟩ : WordBit w) ∈ J3m
          · have hcu : (⟨i, j⟩ : WordBit w) ∈ vp.Jminus := Finset.mem_union_right _ hrm
            rw [pairingBitVal_neg hnbu hcu, pairingBitVal_none hb2 hc2]
            dsimp only [ext]; rw [dite_eq_right hn3p, dite_eq_left hrm]
            dsimp only [e]
            refine subtype_fun_congr φ _ _ ?_
            change (if (⟨i, j⟩ : WordBit w) ∈ vp'.Jminus then vp'.piInv ⟨i, j⟩
              else if (⟨i, j⟩ : WordBit w) ∈ vp''.Jminus then vp''.piInv ⟨i, j⟩ else pi3Inv ⟨i, j⟩) = _
            rw [ite_eq_right hnc1, ite_eq_right hc2]
            dsimp only [pi3Inv]; rw [dite_eq_left hrm]
          · have hncu : (⟨i, j⟩ : WordBit w) ∉ vp.Jminus := by simp [vp, hnc1, hc2, hrm]
            rw [pairingBitVal_none hnbu hncu, pairingBitVal_none hb2 hc2]
            dsimp only [ext]; rw [dite_eq_right hn3p, dite_eq_right hrm]

/-- **Property `(P3)` (Cross-Polarity Join, P-heavy union):**
Given disjoint `S'` (P-heavy `vp'`) and `S''` (N-heavy `vp''`) whose union `S' ∪ S''` is P-heavy,
construct `vp : WordPairing w (S' ∪ S'')`, excess index subset `J3` of cardinality
`2 * (signedWeight w S'').natAbs`, and extension maps `ext` splitting `rankMaxWordPoly`. -/
theorem bds22_p3_cross_PHeavy (F : Type) [CommSemiring F] {d : Nat} {w : WordSig d}
    {S' S'' : Finset (Fin d)} (hdisj : Disjoint S' S'')
    (vp' : WordPairing w S') (hvp' : WordPairingIsPHeavy vp')
    (vp'' : WordPairing w S'') (hvp'' : WordPairingIsNHeavy vp'')
    (hbal : negWeight w (S' ∪ S'') ≤ posWeight w (S' ∪ S'')) :
    ∃ (vp : WordPairing w (S' ∪ S'')) (J3 : Finset (WordBit w))
      (ext : (WordBit w → Bool) → (↥J3 → Bool) → (WordBit w → Bool)),
      J3.card = 2 * (signedWeight w S'').natAbs ∧
      ∀ τ, rankMaxWordPoly F w (S' ∪ S'') vp τ =
        ∑ ψ : (↥J3 → Bool),
          rankMaxWordPoly F w S' vp' (ext τ ψ) * rankMaxWordPoly F w S'' vp'' (ext τ ψ) := by
  classical
  let J3m := negBitSet w S'' \ vp''.Jminus
  let RemPlus' := posBitSet w S' \ vp'.Jplus
  have hp''_le : posWeight w S'' ≤ negWeight w S'' := by
    have h := vp''.card_eq.2; rw [hvp'', card_posBitSet] at h; omega
  have hvp'_c : vp'.Jplus.card = (negBitSet w S').card := by rw [vp'.card_eq.1, hvp']
  have hvp''_c : vp''.Jminus.card = (posBitSet w S'').card := by rw [← vp''.card_eq.1, hvp'']
  have hm_c : J3m.card = (negBitSet w S'').card - vp''.Jminus.card := by
    dsimp only [J3m]; rw [Finset.card_sdiff, Finset.inter_eq_left.mpr vp''.hJminus_sub]
  have hp_c : RemPlus'.card = (posBitSet w S').card - vp'.Jplus.card := by
    dsimp only [RemPlus']; rw [Finset.card_sdiff, Finset.inter_eq_left.mpr vp'.hJplus_sub]
  have hpu : posWeight w (S' ∪ S'') = posWeight w S' + posWeight w S'' := by
    unfold posWeight
    rw [show posIndices w (S' ∪ S'') = posIndices w S' ∪ posIndices w S'' from by
      ext x; simp [posIndices, Finset.mem_union]; tauto]
    exact Finset.sum_union (Finset.disjoint_left.mpr fun x hx1 hx2 =>
      Finset.disjoint_left.mp hdisj (Finset.mem_filter.mp hx1).1 (Finset.mem_filter.mp hx2).1)
  have hnu : negWeight w (S' ∪ S'') = negWeight w S' + negWeight w S'' := by
    unfold negWeight
    rw [show negIndices w (S' ∪ S'') = negIndices w S' ∪ negIndices w S'' from by
      ext x; simp [negIndices, Finset.mem_union]; tauto]
    exact Finset.sum_union (Finset.disjoint_left.mpr fun x hx1 hx2 =>
      Finset.disjoint_left.mp hdisj (Finset.mem_filter.mp hx1).1 (Finset.mem_filter.mp hx2).1)
  have hle : J3m.card ≤ RemPlus'.card := by
    rw [hm_c, hp_c, hvp'_c, hvp''_c, card_posBitSet, card_posBitSet, card_negBitSet, card_negBitSet]
    omega
  obtain ⟨J3, hJ3_sub, hJ3_c⟩ := exists_subset_card RemPlus' J3m.card hle
  obtain ⟨vp, ext, heq⟩ := crossJoinPairings F hdisj vp' hvp' vp'' hvp'' J3 J3m
    hJ3_sub (Finset.Subset.refl _) hJ3_c (Or.inl rfl)
  refine ⟨vp, J3, ext, ?_, heq⟩
  have hsw : (signedWeight w S'').natAbs = negWeight w S'' - posWeight w S'' := by
    have := signedWeight_eq_pos_sub_neg_raw w S''; omega
  rw [hJ3_c, hm_c, hvp''_c, card_negBitSet, card_posBitSet, hsw]; omega

/-- **Property `(P3)` (Cross-Polarity Join, N-heavy union):**
Dual of `bds22_p3_cross_PHeavy` when `S' ∪ S''` is N-heavy, yielding `J3` of cardinality
`2 * (signedWeight w S').natAbs`. -/
theorem bds22_p3_cross_NHeavy (F : Type) [CommSemiring F] {d : Nat} {w : WordSig d}
    {S' S'' : Finset (Fin d)} (hdisj : Disjoint S' S'')
    (vp' : WordPairing w S') (hvp' : WordPairingIsPHeavy vp')
    (vp'' : WordPairing w S'') (hvp'' : WordPairingIsNHeavy vp'')
    (hbal : posWeight w (S' ∪ S'') ≤ negWeight w (S' ∪ S'')) :
    ∃ (vp : WordPairing w (S' ∪ S'')) (J3 : Finset (WordBit w))
      (ext : (WordBit w → Bool) → (↥J3 → Bool) → (WordBit w → Bool)),
      J3.card = 2 * (signedWeight w S').natAbs ∧
      ∀ τ, rankMaxWordPoly F w (S' ∪ S'') vp τ =
        ∑ ψ : (↥J3 → Bool),
          rankMaxWordPoly F w S' vp' (ext τ ψ) * rankMaxWordPoly F w S'' vp'' (ext τ ψ) := by
  classical
  let J3 := posBitSet w S' \ vp'.Jplus
  let RemMinus := negBitSet w S'' \ vp''.Jminus
  have hn'_le : negWeight w S' ≤ posWeight w S' := by
    have h := vp'.card_eq.2; rw [vp'.card_eq.1, hvp', card_negBitSet] at h; omega
  have hvp'_c : vp'.Jplus.card = (negBitSet w S').card := by rw [vp'.card_eq.1, hvp']
  have hvp''_c : vp''.Jminus.card = (posBitSet w S'').card := by rw [← vp''.card_eq.1, hvp'']
  have hp_c : J3.card = (posBitSet w S').card - vp'.Jplus.card := by
    dsimp only [J3]; rw [Finset.card_sdiff, Finset.inter_eq_left.mpr vp'.hJplus_sub]
  have hm_c : RemMinus.card = (negBitSet w S'').card - vp''.Jminus.card := by
    dsimp only [RemMinus]; rw [Finset.card_sdiff, Finset.inter_eq_left.mpr vp''.hJminus_sub]
  have hpu : posWeight w (S' ∪ S'') = posWeight w S' + posWeight w S'' := by
    unfold posWeight
    rw [show posIndices w (S' ∪ S'') = posIndices w S' ∪ posIndices w S'' from by
      ext x; simp [posIndices, Finset.mem_union]; tauto]
    exact Finset.sum_union (Finset.disjoint_left.mpr fun x hx1 hx2 =>
      Finset.disjoint_left.mp hdisj (Finset.mem_filter.mp hx1).1 (Finset.mem_filter.mp hx2).1)
  have hnu : negWeight w (S' ∪ S'') = negWeight w S' + negWeight w S'' := by
    unfold negWeight
    rw [show negIndices w (S' ∪ S'') = negIndices w S' ∪ negIndices w S'' from by
      ext x; simp [negIndices, Finset.mem_union]; tauto]
    exact Finset.sum_union (Finset.disjoint_left.mpr fun x hx1 hx2 =>
      Finset.disjoint_left.mp hdisj (Finset.mem_filter.mp hx1).1 (Finset.mem_filter.mp hx2).1)
  have hle : J3.card ≤ RemMinus.card := by
    rw [hm_c, hp_c, hvp'_c, hvp''_c, card_posBitSet, card_posBitSet, card_negBitSet, card_negBitSet]
    omega
  obtain ⟨J3m, hJ3m_sub, hJ3m_c⟩ := exists_subset_card RemMinus J3.card hle
  obtain ⟨vp, ext, heq⟩ := crossJoinPairings F hdisj vp' hvp' vp'' hvp'' J3 J3m
    (Finset.Subset.refl _) hJ3m_sub hJ3m_c.symm (Or.inr rfl)
  refine ⟨vp, J3, ext, ?_, heq⟩
  have hsw : (signedWeight w S').natAbs = posWeight w S' - negWeight w S' := by
    have := signedWeight_eq_pos_sub_neg_raw w S'; omega
  rw [hp_c, hvp'_c, card_posBitSet, card_negBitSet, hsw]; omega

/-- Inductive tree representation of a set-multilinear algebraic formula over word signature `w`. -/
inductive BDS22Formula (R : Type) {d : Nat} (w : WordSig d) where
  | const (c : R)
  | var (i : Fin d) (a : Fin (4 ^ (w i).natAbs))
  | sum (S : Finset (Fin d)) (inputs : List (BDS22Formula R w))
  | prod (S : Finset (Fin d)) (inputs : List (BDS22Formula R w))

/-- Syntactic variable-block subset computed by a `BDS22Formula`. -/
def BDS22Formula.blockSet {R : Type} {d : Nat} {w : WordSig d} :
    BDS22Formula R w → Finset (Fin d)
  | .const _ => ∅
  | .var i _ => {i}
  | .sum S _ => S
  | .prod S _ => S

/-- Local and recursive set-multilinear well-formedness of a `BDS22Formula`. -/
def BDS22Formula.WellFormed {R : Type} {d : Nat} {w : WordSig d} :
    BDS22Formula R w → Prop
  | .const _ => True
  | .var _ _ => True
  | .sum S ts => ∀ t ∈ ts, t.WellFormed ∧ t.blockSet = S
  | .prod S fs =>
      (∀ f ∈ fs, f.WellFormed ∧ f.blockSet.Nonempty) ∧
      fs.Pairwise (fun a b => Disjoint a.blockSet b.blockSet) ∧
      fs.foldr (fun f acc => f.blockSet ∪ acc) ∅ = S

-- Formal polynomial evaluation of `BDS22Formula` and its lists.
mutual
  /-- Formal polynomial computed by a `BDS22Formula`. -/
  noncomputable def BDS22Formula.eval {R : Type} [CommSemiring R] {d : Nat} {w : WordSig d} :
      BDS22Formula R w → MvPolynomial (WordVar w) R
    | .const c => MvPolynomial.C c
    | .var i a => MvPolynomial.X ⟨i, a⟩
    | .sum _ ts => (BDS22Formula.evalList ts).sum
    | .prod _ fs => (BDS22Formula.evalList fs).prod

  /-- Componentwise evaluation of a list of `BDS22Formula`s. -/
  noncomputable def BDS22Formula.evalList {R : Type} [CommSemiring R] {d : Nat} {w : WordSig d} :
      List (BDS22Formula R w) → List (MvPolynomial (WordVar w) R)
    | [] => []
    | f :: fs => f.eval :: BDS22Formula.evalList fs
end

/-- Relation `evalList fs = fs.map BDS22Formula.eval`. -/
theorem BDS22Formula.evalList_eq {R : Type} [CommSemiring R] {d : Nat} {w : WordSig d}
    (fs : List (BDS22Formula R w)) :
    BDS22Formula.evalList fs = fs.map BDS22Formula.eval := by
  induction fs with
  | nil => rfl
  | cons f fs ih => simp [BDS22Formula.evalList, ih]

/-- Sum evaluation equation for `BDS22Formula`. -/
theorem BDS22Formula.evalSum_eq {R : Type} [CommSemiring R] {d : Nat} {w : WordSig d}
    (S : Finset (Fin d)) (ts : List (BDS22Formula R w)) :
    (BDS22Formula.sum S ts).eval = (ts.map BDS22Formula.eval).sum := by
  simp [BDS22Formula.eval, BDS22Formula.evalList_eq]

/-- Product evaluation equation for `BDS22Formula`. -/
theorem BDS22Formula.evalProd_eq {R : Type} [CommSemiring R] {d : Nat} {w : WordSig d}
    (S : Finset (Fin d)) (fs : List (BDS22Formula R w)) :
    (BDS22Formula.prod S fs).eval = (fs.map BDS22Formula.eval).prod := by
  simp [BDS22Formula.eval, BDS22Formula.evalList_eq]

-- Product-depth of `BDS22Formula` and its lists.
mutual
  /-- Maximum multiplication nesting depth of a `BDS22Formula`. -/
  def BDS22Formula.prodDepth {R : Type} {d : Nat} {w : WordSig d} :
      BDS22Formula R w → Nat
    | .const _ => 0
    | .var _ _ => 0
    | .sum _ ts => listMax (BDS22Formula.prodDepthList ts)
    | .prod _ fs => listMax (BDS22Formula.prodDepthList fs) + 1

  /-- Product-depth list of a list of `BDS22Formula`s. -/
  def BDS22Formula.prodDepthList {R : Type} {d : Nat} {w : WordSig d} :
      List (BDS22Formula R w) → List Nat
    | [] => []
    | f :: fs => f.prodDepth :: BDS22Formula.prodDepthList fs
end

/-- Relation `prodDepthList fs = fs.map BDS22Formula.prodDepth`. -/
theorem BDS22Formula.prodDepthList_eq {R : Type} {d : Nat} {w : WordSig d}
    (fs : List (BDS22Formula R w)) :
    BDS22Formula.prodDepthList fs = fs.map BDS22Formula.prodDepth := by
  induction fs with
  | nil => rfl
  | cons f fs ih => simp [BDS22Formula.prodDepthList, ih]

-- Gate count of `BDS22Formula` and total gate count of child lists.
mutual
  /-- Exact number of gates emitted when compiling a `BDS22Formula`. -/
  def BDS22Formula.gateCount {R : Type} {d : Nat} {w : WordSig d} :
      BDS22Formula R w → Nat
    | .const _ => 1
    | .var _ _ => 1
    | .sum _ ts => BDS22Formula.gateCountList ts + 1
    | .prod _ fs => BDS22Formula.gateCountList fs + 1

  /-- Total compiled gate count of a list of `BDS22Formula`s. -/
  def BDS22Formula.gateCountList {R : Type} {d : Nat} {w : WordSig d} :
      List (BDS22Formula R w) → Nat
    | [] => 0
    | f :: fs => f.gateCount + BDS22Formula.gateCountList fs
end

/-- Relation `gateCountList fs = (fs.map BDS22Formula.gateCount).sum`. -/
theorem BDS22Formula.gateCountList_eq {R : Type} {d : Nat} {w : WordSig d}
    (fs : List (BDS22Formula R w)) :
    BDS22Formula.gateCountList fs = (fs.map BDS22Formula.gateCount).sum := by
  induction fs with
  | nil => rfl
  | cons f fs ih => simp [BDS22Formula.gateCountList, ih]

-- Reverse-order compilation of a `BDS22Formula` onto a reversed gate prefix `rev`.
mutual
  /-- Compile `f` onto reversed gate list `rev`, returning `(outWire, rev')`. -/
  def BDS22Formula.revCompile {R : Type} {d : Nat} {w : WordSig d}
      (rev : List (SetMultilinGate R w)) :
      BDS22Formula R w → Nat × List (SetMultilinGate R w)
    | .const c => (rev.length, .const c :: rev)
    | .var i a => (rev.length, .var i a :: rev)
    | .sum S ts =>
        let r := BDS22Formula.revCompileList rev ts
        (r.2.length, .sum S r.1 :: r.2)
    | .prod S fs =>
        let r := BDS22Formula.revCompileList rev fs
        (r.2.length, .prod S r.1 :: r.2)

  /-- Compile a list of formulas sequentially onto `rev`, returning `(wires, rev')`. -/
  def BDS22Formula.revCompileList {R : Type} {d : Nat} {w : WordSig d}
      (rev : List (SetMultilinGate R w)) :
      List (BDS22Formula R w) → List Nat × List (SetMultilinGate R w)
    | [] => ([], rev)
    | t :: ts =>
        let r1 := BDS22Formula.revCompile rev t
        let r2 := BDS22Formula.revCompileList r1.2 ts
        (r1.1 :: r2.1, r2.2)
end

/-- Compile a `BDS22Formula` into a live `SetMultilinAlgCircuit`. -/
def BDS22Formula.toCircuit {R : Type} {d : Nat} {w : WordSig d}
    (f : BDS22Formula R w) : SetMultilinAlgCircuit R w :=
  let res := BDS22Formula.revCompile [] f
  { gates := res.2.reverse, out := res.1 }

/-- Well-formedness invariant on a reversed gate prefix `rev`. -/
private def RevGatesWF {R : Type} {d : Nat} {w : WordSig d}
    (rev : List (SetMultilinGate R w)) : Prop :=
  ∀ i (hi : i < rev.length),
    (rev.reverse[i]'(by simpa using hi)).WellFormed ⟨rev.reverse, 0⟩ i

/-- Helper: `gate.WellFormed` depends only on `wireSet j` for `j < bound`. -/
private theorem gate_wf_congr {R : Type} {d : Nat} {w : WordSig d}
    (g : SetMultilinGate R w) (C₁ C₂ : SetMultilinAlgCircuit R w) (bound : Nat)
    (h : ∀ j < bound, C₂.wireSet j = C₁.wireSet j)
    (hw : g.WellFormed C₁ bound) : g.WellFormed C₂ bound := by
  cases g with
  | const _ => trivial
  | var _ _ => trivial
  | smul c S j => exact ⟨hw.1, (h j hw.1).trans hw.2⟩
  | sum S inputs => exact fun j hj => ⟨(hw j hj).1, (h j (hw j hj).1).trans (hw j hj).2⟩
  | prod S inputs =>
      have hfold : ∀ (ls : List Nat), (∀ j ∈ ls, j < bound) →
          ls.foldr (fun j acc => C₂.wireSet j ∪ acc) ∅ =
            ls.foldr (fun j acc => C₁.wireSet j ∪ acc) ∅ := by
        intro ls hls
        induction ls with
        | nil => rfl
        | cons x xs ih =>
            simp only [List.foldr_cons]
            rw [h x (hls x (by simp)), ih fun y hy => hls y (by simp [hy])]
      refine ⟨fun j hj => ⟨(hw.1 j hj).1, by rw [h j (hw.1 j hj).1]; exact (hw.1 j hj).2⟩, ?_, ?_⟩
      · exact hw.2.1.imp_of_mem fun {a b} ha hb hab => by
          rw [h a (hw.1 a ha).1, h b (hw.1 b hb).1]; exact hab
      · rw [hfold inputs fun j hj => (hw.1 j hj).1, hw.2.2]

/-- Helper: wire-set lookup on a reversed gate prefix `extra ++ rev`. -/
private theorem wireSet_rev_append {R : Type} {d : Nat} {w : WordSig d}
    (extra rev : List (SetMultilinGate R w)) (o₁ o₂ j : Nat) (hj : j < rev.length) :
    ({ gates := (extra ++ rev).reverse, out := o₁ } : SetMultilinAlgCircuit R w).wireSet j =
      ({ gates := rev.reverse, out := o₂ } : SetMultilinAlgCircuit R w).wireSet j := by
  simp only [SetMultilinAlgCircuit.wireSet, List.reverse_append]
  rw [List.getElem?_append_left (by simp [hj])]

/-- Helper: `evalSetMultilinPrefix` on `extra ++ rev` preserves wire `j < rev.length`. -/
private theorem polyAt_evalPrefix_append {R : Type} [CommSemiring R] {d : Nat} {w : WordSig d}
    (extra rev : List (SetMultilinGate R w)) {j : Nat} (hj : j < rev.length) :
    polyAt (evalSetMultilinPrefix (extra ++ rev)) j = polyAt (evalSetMultilinPrefix rev) j := by
  induction extra with
  | nil => rfl
  | cons g gs ih =>
      simp only [List.cons_append, evalSetMultilinPrefix]
      rw [polyAt_append_left _ _ (by
        rw [evalSetMultilinPrefix_length, List.length_append]
        exact Nat.lt_of_lt_of_le hj (Nat.le_add_left _ _))]
      exact ih

/-- Helper: `setMultilinProdDepthPrefix` on `extra ++ rev` preserves wire `j < rev.length`. -/
private theorem natAt_depthPrefix_append {R : Type} {d : Nat} {w : WordSig d}
    (extra rev : List (SetMultilinGate R w)) {j : Nat} (hj : j < rev.length) :
    natAt (setMultilinProdDepthPrefix (extra ++ rev)) j =
      natAt (setMultilinProdDepthPrefix rev) j := by
  induction extra with
  | nil => rfl
  | cons g gs ih =>
      simp only [List.cons_append, setMultilinProdDepthPrefix]
      rw [natAt_append_left _ _ (by
        rw [setMultilinProdDepthPrefix_length, List.length_append]
        exact Nat.lt_of_lt_of_le hj (Nat.le_add_left _ _))]
      exact ih

/-- Helper: reading appended singleton element from `polyAt`. -/
private theorem polyAt_append_singleton {α R : Type*} [CommSemiring R]
    (xs : List (MvPolynomial α R)) (y : MvPolynomial α R) :
    polyAt (xs ++ [y]) xs.length = y := by
  simp [polyAt]

/-- Helper: reading appended singleton element from `natAt`. -/
private theorem natAt_append_singleton (xs : List Nat) (y : Nat) :
    natAt (xs ++ [y]) xs.length = y := by
  simp [natAt]

/-- Helper: pushing a locally well-formed gate `g` onto a `RevGatesWF` prefix preserves
`RevGatesWF`. -/
private theorem revGatesWF_cons {R : Type} {d : Nat} {w : WordSig d}
    {g : SetMultilinGate R w} {rev : List (SetMultilinGate R w)}
    (hRev : RevGatesWF rev) (hg : g.WellFormed ⟨rev.reverse, 0⟩ rev.length) :
    RevGatesWF (g :: rev) := by
  intro i hi
  by_cases hlt : i < rev.length
  · have hrev_i : (g :: rev).reverse[i]'(by simpa using hi) =
        rev.reverse[i]'(by simpa using hlt) := by
      simp only [List.reverse_cons]; rw [List.getElem_append_left (by simpa using hlt)]
    rw [hrev_i]
    exact gate_wf_congr _ ⟨rev.reverse, 0⟩ ⟨(g :: rev).reverse, 0⟩ i
      (fun j hj => wireSet_rev_append [g] rev 0 0 j (hj.trans hlt)) (hRev i hlt)
  · have hieq : i = rev.length := by simp at hi; omega
    subst hieq
    have hrev_last : (g :: rev).reverse[rev.length]'(by simp) = g := by
      simp [List.reverse_cons]
    rw [hrev_last]
    exact gate_wf_congr g ⟨rev.reverse, 0⟩ ⟨(g :: rev).reverse, 0⟩ rev.length
      (fun j hj => wireSet_rev_append [g] rev 0 0 j hj) hg

/-- Helper: `List.Forall₂` pointwise equality implies equal `listMax`. -/
private theorem forall₂_listMax {α β : Type*} {g : α → Nat} {h : β → Nat}
    {as : List α} {bs : List β} (hf : List.Forall₂ (fun a b => g a = h b) as bs) :
    listMax (as.map g) = listMax (bs.map h) := by
  induction hf with
  | nil => rfl
  | cons hab _ ih => simp [listMax, hab, ih]

/-- Helper: specification of `BDS22Formula.revCompile` by strong induction on `f.gateCount`. -/
private theorem revCompile_spec {R : Type} [CommSemiring R] {d : Nat} {w : WordSig d} :
    ∀ (n : Nat) (f : BDS22Formula R w), f.gateCount ≤ n → f.WellFormed →
      ∀ rev, RevGatesWF rev →
      let res := BDS22Formula.revCompile rev f
      (∃ extra, res.2 = extra ++ rev) ∧ res.2.length = rev.length + f.gateCount ∧
      rev.length ≤ res.1 ∧ res.1 < res.2.length ∧ RevGatesWF res.2 ∧
      ({ gates := res.2.reverse, out := res.1 } : SetMultilinAlgCircuit R w).wireSet res.1 =
        f.blockSet ∧
      polyAt (evalSetMultilinPrefix res.2) res.1 = f.eval ∧
      natAt (setMultilinProdDepthPrefix res.2) res.1 = f.prodDepth := by
  classical
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
      intro f hgn hwf rev hRev
      have hlist : ∀ (bound : Nat), bound < n →
          ∀ (ls : List (BDS22Formula R w)), BDS22Formula.gateCountList ls ≤ bound →
            (∀ t ∈ ls, t.WellFormed) → ∀ rev0, RevGatesWF rev0 →
            let res := BDS22Formula.revCompileList rev0 ls
            (∃ extra, res.2 = extra ++ rev0) ∧
            res.2.length = rev0.length + BDS22Formula.gateCountList ls ∧
            RevGatesWF res.2 ∧
            List.Forall₂ (fun j t => rev0.length ≤ j ∧ j < res.2.length ∧
              ({ gates := res.2.reverse, out := 0 } : SetMultilinAlgCircuit R w).wireSet j =
                t.blockSet ∧
              polyAt (evalSetMultilinPrefix res.2) j = t.eval ∧
              natAt (setMultilinProdDepthPrefix res.2) j = t.prodDepth) res.1 ls := by
        intro bound hbn ls
        induction ls with
        | nil =>
            intro _ _ rev0 hRev0
            exact ⟨⟨[], rfl⟩, rfl, hRev0, List.Forall₂.nil⟩
        | cons t ts ih_ls =>
            intro hsum hmem rev0 hRev0
            have ht_le : t.gateCount ≤ bound := by
              simp only [BDS22Formula.gateCountList] at hsum; omega
            have hts_le : BDS22Formula.gateCountList ts ≤ bound := by
              simp only [BDS22Formula.gateCountList] at hsum; omega
            obtain ⟨⟨ex1, hex1⟩, hlen1, hge1, hlt1, hRev1, hws1, hev1, hpd1⟩ :=
              ih bound hbn t ht_le (hmem t List.mem_cons_self) rev0 hRev0
            let r1 := BDS22Formula.revCompile rev0 t
            obtain ⟨⟨ex2, hex2⟩, hlen2, hRev2, hfor2⟩ :=
              ih_ls hts_le (fun u hu => hmem u (List.mem_cons_of_mem _ hu)) r1.2 hRev1
            let r2 := BDS22Formula.revCompileList r1.2 ts
            refine ⟨⟨ex2 ++ ex1, ?_⟩, ?_, hRev2, List.Forall₂.cons ?_ ?_⟩
            · dsimp only [BDS22Formula.revCompileList]
              change r2.2 = _; rw [hex2, hex1, List.append_assoc]
            · dsimp only [BDS22Formula.revCompileList, BDS22Formula.gateCountList]
              change r2.2.length = _; rw [hlen2, hlen1]; omega
            · refine ⟨hge1, Nat.lt_of_lt_of_le hlt1 ?_, ?_, ?_, ?_⟩
              · change r1.2.length ≤ r2.2.length
                rw [hlen2]; exact Nat.le_add_right _ _
              · change ({ gates := r2.2.reverse, out := 0 } : SetMultilinAlgCircuit R w).wireSet r1.1 =
                    _
                rw [hex2, wireSet_rev_append ex2 r1.2 0 r1.1 r1.1 hlt1, hws1]
              · change polyAt (evalSetMultilinPrefix r2.2) r1.1 = _
                rw [hex2, polyAt_evalPrefix_append ex2 r1.2 hlt1, hev1]
              · change natAt (setMultilinProdDepthPrefix r2.2) r1.1 = _
                rw [hex2, natAt_depthPrefix_append ex2 r1.2 hlt1, hpd1]
            · exact hfor2.imp fun {j t} hj =>
                ⟨le_trans (by change rev0.length ≤ r1.2.length; exact hge1.trans hlt1.le) hj.1, hj.2⟩
      cases f with
      | const c =>
          refine ⟨⟨[.const c], rfl⟩, rfl, le_rfl, Nat.lt_succ_self _,
            revGatesWF_cons hRev trivial, ?_, ?_, ?_⟩
          · simp [BDS22Formula.revCompile, SetMultilinAlgCircuit.wireSet, List.reverse_cons,
              SetMultilinGate.blockSet, BDS22Formula.blockSet]
          · simp only [BDS22Formula.revCompile, evalSetMultilinPrefix, evalSetMultilinGate,
              BDS22Formula.eval]
            rw [← evalSetMultilinPrefix_length rev, polyAt_append_singleton]
          · simp only [BDS22Formula.revCompile, setMultilinProdDepthPrefix,
              setMultilinGateProdDepth, BDS22Formula.prodDepth]
            rw [← setMultilinProdDepthPrefix_length rev, natAt_append_singleton]
      | var i a =>
          refine ⟨⟨[.var i a], rfl⟩, rfl, le_rfl, Nat.lt_succ_self _,
            revGatesWF_cons hRev trivial, ?_, ?_, ?_⟩
          · simp [BDS22Formula.revCompile, SetMultilinAlgCircuit.wireSet, List.reverse_cons,
              SetMultilinGate.blockSet, BDS22Formula.blockSet]
          · simp only [BDS22Formula.revCompile, evalSetMultilinPrefix, evalSetMultilinGate,
              BDS22Formula.eval]
            rw [← evalSetMultilinPrefix_length rev, polyAt_append_singleton]
          · simp only [BDS22Formula.revCompile, setMultilinProdDepthPrefix,
              setMultilinGateProdDepth, BDS22Formula.prodDepth]
            rw [← setMultilinProdDepthPrefix_length rev, natAt_append_singleton]
      | sum S ts =>
          simp only [BDS22Formula.gateCount] at hgn
          simp only [BDS22Formula.WellFormed] at hwf
          obtain ⟨⟨ex, hex⟩, hlen, hRev1, hfor⟩ :=
            hlist (n - 1) (by omega) ts (by omega) (fun t ht => (hwf t ht).1) rev hRev
          let r1 := BDS22Formula.revCompileList rev ts
          have hg_wf : (SetMultilinGate.sum S r1.1 : SetMultilinGate R w).WellFormed
              ⟨r1.2.reverse, 0⟩ r1.2.length := by
            intro j hj
            obtain ⟨t, ht, hjt⟩ := forall₂_mem_right hfor hj
            exact ⟨hjt.2.1, hjt.2.2.1.trans (hwf t ht).2⟩
          refine ⟨⟨.sum S r1.1 :: ex, by simp [BDS22Formula.revCompile, hex]; rfl⟩,
            by simp [BDS22Formula.revCompile, BDS22Formula.gateCount, hlen]; rfl,
            by simp [BDS22Formula.revCompile, hlen],
            by simp [BDS22Formula.revCompile],
            revGatesWF_cons hRev1 hg_wf, ?_, ?_, ?_⟩
          · simp [BDS22Formula.revCompile, SetMultilinAlgCircuit.wireSet, List.reverse_cons,
              SetMultilinGate.blockSet, BDS22Formula.blockSet]
          · simp only [BDS22Formula.revCompile, evalSetMultilinPrefix]
            rw [← evalSetMultilinPrefix_length r1.2, polyAt_append_singleton, evalSetMultilinGate,
              BDS22Formula.evalSum_eq]
            exact forall₂_map_sum (hfor.imp fun {_ _} h => h.2.2.2.1)
          · simp only [BDS22Formula.revCompile, setMultilinProdDepthPrefix]
            rw [← setMultilinProdDepthPrefix_length r1.2, natAt_append_singleton,
              setMultilinGateProdDepth, BDS22Formula.prodDepth, BDS22Formula.prodDepthList_eq]
            exact forall₂_listMax (hfor.imp fun {_ _} h => h.2.2.2.2)
      | prod S fs =>
          simp only [BDS22Formula.gateCount] at hgn
          simp only [BDS22Formula.WellFormed] at hwf
          obtain ⟨⟨ex, hex⟩, hlen, hRev1, hfor⟩ :=
            hlist (n - 1) (by omega) fs (by omega) (fun f hf => (hwf.1 f hf).1) rev hRev
          let r1 := BDS22Formula.revCompileList rev fs
          have hg_wf : (SetMultilinGate.prod S r1.1 : SetMultilinGate R w).WellFormed
              ⟨r1.2.reverse, 0⟩ r1.2.length := by
            refine ⟨fun j hj => ?_, ?_, ?_⟩
            · obtain ⟨f, hf, hjf⟩ := forall₂_mem_right hfor hj
              exact ⟨hjf.2.1, by rw [hjf.2.2.1]; exact (hwf.1 f hf).2⟩
            · exact forall₂_pairwise (hfor.imp fun {_ _} h => h.2.2.1) hwf.2.1
            · rw [forall₂_foldr_union (hfor.imp fun {_ _} h => h.2.2.1), hwf.2.2]
          refine ⟨⟨.prod S r1.1 :: ex, by simp [BDS22Formula.revCompile, hex]; rfl⟩,
            by simp [BDS22Formula.revCompile, BDS22Formula.gateCount, hlen]; rfl,
            by simp [BDS22Formula.revCompile, hlen],
            by simp [BDS22Formula.revCompile],
            revGatesWF_cons hRev1 hg_wf, ?_, ?_, ?_⟩
          · simp [BDS22Formula.revCompile, SetMultilinAlgCircuit.wireSet, List.reverse_cons,
              SetMultilinGate.blockSet, BDS22Formula.blockSet]
          · simp only [BDS22Formula.revCompile, evalSetMultilinPrefix]
            rw [← evalSetMultilinPrefix_length r1.2, polyAt_append_singleton, evalSetMultilinGate,
              BDS22Formula.evalProd_eq]
            exact forall₂_map_prod (hfor.imp fun {_ _} h => h.2.2.2.1)
          · simp only [BDS22Formula.revCompile, setMultilinProdDepthPrefix]
            rw [← setMultilinProdDepthPrefix_length r1.2, natAt_append_singleton,
              setMultilinGateProdDepth, BDS22Formula.prodDepth, BDS22Formula.prodDepthList_eq]
            congr 1
            exact forall₂_listMax (hfor.imp fun {_ _} h => h.2.2.2.2)

/-- Compiling a well-formed `BDS22Formula` yields a well-formed `SetMultilinAlgCircuit` with
matching size `f.gateCount + 1`, polynomial `f.eval`, product depth `f.prodDepth`, and output
variable-block set `f.blockSet`. -/
theorem bds22Formula_toCircuit_spec {R : Type} [CommSemiring R] {d : Nat} {w : WordSig d}
    (f : BDS22Formula R w) (hf : f.WellFormed) :
    let C := f.toCircuit
    C.WellFormed ∧ C.size = f.gateCount + 1 ∧ C.eval = f.eval ∧
    C.prodDepth = f.prodDepth ∧ C.wireSet C.out = f.blockSet := by
  have hRev0 : RevGatesWF ([] : List (SetMultilinGate R w)) := fun i hi => by simp at hi
  obtain ⟨_, hlen, _, hlt, hRev, hws, hev, hpd⟩ := revCompile_spec f.gateCount f le_rfl hf [] hRev0
  let res := BDS22Formula.revCompile [] f
  refine ⟨⟨fun i hi => ?_, Or.inr (by simpa [BDS22Formula.toCircuit] using hlt)⟩,
    ?_, ?_, ?_, hws⟩
  · have hi' : i < res.2.length := by simpa [BDS22Formula.toCircuit] using hi
    exact gate_wf_congr _ ⟨res.2.reverse, 0⟩ ⟨res.2.reverse, res.1⟩ i (fun _ _ => rfl) (hRev i hi')
  · simp [BDS22Formula.toCircuit, SetMultilinAlgCircuit.size, hlen]
  · simpa [BDS22Formula.toCircuit, SetMultilinAlgCircuit.eval, SetMultilinAlgCircuit.evalWire,
      SetMultilinAlgCircuit.wireVals] using hev
  · simpa [BDS22Formula.toCircuit, SetMultilinAlgCircuit.prodDepth,
      SetMultilinAlgCircuit.wireProdDepth, SetMultilinAlgCircuit.wireProdDepths] using hpd

/-- Helper: `listMax` over a list bounded pointwise by `b` is at most `b`. -/
private theorem listMax_le_of_all {ls : List Nat} {b : Nat} (h : ∀ x ∈ ls, x ≤ b) :
    listMax ls ≤ b := by
  induction ls with
  | nil => simp [listMax]
  | cons x xs ih =>
      simp only [listMax]
      exact max_le (h x List.mem_cons_self) (ih fun y hy => h y (List.mem_cons_of_mem _ hy))

/-- Depth-`≤ 1` formula computing `rankMaxWordPoly F w S vp τ` directly as a sum of monomials. -/
noncomputable def rankMaxBaseFormula (F : Type) [CommSemiring F] {d : Nat} (w : WordSig d)
    (S : Finset (Fin d)) (vp : WordPairing w S) (τ : WordBit w → Bool) : BDS22Formula F w :=
  if S = ∅ then .const 1
  else
    let terms := (Finset.univ : Finset (↥vp.Jplus → Bool)).toList.map fun φ =>
      BDS22Formula.prod S (S.toList.map fun i =>
        BDS22Formula.var i (wordBitsEquiv w i fun j => pairingBitVal vp τ φ ⟨i, j⟩))
    BDS22Formula.sum S terms

/-- Correctness, depth-`≤ 1`, and size bound for `rankMaxBaseFormula`. -/
theorem rankMaxBaseFormula_spec (F : Type) [CommSemiring F] {d : Nat} (w : WordSig d)
    (S : Finset (Fin d)) (vp : WordPairing w S) (τ : WordBit w → Bool) :
    let fml := rankMaxBaseFormula F w S vp τ
    fml.WellFormed ∧ fml.blockSet = S ∧
    fml.eval = rankMaxWordPoly F w S vp τ ∧
    fml.prodDepth ≤ 1 ∧
    fml.gateCount + 1 ≤ max 1 S.card * 2 ^ (vp.Jplus.card + 2) := by
  classical
  by_cases hS : S = ∅
  · subst hS
    have hrk : rankMaxWordPoly F w ∅ vp τ = 1 := by
      have hvp0 : vp.Jplus = ∅ := by
        ext x
        simp only [Finset.notMem_empty, iff_false]
        intro hx
        have := Finset.mem_filter.mp ((mem_posBitSet w ∅ x).mp (vp.hJplus_sub hx))
        simp at this
      unfold rankMaxWordPoly bitAssignMono
      have huniq : Unique (↥vp.Jplus → Bool) :=
        { default := fun ⟨x, hx⟩ => False.elim (by rw [hvp0] at hx; simp at hx)
          uniq := fun f => funext fun ⟨x, hx⟩ => False.elim (by rw [hvp0] at hx; simp at hx) }
      simp
    refine ⟨by simp [rankMaxBaseFormula, BDS22Formula.WellFormed], rfl,
      by simp [rankMaxBaseFormula, hrk, BDS22Formula.eval, map_one],
      by simp [rankMaxBaseFormula, BDS22Formula.prodDepth], ?_⟩
    simp only [rankMaxBaseFormula, ↓reduceIte, BDS22Formula.gateCount, Finset.card_empty]
    have : 4 ≤ 2 ^ (vp.Jplus.card + 2) := by
      calc 4 = 2 ^ 2 := by norm_num
        _ ≤ 2 ^ (vp.Jplus.card + 2) := Nat.pow_le_pow_right (by omega) (by omega)
    have hm : max 1 0 = 1 := by decide
    rw [hm, one_mul]; omega
  · have hSne : S.Nonempty := Finset.nonempty_iff_ne_empty.mpr hS
    have hmax : max 1 S.card = S.card := Nat.max_eq_right hSne.card_pos
    have hnodup : S.toList.Pairwise (fun a b => a ≠ b) := S.nodup_toList
    have hvar_eval : ∀ (φ : ↥vp.Jplus → Bool),
        ((S.toList.map fun i => BDS22Formula.var i
          (wordBitsEquiv w i fun j => pairingBitVal vp τ φ ⟨i, j⟩)).map
          (BDS22Formula.eval (R := F))).prod =
        bitAssignMono F w S (pairingBitVal vp τ φ) := by
      intro φ
      rw [List.map_map]
      exact finset_prod_toList S fun i =>
        MvPolynomial.X (⟨i, wordBitsEquiv w i fun j => pairingBitVal vp τ φ ⟨i, j⟩⟩ : WordVar w)
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · simp only [rankMaxBaseFormula, hS, ↓reduceIte, BDS22Formula.WellFormed]
      intro t ht
      rcases List.mem_map.mp ht with ⟨φ, _, rfl⟩
      simp only [BDS22Formula.WellFormed]
      refine ⟨⟨?_, ?_, ?_⟩, rfl⟩
      · intro f hf; rcases List.mem_map.mp hf with ⟨i, _, rfl⟩
        exact ⟨by simp [BDS22Formula.WellFormed], by simp [BDS22Formula.blockSet]⟩
      · refine List.pairwise_map.mpr ?_
        exact hnodup.imp fun {a b} hab => by simp [BDS22Formula.blockSet, hab]
      · have hfold_eq : ∀ (l : List (Fin d)) (g : Fin d → BDS22Formula F w),
            (∀ i, (g i).blockSet = {i}) →
            (l.map g).foldr (fun f acc => f.blockSet ∪ acc) ∅ = l.toFinset := by
          intro l g hg; induction l with
          | nil => simp
          | cons a l ih =>
              simp only [List.map_cons, List.foldr_cons, hg a, ih, List.toFinset_cons]
              rw [Finset.singleton_union]
        rw [hfold_eq _ _ (fun _ => rfl)]
        exact Finset.ext fun x => by simp
    · simp [rankMaxBaseFormula, hS, BDS22Formula.blockSet]
    · simp only [rankMaxBaseFormula, hS, ↓reduceIte, BDS22Formula.evalSum_eq, List.map_map]
      have heval_fn : (fun φ => (BDS22Formula.prod S (S.toList.map fun i =>
          BDS22Formula.var (R := F) i (wordBitsEquiv w i fun j =>
            pairingBitVal vp τ φ ⟨i, j⟩))).eval) =
          (fun φ => bitAssignMono F w S (pairingBitVal vp τ φ)) := by
        funext φ
        rw [BDS22Formula.evalProd_eq, hvar_eval φ]
      simp only [Function.comp_def, heval_fn]
      exact finset_sum_toList _ _
    · simp only [rankMaxBaseFormula, hS, ↓reduceIte, BDS22Formula.prodDepth,
        BDS22Formula.prodDepthList_eq]
      refine listMax_le_of_all fun d' hd' => ?_
      rcases List.mem_map.mp hd' with ⟨t, ht, rfl⟩
      rcases List.mem_map.mp ht with ⟨φ, _, rfl⟩
      simp only [BDS22Formula.prodDepth, BDS22Formula.prodDepthList_eq]
      have h0 : listMax ((S.toList.map fun i => BDS22Formula.var (R := F) i
          (wordBitsEquiv w i fun j => pairingBitVal vp τ φ ⟨i, j⟩)).map
          BDS22Formula.prodDepth) ≤ 0 := by
        refine listMax_le_of_all fun z hz => ?_
        rcases List.mem_map.mp hz with ⟨v, hv, rfl⟩
        rcases List.mem_map.mp hv with ⟨i, _, rfl⟩
        simp [BDS22Formula.prodDepth]
      omega
    · simp only [rankMaxBaseFormula, hS, ↓reduceIte, BDS22Formula.gateCount,
        BDS22Formula.gateCountList_eq, List.map_map]
      have hterm_gc : ∀ φ, (BDS22Formula.prod S (S.toList.map fun i =>
          BDS22Formula.var (R := F) i (wordBitsEquiv w i fun j =>
            pairingBitVal vp τ φ ⟨i, j⟩))).gateCount = S.card + 1 := by
        intro φ
        simp only [BDS22Formula.gateCount, BDS22Formula.gateCountList_eq, List.map_map]
        have hsum1 : (S.toList.map fun i =>
            (BDS22Formula.var (R := F) i (wordBitsEquiv w i fun j =>
              pairingBitVal vp τ φ ⟨i, j⟩)).gateCount).sum = S.card := by
          simp [BDS22Formula.gateCount, Finset.length_toList]
        simp only [Function.comp_def]
        rw [hsum1]
      have hnum_terms : (Finset.univ : Finset (↥vp.Jplus → Bool)).toList.length = 2 ^ vp.Jplus.card := by
        rw [Finset.length_toList, Finset.card_univ, Fintype.card_fun, Fintype.card_bool,
          Fintype.card_coe]
      have htot_sum : ((Finset.univ : Finset (↥vp.Jplus → Bool)).toList.map fun φ =>
          (BDS22Formula.prod S (S.toList.map fun i => BDS22Formula.var (R := F) i
            (wordBitsEquiv w i fun j => pairingBitVal vp τ φ ⟨i, j⟩))).gateCount).sum =
          2 ^ vp.Jplus.card * (S.card + 1) := by
        have heq : ((Finset.univ : Finset (↥vp.Jplus → Bool)).toList.map fun φ =>
            (BDS22Formula.prod S (S.toList.map fun i => BDS22Formula.var (R := F) i
              (wordBitsEquiv w i fun j => pairingBitVal vp τ φ ⟨i, j⟩))).gateCount) =
            List.replicate (2 ^ vp.Jplus.card) (S.card + 1) := by
          refine List.ext_getElem (by simp [hnum_terms]) fun k hk1 _ => ?_
          simp [hterm_gc]
        rw [heq, List.sum_replicate, smul_eq_mul]
      simp only [Function.comp_def]
      rw [htot_sum, hmax]
      have h1 : S.card + 1 ≤ 2 * S.card := by omega
      have h2 : 2 ≤ 2 * S.card := by omega
      calc 2 ^ vp.Jplus.card * (S.card + 1) + 1 + 1
          ≤ 2 ^ vp.Jplus.card * (2 * S.card) + 2 * S.card := by
            have hmul := Nat.mul_le_mul_left (2 ^ vp.Jplus.card) h1
            omega
        _ = (2 * 2 ^ vp.Jplus.card + 2) * S.card := by ring
        _ ≤ (4 * 2 ^ vp.Jplus.card) * S.card := by
            have : 1 ≤ 2 ^ vp.Jplus.card := Nat.one_le_pow _ _ (by omega)
            gcongr; omega
        _ = S.card * 2 ^ (vp.Jplus.card + 2) := by rw [pow_add]; norm_num; ring

/-- Disjointness and fold identity when splitting `parts` into P-heavy and N-heavy lists. -/
private theorem split_parts_fold {α : Type*} {d : Nat} (proj : α → Finset (Fin d))
    (pred : α → Bool) :
    ∀ (ls : List α),
      ls.Pairwise (fun a b => Disjoint (proj a) (proj b)) →
      let pL := ls.filter pred
      let nL := ls.filter (fun x => !pred x)
      let S1 := pL.foldr (fun x acc => proj x ∪ acc) ∅
      let S2 := nL.foldr (fun x acc => proj x ∪ acc) ∅
      Disjoint S1 S2 ∧ S1 ∪ S2 = ls.foldr (fun x acc => proj x ∪ acc) ∅ ∧
      (∀ x ∈ pL, ∀ y ∈ nL, Disjoint (proj x) (proj y))
  | [], _ => ⟨by simp, by simp, fun _ h => by simp at h⟩
  | a :: as, hpw => by
      rcases List.pairwise_cons.mp hpw with ⟨ha, hpw_as⟩
      have ih := split_parts_fold proj pred as hpw_as
      have hdisj_all : ∀ ls' : List α, (∀ x ∈ ls', x ∈ as) →
          Disjoint (proj a) (ls'.foldr (fun x acc => proj x ∪ acc) ∅) := fun ls' hsub =>
        disjoint_foldr_proj proj (proj a) ls' fun x hx => ha x (hsub x hx)
      by_cases hp : pred a = true
      · dsimp only
        rw [List.filter_cons_of_pos (p := pred) hp,
          List.filter_cons_of_neg (p := fun x => !pred x) (by simp [hp])]
        simp only [List.foldr_cons]
        refine ⟨Finset.disjoint_union_left.mpr ⟨hdisj_all _ (fun _ h => (List.mem_filter.mp h).1),
          ih.1⟩, ?_, fun x hx y hy => ?_⟩
        · rw [Finset.union_assoc, ih.2.1]
        · rcases List.mem_cons.mp hx with rfl | hx'
          · exact ha y (List.mem_filter.mp hy).1
          · exact ih.2.2 x hx' y hy
      · have hpf : pred a = false := Bool.eq_false_iff.mpr hp
        dsimp only
        rw [List.filter_cons_of_neg (p := pred) hp,
          List.filter_cons_of_pos (p := fun x => !pred x) (by simp [hpf])]
        simp only [List.foldr_cons]
        refine ⟨Finset.disjoint_union_right.mpr ⟨(hdisj_all _ (fun _ h => (List.mem_filter.mp h).1)).symm,
          ih.1⟩, ?_, fun x hx y hy => ?_⟩
        · rw [Finset.union_left_comm, ih.2.1]
        · rcases List.mem_cons.mp hy with rfl | hy'
          · exact (ha x (List.mem_filter.mp hx).1).symm
          · exact ih.2.2 x hx y hy'

/-- Disjoint formula component ready for `(P2)` + `(P3)` depth-`+1` combination. -/
private structure BDS22Part (F : Type) [CommSemiring F] {d : Nat} (w : WordSig d) where
  S : Finset (Fin d)
  vp : WordPairing w S
  fmlOf : (WordBit w → Bool) → BDS22Formula F w
  hne : S.Nonempty
  hwf : ∀ τ, (fmlOf τ).WellFormed
  hbs : ∀ τ, (fmlOf τ).blockSet = S
  heval : ∀ τ, (fmlOf τ).eval = rankMaxWordPoly F w S vp τ

/-- Helper: build `List (PHeavyPiece w)` recursively from a P-heavy filtered `BDS22Part` list. -/
private def toPHeavyPieces {F : Type} [CommSemiring F] {d : Nat} {w : WordSig d} :
    ∀ (ls : List (BDS22Part F w)),
      (∀ p ∈ ls, negWeight w p.S ≤ posWeight w p.S) → List (PHeavyPiece w)
  | [], _ => []
  | p :: ps, h =>
      ⟨p.S, p.vp, wordPairingIsPHeavy_of_le p.vp (h p List.mem_cons_self)⟩ ::
        toPHeavyPieces ps fun q hq => h q (List.mem_cons_of_mem _ hq)

/-- Helper: structural properties of `toPHeavyPieces`. -/
private theorem toPHeavyPieces_props (F : Type) [CommSemiring F] {d : Nat} {w : WordSig d} :
    ∀ (ls : List (BDS22Part F w)) (h : ∀ p ∈ ls, negWeight w p.S ≤ posWeight w p.S),
      (toPHeavyPieces ls h).foldr (fun a acc => a.S ∪ acc) ∅ =
        ls.foldr (fun p acc => p.S ∪ acc) ∅ ∧
      (ls.Pairwise (fun a b => Disjoint a.S b.S) →
        (toPHeavyPieces ls h).Pairwise (fun a b => Disjoint a.S b.S)) ∧
      (∀ τ, ((toPHeavyPieces ls h).map fun a => rankMaxWordPoly F w a.S a.vp τ).prod =
        (ls.map fun p => (p.fmlOf τ).eval).prod)
  | [], _ => ⟨rfl, fun _ => List.Pairwise.nil, fun _ => rfl⟩
  | p :: ps, h => by
      have ih := toPHeavyPieces_props F ps fun q hq => h q (List.mem_cons_of_mem _ hq)
      refine ⟨?_, ?_, fun τ => ?_⟩
      · simp only [toPHeavyPieces, List.foldr_cons, ih.1]
      · intro hpw
        rcases List.pairwise_cons.mp hpw with ⟨hp, hps⟩
        refine List.pairwise_cons.mpr ⟨fun a ha => ?_, ih.2.1 hps⟩
        have hmem_map : ∀ (xs : List (BDS22Part F w))
            (hx : ∀ q ∈ xs, negWeight w q.S ≤ posWeight w q.S)
            {a : PHeavyPiece w}, a ∈ toPHeavyPieces xs hx → ∃ q ∈ xs, a.S = q.S := by
          intro xs hx a ha
          induction xs with
          | nil => simp [toPHeavyPieces] at ha
          | cons y ys ihy =>
              simp only [toPHeavyPieces, List.mem_cons] at ha
              rcases ha with rfl | ha'
              · exact ⟨y, List.mem_cons_self, rfl⟩
              · obtain ⟨q, hq, heq⟩ := ihy _ ha'
                exact ⟨q, List.mem_cons_of_mem _ hq, heq⟩
        obtain ⟨q, hq, hS⟩ := hmem_map ps _ ha
        rw [hS]; exact hp q hq
      · simp only [toPHeavyPieces, List.map_cons, List.prod_cons, p.heval τ, ih.2.2 τ]

/-- Helper: build `List (NHeavyPiece w)` recursively from an N-heavy filtered `BDS22Part` list. -/
private def toNHeavyPieces {F : Type} [CommSemiring F] {d : Nat} {w : WordSig d} :
    ∀ (ls : List (BDS22Part F w)),
      (∀ p ∈ ls, posWeight w p.S ≤ negWeight w p.S) → List (NHeavyPiece w)
  | [], _ => []
  | p :: ps, h =>
      ⟨p.S, p.vp, wordPairingIsNHeavy_of_le p.vp (h p List.mem_cons_self)⟩ ::
        toNHeavyPieces ps fun q hq => h q (List.mem_cons_of_mem _ hq)

/-- Helper: structural properties of `toNHeavyPieces`. -/
private theorem toNHeavyPieces_props (F : Type) [CommSemiring F] {d : Nat} {w : WordSig d} :
    ∀ (ls : List (BDS22Part F w)) (h : ∀ p ∈ ls, posWeight w p.S ≤ negWeight w p.S),
      (toNHeavyPieces ls h).foldr (fun a acc => a.S ∪ acc) ∅ =
        ls.foldr (fun p acc => p.S ∪ acc) ∅ ∧
      (ls.Pairwise (fun a b => Disjoint a.S b.S) →
        (toNHeavyPieces ls h).Pairwise (fun a b => Disjoint a.S b.S)) ∧
      (∀ τ, ((toNHeavyPieces ls h).map fun a => rankMaxWordPoly F w a.S a.vp τ).prod =
        (ls.map fun p => (p.fmlOf τ).eval).prod)
  | [], _ => ⟨rfl, fun _ => List.Pairwise.nil, fun _ => rfl⟩
  | p :: ps, h => by
      have ih := toNHeavyPieces_props F ps fun q hq => h q (List.mem_cons_of_mem _ hq)
      refine ⟨?_, ?_, fun τ => ?_⟩
      · simp only [toNHeavyPieces, List.foldr_cons, ih.1]
      · intro hpw
        rcases List.pairwise_cons.mp hpw with ⟨hp, hps⟩
        refine List.pairwise_cons.mpr ⟨fun a ha => ?_, ih.2.1 hps⟩
        have hmem_map : ∀ (xs : List (BDS22Part F w))
            (hx : ∀ q ∈ xs, posWeight w q.S ≤ negWeight w q.S)
            {a : NHeavyPiece w}, a ∈ toNHeavyPieces xs hx → ∃ q ∈ xs, a.S = q.S := by
          intro xs hx a ha
          induction xs with
          | nil => simp [toNHeavyPieces] at ha
          | cons y ys ihy =>
              simp only [toNHeavyPieces, List.mem_cons] at ha
              rcases ha with rfl | ha'
              · exact ⟨y, List.mem_cons_self, rfl⟩
              · obtain ⟨q, hq, heq⟩ := ihy _ ha'
                exact ⟨q, List.mem_cons_of_mem _ hq, heq⟩
        obtain ⟨q, hq, hS⟩ := hmem_map ps _ ha
        rw [hS]; exact hp q hq
      · simp only [toNHeavyPieces, List.map_cons, List.prod_cons, p.heval τ, ih.2.2 τ]

/-- Helper: absolute signed weight of a folded union is at most the sum of piece weights. -/
private theorem abs_signedWeight_foldr_le {d : Nat} (w : WordSig d) :
    ∀ (ls : List (Finset (Fin d))),
      ls.Pairwise Disjoint →
      (signedWeight w (ls.foldr (fun T acc => T ∪ acc) ∅)).natAbs ≤
        (ls.map (fun T => (signedWeight w T).natAbs)).sum
  | [], _ => by simp [signedWeight]
  | T :: ts, hpw => by
      rcases List.pairwise_cons.mp hpw with ⟨hT, hpw_ts⟩
      have hdisj := disjoint_foldr_proj (fun U : Finset (Fin d) => U) T ts hT
      have hsw := signedWeight_union w hdisj
      have ih := abs_signedWeight_foldr_le w ts hpw_ts
      simp only [List.foldr_cons, List.map_cons, List.sum_cons]
      change (signedWeight w (T ∪ List.foldr (fun U acc => U ∪ acc) ∅ ts)).natAbs ≤ _
      rw [hsw]
      exact (Int.natAbs_add_le _ _).trans (Nat.add_le_add_left ih _)

/-- Helper: bound `signedWeight` of filtered `BDS22Part` union by `hwsum`. -/
private theorem abs_signedWeight_partList_le {F : Type} [CommSemiring F] {d : Nat}
    {w : WordSig d} {ls : List (BDS22Part F w)}
    (hpw : ls.Pairwise (fun a b => Disjoint a.S b.S)) :
    (signedWeight w (ls.foldr (fun p acc => p.S ∪ acc) ∅)).natAbs ≤
      (ls.map fun p => (signedWeight w p.S).natAbs).sum := by
  have hle := abs_signedWeight_foldr_le w (ls.map BDS22Part.S)
    (List.pairwise_map.mpr hpw)
  have hfold : (ls.map BDS22Part.S).foldr (fun T acc => T ∪ acc) ∅ =
      ls.foldr (fun p acc => p.S ∪ acc) ∅ := by
    clear hpw hle
    induction ls with
    | nil => rfl
    | cons a as ih => simp only [List.map_cons, List.foldr_cons]; rw [ih]
  rw [hfold, List.map_map] at hle
  exact hle

/-- Helper: sum of `BDS22Formula.gateCount` bounded when `g.gateCount + 1 ≤ M` (`1 ≤ M`). -/
private theorem gateCountList_le_length_mul {R : Type} {d : Nat} {w : WordSig d} {M : Nat}
    (hM : 1 ≤ M) :
    ∀ (fs : List (BDS22Formula R w)),
      (∀ f ∈ fs, f.gateCount + 1 ≤ M) →
      BDS22Formula.gateCountList fs ≤ fs.length * (M - 1)
  | [], _ => by simp [BDS22Formula.gateCountList]
  | f :: fs, hf => by
      have ih := gateCountList_le_length_mul hM fs fun g hg => hf g (List.mem_cons_of_mem _ hg)
      have hf0 := hf f List.mem_cons_self
      simp only [BDS22Formula.gateCountList, List.length_cons, Nat.add_mul, one_mul]
      omega

/-- Unified depth-`+1` combination helper via `(P2)` and `(P3)`: given pairwise-disjoint nonempty
formula pieces partitioning `S` (`S.Nonempty`), each of product depth `≤ δsub` and size `≤ M`, with
weight sum `≤ W`, constructs `vp : WordPairing w S` and `fmlOf` of product depth `≤ δsub + 1` and
`gateCount + 1 ≤ S.card * 2 ^ (2 * W + 2) * M`. -/
private theorem combinePartsToDepth (F : Type) [CommSemiring F] {d : Nat} (w : WordSig d)
    (S : Finset (Fin d)) (hSne : S.Nonempty) (parts : List (BDS22Part F w))
    (hpw : parts.Pairwise (fun a b => Disjoint a.S b.S))
    (hfold : parts.foldr (fun a acc => a.S ∪ acc) ∅ = S)
    (δsub M W : Nat) (hM : 1 ≤ M)
    (hpd : ∀ p ∈ parts, ∀ τ, (p.fmlOf τ).prodDepth ≤ δsub)
    (hsz : ∀ p ∈ parts, ∀ τ, (p.fmlOf τ).gateCount + 1 ≤ M)
    (hwsum : (parts.map (fun p => (signedWeight w p.S).natAbs)).sum ≤ W) :
    ∃ (vp : WordPairing w S) (fmlOf : (WordBit w → Bool) → BDS22Formula F w),
      ∀ τ, (fmlOf τ).WellFormed ∧ (fmlOf τ).blockSet = S ∧
        (fmlOf τ).eval = rankMaxWordPoly F w S vp τ ∧
        (fmlOf τ).prodDepth ≤ δsub + 1 ∧
        (fmlOf τ).gateCount + 1 ≤ S.card * 2 ^ (2 * W + 2) * M := by
  classical
  let pred : BDS22Part F w → Bool := fun p => decide (negWeight w p.S ≤ posWeight w p.S)
  let pL := parts.filter pred
  let nL := parts.filter (fun p => !pred p)
  have hsp := split_parts_fold (fun p : BDS22Part F w => p.S) pred parts hpw
  let S' := pL.foldr (fun p acc => p.S ∪ acc) ∅
  let S'' := nL.foldr (fun p acc => p.S ∪ acc) ∅
  have hdisj12 : Disjoint S' S'' := hsp.1
  have hS12 : S' ∪ S'' = S := hsp.2.1.trans hfold
  have hpL_ok : ∀ p ∈ pL, negWeight w p.S ≤ posWeight w p.S := by
    intro p hp; simpa [pL, pred] using (List.mem_filter.mp hp).2
  have hnL_ok : ∀ p ∈ nL, posWeight w p.S ≤ negWeight w p.S := by
    intro p hp
    have hnp := (List.mem_filter.mp hp).2
    simp only [pred, Bool.not_eq_true', decide_eq_false_iff_not, not_le] at hnp
    exact hnp.le
  have hpw_pL : pL.Pairwise (fun a b => Disjoint a.S b.S) := pairwise_filter pred hpw
  have hpw_nL : nL.Pairwise (fun a b => Disjoint a.S b.S) := pairwise_filter (fun p => !pred p) hpw
  let pPieces := toPHeavyPieces pL hpL_ok
  let nPieces := toNHeavyPieces nL hnL_ok
  have hpProps := toPHeavyPieces_props F pL hpL_ok
  have hnProps := toNHeavyPieces_props F nL hnL_ok
  obtain ⟨vp'_raw, hvp'_P, hprod'_raw⟩ := bds22_p2_list_PHeavy F pPieces (hpProps.2.1 hpw_pL)
  obtain ⟨vp''_raw, hvp''_N, hprod''_raw⟩ := bds22_p2_list_NHeavy F nPieces (hnProps.2.1 hpw_nL)
  have hS'_eq : pPieces.foldr (fun a acc => a.S ∪ acc) ∅ = S' := hpProps.1
  have hS''_eq : nPieces.foldr (fun a acc => a.S ∪ acc) ∅ = S'' := hnProps.1
  let vp' : WordPairing w S' := castWordPairing hS'_eq vp'_raw
  let vp'' : WordPairing w S'' := castWordPairing hS''_eq vp''_raw
  have hvp' : WordPairingIsPHeavy vp' := by
    have : ∀ (A B : Finset (Fin d)) (h : A = B) (vp : WordPairing w A),
        WordPairingIsPHeavy vp → WordPairingIsPHeavy (castWordPairing h vp) :=
      fun A B h vp hv => by subst h; exact hv
    exact this _ S' hS'_eq vp'_raw hvp'_P
  have hvp'' : WordPairingIsNHeavy vp'' := by
    have : ∀ (A B : Finset (Fin d)) (h : A = B) (vp : WordPairing w A),
        WordPairingIsNHeavy vp → WordPairingIsNHeavy (castWordPairing h vp) :=
      fun A B h vp hv => by subst h; exact hv
    exact this _ S'' hS''_eq vp''_raw hvp''_N
  have hprod' : ∀ τ, rankMaxWordPoly F w S' vp' τ = (pL.map fun p => (p.fmlOf τ).eval).prod := by
    intro τ
    rw [rankMaxWordPoly_castSet F w hS'_eq vp'_raw τ, hprod'_raw τ, hpProps.2.2 τ]
  have hprod'' : ∀ τ, rankMaxWordPoly F w S'' vp'' τ = (nL.map fun p => (p.fmlOf τ).eval).prod := by
    intro τ
    rw [rankMaxWordPoly_castSet F w hS''_eq vp''_raw τ, hprod''_raw τ, hnProps.2.2 τ]
  have hwS' : (signedWeight w S').natAbs ≤ W :=
    (abs_signedWeight_partList_le hpw_pL).trans ((list_filter_map_sum_le pred _ parts).trans hwsum)
  have hwS'' : (signedWeight w S'').natAbs ≤ W :=
    (abs_signedWeight_partList_le hpw_nL).trans
      ((list_filter_map_sum_le (fun p => !pred p) _ parts).trans hwsum)
  have hjoin : ∃ (vp : WordPairing w S) (J3 : Finset (WordBit w))
      (ext : (WordBit w → Bool) → (↥J3 → Bool) → (WordBit w → Bool)),
      J3.card ≤ 2 * W ∧
      ∀ τ, rankMaxWordPoly F w S vp τ =
        ∑ ψ : (↥J3 → Bool),
          rankMaxWordPoly F w S' vp' (ext τ ψ) * rankMaxWordPoly F w S'' vp'' (ext τ ψ) := by
    by_cases hbal : negWeight w (S' ∪ S'') ≤ posWeight w (S' ∪ S'')
    · obtain ⟨vp0, J3, ext, hJ3c, heq⟩ :=
        bds22_p3_cross_PHeavy F hdisj12 vp' hvp' vp'' hvp'' hbal
      refine ⟨castWordPairing hS12 vp0, J3, ext, by omega, fun τ => ?_⟩
      rw [rankMaxWordPoly_castSet F w hS12 vp0 τ, heq τ]
    · have hbalN : posWeight w (S' ∪ S'') ≤ negWeight w (S' ∪ S'') := Nat.le_of_not_ge hbal
      obtain ⟨vp0, J3, ext, hJ3c, heq⟩ :=
        bds22_p3_cross_NHeavy F hdisj12 vp' hvp' vp'' hvp'' hbalN
      refine ⟨castWordPairing hS12 vp0, J3, ext, by omega, fun τ => ?_⟩
      rw [rankMaxWordPoly_castSet F w hS12 vp0 τ, heq τ]
  obtain ⟨vp, J3, ext, hJ3_le, hsplit_eq⟩ := hjoin
  let allParts := pL ++ nL
  have hall_mem : ∀ p ∈ allParts, p ∈ parts := by
    intro p hp
    rcases List.mem_append.mp hp with hp1 | hp2
    · exact (List.mem_filter.mp hp1).1
    · exact (List.mem_filter.mp hp2).1
  have hall_pw : allParts.Pairwise (fun a b => Disjoint a.S b.S) :=
    List.pairwise_append.mpr ⟨hpw_pL, hpw_nL, hsp.2.2⟩
  have hall_fold : allParts.foldr (fun p acc => p.S ∪ acc) ∅ = S := by
    have hfold_init : ∀ (xs : List (BDS22Part F w)) (U : Finset (Fin d)),
        xs.foldr (fun p acc => p.S ∪ acc) U = xs.foldr (fun p acc => p.S ∪ acc) ∅ ∪ U := by
      intro xs U; induction xs with
      | nil => simp
      | cons x xs ih => simp only [List.foldr_cons, ih, Finset.union_assoc]
    dsimp only [allParts]
    rw [List.foldr_append, hfold_init]
    exact hS12
  have hall_len : allParts.length ≤ S.card := by
    have hmap_len : (allParts.map BDS22Part.S).length = allParts.length := List.length_map _
    rw [← hmap_len]
    refine list_disjoint_length_le_card (allParts.map BDS22Part.S) S ?_
      (List.pairwise_map.mpr hall_pw)
    intro T hT
    rcases List.mem_map.mp hT with ⟨p, hp, rfl⟩
    refine ⟨p.hne, ?_⟩
    have hmap_fold : (allParts.map BDS22Part.S).foldr (· ∪ ·) ∅ = S := by
      rw [← hall_fold]
      clear hT hp hall_pw hall_mem hsp hpw hfold hSne p hS12 hall_fold
      induction allParts with
      | nil => rfl
      | cons a as ih => simp only [List.map_cons, List.foldr_cons]; rw [ih]
    rw [← hmap_fold]
    exact subset_foldr_of_mem (List.mem_map.mpr ⟨p, hp, rfl⟩)
  let fmlOf : (WordBit w → Bool) → BDS22Formula F w := fun τ =>
    BDS22Formula.sum S ((Finset.univ : Finset (↥J3 → Bool)).toList.map fun ψ =>
      BDS22Formula.prod S (allParts.map fun p => p.fmlOf (ext τ ψ)))
  refine ⟨vp, fmlOf, fun τ => ⟨?_, rfl, ?_, ?_, ?_⟩⟩
  · simp only [fmlOf, BDS22Formula.WellFormed]
    intro t ht
    rcases List.mem_map.mp ht with ⟨ψ, _, rfl⟩
    simp only [BDS22Formula.WellFormed]
    refine ⟨⟨?_, ?_, ?_⟩, rfl⟩
    · intro f hf
      rcases List.mem_map.mp hf with ⟨p, hp, rfl⟩
      refine ⟨p.hwf _, ?_⟩
      rw [p.hbs _]; exact p.hne
    · refine List.pairwise_map.mpr ?_
      exact hall_pw.imp fun {a b} hab => by rw [a.hbs _, b.hbs _]; exact hab
    · have hfold_eq : ∀ (xs : List (BDS22Part F w)),
          (xs.map fun p => p.fmlOf (ext τ ψ)).foldr (fun f acc => f.blockSet ∪ acc) ∅ =
            xs.foldr (fun p acc => p.S ∪ acc) ∅ := by
        intro xs; induction xs with
        | nil => rfl
        | cons x xs ih => simp only [List.map_cons, List.foldr_cons, x.hbs _, ih]
      rw [hfold_eq allParts, hall_fold]
  · simp only [fmlOf, BDS22Formula.evalSum_eq, List.map_map]
    have hterm : ∀ ψ : (↥J3 → Bool),
        (BDS22Formula.prod S (allParts.map fun p => p.fmlOf (ext τ ψ))).eval =
          rankMaxWordPoly F w S' vp' (ext τ ψ) * rankMaxWordPoly F w S'' vp'' (ext τ ψ) := by
      intro ψ
      rw [BDS22Formula.evalProd_eq, List.map_map]
      simp only [Function.comp_def]
      have hmap_ap : (allParts.map fun x => (x.fmlOf (ext τ ψ)).eval) =
          (pL.map fun x => (x.fmlOf (ext τ ψ)).eval) ++
          (nL.map fun x => (x.fmlOf (ext τ ψ)).eval) := by
        dsimp only [allParts]; rw [List.map_append]
      rw [hmap_ap, List.prod_append, hprod', hprod'']
    simp only [Function.comp_def, hterm]
    rw [finset_sum_toList, hsplit_eq τ]
  · simp only [fmlOf, BDS22Formula.prodDepth, BDS22Formula.prodDepthList_eq]
    refine listMax_le_of_all fun d' hd' => ?_
    rcases List.mem_map.mp hd' with ⟨t, ht, rfl⟩
    rcases List.mem_map.mp ht with ⟨ψ, _, rfl⟩
    simp only [BDS22Formula.prodDepth, BDS22Formula.prodDepthList_eq]
    have hinner : listMax ((allParts.map fun p => p.fmlOf (ext τ ψ)).map BDS22Formula.prodDepth) ≤
        δsub := by
      refine listMax_le_of_all fun d'' hd'' => ?_
      rcases List.mem_map.mp hd'' with ⟨f, hf, rfl⟩
      rcases List.mem_map.mp hf with ⟨p, hp, rfl⟩
      exact hpd p (hall_mem p hp) _
    omega
  · simp only [fmlOf, BDS22Formula.gateCount, BDS22Formula.gateCountList_eq, List.map_map]
    have hterm_le : ∀ ψ : (↥J3 → Bool),
        (BDS22Formula.prod S (allParts.map fun p => p.fmlOf (ext τ ψ))).gateCount ≤
          S.card * M := by
      intro ψ
      simp only [BDS22Formula.gateCount]
      have hsub_sum : BDS22Formula.gateCountList (allParts.map fun p => p.fmlOf (ext τ ψ)) ≤
          (allParts.map fun p => p.fmlOf (ext τ ψ)).length * (M - 1) :=
        gateCountList_le_length_mul hM _ fun f hf => by
          rcases List.mem_map.mp hf with ⟨p, hp, rfl⟩
          exact hsz p (hall_mem p hp) _
      rw [List.length_map] at hsub_sum
      have hcard_pos : 1 ≤ S.card := hSne.card_pos
      calc BDS22Formula.gateCountList (allParts.map fun p => p.fmlOf (ext τ ψ)) + 1
          ≤ allParts.length * (M - 1) + 1 := by omega
        _ ≤ S.card * (M - 1) + S.card := Nat.add_le_add (Nat.mul_le_mul_right _ hall_len) hcard_pos
        _ = S.card * (M - 1 + 1) := by ring
        _ = S.card * M := by rw [Nat.sub_add_cancel hM]
    let numT := (Finset.univ : Finset (↥J3 → Bool)).toList.length
    have hnum_T : numT = 2 ^ J3.card := by
      dsimp only [numT]
      rw [Finset.length_toList, Finset.card_univ, Fintype.card_fun, Fintype.card_bool,
        Fintype.card_coe]
    have hsum_le : ((Finset.univ : Finset (↥J3 → Bool)).toList.map fun ψ =>
        (BDS22Formula.prod S (allParts.map fun p => p.fmlOf (ext τ ψ))).gateCount).sum ≤
        numT * (S.card * M) := by
      have heq_const : numT * (S.card * M) =
          ((Finset.univ : Finset (↥J3 → Bool)).toList.map fun _ => S.card * M).sum := by
        simp [numT, List.sum_replicate, smul_eq_mul]
      rw [heq_const]
      exact List.sum_le_sum fun ψ _ => hterm_le ψ
    have hpowJ : 2 ^ J3.card ≤ 2 ^ (2 * W) := Nat.pow_le_pow_right (by omega) hJ3_le
    have hpow2 : 1 ≤ 2 ^ (2 * W) := Nat.one_le_pow _ _ (by omega)
    have hcard_pos : 1 ≤ S.card := hSne.card_pos
    have hSM_pos : 1 ≤ S.card * M := Nat.mul_pos hcard_pos hM
    have h2_le : 2 ≤ 2 * (2 ^ (2 * W) * (S.card * M)) := by
      have : 1 ≤ 2 ^ (2 * W) * (S.card * M) := Nat.mul_pos hpow2 hSM_pos
      omega
    calc ((Finset.univ : Finset (↥J3 → Bool)).toList.map fun ψ =>
          (BDS22Formula.prod S (allParts.map fun p => p.fmlOf (ext τ ψ))).gateCount).sum + 1 + 1
        ≤ numT * (S.card * M) + 2 := by omega
      _ = 2 ^ J3.card * (S.card * M) + 2 := by rw [hnum_T]
      _ ≤ 2 ^ (2 * W) * (S.card * M) + 2 * (2 ^ (2 * W) * (S.card * M)) :=
          Nat.add_le_add (Nat.mul_le_mul_right _ hpowJ) h2_le
      _ ≤ 4 * (2 ^ (2 * W) * (S.card * M)) := by omega
      _ = S.card * 2 ^ (2 * W + 2) * M := by rw [pow_add]; norm_num; ring

/-! ## Section 2: `Claim 12`, `Lemma 11`, `Claim 15`, & `Claim 21` (`BDS '22` Bounds) -/

-- Rename variable indices inside a `BDS22Formula` and its child lists.
mutual
  /-- Map local block variables `(i, a)` along `g` preserving tree shape and depth. -/
  def BDS22Formula.renameBlocks {R : Type} {d : Nat} {w₁ w₂ : WordSig d}
      (g : ∀ i : Fin d, Fin (4 ^ (w₁ i).natAbs) → Fin (4 ^ (w₂ i).natAbs)) :
      BDS22Formula R w₁ → BDS22Formula R w₂
    | .const c => .const c
    | .var i a => .var i (g i a)
    | .sum S ts => .sum S (BDS22Formula.renameBlocksList g ts)
    | .prod S fs => .prod S (BDS22Formula.renameBlocksList g fs)

  /-- Map a list of `BDS22Formula`s along `g`. -/
  def BDS22Formula.renameBlocksList {R : Type} {d : Nat} {w₁ w₂ : WordSig d}
      (g : ∀ i : Fin d, Fin (4 ^ (w₁ i).natAbs) → Fin (4 ^ (w₂ i).natAbs)) :
      List (BDS22Formula R w₁) → List (BDS22Formula R w₂)
    | [] => []
    | f :: fs => f.renameBlocks g :: BDS22Formula.renameBlocksList g fs
end

/-- `renameBlocksList g fs = fs.map (BDS22Formula.renameBlocks g)`. -/
theorem BDS22Formula.renameBlocksList_eq {R : Type} {d : Nat} {w₁ w₂ : WordSig d}
    (g : ∀ i : Fin d, Fin (4 ^ (w₁ i).natAbs) → Fin (4 ^ (w₂ i).natAbs))
    (fs : List (BDS22Formula R w₁)) :
    BDS22Formula.renameBlocksList g fs = fs.map (BDS22Formula.renameBlocks g) := by
  induction fs with
  | nil => rfl
  | cons f fs ih => simp [BDS22Formula.renameBlocksList, ih]

/-- Block-set preservation of `BDS22Formula.renameBlocks`. -/
theorem BDS22Formula.renameBlocks_blockSet {R : Type} {d : Nat} {w₁ w₂ : WordSig d}
    (g : ∀ i : Fin d, Fin (4 ^ (w₁ i).natAbs) → Fin (4 ^ (w₂ i).natAbs))
    (f : BDS22Formula R w₁) :
    (f.renameBlocks g).blockSet = f.blockSet := by
  cases f <;> simp [BDS22Formula.renameBlocks, BDS22Formula.blockSet]

/-- Rename preservation of `WellFormed` for `BDS22Formula.renameBlocks`. -/
private theorem renameBlocks_wf {R : Type} {d : Nat} {w₁ w₂ : WordSig d}
    (g : ∀ i : Fin d, Fin (4 ^ (w₁ i).natAbs) → Fin (4 ^ (w₂ i).natAbs)) :
    ∀ f : BDS22Formula R w₁, f.WellFormed → (f.renameBlocks g).WellFormed := by
  intro f
  cases f with
  | const c => simp [BDS22Formula.renameBlocks, BDS22Formula.WellFormed]
  | var i a => simp [BDS22Formula.renameBlocks, BDS22Formula.WellFormed]
  | sum S ts =>
      intro hwf
      simp only [BDS22Formula.renameBlocks, BDS22Formula.WellFormed,
        BDS22Formula.renameBlocksList_eq] at hwf ⊢
      intro t ht
      rcases List.mem_map.mp ht with ⟨u, hu, rfl⟩
      exact ⟨renameBlocks_wf g u (hwf u hu).1,
        by rw [BDS22Formula.renameBlocks_blockSet, (hwf u hu).2]⟩
  | prod S fs =>
      intro hwf
      simp only [BDS22Formula.renameBlocks, BDS22Formula.WellFormed,
        BDS22Formula.renameBlocksList_eq] at hwf ⊢
      refine ⟨fun f hf => ?_, ?_, ?_⟩
      · rcases List.mem_map.mp hf with ⟨u, hu, rfl⟩
        exact ⟨renameBlocks_wf g u (hwf.1 u hu).1,
          by rw [BDS22Formula.renameBlocks_blockSet]; exact (hwf.1 u hu).2⟩
      · exact List.pairwise_map.mpr (hwf.2.1.imp fun {a b} hab => by
          rw [BDS22Formula.renameBlocks_blockSet, BDS22Formula.renameBlocks_blockSet]; exact hab)
      · have hfold : ∀ xs : List (BDS22Formula R w₁),
            (xs.map (BDS22Formula.renameBlocks g)).foldr (fun f acc => f.blockSet ∪ acc) ∅ =
              xs.foldr (fun f acc => f.blockSet ∪ acc) ∅ := by
          intro xs; induction xs with
          | nil => rfl
          | cons x xs ih => simp [BDS22Formula.renameBlocks_blockSet, ih]
        rw [hfold, hwf.2.2]

/-- Rename preservation of `prodDepth` for `BDS22Formula.renameBlocks`. -/
private theorem renameBlocks_prodDepth {R : Type} {d : Nat} {w₁ w₂ : WordSig d}
    (g : ∀ i : Fin d, Fin (4 ^ (w₁ i).natAbs) → Fin (4 ^ (w₂ i).natAbs)) :
    ∀ f : BDS22Formula R w₁, (f.renameBlocks g).prodDepth = f.prodDepth
  | .const _ => by simp [BDS22Formula.renameBlocks, BDS22Formula.prodDepth]
  | .var _ _ => by simp [BDS22Formula.renameBlocks, BDS22Formula.prodDepth]
  | .sum S ts => by
      simp only [BDS22Formula.renameBlocks, BDS22Formula.prodDepth,
        BDS22Formula.prodDepthList_eq, BDS22Formula.renameBlocksList_eq, List.map_map]
      congr 1; refine List.map_congr_left fun t _ => renameBlocks_prodDepth g t
  | .prod S fs => by
      simp only [BDS22Formula.renameBlocks, BDS22Formula.prodDepth,
        BDS22Formula.prodDepthList_eq, BDS22Formula.renameBlocksList_eq, List.map_map]
      congr 2; refine List.map_congr_left fun f _ => renameBlocks_prodDepth g f

/-- Rename preservation of `gateCount` for `BDS22Formula.renameBlocks`. -/
private theorem renameBlocks_gateCount {R : Type} {d : Nat} {w₁ w₂ : WordSig d}
    (g : ∀ i : Fin d, Fin (4 ^ (w₁ i).natAbs) → Fin (4 ^ (w₂ i).natAbs)) :
    ∀ f : BDS22Formula R w₁, (f.renameBlocks g).gateCount = f.gateCount
  | .const _ => by simp [BDS22Formula.renameBlocks, BDS22Formula.gateCount]
  | .var _ _ => by simp [BDS22Formula.renameBlocks, BDS22Formula.gateCount]
  | .sum S ts => by
      simp only [BDS22Formula.renameBlocks, BDS22Formula.gateCount,
        BDS22Formula.gateCountList_eq, BDS22Formula.renameBlocksList_eq, List.map_map]
      congr 1; refine congrArg List.sum (List.map_congr_left fun t _ => renameBlocks_gateCount g t)
  | .prod S fs => by
      simp only [BDS22Formula.renameBlocks, BDS22Formula.gateCount,
        BDS22Formula.gateCountList_eq, BDS22Formula.renameBlocksList_eq, List.map_map]
      congr 1; refine congrArg List.sum (List.map_congr_left fun f _ => renameBlocks_gateCount g f)

/-- Helper: `MvPolynomial.rename` commutes with `List.sum`. -/
private theorem rename_list_sum {R : Type} [CommSemiring R] {α β : Type*} (φ : α → β) :
    ∀ xs : List (MvPolynomial α R),
      (xs.map (MvPolynomial.rename φ)).sum = MvPolynomial.rename φ xs.sum
  | [] => by simp
  | x :: xs => by simp [map_add, rename_list_sum φ xs]

/-- Helper: `MvPolynomial.rename` commutes with `List.prod`. -/
private theorem rename_list_prod {R : Type} [CommSemiring R] {α β : Type*} (φ : α → β) :
    ∀ xs : List (MvPolynomial α R),
      (xs.map (MvPolynomial.rename φ)).prod = MvPolynomial.rename φ xs.prod
  | [] => by simp
  | x :: xs => by simp [map_mul, rename_list_prod φ xs]

/-- Rename evaluation identity for `BDS22Formula.renameBlocks`. -/
private theorem renameBlocks_eval {R : Type} [CommSemiring R] {d : Nat} {w₁ w₂ : WordSig d}
    (g : ∀ i : Fin d, Fin (4 ^ (w₁ i).natAbs) → Fin (4 ^ (w₂ i).natAbs)) :
    ∀ f : BDS22Formula R w₁, (f.renameBlocks g).eval =
      MvPolynomial.rename (fun v : WordVar w₁ => (⟨v.1, g v.1 v.2⟩ : WordVar w₂)) f.eval := by
  intro f
  cases f with
  | const c =>
      simp only [BDS22Formula.renameBlocks, BDS22Formula.eval]
      exact (MvPolynomial.rename_C _ c).symm
  | var i a =>
      simp only [BDS22Formula.renameBlocks, BDS22Formula.eval]
      exact (MvPolynomial.rename_X
        (fun v : WordVar w₁ => (⟨v.1, g v.1 v.2⟩ : WordVar w₂)) (⟨i, a⟩ : WordVar w₁)).symm
  | sum S ts =>
      simp only [BDS22Formula.renameBlocks]
      rw [BDS22Formula.evalSum_eq, BDS22Formula.evalSum_eq, BDS22Formula.renameBlocksList_eq]
      have hm : ((ts.map (BDS22Formula.renameBlocks g)).map (BDS22Formula.eval (R := R))).sum =
          ((ts.map (BDS22Formula.eval (R := R))).map
            (MvPolynomial.rename (fun v : WordVar w₁ => (⟨v.1, g v.1 v.2⟩ : WordVar w₂)))).sum := by
        rw [List.map_map, List.map_map]
        exact congrArg List.sum (List.map_congr_left fun t _ => renameBlocks_eval g t)
      rw [hm, rename_list_sum]
  | prod S fs =>
      simp only [BDS22Formula.renameBlocks]
      rw [BDS22Formula.evalProd_eq, BDS22Formula.evalProd_eq, BDS22Formula.renameBlocksList_eq]
      have hm : ((fs.map (BDS22Formula.renameBlocks g)).map (BDS22Formula.eval (R := R))).prod =
          ((fs.map (BDS22Formula.eval (R := R))).map
            (MvPolynomial.rename (fun v : WordVar w₁ => (⟨v.1, g v.1 v.2⟩ : WordVar w₂)))).prod := by
        rw [List.map_map, List.map_map]
        exact congrArg List.prod (List.map_congr_left fun f _ => renameBlocks_eval g f)
      rw [hm, rename_list_prod]

/-- Public specification of `BDS22Formula.renameBlocks`: preserves `WellFormed`, `blockSet`,
`prodDepth`, and `gateCount`, while renaming variables via `g`. -/
theorem BDS22Formula.renameBlocks_spec {R : Type} [CommSemiring R] {d : Nat} {w₁ w₂ : WordSig d}
    (g : ∀ i : Fin d, Fin (4 ^ (w₁ i).natAbs) → Fin (4 ^ (w₂ i).natAbs))
    (f : BDS22Formula R w₁) (hwf : f.WellFormed) :
    (f.renameBlocks g).WellFormed ∧
    (f.renameBlocks g).blockSet = f.blockSet ∧
    (f.renameBlocks g).prodDepth = f.prodDepth ∧
    (f.renameBlocks g).gateCount = f.gateCount ∧
    (f.renameBlocks g).eval =
      MvPolynomial.rename (fun v : WordVar w₁ => (⟨v.1, g v.1 v.2⟩ : WordVar w₂)) f.eval :=
  ⟨renameBlocks_wf g f hwf, BDS22Formula.renameBlocks_blockSet g f, renameBlocks_prodDepth g f,
    renameBlocks_gateCount g f, renameBlocks_eval g f⟩

/-- Cast a formula-backed `rankMaxWordPoly` construction across a literal `WordSig` equality
`w₁ = w₂`. -/
private theorem cast_word_part (F : Type) [CommSemiring F] {d : Nat} {w₁ w₂ : WordSig d}
    (heq : w₁ = w₂) {S : Finset (Fin d)} (vp₁ : WordPairing w₁ S)
    (fml₁ : (WordBit w₁ → Bool) → BDS22Formula F w₁) {pd gc : Nat}
    (hsp : ∀ τ₁, (fml₁ τ₁).WellFormed ∧ (fml₁ τ₁).blockSet = S ∧
      (fml₁ τ₁).eval = rankMaxWordPoly F w₁ S vp₁ τ₁ ∧
      (fml₁ τ₁).prodDepth ≤ pd ∧ (fml₁ τ₁).gateCount + 1 ≤ gc) :
    ∃ (vp₂ : WordPairing w₂ S) (fml₂ : (WordBit w₂ → Bool) → BDS22Formula F w₂),
      ∀ τ, (fml₂ τ).WellFormed ∧ (fml₂ τ).blockSet = S ∧
        (fml₂ τ).eval = rankMaxWordPoly F w₂ S vp₂ τ ∧
        (fml₂ τ).prodDepth ≤ pd ∧ (fml₂ τ).gateCount + 1 ≤ gc := by
  subst heq; exact ⟨vp₁, fml₁, hsp⟩

/-- Transport a `WordPairing` and `rankMaxWordPoly` formula along blockwise equality
`∀ i ∈ S, w₁ i = w₂ i`. -/
private theorem transfer_subword_part (F : Type) [CommSemiring F] {d : Nat} {w₁ w₂ : WordSig d}
    {S : Finset (Fin d)} (hagree : ∀ i ∈ S, w₁ i = w₂ i)
    (vp₁ : WordPairing w₁ S) (fml₁ : (WordBit w₁ → Bool) → BDS22Formula F w₁) {pd gc : Nat}
    (hsp : ∀ τ₁, (fml₁ τ₁).WellFormed ∧ (fml₁ τ₁).blockSet = S ∧
      (fml₁ τ₁).eval = rankMaxWordPoly F w₁ S vp₁ τ₁ ∧
      (fml₁ τ₁).prodDepth ≤ pd ∧ (fml₁ τ₁).gateCount + 1 ≤ gc) :
    ∃ (vp₂ : WordPairing w₂ S) (fml₂ : (WordBit w₂ → Bool) → BDS22Formula F w₂),
      ∀ τ, (fml₂ τ).WellFormed ∧ (fml₂ τ).blockSet = S ∧
        (fml₂ τ).eval = rankMaxWordPoly F w₂ S vp₂ τ ∧
        (fml₂ τ).prodDepth ≤ pd ∧ (fml₂ τ).gateCount + 1 ≤ gc := by
  classical
  let toB2 (b : WordBit w₁) (hb : b.1 ∈ S) : WordBit w₂ :=
    ⟨b.1, Fin.cast (by rw [hagree b.1 hb]) b.2⟩
  let toB1 (b : WordBit w₂) (hb : b.1 ∈ S) : WordBit w₁ :=
    ⟨b.1, Fin.cast (by rw [hagree b.1 hb]) b.2⟩
  have htoB12 : ∀ b (h1 h2 : b.1 ∈ S), toB2 (toB1 b h1) h2 = b :=
    fun ⟨_, _⟩ _ _ => rfl
  have htoB21 : ∀ b (h1 h2 : b.1 ∈ S), toB1 (toB2 b h1) h2 = b :=
    fun ⟨_, _⟩ _ _ => rfl
  have htoB_eq : ∀ {x : WordBit w₁} {y : WordBit w₂} (hx : x.1 ∈ S) (hy : y.1 ∈ S),
      toB2 x hx = y → x = toB1 y hy := fun {x _} hx hy h => by
    subst h; exact (htoB21 x hx hy).symm
  have htoB2_congr : ∀ {x₁ x₂ : WordBit w₁} (h1 : x₁.1 ∈ S) (h2 : x₂.1 ∈ S),
      x₁ = x₂ → toB2 x₁ h1 = toB2 x₂ h2 := fun {x₁ _} h1 h2 h => by subst h; rfl
  have hJp1_in : ∀ b ∈ vp₁.Jplus, b.1 ∈ S := fun b hb =>
    (Finset.mem_filter.mp ((mem_posBitSet w₁ S b).mp (vp₁.hJplus_sub hb))).1
  have hJm1_in : ∀ c ∈ vp₁.Jminus, c.1 ∈ S := fun c hc =>
    (Finset.mem_filter.mp ((mem_negBitSet w₁ S c).mp (vp₁.hJminus_sub hc))).1
  let Jp2 : Finset (WordBit w₂) := vp₁.Jplus.attach.image fun b => toB2 b.1 (hJp1_in b.1 b.2)
  let Jm2 : Finset (WordBit w₂) := vp₁.Jminus.attach.image fun c => toB2 c.1 (hJm1_in c.1 c.2)
  have hJp2_in : ∀ b ∈ Jp2, b.1 ∈ S := by
    intro b hb; rcases Finset.mem_image.mp hb with ⟨⟨a, ha⟩, _, rfl⟩; exact hJp1_in a ha
  have hJm2_in : ∀ c ∈ Jm2, c.1 ∈ S := by
    intro c hc; rcases Finset.mem_image.mp hc with ⟨⟨a, ha⟩, _, rfl⟩; exact hJm1_in a ha
  have hJp2_iff : ∀ b (hb : b.1 ∈ S), b ∈ Jp2 ↔ toB1 b hb ∈ vp₁.Jplus := by
    intro b hb; constructor
    · intro hm; rcases Finset.mem_image.mp hm with ⟨⟨a, ha⟩, _, hba⟩
      have heq : a = toB1 b hb := htoB_eq (hJp1_in a ha) hb hba
      rw [← heq]; exact ha
    · intro hm; exact Finset.mem_image.mpr ⟨⟨toB1 b hb, hm⟩, Finset.mem_attach _ _, htoB12 b hb hb⟩
  have hJm2_iff : ∀ c (hc : c.1 ∈ S), c ∈ Jm2 ↔ toB1 c hc ∈ vp₁.Jminus := by
    intro c hc; constructor
    · intro hm; rcases Finset.mem_image.mp hm with ⟨⟨a, ha⟩, _, hca⟩
      have heq : a = toB1 c hc := htoB_eq (hJm1_in a ha) hc hca
      rw [← heq]; exact ha
    · intro hm; exact Finset.mem_image.mpr ⟨⟨toB1 c hc, hm⟩, Finset.mem_attach _ _, htoB12 c hc hc⟩
  have hJpeq : Jp2.card = vp₁.Jplus.card := by
    rw [Finset.card_image_of_injective _ (fun ⟨⟨a1, ka1⟩, ha1⟩ ⟨⟨a2, ka2⟩, ha2⟩ h => by
      have hf : a1 = a2 := congrArg Sigma.fst h
      subst hf
      have hk : ka1 = ka2 := Fin.ext (by simpa [toB2] using congrArg Fin.val (eq_of_heq (Sigma.mk.inj h).2))
      subst hk; rfl), Finset.card_attach]
  have hJmeq : Jm2.card = vp₁.Jminus.card := by
    rw [Finset.card_image_of_injective _ (fun ⟨⟨a1, ka1⟩, ha1⟩ ⟨⟨a2, ka2⟩, ha2⟩ h => by
      have hf : a1 = a2 := congrArg Sigma.fst h
      subst hf
      have hk : ka1 = ka2 := Fin.ext (by simpa [toB2] using congrArg Fin.val (eq_of_heq (Sigma.mk.inj h).2))
      subst hk; rfl), Finset.card_attach]
  have hJp2_sub : Jp2 ⊆ posBitSet w₂ S := fun b hb => by
    have hi := hJp2_in b hb
    have hp := Finset.mem_filter.mp
      ((mem_posBitSet w₁ S (toB1 b hi)).mp (vp₁.hJplus_sub ((hJp2_iff b hi).mp hb)))
    exact (mem_posBitSet w₂ S b).mpr (Finset.mem_filter.mpr ⟨hi, by rw [← hagree b.1 hi]; exact hp.2⟩)
  have hJm2_sub : Jm2 ⊆ negBitSet w₂ S := fun c hc => by
    have hi := hJm2_in c hc
    have hn := Finset.mem_filter.mp
      ((mem_negBitSet w₁ S (toB1 c hi)).mp (vp₁.hJminus_sub ((hJm2_iff c hi).mp hc)))
    exact (mem_negBitSet w₂ S c).mpr (Finset.mem_filter.mpr ⟨hi, by rw [← hagree c.1 hi]; exact hn.2⟩)
  let vp₂ : WordPairing w₂ S :=
    { Jplus := Jp2
      Jminus := Jm2
      pi := fun b => if hb : b ∈ Jp2 then
        toB2 (vp₁.pi (toB1 b (hJp2_in b hb)))
          (hJm1_in _ (vp₁.hpi_mem _ ((hJp2_iff b (hJp2_in b hb)).mp hb)))
        else b
      piInv := fun c => if hc : c ∈ Jm2 then
        toB2 (vp₁.piInv (toB1 c (hJm2_in c hc)))
          (hJp1_in _ (vp₁.hpiInv_mem _ ((hJm2_iff c (hJm2_in c hc)).mp hc)))
        else c
      hJplus_sub := hJp2_sub
      hJminus_sub := hJm2_sub
      hpi_mem := fun b hb => by
        simp only [dite_eq_left hb]
        exact Finset.mem_image.mpr ⟨⟨vp₁.pi (toB1 b (hJp2_in b hb)),
          vp₁.hpi_mem _ ((hJp2_iff b (hJp2_in b hb)).mp hb)⟩, Finset.mem_attach _ _, rfl⟩
      hpiInv_mem := fun c hc => by
        simp only [dite_eq_left hc]
        exact Finset.mem_image.mpr ⟨⟨vp₁.piInv (toB1 c (hJm2_in c hc)),
          vp₁.hpiInv_mem _ ((hJm2_iff c (hJm2_in c hc)).mp hc)⟩, Finset.mem_attach _ _, rfl⟩
      hpi_left := fun b hb => by
        have hmem_pi : vp₁.pi (toB1 b (hJp2_in b hb)) ∈ vp₁.Jminus :=
          vp₁.hpi_mem _ ((hJp2_iff b (hJp2_in b hb)).mp hb)
        have h1 : toB2 (vp₁.pi (toB1 b (hJp2_in b hb))) (hJm1_in _ hmem_pi) ∈ Jm2 :=
          Finset.mem_image.mpr ⟨⟨_, hmem_pi⟩, Finset.mem_attach _ _, rfl⟩
        simp only [dite_eq_left hb, dite_eq_left h1]
        have hin := (congrArg vp₁.piInv (htoB21 (vp₁.pi (toB1 b (hJp2_in b hb)))
          (hJm1_in _ hmem_pi) (hJm2_in _ h1))).trans
          (vp₁.hpi_left _ ((hJp2_iff b (hJp2_in b hb)).mp hb))
        have hcon := htoB2_congr (hJp1_in _ (vp₁.hpiInv_mem _ ((hJm2_iff _ (hJm2_in _ h1)).mp h1)))
          (hJp2_in b hb) hin
        exact hcon.trans (htoB12 b (hJp2_in b hb) (hJp2_in b hb))
      hpi_right := fun c hc => by
        have hmem_inv : vp₁.piInv (toB1 c (hJm2_in c hc)) ∈ vp₁.Jplus :=
          vp₁.hpiInv_mem _ ((hJm2_iff c (hJm2_in c hc)).mp hc)
        have h1 : toB2 (vp₁.piInv (toB1 c (hJm2_in c hc))) (hJp1_in _ hmem_inv) ∈ Jp2 :=
          Finset.mem_image.mpr ⟨⟨_, hmem_inv⟩, Finset.mem_attach _ _, rfl⟩
        simp only [dite_eq_left hc, dite_eq_left h1]
        have hin := (congrArg vp₁.pi (htoB21 (vp₁.piInv (toB1 c (hJm2_in c hc)))
          (hJp1_in _ hmem_inv) (hJp2_in _ h1))).trans
          (vp₁.hpi_right _ ((hJm2_iff c (hJm2_in c hc)).mp hc))
        have hcon := htoB2_congr (hJm1_in _ (vp₁.hpi_mem _ ((hJp2_iff _ (hJp2_in _ h1)).mp h1)))
          (hJm2_in c hc) hin
        exact hcon.trans (htoB12 c (hJm2_in c hc) (hJm2_in c hc))
      hheavy := by
        have hp_card : (posBitSet w₁ S).card = (posBitSet w₂ S).card := by
          simp only [card_posBitSet, posWeight]
          refine congrArg (2 * ·) (Finset.sum_congr ?_ fun i hi =>
            by rw [hagree i (Finset.mem_filter.mp hi).1])
          ext i; simp only [posIndices, Finset.mem_filter]; constructor <;> rintro ⟨hi, hw⟩ <;>
            exact ⟨hi, by first | rw [← hagree i hi]; exact hw | rw [hagree i hi]; exact hw⟩
        have hn_card : (negBitSet w₁ S).card = (negBitSet w₂ S).card := by
          simp only [card_negBitSet, negWeight]
          refine congrArg (2 * ·) (Finset.sum_congr ?_ fun i hi =>
            by rw [hagree i (Finset.mem_filter.mp hi).1])
          ext i; simp only [negIndices, Finset.mem_filter]; constructor <;> rintro ⟨hi, hw⟩ <;>
            exact ⟨hi, by first | rw [← hagree i hi]; exact hw | rw [hagree i hi]; exact hw⟩
        rcases vp₁.hheavy with h | h
        · left
          refine Finset.eq_of_subset_of_card_le hJm2_sub ?_
          rw [hJmeq, ← hn_card, h]
        · right
          refine Finset.eq_of_subset_of_card_le hJp2_sub ?_
          rw [hJpeq, ← hp_card, h] }
  let g : ∀ i : Fin d, Fin (4 ^ (w₁ i).natAbs) → Fin (4 ^ (w₂ i).natAbs) := fun i a =>
    if hi : i ∈ S then Fin.cast (by rw [hagree i hi]) a else ⟨0, Nat.pow_pos (by decide)⟩
  let τ₁Of : (WordBit w₂ → Bool) → (WordBit w₁ → Bool) := fun τ b =>
    if hb : b.1 ∈ S then τ (toB2 b hb) else false
  refine ⟨vp₂, fun τ => (fml₁ (τ₁Of τ)).renameBlocks g, fun τ => ?_⟩
  have hs := hsp (τ₁Of τ)
  have hrs := BDS22Formula.renameBlocks_spec g (fml₁ (τ₁Of τ)) hs.1
  refine ⟨hrs.1, hrs.2.1.trans hs.2.1, ?_,
    by rw [hrs.2.2.1]; exact hs.2.2.2.1, by rw [hrs.2.2.2.1]; exact hs.2.2.2.2⟩
  rw [hrs.2.2.2.2, hs.2.2.1]
  let eqvJ : ↥vp₁.Jplus ≃ ↥vp₂.Jplus :=
    { toFun := fun ⟨b, hb⟩ => ⟨toB2 b (hJp1_in b hb),
        Finset.mem_image.mpr ⟨⟨b, hb⟩, Finset.mem_attach _ _, rfl⟩⟩
      invFun := fun ⟨c, hc⟩ => ⟨toB1 c (hJp2_in c hc), (hJp2_iff c (hJp2_in c hc)).mp hc⟩
      left_inv := fun ⟨b, hb⟩ => Subtype.ext (htoB21 b (hJp1_in b hb)
        (hJp2_in _ (Finset.mem_image.mpr ⟨⟨b, hb⟩, Finset.mem_attach _ _, rfl⟩)))
      right_inv := fun ⟨c, hc⟩ => Subtype.ext (htoB12 c (hJp2_in c hc) (hJp2_in c hc)) }
  let gPhi : (↥vp₁.Jplus → Bool) ≃ (↥vp₂.Jplus → Bool) := Equiv.piCongrLeft' (fun _ => Bool) eqvJ
  unfold rankMaxWordPoly
  rw [map_sum]
  refine Fintype.sum_equiv gPhi _ _ fun φ => ?_
  unfold bitAssignMono
  rw [map_prod]
  refine Finset.prod_congr rfl fun i hiS => ?_
  rw [MvPolynomial.rename_X]
  dsimp only [g]; rw [dite_eq_left hiS]
  have heq_w : (w₁ i).natAbs = (w₂ i).natAbs := congrArg Int.natAbs (hagree i hiS)
  have hfin_eq : (Fin.cast (by rw [hagree i hiS])
      (wordBitsEquiv w₁ i fun k => pairingBitVal vp₁ (τ₁Of τ) φ ⟨i, k⟩) :
      Fin (4 ^ (w₂ i).natAbs)) =
      wordBitsEquiv w₂ i fun k => pairingBitVal vp₂ τ (gPhi φ) ⟨i, k⟩ := by
    rw [wordBitsEquiv_cast i heq_w]
    congr 1; funext k
    let b1 : WordBit w₁ := ⟨i, Fin.cast (congrArg (2 * ·) heq_w.symm) k⟩
    let b2 : WordBit w₂ := ⟨i, k⟩
    have hb2_eq : toB2 b1 hiS = b2 := Sigma.ext rfl (by simp [toB2, b1, b2])
    have hb1_eq : toB1 b2 hiS = b1 := Sigma.ext rfl (by simp [toB1, b1, b2])
    change pairingBitVal vp₁ (τ₁Of τ) φ b1 = pairingBitVal vp₂ τ (gPhi φ) b2
    by_cases h1p : b1 ∈ vp₁.Jplus
    · have h2p : b2 ∈ vp₂.Jplus := (hJp2_iff b2 hiS).mpr (by rw [hb1_eq]; exact h1p)
      rw [pairingBitVal_pos h1p, pairingBitVal_pos h2p]
      dsimp only [gPhi, Equiv.piCongrLeft'_apply, eqvJ]
      refine subtype_fun_congr φ _ _ hb1_eq.symm
    · have h2np : b2 ∉ vp₂.Jplus := fun h2 => h1p (hb1_eq ▸ (hJp2_iff b2 hiS).mp h2)
      by_cases h1m : b1 ∈ vp₁.Jminus
      · have h2m : b2 ∈ vp₂.Jminus := (hJm2_iff b2 hiS).mpr (by rw [hb1_eq]; exact h1m)
        rw [pairingBitVal_neg h1p h1m, pairingBitVal_neg h2np h2m]
        dsimp only [gPhi, Equiv.piCongrLeft'_apply, eqvJ]
        refine subtype_fun_congr φ _ _ ?_
        have hsub : vp₂.piInv b2 = toB2 (vp₁.piInv (toB1 b2 (hJm2_in b2 h2m)))
            (hJp1_in _ (vp₁.hpiInv_mem _ ((hJm2_iff b2 (hJm2_in b2 h2m)).mp h2m))) := dite_eq_left h2m
        exact (congrArg vp₁.piInv hb1_eq.symm).trans
          (htoB_eq (hJp1_in _ (vp₁.hpiInv_mem _ ((hJm2_iff b2 (hJm2_in b2 h2m)).mp h2m)))
            (hJp2_in _ (vp₂.hpiInv_mem b2 h2m)) hsub.symm)
      · have h2nm : b2 ∉ vp₂.Jminus := fun h2 => h1m (hb1_eq ▸ (hJm2_iff b2 hiS).mp h2)
        rw [pairingBitVal_none h1p h1m, pairingBitVal_none h2np h2nm]
        dsimp only [τ₁Of]; rw [dite_eq_left hiS, hb2_eq]
  exact congrArg MvPolynomial.X (Sigma.ext rfl (heq_of_eq hfin_eq))

/-- Negate word polarity of a `BDS22Formula`-backed rank-maximal construction via
`flipWordPairing`, `rankMaxWordPoly_flip`, and `cast_word_part`. -/
private theorem flip_word_part (F : Type) [CommSemiring F] {d : Nat} {w : WordSig d}
    {S : Finset (Fin d)} (vpN : WordPairing (negateWord w) S)
    (fmlN : (WordBit (negateWord w) → Bool) → BDS22Formula F (negateWord w)) {pd gc : Nat}
    (hsp : ∀ τN, (fmlN τN).WellFormed ∧ (fmlN τN).blockSet = S ∧
      (fmlN τN).eval = rankMaxWordPoly F (negateWord w) S vpN τN ∧
      (fmlN τN).prodDepth ≤ pd ∧ (fmlN τN).gateCount + 1 ≤ gc) :
    ∃ (vp : WordPairing w S) (fml : (WordBit w → Bool) → BDS22Formula F w),
      ∀ τ, (fml τ).WellFormed ∧ (fml τ).blockSet = S ∧
        (fml τ).eval = rankMaxWordPoly F w S vp τ ∧
        (fml τ).prodDepth ≤ pd ∧ (fml τ).gateCount + 1 ≤ gc := by
  let w' := negateWord (negateWord w)
  let g : ∀ i : Fin d, Fin (4 ^ (negateWord w i).natAbs) → Fin (4 ^ (w' i).natAbs) := fun i a =>
    Fin.cast (by simp [w', negateWord]) a
  have step : ∃ (vp' : WordPairing w' S) (fml' : (WordBit w' → Bool) → BDS22Formula F w'),
      ∀ τ', (fml' τ').WellFormed ∧ (fml' τ').blockSet = S ∧
        (fml' τ').eval = rankMaxWordPoly F w' S vp' τ' ∧
        (fml' τ').prodDepth ≤ pd ∧ (fml' τ').gateCount + 1 ≤ gc := by
    refine ⟨flipWordPairing vpN,
      fun τ' => (fmlN (fun b => τ' (wordBitNegEquiv (negateWord w) b))).renameBlocks g, fun τ' => ?_⟩
    have hs := hsp (fun b => τ' (wordBitNegEquiv (negateWord w) b))
    have hrs := BDS22Formula.renameBlocks_spec g _ hs.1
    refine ⟨hrs.1, hrs.2.1.trans hs.2.1, ?_,
      by rw [hrs.2.2.1]; exact hs.2.2.2.1, by rw [hrs.2.2.2.1]; exact hs.2.2.2.2⟩
    rw [hrs.2.2.2.2, hs.2.2.1]
    exact rankMaxWordPoly_flip F vpN τ'
  rcases step with ⟨vp', fml', hsp'⟩
  exact cast_word_part F (funext fun i => Int.neg_neg (w i)) vp' fml' hsp'

/-- Helper: build `BDS22Formula` depth-`1` leaf pieces when `n_{δ-1} = 0` or at uniform-sign
singletons, using `rankMaxBaseFormula` cleanly. -/
private theorem rankMax_uniform_or_zero_part (F : Type) [CommSemiring F] {d : Nat} (w : WordSig d)
    (T : Finset (Fin d)) (hTne : T.Nonempty)
    (huni : posIndices w T = ∅ ∨ negIndices w T = ∅) :
    ∃ (vp : WordPairing w T) (fml : (WordBit w → Bool) → BDS22Formula F w),
      ∀ τ, (fml τ).WellFormed ∧ (fml τ).blockSet = T ∧
        (fml τ).eval = rankMaxWordPoly F w T vp τ ∧
        (fml τ).prodDepth ≤ 1 ∧ (fml τ).gateCount + 1 ≤ T.card * 4 + 1 := by
  obtain ⟨vp⟩ := WordPairing.exists_of_set w T
  have hJp0 : vp.Jplus.card = 0 := by
    rw [vp.card_eq.2]
    rcases huni with hp | hn
    · have : posWeight w T = 0 := by simp [posWeight, hp]
      rw [this, Nat.zero_min, mul_zero]
    · have : negWeight w T = 0 := by simp [negWeight, hn]
      rw [this, Nat.min_zero, mul_zero]
  refine ⟨vp, rankMaxBaseFormula F w T vp, fun τ => ?_⟩
  have hsp := rankMaxBaseFormula_spec F w T vp τ
  rw [hJp0, max_eq_right hTne.card_pos] at hsp
  exact ⟨hsp.1, hsp.2.1, hsp.2.2.1, hsp.2.2.2.1, hsp.2.2.2.2.trans (by omega)⟩

/-- Helper: build a `List (BDS22Part F w)` from a list of nonempty subsets `xs` satisfying `P`. -/
private theorem buildBDSParts {F : Type} [CommSemiring F] {d : Nat} {w : WordSig d}
    {P : Finset (Fin d) → Prop} {pd gc : Nat}
    (mk : ∀ T : Finset (Fin d), T.Nonempty → P T →
      ∃ (vp : WordPairing w T) (fml : (WordBit w → Bool) → BDS22Formula F w),
        ∀ τ, (fml τ).WellFormed ∧ (fml τ).blockSet = T ∧
          (fml τ).eval = rankMaxWordPoly F w T vp τ ∧
          (fml τ).prodDepth ≤ pd ∧ (fml τ).gateCount + 1 ≤ gc) :
    ∀ xs : List (Finset (Fin d)), (∀ T ∈ xs, T.Nonempty ∧ P T) →
      ∃ ps : List (BDS22Part F w), ps.map BDS22Part.S = xs ∧
        (∀ p ∈ ps, ∀ τ, (p.fmlOf τ).prodDepth ≤ pd ∧ (p.fmlOf τ).gateCount + 1 ≤ gc)
  | [], _ => ⟨[], rfl, fun _ h => by cases h⟩
  | T :: ts, hxs => by
      have hT := hxs T List.mem_cons_self
      obtain ⟨vpT, fmlT, hsp⟩ := mk T hT.1 hT.2
      obtain ⟨tl, hm, hb⟩ := buildBDSParts mk ts fun U hU => hxs U (List.mem_cons_of_mem _ hU)
      refine ⟨⟨T, vpT, fmlT, hT.1, fun τ => (hsp τ).1, fun τ => (hsp τ).2.1,
        fun τ => (hsp τ).2.2.1⟩ :: tl, by simp [hm], fun p hp τ => ?_⟩
      rcases List.mem_cons.mp hp with rfl | htl
      · exact ⟨(hsp τ).2.2.2.1, (hsp τ).2.2.2.2⟩
      · exact hb p htl τ

/-- Helper: transform a `List (BDS22Part F w₁)` into `List (BDS22Part F w₂)` preserving `S`. -/
private theorem xformBDSParts {F : Type} [CommSemiring F] {d : Nat} {w₁ w₂ : WordSig d}
    {Q : BDS22Part F w₁ → Prop} {pd gc : Nat}
    (xf : ∀ p : BDS22Part F w₁, Q p →
      ∃ (vp : WordPairing w₂ p.S) (fml : (WordBit w₂ → Bool) → BDS22Formula F w₂),
        ∀ τ, (fml τ).WellFormed ∧ (fml τ).blockSet = p.S ∧
          (fml τ).eval = rankMaxWordPoly F w₂ p.S vp τ ∧
          (fml τ).prodDepth ≤ pd ∧ (fml τ).gateCount + 1 ≤ gc) :
    ∀ xs : List (BDS22Part F w₁), (∀ p ∈ xs, Q p) →
      ∃ ys : List (BDS22Part F w₂), ys.map BDS22Part.S = xs.map BDS22Part.S ∧
        (∀ q ∈ ys, ∀ τ, (q.fmlOf τ).prodDepth ≤ pd ∧ (q.fmlOf τ).gateCount + 1 ≤ gc)
  | [], _ => ⟨[], rfl, fun _ h => by cases h⟩
  | p :: ps, hxs => by
      obtain ⟨vpQ, fmlQ, hsp⟩ := xf p (hxs p List.mem_cons_self)
      obtain ⟨tl, hm, hb⟩ := xformBDSParts xf ps fun q hq => hxs q (List.mem_cons_of_mem _ hq)
      refine ⟨⟨p.S, vpQ, fmlQ, p.hne, fun τ => (hsp τ).1, fun τ => (hsp τ).2.1,
        fun τ => (hsp τ).2.2.1⟩ :: tl, by simp [hm], fun q hq τ => ?_⟩
      rcases List.mem_cons.mp hq with rfl | htl
      · exact ⟨(hsp τ).2.2.2.1, (hsp τ).2.2.2.2⟩
      · exact hb q htl τ

/-- Helper: folded union `S` of `List (BDS22Part F w)` equals `(xs.map BDS22Part.S).foldr (· ∪ ·) ∅`. -/
private theorem foldr_bdsPart_eq {F : Type} [CommSemiring F] {d : Nat} {w : WordSig d}
    (xs : List (BDS22Part F w)) :
    xs.foldr (fun p acc => p.S ∪ acc) ∅ = (xs.map BDS22Part.S).foldr (· ∪ ·) ∅ := by
  induction xs with
  | nil => rfl
  | cons _ _ ih => simp [ih]

/-- Helper: invariance of weight sum when `ys` and `xs` have matching `BDS22Part.S` lists. -/
private theorem sum_abs_signedWeight_map_eq {F : Type} [CommSemiring F] {d : Nat}
    {w₁ w₂ : WordSig d} {xs : List (BDS22Part F w₁)} {ys : List (BDS22Part F w₂)}
    (hmap : ys.map BDS22Part.S = xs.map BDS22Part.S)
    (hpt : ∀ A ∈ xs.map BDS22Part.S, (signedWeight w₂ A).natAbs = (signedWeight w₁ A).natAbs) :
    (ys.map (fun p => (signedWeight w₂ p.S).natAbs)).sum =
      (xs.map (fun p => (signedWeight w₁ p.S).natAbs)).sum := by
  have hm1 : ys.map (fun p => (signedWeight w₂ p.S).natAbs) =
      (ys.map BDS22Part.S).map (fun A => (signedWeight w₂ A).natAbs) := by rw [List.map_map]; rfl
  have hm2 : xs.map (fun p => (signedWeight w₁ p.S).natAbs) =
      (xs.map BDS22Part.S).map (fun A => (signedWeight w₁ A).natAbs) := by rw [List.map_map]; rfl
  rw [hm1, hm2, hmap]
  exact congrArg List.sum (List.map_congr_left hpt)

/-- Helper: sum of `|(signedWeight w T)|` over pairwise-disjoint uniform-sign chunks inside `A`
equals `∑ i ∈ xs.foldr (· ∪ ·) ∅, (w i).natAbs`. -/
private theorem abs_signedWeight_fold_of_sign {d : Nat} (w : WordSig d)
    (A : Finset (Fin d)) (hsign : (∀ i ∈ A, 0 < w i) ∨ (∀ i ∈ A, w i < 0)) :
    ∀ xs : List (Finset (Fin d)), xs.Pairwise Disjoint → (∀ T ∈ xs, T ⊆ A) →
      (xs.map fun T => (signedWeight w T).natAbs).sum =
        ∑ i ∈ xs.foldr (· ∪ ·) ∅, (w i).natAbs := by
  intro xs hxpw hxsub
  induction xs with
  | nil => simp
  | cons T ts iht =>
      rcases List.pairwise_cons.mp hxpw with ⟨hd, htl_pw⟩
      have hdisj : Disjoint T (ts.foldr (· ∪ ·) ∅) := disjoint_foldr_of_forall hd
      have hT_sub := hxsub T List.mem_cons_self
      have hTabs : (signedWeight w T).natAbs = ∑ i ∈ T, (w i).natAbs := by
        rcases hsign with hp | hn
        · have hs : signedWeight w T = ((∑ i ∈ T, (w i).natAbs : Nat) : ℤ) := by
            unfold signedWeight; rw [Nat.cast_sum]
            exact Finset.sum_congr rfl fun i hi => (Int.ofNat_natAbs_of_nonneg (hp i (hT_sub hi)).le).symm
          rw [hs, Int.natAbs_natCast]
        · have hs : signedWeight w T = -((∑ i ∈ T, (w i).natAbs : Nat) : ℤ) := by
            unfold signedWeight; rw [Nat.cast_sum, ← Finset.sum_neg_distrib]
            exact Finset.sum_congr rfl fun i hi => by
              rw [Int.ofNat_natAbs_of_nonpos (hn i (hT_sub hi)).le, neg_neg]
          rw [hs, Int.natAbs_neg, Int.natAbs_natCast]
      simp only [List.map_cons, List.sum_cons, List.foldr_cons]
      rw [Finset.sum_union hdisj, hTabs, iht htl_pw fun U hU => hxsub U (List.mem_cons_of_mem _ hU)]

/-- Helper: `Claim 12` inductive piece splitter (`2 ≤ δ ≤ Δ_0 + 1`) returning pairwise-disjoint
`BDS22Part`s of depth `≤ δ - 1` and total weight sum `≤ 5 * k * R` (including `[BDS22-E5]`
`n_{δ-1} = 0`). -/
private theorem claim12_split_step (F : Type) [CommSemiring F] {Δ pΔ nΔ d wpos k R δ : Nat}
    (hΔ : 2 ≤ Δ) (hR : 3 ≤ R) {w : WordSig d}
    (hw : ∀ i : Fin d, w i = (wpos : ℤ) ∨ w i = -((k : ℤ)))
    (hwpos : 1 ≤ wpos) (hk : 1 ≤ k) (hw_le : wpos ≤ k)
    (hpΔ : 1 ≤ pΔ) (hbal : |(pΔ : ℚ) * ((wpos : ℚ) / (k : ℚ)) - (nΔ : ℚ)| ≤ 1)
    (hpd : (pΔ : ℚ) ≤ (d : ℚ)) (hdR : (d : ℚ) ≤ (R : ℚ) ^ bdsG Δ)
    (hδ2 : 2 ≤ δ) (hδtop : δ ≤ bdsDelta0 (R : ℚ) ((wpos : ℚ) / (k : ℚ)) pΔ Δ + 1)
    {S : Finset (Fin d)} (hwS : (signedWeight w S).natAbs ≤ k)
    (hSpos : (posIndices w S).card ≤ bdsPDelta (R : ℚ) ((wpos : ℚ) / (k : ℚ)) pΔ
      (bdsDelta0 (R : ℚ) ((wpos : ℚ) / (k : ℚ)) pΔ Δ) δ)
    (hSneg : (negIndices w S).card ≤ bdsNDelta (R : ℚ) ((wpos : ℚ) / (k : ℚ)) nΔ
      (bdsDelta0 (R : ℚ) ((wpos : ℚ) / (k : ℚ)) pΔ Δ) δ)
    (ih : ∀ T : Finset (Fin d), T.Nonempty → T ⊆ S → (signedWeight w T).natAbs ≤ k →
      (posIndices w T).card ≤ bdsPDelta (R : ℚ) ((wpos : ℚ) / (k : ℚ)) pΔ
        (bdsDelta0 (R : ℚ) ((wpos : ℚ) / (k : ℚ)) pΔ Δ) (δ - 1) →
      (negIndices w T).card ≤ bdsNDelta (R : ℚ) ((wpos : ℚ) / (k : ℚ)) nΔ
        (bdsDelta0 (R : ℚ) ((wpos : ℚ) / (k : ℚ)) pΔ Δ) (δ - 1) →
      ∃ (vpT : WordPairing w T) (fmlT : (WordBit w → Bool) → BDS22Formula F w),
        ∀ τ, (fmlT τ).WellFormed ∧ (fmlT τ).blockSet = T ∧
          (fmlT τ).eval = rankMaxWordPoly F w T vpT τ ∧
          (fmlT τ).prodDepth ≤ δ - 1 ∧
          (fmlT τ).gateCount + 1 ≤ S.card ^ (δ - 1) * 2 ^ (12 * k * (δ - 1) * R)) :
    ∃ parts : List (BDS22Part F w),
      parts.Pairwise (fun a b => Disjoint a.S b.S) ∧
      parts.foldr (fun p acc => p.S ∪ acc) ∅ = S ∧
      (∀ p ∈ parts, ∀ τ, (p.fmlOf τ).prodDepth ≤ δ - 1 ∧
        (p.fmlOf τ).gateCount + 1 ≤ max 1 S.card ^ (δ - 1) * 2 ^ (12 * k * (δ - 1) * R)) ∧
      (parts.map (fun p => (signedWeight w p.S).natAbs)).sum ≤ 5 * k * R := by
  classical
  let α : ℚ := (wpos : ℚ) / (k : ℚ)
  let Rq : ℚ := (R : ℚ)
  let Δ0 := bdsDelta0 Rq α pΔ Δ
  let p' := bdsPDelta Rq α pΔ Δ0 (δ - 1)
  let n' := bdsNDelta Rq α nΔ Δ0 (δ - 1)
  have hδ_le : δ ≤ Δ0 + 1 := hδtop
  have hRq2 : (2 : ℚ) ≤ Rq := by dsimp only [Rq]; exact_mod_cast (by omega : 2 ≤ R)
  have hα_nn : 0 ≤ α := by positivity
  have hp'_pos : 1 ≤ p' := bdsPDelta_pos hRq2 α hpΔ Δ0 (δ - 1)
  have hpowM : ∀ {S' : Finset (Fin d)},
      S'.card ^ (δ - 1) * 2 ^ (12 * k * (δ - 1) * R) ≤
        max 1 S'.card ^ (δ - 1) * 2 ^ (12 * k * (δ - 1) * R) :=
    Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (le_max_right _ _) _)
  by_cases hn'_pos : 1 ≤ n'
  · obtain ⟨Tlist, hTm, hTpw, hTfold, hTsum⟩ :=
      bds22_claim13_partition hΔ hR hw hwpos hk hw_le hpΔ hbal hpd hdR hδ2 hδtop hn'_pos
        S hwS hSpos hSneg
    obtain ⟨ps, hps_map, hps_b⟩ := buildBDSParts
      (P := fun T => T ⊆ S ∧ (posIndices w T).card ≤ p' ∧ (negIndices w T).card ≤ n' ∧
        (signedWeight w T).natAbs ≤ k)
      (fun T hTne hT => by
        obtain ⟨vpT, fmlT, hsp⟩ := ih T hTne hT.1 hT.2.2.2 hT.2.1 hT.2.2.1
        exact ⟨vpT, fmlT, fun τ => ⟨(hsp τ).1, (hsp τ).2.1, (hsp τ).2.2.1,
          (hsp τ).2.2.2.1, (hsp τ).2.2.2.2.trans hpowM⟩⟩)
      Tlist fun T hT => ⟨(hTm T hT).1, hTfold ▸ subset_foldr_of_mem hT,
        (hTm T hT).2.1, (hTm T hT).2.2.1, (hTm T hT).2.2.2⟩
    refine ⟨ps, List.pairwise_map.mp (hps_map ▸ hTpw),
      by rw [foldr_bdsPart_eq, hps_map, hTfold], hps_b, ?_⟩
    have hm : ps.map (fun p => (signedWeight w p.S).natAbs) =
        Tlist.map (fun T => (signedWeight w T).natAbs) := by rw [← hps_map, List.map_map]; rfl
    rw [hm]; exact hTsum
  · have hn0 : n' = 0 := by omega
    have hΔ0 := bdsDelta0_spec hΔ hRq2 α hpΔ hpd hdR
    have hnlt : ¬ Δ0 < δ - 1 := by omega
    have hp'_eq : p' = bdsPMin Rq α (δ - 1) := ite_eq_right hnlt
    have hn'_eq : n' = bdsNatRound ((p' : ℚ) * α) := by
      dsimp only [n', bdsNDelta]; rw [ite_eq_right hnlt, hp'_eq]
    have hr0 : bdsRound ((p' : ℚ) * α) = 0 := by
      have hc := bdsNatRound_cast (mul_nonneg (Nat.cast_nonneg p') hα_nn)
      rw [← hn'_eq, hn0] at hc; exact hc.symm
    have hpa_le : (p' : ℚ) * α ≤ 1 / 2 := by
      have hlt := lt_bdsRatFloor_add_one ((p' : ℚ) * α + 1 / 2)
      have h0q : (bdsRatFloor ((p' : ℚ) * α + 1 / 2) : ℚ) = 0 := by
        change (bdsRound ((p' : ℚ) * α) : ℚ) = 0; exact_mod_cast hr0
      linarith
    have hprev_pos : 0 < bdsFc Rq α (δ - 2) :=
      lt_of_le_of_lt (by positivity) (hΔ0.2.2 (δ - 2) (by omega))
    have hfc_eq : bdsFc Rq α (δ - 1) = α := by
      obtain ⟨t, ht⟩ : ∃ t, δ - 1 = t + 1 := ⟨δ - 2, by omega⟩
      have hneq : bdsFc Rq α t ≠ 0 := by rw [show t = δ - 2 by omega]; exact hprev_pos.ne'
      have hfc_cost : bdsFc Rq α (δ - 1) = bdsCost α p' := by
        rw [hp'_eq, ht]; simp only [bdsFc, bdsPMin, ite_eq_right hneq]
      rw [hfc_cost, bdsCost, bdsDist, show (bdsRound ((p' : ℚ) * α) : ℚ) = 0 from by exact_mod_cast hr0,
        sub_zero, abs_of_nonneg (mul_nonneg (Nat.cast_nonneg p') hα_nn)]
      have hpq : (p' : ℚ) ≠ 0 := by exact_mod_cast (by omega : p' ≠ 0)
      rw [mul_comm, mul_div_cancel_right₀ _ hpq]
    have hP_cost : ((posIndices w S).card : ℚ) * α ≤ 2 * Rq := by
      have hpm := bdsPDelta_mul_fc_le hΔ hRq2 α hpΔ hpd hdR (by omega : 1 ≤ δ) hδtop
      have hcq : ((posIndices w S).card : ℚ) ≤ (bdsPDelta Rq α pΔ Δ0 δ : ℚ) := Nat.cast_le.mpr hSpos
      rw [← hfc_eq]; exact (mul_le_mul_of_nonneg_right hcq (bdsFc_nonneg Rq α (δ - 1))).trans hpm
    have hnz : IsNonzeroWord w := fun i => (hw i).elim (fun h => by omega) (fun h => by omega)
    have hposW_le : posWeight w S ≤ 2 * k * R := by
      have hPw : posWeight w S = (posIndices w S).card * wpos := by
        unfold posWeight
        have hc : ∀ i ∈ posIndices w S, (w i).natAbs = wpos := fun i hi => by
          have := (Finset.mem_filter.mp hi).2; rcases hw i with h | h <;> omega
        rw [Finset.sum_congr rfl hc, Finset.sum_const, smul_eq_mul]
      have hkpos : (0 : ℚ) < (k : ℚ) := Nat.cast_pos.mpr hk
      have hq : (((posIndices w S).card * wpos : Nat) : ℚ) ≤ ((2 * k * R : Nat) : ℚ) := by
        have hm := mul_le_mul_of_nonneg_left hP_cost hkpos.le
        have h1 : (k : ℚ) * (((posIndices w S).card : ℚ) * α) =
            (((posIndices w S).card * wpos : Nat) : ℚ) := by
          dsimp only [α]; push_cast; field_simp [hkpos.ne']
        have h2 : (k : ℚ) * (2 * Rq) = ((2 * k * R : Nat) : ℚ) := by
          dsimp only [Rq]; push_cast; ring
        linarith
      exact hPw ▸ Nat.cast_le.mp hq
    have hnegW_le : negWeight w S ≤ 3 * k * R := by
      have hsw := signedWeight_eq_pos_sub_neg hnz S
      have hle : negWeight w S ≤ posWeight w S + k := by omega
      have hkR : k ≤ k * R := Nat.le_mul_of_pos_right k (by omega)
      linarith [hposW_le, hkR]
    obtain ⟨posChunks, hpc_m, hpc_pw, hpc_fold⟩ := partition_chunks_le p' hp'_pos (posIndices w S)
    obtain ⟨negSings, hns_m, hns_pw, hns_fold⟩ := partition_singletons (negIndices w S)
    obtain ⟨pPos, hpPos_map, hpPos_b⟩ := buildBDSParts
      (P := fun T => T.card ≤ p' ∧ T ⊆ posIndices w S)
      (fun T hTne hT => by
        have hT_pos : (posIndices w T).card ≤ p' :=
          (Finset.card_le_card (Finset.filter_subset _ _)).trans hT.1
        have hT_neg0 : negIndices w T = ∅ := by
          ext i; simp only [negIndices, Finset.mem_filter, Finset.notMem_empty, iff_false, not_and]
          intro hiT; have := (Finset.mem_filter.mp (hT.2 hiT)).2; omega
        have hT_w : (signedWeight w T).natAbs ≤ k := by
          have hsw := signedWeight_eq_pos_sub_neg hnz T
          have hNW : negWeight w T = 0 := by simp [negWeight, hT_neg0]
          have hPW : posWeight w T ≤ p' * wpos := by
            unfold posWeight
            have hc : ∀ i ∈ posIndices w T, (w i).natAbs = wpos := fun i hi => by
              have := (Finset.mem_filter.mp hi).2; rcases hw i with h | h <;> omega
            rw [Finset.sum_congr rfl hc, Finset.sum_const, smul_eq_mul]
            exact Nat.mul_le_mul_right wpos hT_pos
          have hkpos : (0 : ℚ) < (k : ℚ) := Nat.cast_pos.mpr hk
          have hq : ((p' * wpos : Nat) : ℚ) ≤ (k : ℚ) := by
            calc ((p' * wpos : Nat) : ℚ) = (k : ℚ) * ((p' : ℚ) * α) := by
                  dsimp only [α]; push_cast; field_simp [hkpos.ne']
              _ ≤ (k : ℚ) * (1 / 2) := mul_le_mul_of_nonneg_left hpa_le hkpos.le
              _ ≤ (k : ℚ) := by linarith
          have hpw_k : p' * wpos ≤ k := Nat.cast_le.mp hq
          omega
        obtain ⟨vpT, fmlT, hsp⟩ := ih T hTne (hT.2.trans (Finset.filter_subset _ _))
          hT_w hT_pos (by simp [hT_neg0])
        exact ⟨vpT, fmlT, fun τ => ⟨(hsp τ).1, (hsp τ).2.1, (hsp τ).2.2.1,
          (hsp τ).2.2.2.1, (hsp τ).2.2.2.2.trans hpowM⟩⟩)
      posChunks fun T hT => ⟨(hpc_m T hT).1, (hpc_m T hT).2, hpc_fold ▸ subset_foldr_of_mem hT⟩
    obtain ⟨pNeg, hpNeg_map, hpNeg_b⟩ := buildBDSParts
      (P := fun T => T.card = 1 ∧ T ⊆ negIndices w S)
      (pd := δ - 1) (gc := max 1 S.card ^ (δ - 1) * 2 ^ (12 * k * (δ - 1) * R))
      (fun T hTne hT => by
        have hT_pos0 : posIndices w T = ∅ := by
          ext i; simp only [posIndices, Finset.mem_filter, Finset.notMem_empty, iff_false, not_and]
          intro hiT; have := (Finset.mem_filter.mp (hT.2 hiT)).2; omega
        obtain ⟨vpT, fmlT, hsp⟩ := rankMax_uniform_or_zero_part F w T hTne (Or.inl hT_pos0)
        exact ⟨vpT, fmlT, fun τ => ⟨(hsp τ).1, (hsp τ).2.1, (hsp τ).2.2.1,
          (hsp τ).2.2.2.1.trans (by omega), (hsp τ).2.2.2.2.trans (by
            rw [hT.1]
            have h1 : 1 ≤ k * (δ - 1) * R :=
              Nat.mul_pos (Nat.mul_pos hk (by omega)) (by omega)
            have h3 : 3 ≤ 12 * k * (δ - 1) * R := calc
              3 ≤ 12 * 1 := by decide
              _ ≤ 12 * (k * (δ - 1) * R) := Nat.mul_le_mul_left 12 h1
              _ = 12 * k * (δ - 1) * R := by ring
            exact Nat.mul_le_mul
              (Nat.one_le_pow _ _ (Nat.lt_of_lt_of_le Nat.zero_lt_one (le_max_left _ _)))
              ((by decide : 1 * 4 + 1 ≤ 2 ^ 3).trans (Nat.pow_le_pow_right Nat.zero_lt_two h3)))⟩⟩)
      negSings fun T hT => ⟨(hns_m T hT).1, (hns_m T hT).2, hns_fold ▸ subset_foldr_of_mem hT⟩
    refine ⟨pPos ++ pNeg, ?_, ?_, fun p hp τ => (List.mem_append.mp hp).elim
      (fun h => hpPos_b p h τ) (fun h => hpNeg_b p h τ), ?_⟩
    · refine List.pairwise_append.mpr ⟨List.pairwise_map.mp (hpPos_map ▸ hpc_pw),
        List.pairwise_map.mp (hpNeg_map ▸ hns_pw), fun a ha b hb => ?_⟩
      exact (disjoint_posIndices_negIndices w S).mono
        (hpc_fold ▸ subset_foldr_of_mem (hpPos_map ▸ List.mem_map_of_mem ha))
        (hns_fold ▸ subset_foldr_of_mem (hpNeg_map ▸ List.mem_map_of_mem hb))
    · rw [foldr_bdsPart_eq, List.map_append, List.foldr_append, hpPos_map, hpNeg_map,
        foldr_union_init, hpc_fold, hns_fold]
      exact posIndices_union_negIndices hnz S
    · have hp_s := abs_signedWeight_fold_of_sign w (posIndices w S)
        (Or.inl fun i hi => (Finset.mem_filter.mp hi).2) posChunks hpc_pw
        (fun T hT => hpc_fold ▸ subset_foldr_of_mem hT)
      have hn_s := abs_signedWeight_fold_of_sign w (negIndices w S)
        (Or.inr fun i hi => (Finset.mem_filter.mp hi).2) negSings hns_pw
        (fun T hT => hns_fold ▸ subset_foldr_of_mem hT)
      rw [hpc_fold] at hp_s; rw [hns_fold] at hn_s
      have hm1 : pPos.map (fun p => (signedWeight w p.S).natAbs) =
          posChunks.map (fun T => (signedWeight w T).natAbs) := by rw [← hpPos_map, List.map_map]; rfl
      have hm2 : pNeg.map (fun p => (signedWeight w p.S).natAbs) =
          negSings.map (fun T => (signedWeight w T).natAbs) := by rw [← hpNeg_map, List.map_map]; rfl
      simp only [List.map_append, List.sum_append, hm1, hm2, hp_s, hn_s]
      change posWeight w S + negWeight w S ≤ 5 * k * R
      linarith

/-- **Claim 12 (`bds22_claim12_raw`, `[BDS22-E5, E7]`):**
For any nonempty `S ⊆ Fin d` with `|w S| ≤ k`, `|S_+| ≤ p_δ`, and `|S_-| ≤ n_δ` (`1 ≤ δ ≤ Δ_0 + 1`),
constructs `vp` and a `BDS22Formula` of product-depth `≤ δ` and
`gateCount + 1 ≤ S.card ^ δ * 2 ^ (12 * k * δ * R)`. -/
private theorem bds22_claim12_raw (F : Type) [CommSemiring F] {Δ pΔ nΔ d wpos k R : Nat}
    (hΔ : 2 ≤ Δ) (hR : 3 ≤ R) {w : WordSig d}
    (hw : ∀ i : Fin d, w i = (wpos : ℤ) ∨ w i = -((k : ℤ)))
    (hwpos : 1 ≤ wpos) (hk : 1 ≤ k) (hw_le : wpos ≤ k)
    (hpΔ : 1 ≤ pΔ) (hbal : |(pΔ : ℚ) * ((wpos : ℚ) / (k : ℚ)) - (nΔ : ℚ)| ≤ 1)
    (hpd : (pΔ : ℚ) ≤ (d : ℚ)) (hdR : (d : ℚ) ≤ (R : ℚ) ^ bdsG Δ) :
    ∀ δ : Nat, 1 ≤ δ → δ ≤ bdsDelta0 (R : ℚ) ((wpos : ℚ) / (k : ℚ)) pΔ Δ + 1 →
      ∀ S : Finset (Fin d), S.Nonempty → (signedWeight w S).natAbs ≤ k →
        (posIndices w S).card ≤ bdsPDelta (R : ℚ) ((wpos : ℚ) / (k : ℚ)) pΔ
          (bdsDelta0 (R : ℚ) ((wpos : ℚ) / (k : ℚ)) pΔ Δ) δ →
        (negIndices w S).card ≤ bdsNDelta (R : ℚ) ((wpos : ℚ) / (k : ℚ)) nΔ
          (bdsDelta0 (R : ℚ) ((wpos : ℚ) / (k : ℚ)) pΔ Δ) δ →
        ∃ (vp : WordPairing w S) (fml : (WordBit w → Bool) → BDS22Formula F w),
          ∀ τ, (fml τ).WellFormed ∧ (fml τ).blockSet = S ∧
            (fml τ).eval = rankMaxWordPoly F w S vp τ ∧
            (fml τ).prodDepth ≤ δ ∧
            (fml τ).gateCount + 1 ≤ S.card ^ δ * 2 ^ (12 * k * δ * R) := by
  let α : ℚ := (wpos : ℚ) / (k : ℚ)
  let Rq : ℚ := (R : ℚ)
  let Δ0 := bdsDelta0 Rq α pΔ Δ
  have hRq2 : (2 : ℚ) ≤ Rq := by dsimp only [Rq]; exact_mod_cast (by omega : 2 ≤ R)
  intro δ hδ1 hδtop
  induction δ with
  | zero => omega
  | succ δsub ih =>
      intro S hSne hwS hSpos hSneg
      by_cases hbase : δsub = 0
      · subst hbase
        obtain ⟨vp⟩ := WordPairing.exists_of_set w S
        have hpm := bdsPDelta_mul_fc_le hΔ hRq2 α hpΔ hpd hdR (by omega : 1 ≤ 1) hδtop
        have hfc0 : bdsFc Rq α 0 = 1 := rfl
        have hp1_q : (bdsPDelta Rq α pΔ Δ0 1 : ℚ) ≤ ((2 * R : Nat) : ℚ) := by
          have : (bdsPDelta Rq α pΔ Δ0 1 : ℚ) ≤ 2 * Rq := by simpa [hfc0] using hpm
          simpa [Rq] using this
        have hp1_le : bdsPDelta Rq α pΔ Δ0 1 ≤ 2 * R := Nat.cast_le.mp hp1_q
        have hPw : posWeight w S ≤ 2 * R * k := by
          unfold posWeight
          calc ∑ i ∈ posIndices w S, (w i).natAbs
              ≤ ∑ _i ∈ posIndices w S, k := Finset.sum_le_sum fun i hi => by
                have := (Finset.mem_filter.mp hi).2; rcases hw i with h | h <;> omega
            _ = (posIndices w S).card * k := by simp
            _ ≤ 2 * R * k := Nat.mul_le_mul_right k (hSpos.trans hp1_le)
        have hJp : vp.Jplus.card ≤ 4 * k * R := by
          have hmin : min (posWeight w S) (negWeight w S) ≤ 2 * k * R :=
            (min_le_left _ _).trans (by nlinarith)
          nlinarith [vp.card_eq.2]
        refine ⟨vp, rankMaxBaseFormula F w S vp, fun τ => ?_⟩
        have hsp := rankMaxBaseFormula_spec F w S vp τ
        refine ⟨hsp.1, hsp.2.1, hsp.2.2.1, hsp.2.2.2.1, ?_⟩
        have hpow : 2 ^ (vp.Jplus.card + 2) ≤ 2 ^ (12 * k * 1 * R) :=
          Nat.pow_le_pow_right Nat.zero_lt_two (by nlinarith)
        calc (rankMaxBaseFormula F w S vp τ).gateCount + 1
            ≤ max 1 S.card * 2 ^ (vp.Jplus.card + 2) := hsp.2.2.2.2
          _ = S.card * 2 ^ (vp.Jplus.card + 2) := by rw [max_eq_right hSne.card_pos]
          _ ≤ S.card ^ 1 * 2 ^ (12 * k * 1 * R) := by
              rw [pow_one]; exact Nat.mul_le_mul_left _ hpow
      · have ih_sub : ∀ T : Finset (Fin d), T.Nonempty → T ⊆ S → (signedWeight w T).natAbs ≤ k →
            (posIndices w T).card ≤ bdsPDelta Rq α pΔ Δ0 δsub →
            (negIndices w T).card ≤ bdsNDelta Rq α nΔ Δ0 δsub →
            ∃ (vpT : WordPairing w T) (fmlT : (WordBit w → Bool) → BDS22Formula F w),
              ∀ τ, (fmlT τ).WellFormed ∧ (fmlT τ).blockSet = T ∧
                (fmlT τ).eval = rankMaxWordPoly F w T vpT τ ∧
                (fmlT τ).prodDepth ≤ δsub ∧
                (fmlT τ).gateCount + 1 ≤ S.card ^ δsub * 2 ^ (12 * k * δsub * R) := by
          intro T hTne hTS hwT hTp hTn
          obtain ⟨vpT, fmlT, hsp⟩ := ih (by omega) (by omega) T hTne hwT hTp hTn
          exact ⟨vpT, fmlT, fun τ => ⟨(hsp τ).1, (hsp τ).2.1, (hsp τ).2.2.1, (hsp τ).2.2.2.1,
            (hsp τ).2.2.2.2.trans (Nat.mul_le_mul_right _
              (Nat.pow_le_pow_left (Finset.card_le_card hTS) _))⟩⟩
        obtain ⟨parts, hpw, hfold, hbounds, hwsum⟩ :=
          claim12_split_step F hΔ hR hw hwpos hk hw_le hpΔ hbal hpd hdR (by omega : 2 ≤ δsub + 1)
            hδtop hwS hSpos hSneg ih_sub
        let M := S.card ^ δsub * 2 ^ (12 * k * δsub * R)
        have hM_pos : 1 ≤ M := Nat.mul_pos (Nat.pow_pos hSne.card_pos) (Nat.pow_pos Nat.zero_lt_two)
        have hmaxS : max 1 S.card = S.card := max_eq_right hSne.card_pos
        have hbounds' : ∀ p ∈ parts, ∀ τ, (p.fmlOf τ).prodDepth ≤ δsub ∧
            (p.fmlOf τ).gateCount + 1 ≤ M := fun p hp τ => by simpa [hmaxS, M] using hbounds p hp τ
        obtain ⟨vp, fml, hcomb⟩ := combinePartsToDepth F w S hSne parts hpw hfold δsub M
          (5 * k * R) hM_pos (fun p hp τ => (hbounds' p hp τ).1) (fun p hp τ => (hbounds' p hp τ).2)
          hwsum
        refine ⟨vp, fml, fun τ => ⟨(hcomb τ).1, (hcomb τ).2.1, (hcomb τ).2.2.1, (hcomb τ).2.2.2.1,
          (hcomb τ).2.2.2.2.trans ?_⟩⟩
        have hexp_eq : 12 * k * (δsub + 1) * R = 12 * k * R + 12 * k * δsub * R := by ring
        calc S.card * 2 ^ (2 * (5 * k * R) + 2) * (S.card ^ δsub * 2 ^ (12 * k * δsub * R))
            = (S.card * S.card ^ δsub) * (2 ^ (2 * (5 * k * R) + 2) * 2 ^ (12 * k * δsub * R)) := by
              ac_rfl
          _ ≤ S.card ^ (δsub + 1) * (2 ^ (12 * k * R) * 2 ^ (12 * k * δsub * R)) := by
              have h1 : 1 ≤ k * R := Nat.mul_pos hk (by omega)
              exact Nat.mul_le_mul (le_of_eq (pow_succ' S.card δsub).symm)
                (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right Nat.zero_lt_two (by nlinarith)))
          _ = S.card ^ (δsub + 1) * 2 ^ (12 * k * (δsub + 1) * R) := by rw [← pow_add, ← hexp_eq]

/-- Shared two-weight `{a, -b}` subword parameter helper (`hbal : |(pΔ : ℚ) * (a/b) - nΔ| ≤ 1`). -/
private theorem twoWeight_bal_of_bound {d wpos k : Nat} {w : WordSig d}
    (hw : ∀ i : Fin d, w i = (wpos : ℤ) ∨ w i = -((k : ℤ)))
    (hwpos : 1 ≤ wpos) (hk : 1 ≤ k) (hw_le : wpos ≤ k)
    (S : Finset (Fin d)) (hwS : (signedWeight w S).natAbs ≤ k) :
    |((max 1 (posIndices w S).card : Nat) : ℚ) * ((wpos : ℚ) / (k : ℚ)) -
        ((negIndices w S).card : ℚ)| ≤ 1 := by
  let α : ℚ := (wpos : ℚ) / (k : ℚ)
  have hsw := twoWeight_signedWeight_eq hw hwpos hk S
  have hk_pos : (0 : ℚ) < (k : ℚ) := Nat.cast_pos.mpr hk
  have hwS_q : |(signedWeight w S : ℚ)| ≤ (k : ℚ) := by
    have : ((signedWeight w S).natAbs : ℚ) ≤ (k : ℚ) := Nat.cast_le.mpr hwS
    simpa [Int.cast_abs] using this
  have hbase : |((posIndices w S).card : ℚ) * α - ((negIndices w S).card : ℚ)| ≤ 1 := by
    have hm : (k : ℚ) * |((posIndices w S).card : ℚ) * α - ((negIndices w S).card : ℚ)| ≤
        (k : ℚ) * 1 := by
      calc (k : ℚ) * |((posIndices w S).card : ℚ) * α - ((negIndices w S).card : ℚ)|
          = |(k : ℚ) * (((posIndices w S).card : ℚ) * α - ((negIndices w S).card : ℚ))| := by
            rw [abs_mul, abs_of_pos hk_pos]
        _ = |(signedWeight w S : ℚ)| := by rw [← hsw]
        _ ≤ (k : ℚ) * 1 := by linarith
    exact le_of_mul_le_mul_left hm hk_pos
  by_cases hp0 : (posIndices w S).card = 0
  · have hα1 : α ≤ 1 := by dsimp only [α]; rw [div_le_one hk_pos]; exact Nat.cast_le.mpr hw_le
    have hα0 : 0 ≤ α := by positivity
    have hn0 : ((negIndices w S).card : ℚ) ≤ 1 := by simpa [hp0] using hbase
    have hm1 : max 1 (posIndices w S).card = 1 := by rw [hp0]; decide
    rw [hm1, Nat.cast_one, one_mul, abs_le]
    exact ⟨by nlinarith, by nlinarith⟩
  · have hm : max 1 (posIndices w S).card = (posIndices w S).card := max_eq_right (Nat.pos_of_ne_zero hp0)
    rw [hm]; exact hbase

/-- **Claim 12 (`bds22_claim12_formula`, `[BDS22-E5, E7]`):**
Total wrapper over every `S : Finset (Fin d)` producing `vp : WordPairing w S` and a set-multilinear
formula of product-depth `≤ δ` (`1 ≤ δ ≤ Δ_0 + 1`) and
`gateCount + 1 ≤ max 1 S.card ^ δ * 2 ^ (12 * k * δ * R)`. -/
theorem bds22_claim12_formula (F : Type) [CommSemiring F] {Δ pΔ nΔ d wpos k R : Nat}
    (hΔ : 2 ≤ Δ) (hR : 3 ≤ R) {w : WordSig d}
    (hw : ∀ i : Fin d, w i = (wpos : ℤ) ∨ w i = -((k : ℤ)))
    (hwpos : 1 ≤ wpos) (hk : 1 ≤ k) (hw_le : wpos ≤ k)
    (hpΔ : 1 ≤ pΔ) (hbal : |(pΔ : ℚ) * ((wpos : ℚ) / (k : ℚ)) - (nΔ : ℚ)| ≤ 1)
    (hpd : (pΔ : ℚ) ≤ (d : ℚ)) (hdR : (d : ℚ) ≤ (R : ℚ) ^ bdsG Δ)
    {δ : Nat} (hδ1 : 1 ≤ δ) (hδtop : δ ≤ bdsDelta0 (R : ℚ) ((wpos : ℚ) / (k : ℚ)) pΔ Δ + 1)
    (S : Finset (Fin d)) (hwS : (signedWeight w S).natAbs ≤ k)
    (hSpos : (posIndices w S).card ≤ bdsPDelta (R : ℚ) ((wpos : ℚ) / (k : ℚ)) pΔ
      (bdsDelta0 (R : ℚ) ((wpos : ℚ) / (k : ℚ)) pΔ Δ) δ)
    (hSneg : (negIndices w S).card ≤ bdsNDelta (R : ℚ) ((wpos : ℚ) / (k : ℚ)) nΔ
      (bdsDelta0 (R : ℚ) ((wpos : ℚ) / (k : ℚ)) pΔ Δ) δ) :
    ∃ (vp : WordPairing w S) (fml : (WordBit w → Bool) → BDS22Formula F w),
      ∀ τ, (fml τ).WellFormed ∧ (fml τ).blockSet = S ∧
        (fml τ).eval = rankMaxWordPoly F w S vp τ ∧
        (fml τ).prodDepth ≤ δ ∧
        (fml τ).gateCount + 1 ≤ max 1 S.card ^ δ * 2 ^ (12 * k * δ * R) := by
  by_cases hSne : S.Nonempty
  · obtain ⟨vp, fml, hsp⟩ :=
      bds22_claim12_raw F hΔ hR hw hwpos hk hw_le hpΔ hbal hpd hdR δ hδ1 hδtop S hSne hwS hSpos hSneg
    refine ⟨vp, fml, fun τ => ⟨(hsp τ).1, (hsp τ).2.1, (hsp τ).2.2.1, (hsp τ).2.2.2.1, ?_⟩⟩
    rw [max_eq_right hSne.card_pos]; exact (hsp τ).2.2.2.2
  · have hS0 : S = ∅ := Finset.not_nonempty_iff_eq_empty.mp hSne
    subst hS0
    refine ⟨emptyWordPairing w, fun _ => BDS22Formula.const 1, fun τ =>
      ⟨by simp [BDS22Formula.WellFormed], rfl, (rankMaxWordPoly_empty F w τ).symm,
        Nat.zero_le δ, ?_⟩⟩
    have hm : max 1 (∅ : Finset (Fin d)).card = 1 := by simp
    rw [hm, one_pow, one_mul]
    exact (by simp [BDS22Formula.gateCount] : (BDS22Formula.const (1 : F) (w := w)).gateCount + 1 ≤ 2).trans
      ((pow_one 2).symm ▸ Nat.pow_le_pow_right Nat.zero_lt_two
        (by have : 1 ≤ k * δ := Nat.mul_pos hk hδ1; nlinarith))

/-- **Lemma 11 (`bds22_lemma11_twoWeight`):**
Over every field `F`, for any two-weight `{wpos, -k}` word `w` (`1 ≤ wpos ≤ k`), depth `Δ ≥ 2`,
subset `S ⊆ Fin d` with `|w S| ≤ k`, and threshold `R ≥ 3` satisfying `(max 1 d : ℚ) ≤ R ^ bdsG Δ`,
constructs `C : SetMultilinAlgCircuit F w` of product-depth `≤ Δ` and size
`≤ max 1 S.card ^ Δ * 2 ^ (12 * k * Δ * R)` achieving relative rank
`(1 / 2) ^ (signedWeight w S).natAbs`. -/
theorem bds22_lemma11_twoWeight (F : Type) [Field F] {d wpos k Δ R : Nat}
    (hΔ : 2 ≤ Δ) (hR : 3 ≤ R) {w : WordSig d}
    (hw : ∀ i : Fin d, w i = (wpos : ℤ) ∨ w i = -((k : ℤ)))
    (hwpos : 1 ≤ wpos) (hk : 1 ≤ k) (hw_le : wpos ≤ k)
    (hdR : (max 1 d : ℚ) ≤ (R : ℚ) ^ bdsG Δ)
    (S : Finset (Fin d)) (hwS : (signedWeight w S).natAbs ≤ k) :
    ∃ C : SetMultilinAlgCircuit F w,
      C.WellFormed ∧ C.wireSet C.out = S ∧ C.prodDepth ≤ Δ ∧
      C.size ≤ max 1 S.card ^ Δ * 2 ^ (12 * k * Δ * R) ∧
      evalImbalancedRelRank F w S C.eval = (1 / 2 : ℚ) ^ (signedWeight w S).natAbs := by
  have hnz : IsNonzeroWord w := fun i => (hw i).elim (fun h => by omega) (fun h => by omega)
  by_cases hSne : S.Nonempty
  · obtain ⟨i0, _⟩ := hSne
    have hd1 : 1 ≤ d := Nat.lt_of_le_of_lt (Nat.zero_le _) i0.isLt
    have hmaxd : max 1 d = d := max_eq_right hd1
    let α : ℚ := (wpos : ℚ) / (k : ℚ)
    let Rq : ℚ := (R : ℚ)
    have hRq2 : (2 : ℚ) ≤ Rq := by dsimp only [Rq]; exact_mod_cast (by omega : 2 ≤ R)
    let pΔ := max 1 (posIndices w S).card
    let nΔ := (negIndices w S).card
    have hpΔ : 1 ≤ pΔ := le_max_left _ _
    have hpd_d : (pΔ : ℚ) ≤ (d : ℚ) := by
      have h1 : (pΔ : ℚ) ≤ ((max 1 d : Nat) : ℚ) :=
        Nat.cast_le.mpr (max_le_max_left 1 ((Finset.card_le_univ _).trans_eq (Fintype.card_fin d)))
      rwa [hmaxd] at h1
    have hdR' : (d : ℚ) ≤ Rq ^ bdsG Δ := by
      have h1 := cast_max_one_le hdR; rwa [hmaxd] at h1
    have hbal : |(pΔ : ℚ) * α - (nΔ : ℚ)| ≤ 1 := twoWeight_bal_of_bound hw hwpos hk hw_le S hwS
    let Δ0 := bdsDelta0 Rq α pΔ Δ
    have hΔ0 := bdsDelta0_spec hΔ hRq2 α hpΔ hpd_d hdR'
    let δ := Δ0 + 1
    have hSpos : (posIndices w S).card ≤ bdsPDelta Rq α pΔ Δ0 δ := by
      unfold bdsPDelta; rw [ite_eq_left (by omega : Δ0 < δ)]; exact le_max_right _ _
    have hSneg : (negIndices w S).card ≤ bdsNDelta Rq α nΔ Δ0 δ := by
      unfold bdsNDelta; rw [ite_eq_left (by omega : Δ0 < δ)]
    obtain ⟨vp, fml, hsp⟩ := bds22_claim12_formula F hΔ hR hw hwpos hk hw_le hpΔ hbal hpd_d hdR'
      (by omega : 1 ≤ δ) le_rfl S hwS hSpos hSneg
    let f0 := fml (fun _ => false)
    have hf0 := hsp (fun _ => false)
    have hc := bds22Formula_toCircuit_spec f0 hf0.1
    refine ⟨f0.toCircuit, hc.1, hc.2.2.2.2.trans hf0.2.1,
      hc.2.2.2.1.trans_le (hf0.2.2.2.1.trans (by omega)), ?_, ?_⟩
    · have hsz : f0.toCircuit.size ≤ f0.gateCount + 1 := hc.2.1.le
      have hδΔ : δ ≤ Δ := by have := hΔ0.1; omega
      have hkδR : k * δ * R ≤ k * Δ * R := Nat.mul_le_mul_right R (Nat.mul_le_mul_left k hδΔ)
      exact hsz.trans (hf0.2.2.2.2.trans (Nat.mul_le_mul
        (Nat.pow_le_pow_right (Nat.lt_of_lt_of_le Nat.zero_lt_one (le_max_left _ _)) hδΔ)
        (Nat.pow_le_pow_right Nat.zero_lt_two (by nlinarith))))
    · rw [hc.2.2.1, hf0.2.2.1]; exact (bds22_p1_rankMaxWordPoly F hnz S vp _).2
  · have hS0 : S = ∅ := Finset.not_nonempty_iff_eq_empty.mp hSne
    subst hS0
    let f0 : BDS22Formula F w := BDS22Formula.const 1
    have hwf0 : f0.WellFormed := by simp [f0, BDS22Formula.WellFormed]
    have hc := bds22Formula_toCircuit_spec f0 hwf0
    have hsz : f0.toCircuit.size ≤ 2 := by simpa [f0, BDS22Formula.gateCount] using hc.2.1.le
    have h2pow : 2 ≤ max 1 (∅ : Finset (Fin d)).card ^ Δ * 2 ^ (12 * k * Δ * R) := by
      have : 1 ≤ k * Δ * R := Nat.mul_pos (Nat.mul_pos hk (by omega)) (by omega)
      simpa using Nat.pow_le_pow_right Nat.zero_lt_two (by nlinarith : 1 ≤ 12 * k * Δ * R)
    refine ⟨f0.toCircuit, hc.1, hc.2.2.2.2, hc.2.2.2.1.trans_le (Nat.zero_le _),
      hsz.trans h2pow, ?_⟩
    rw [hc.2.2.1]
    simpa [f0, BDS22Formula.eval, rankMaxWordPoly_empty] using
      (bds22_p1_rankMaxWordPoly F hnz ∅ (emptyWordPairing w) (fun _ => false)).2

/-- Helper producing `Claim 15` `P_Δ` depth-`(Δ - 1)` `BDS22Part`s for one `{a, -b}` block
`T ⊆ S` (`2 ≤ Δ`). -/
private theorem claim15_pdelta_ab (F : Type) [CommSemiring F] {d a b k Δ R : Nat}
    (hΔ : 2 ≤ Δ) (hR : 3 ≤ R) (ha : 1 ≤ a) (hab : a ≤ b) (hbk : b ≤ k)
    {w : WordSig d} (S T : Finset (Fin d)) (hTS : T ⊆ S) (hTne : T.Nonempty)
    (hw_ab : ∀ i ∈ T, w i = (a : ℤ) ∨ w i = -((b : ℤ)))
    (hwT : (signedWeight w T).natAbs ≤ b) (hdR : (max 1 d : ℚ) ≤ (R : ℚ) ^ bdsG Δ) :
    ∃ ps : List (BDS22Part F w),
      ps.Pairwise (fun x y => Disjoint x.S y.S) ∧
      ps.foldr (fun p acc => p.S ∪ acc) ∅ = T ∧
      (∀ p ∈ ps, ∀ τ, (p.fmlOf τ).prodDepth ≤ Δ - 1 ∧
        (p.fmlOf τ).gateCount + 1 ≤ max 1 S.card ^ (Δ - 1) * 2 ^ (12 * k * (Δ - 1) * R)) ∧
      (ps.map (fun p => (signedWeight w p.S).natAbs)).sum ≤ 5 * k * R := by
  classical
  have hk1 : 1 ≤ k := ha.trans (hab.trans hbk)
  let w' : WordSig d := fun i => if i ∈ T then w i else (a : ℤ)
  have hagree : ∀ i ∈ T, w' i = w i := fun i hi => ite_eq_left hi
  have hw' : ∀ i : Fin d, w' i = (a : ℤ) ∨ w' i = -((b : ℤ)) := fun i => by
    by_cases hi : i ∈ T <;> simp [w', hi]; exact hw_ab i hi
  have hsw_eq : signedWeight w' T = signedWeight w T := Finset.sum_congr rfl fun i hi => hagree i hi
  have hwT' : (signedWeight w' T).natAbs ≤ b := by rw [hsw_eq]; exact hwT
  let α : ℚ := (a : ℚ) / (b : ℚ)
  let Rq : ℚ := (R : ℚ)
  have hRq2 : (2 : ℚ) ≤ Rq := by dsimp only [Rq]; exact_mod_cast (by omega : 2 ≤ R)
  have hd1 : 1 ≤ d := Nat.lt_of_le_of_lt (Nat.zero_le _) hTne.choose.isLt
  have hmaxd : max 1 d = d := max_eq_right hd1
  let pΔ := max 1 (posIndices w' T).card
  let nΔ := (negIndices w' T).card
  have hpΔ : 1 ≤ pΔ := le_max_left _ _
  have hpd_d : (pΔ : ℚ) ≤ (d : ℚ) := by
    have h1 : (pΔ : ℚ) ≤ ((max 1 d : Nat) : ℚ) :=
      Nat.cast_le.mpr (max_le_max_left 1 ((Finset.card_le_univ _).trans_eq (Fintype.card_fin d)))
    rwa [hmaxd] at h1
  have hdR' : (d : ℚ) ≤ Rq ^ bdsG Δ := by
    have h1 := cast_max_one_le hdR; rwa [hmaxd] at h1
  have hbal : |(pΔ : ℚ) * α - (nΔ : ℚ)| ≤ 1 :=
    twoWeight_bal_of_bound hw' ha (ha.trans hab) hab T hwT'
  let Δ0 := bdsDelta0 Rq α pΔ Δ
  have hΔ0 := bdsDelta0_spec hΔ hRq2 α hpΔ hpd_d hdR'
  by_cases hΔ0_zero : Δ0 = 0
  · obtain ⟨vp'⟩ := WordPairing.exists_of_set w' T
    have hpm := bdsPDelta_mul_fc_le hΔ hRq2 α hpΔ hpd_d hdR' (by omega : 1 ≤ 1)
      (by change 1 ≤ Δ0 + 1; omega)
    have hfc0 : bdsFc Rq α 0 = 1 := rfl
    have hp1_q : (pΔ : ℚ) ≤ ((2 * R : Nat) : ℚ) := by
      have hpd1 : bdsPDelta Rq α pΔ Δ0 1 = pΔ := by
        unfold bdsPDelta; exact ite_eq_left (by omega : Δ0 < 1)
      change (bdsPDelta Rq α pΔ Δ0 1 : ℚ) * bdsFc Rq α 0 ≤ 2 * Rq at hpm
      rw [hpd1, hfc0, mul_one] at hpm
      simpa [Rq] using hpm
    have hp1_le : pΔ ≤ 2 * R := Nat.cast_le.mp hp1_q
    have hPw : posWeight w' T ≤ 2 * R * b := by
      unfold posWeight
      calc ∑ i ∈ posIndices w' T, (w' i).natAbs
          ≤ ∑ _i ∈ posIndices w' T, b := Finset.sum_le_sum fun i hi => by
            have := (Finset.mem_filter.mp hi).2; rcases hw' i with h | h <;> omega
        _ = (posIndices w' T).card * b := by simp
        _ ≤ pΔ * b := Nat.mul_le_mul_right b (le_max_right _ _)
        _ ≤ 2 * R * b := Nat.mul_le_mul_right b hp1_le
    have hJp : vp'.Jplus.card ≤ 4 * b * R := by
      have hmin : min (posWeight w' T) (negWeight w' T) ≤ 2 * b * R :=
        (min_le_left _ _).trans (by nlinarith)
      nlinarith [vp'.card_eq.2]
    obtain ⟨vp, fml, htr⟩ := transfer_subword_part F hagree vp' (rankMaxBaseFormula F w' T vp')
      fun τ' => rankMaxBaseFormula_spec F w' T vp' τ'
    refine ⟨[⟨T, vp, fml, hTne, fun τ => (htr τ).1, fun τ => (htr τ).2.1,
        fun τ => (htr τ).2.2.1⟩],
      List.pairwise_singleton _ _, by simp, fun p hp τ => ?_, ?_⟩
    · simp only [List.mem_singleton] at hp; subst hp
      refine ⟨(htr τ).2.2.2.1.trans (by omega), (htr τ).2.2.2.2.trans ?_⟩
      have hc : max 1 T.card ≤ max 1 S.card := max_le_max_left 1 (Finset.card_le_card hTS)
      have hsc : max 1 T.card ≤ max 1 S.card ^ (Δ - 1) := by
        have hM1 : 1 ≤ max 1 S.card ^ (Δ - 2) :=
          Nat.one_le_pow _ _ (Nat.lt_of_lt_of_le Nat.zero_lt_one (le_max_left _ _))
        calc max 1 T.card ≤ max 1 S.card * 1 := by simpa using hc
          _ ≤ max 1 S.card * max 1 S.card ^ (Δ - 2) := Nat.mul_le_mul_left _ hM1
          _ = max 1 S.card ^ (Δ - 1) := by rw [show Δ - 1 = (Δ - 2) + 1 from by omega, pow_succ']
      have hexp : b * R ≤ k * (Δ - 1) * R :=
        Nat.mul_le_mul_right R (by simpa using Nat.mul_le_mul hbk (by omega : 1 ≤ Δ - 1))
      exact Nat.mul_le_mul hsc (Nat.pow_le_pow_right Nat.zero_lt_two (by nlinarith))
    · simp only [List.map_singleton, List.sum_singleton]
      exact hwT.trans (hbk.trans (by nlinarith))
  · have hΔ0_pos : 1 ≤ Δ0 := Nat.pos_of_ne_zero hΔ0_zero
    let δ := Δ0 + 1
    have hSpos : (posIndices w' T).card ≤ bdsPDelta Rq α pΔ Δ0 δ := by
      unfold bdsPDelta; rw [ite_eq_left (by omega : Δ0 < δ)]; exact le_max_right _ _
    have hSneg : (negIndices w' T).card ≤ bdsNDelta Rq α nΔ Δ0 δ := by
      unfold bdsNDelta; rw [ite_eq_left (by omega : Δ0 < δ)]
    have ih_raw := bds22_claim12_raw F hΔ hR hw' ha (ha.trans hab) hab hpΔ hbal hpd_d hdR'
      Δ0 hΔ0_pos (by omega : Δ0 ≤ Δ0 + 1)
    have ih_sub : ∀ U : Finset (Fin d), U.Nonempty → U ⊆ T → (signedWeight w' U).natAbs ≤ b →
        (posIndices w' U).card ≤ bdsPDelta Rq α pΔ Δ0 (δ - 1) →
        (negIndices w' U).card ≤ bdsNDelta Rq α nΔ Δ0 (δ - 1) →
        ∃ (vpU : WordPairing w' U) (fmlU : (WordBit w' → Bool) → BDS22Formula F w'),
          ∀ τ, (fmlU τ).WellFormed ∧ (fmlU τ).blockSet = U ∧
            (fmlU τ).eval = rankMaxWordPoly F w' U vpU τ ∧
            (fmlU τ).prodDepth ≤ δ - 1 ∧
            (fmlU τ).gateCount + 1 ≤ T.card ^ (δ - 1) * 2 ^ (12 * b * (δ - 1) * R) := by
      intro U hUne hUT hwU hUp hUn
      obtain ⟨vpU, fmlU, hsp⟩ := ih_raw U hUne hwU (by simpa [δ] using hUp) (by simpa [δ] using hUn)
      exact ⟨vpU, fmlU, fun τ => ⟨(hsp τ).1, (hsp τ).2.1, (hsp τ).2.2.1,
        by simpa [δ] using (hsp τ).2.2.2.1,
        (hsp τ).2.2.2.2.trans (Nat.mul_le_mul_right _
          (by simpa [δ] using Nat.pow_le_pow_left (Finset.card_le_card hUT) Δ0))⟩⟩
    obtain ⟨ps', hpw', hfold', hb', hsum'⟩ := claim12_split_step F hΔ hR hw' ha (ha.trans hab)
      hab hpΔ hbal hpd_d hdR' (by omega : 2 ≤ δ) le_rfl hwT' hSpos hSneg ih_sub
    obtain ⟨ys, hys_map, hys_b⟩ := xformBDSParts
      (Q := fun p : BDS22Part F w' => p.S ⊆ T ∧ ∀ τ', (p.fmlOf τ').prodDepth ≤ δ - 1 ∧
        (p.fmlOf τ').gateCount + 1 ≤ max 1 T.card ^ (δ - 1) * 2 ^ (12 * b * (δ - 1) * R))
      (pd := Δ - 1) (gc := max 1 S.card ^ (Δ - 1) * 2 ^ (12 * k * (Δ - 1) * R))
      (fun p hp => by
        obtain ⟨vpQ, fmlQ, htr⟩ := transfer_subword_part F (fun i hi => hagree i (hp.1 hi))
          p.vp p.fmlOf fun τ' => ⟨p.hwf τ', p.hbs τ', p.heval τ', hp.2 τ'⟩
        have hδm1 : δ - 1 ≤ Δ - 1 := by have := hΔ0.1; omega
        have hcexp : b * (δ - 1) * R ≤ k * (Δ - 1) * R :=
          Nat.mul_le_mul_right R (Nat.mul_le_mul hbk hδm1)
        exact ⟨vpQ, fmlQ, fun τ => ⟨(htr τ).1, (htr τ).2.1, (htr τ).2.2.1,
          (htr τ).2.2.2.1.trans hδm1, (htr τ).2.2.2.2.trans (Nat.mul_le_mul
            ((Nat.pow_le_pow_left (max_le_max_left 1 (Finset.card_le_card hTS)) _).trans
              (Nat.pow_le_pow_right (Nat.lt_of_lt_of_le Nat.zero_lt_one (le_max_left _ _))
                hδm1))
            (Nat.pow_le_pow_right Nat.zero_lt_two (by linarith)))⟩⟩)
      ps' fun p hp => ⟨by
        rw [← hfold']
        simpa [foldr_bdsPart_eq] using subset_foldr_of_mem (List.mem_map.mpr ⟨p, hp, rfl⟩),
        hb' p hp⟩
    refine ⟨ys, List.pairwise_map.mp (hys_map ▸ List.pairwise_map.mpr hpw'),
      by rw [foldr_bdsPart_eq ys, hys_map, ← foldr_bdsPart_eq ps', hfold'], hys_b, ?_⟩
    rw [sum_abs_signedWeight_map_eq hys_map (fun A hA => by
      rcases List.mem_map.mp hA with ⟨p, hp, rfl⟩
      have hpT : p.S ⊆ T := by
        rw [← hfold', foldr_bdsPart_eq]
        exact subset_foldr_of_mem (List.mem_map.mpr ⟨p, hp, rfl⟩)
      exact congrArg Int.natAbs (Finset.sum_congr rfl fun i hi => (hagree i (hpT hi)).symm))]
    exact hsum'.trans (by nlinarith)

/-- Helper constructing a depth-`(Δ - 1)` `BDS22Part` list for one `{a, -b}` block `T`
(`Q_Δ` branch, `2 ≤ Δ`). -/
private theorem claim15_qdelta_ab (F : Type) [CommSemiring F] {d a b k Δ Rprev : Nat}
    (hΔ : 2 ≤ Δ) (hR : 3 ≤ Rprev) (ha : 1 ≤ a) (hab : a ≤ b) (hbk : b ≤ k)
    {w : WordSig d} (S T : Finset (Fin d)) (hTS : T ⊆ S) (hTne : T.Nonempty)
    (hw_ab : ∀ i ∈ T, w i = (a : ℤ) ∨ w i = -((b : ℤ)))
    (hwT : (signedWeight w T).natAbs ≤ b) (hdR : (max 1 d : ℚ) ≤ (Rprev : ℚ) ^ bdsG (Δ - 1)) :
    ∃ ps : List (BDS22Part F w),
      ps.Pairwise (fun x y => Disjoint x.S y.S) ∧
      ps.foldr (fun p acc => p.S ∪ acc) ∅ = T ∧
      (∀ p ∈ ps, ∀ τ, (p.fmlOf τ).prodDepth ≤ Δ - 1 ∧
        (p.fmlOf τ).gateCount + 1 ≤ max 1 S.card ^ (Δ - 1) * 2 ^ (12 * k * (Δ - 1) * Rprev)) ∧
      (ps.map (fun p => (signedWeight w p.S).natAbs)).sum ≤ k := by
  classical
  have hk1 : 1 ≤ k := ha.trans (hab.trans hbk)
  let w' : WordSig d := fun i => if i ∈ T then w i else (a : ℤ)
  have hagree : ∀ i ∈ T, w' i = w i := fun i hi => ite_eq_left hi
  have hw' : ∀ i : Fin d, w' i = (a : ℤ) ∨ w' i = -((b : ℤ)) := fun i => by
    by_cases hi : i ∈ T <;> simp [w', hi]; exact hw_ab i hi
  have hsw_eq : signedWeight w' T = signedWeight w T := Finset.sum_congr rfl fun i hi => hagree i hi
  have hwT' : (signedWeight w' T).natAbs ≤ b := by rw [hsw_eq]; exact hwT
  have hsingle : ∀ (vp : WordPairing w T) (fml : (WordBit w → Bool) → BDS22Formula F w),
      (∀ τ, (fml τ).WellFormed ∧ (fml τ).blockSet = T ∧
        (fml τ).eval = rankMaxWordPoly F w T vp τ ∧
        (fml τ).prodDepth ≤ Δ - 1 ∧
        (fml τ).gateCount + 1 ≤ max 1 S.card ^ (Δ - 1) * 2 ^ (12 * k * (Δ - 1) * Rprev)) →
      ∃ ps : List (BDS22Part F w),
        ps.Pairwise (fun x y => Disjoint x.S y.S) ∧
        ps.foldr (fun p acc => p.S ∪ acc) ∅ = T ∧
        (∀ p ∈ ps, ∀ τ, (p.fmlOf τ).prodDepth ≤ Δ - 1 ∧
          (p.fmlOf τ).gateCount + 1 ≤ max 1 S.card ^ (Δ - 1) * 2 ^ (12 * k * (Δ - 1) * Rprev)) ∧
        (ps.map (fun p => (signedWeight w p.S).natAbs)).sum ≤ k := fun vp fml hsp =>
    ⟨[⟨T, vp, fml, hTne, fun τ => (hsp τ).1, fun τ => (hsp τ).2.1, fun τ => (hsp τ).2.2.1⟩],
      List.pairwise_singleton _ _, by simp, fun p hp τ => by
        simp only [List.mem_singleton] at hp; subst hp; exact ⟨(hsp τ).2.2.2.1, (hsp τ).2.2.2.2⟩,
      by simp only [List.map_singleton, List.sum_singleton]; exact hwT.trans hbk⟩
  by_cases hΔ2 : Δ = 2
  · subst hΔ2
    obtain ⟨vp'⟩ := WordPairing.exists_of_set w' T
    have hd_q : (d : ℚ) ≤ (Rprev : ℚ) := by
      have : (max 1 d : ℚ) ≤ (Rprev : ℚ) := by simpa [bdsG_one] using hdR
      exact (le_max_right 1 (d : ℚ)).trans this
    have hd_le_R : d ≤ Rprev := Nat.cast_le.mp hd_q
    have hPw : posWeight w' T ≤ Rprev * b := by
      unfold posWeight
      calc ∑ i ∈ posIndices w' T, (w' i).natAbs
          ≤ ∑ _i ∈ posIndices w' T, b := Finset.sum_le_sum fun i hi => by
            have := (Finset.mem_filter.mp hi).2; rcases hw' i with h | h <;> omega
        _ = (posIndices w' T).card * b := by simp
        _ ≤ d * b := Nat.mul_le_mul_right b ((Finset.card_le_univ _).trans_eq (Fintype.card_fin d))
        _ ≤ Rprev * b := Nat.mul_le_mul_right b hd_le_R
    have hJp : vp'.Jplus.card ≤ 2 * b * Rprev := by
      have hmin : min (posWeight w' T) (negWeight w' T) ≤ b * Rprev :=
        (min_le_left _ _).trans (by nlinarith)
      nlinarith [vp'.card_eq.2]
    obtain ⟨vp, fml, htr⟩ := transfer_subword_part F hagree vp' (rankMaxBaseFormula F w' T vp')
      fun τ' => rankMaxBaseFormula_spec F w' T vp' τ'
    refine hsingle vp fml fun τ => ⟨(htr τ).1, (htr τ).2.1, (htr τ).2.2.1,
      by simpa using (htr τ).2.2.2.1, (htr τ).2.2.2.2.trans ?_⟩
    have hc : max 1 T.card ≤ max 1 S.card := max_le_max_left 1 (Finset.card_le_card hTS)
    have hbr : b * Rprev ≤ k * Rprev := Nat.mul_le_mul_right Rprev hbk
    simpa using Nat.mul_le_mul hc (Nat.pow_le_pow_right Nat.zero_lt_two (by nlinarith))
  · have hΔ3 : 2 ≤ Δ - 1 := by omega
    have hd1 : 1 ≤ d := Nat.lt_of_le_of_lt (Nat.zero_le _) hTne.choose.isLt
    have hmaxd : max 1 d = d := max_eq_right hd1
    let α : ℚ := (a : ℚ) / (b : ℚ)
    let Rq : ℚ := (Rprev : ℚ)
    have hRq2 : (2 : ℚ) ≤ Rq := by dsimp only [Rq]; exact_mod_cast (by omega : 2 ≤ Rprev)
    let pΔ := max 1 (posIndices w' T).card
    let nΔ := (negIndices w' T).card
    have hpΔ : 1 ≤ pΔ := le_max_left _ _
    have hpd_d : (pΔ : ℚ) ≤ (d : ℚ) := by
      have h1 : (pΔ : ℚ) ≤ ((max 1 d : Nat) : ℚ) :=
        Nat.cast_le.mpr (max_le_max_left 1 ((Finset.card_le_univ _).trans_eq (Fintype.card_fin d)))
      rwa [hmaxd] at h1
    have hdR' : (d : ℚ) ≤ Rq ^ bdsG (Δ - 1) := by
      have h1 := cast_max_one_le hdR; rwa [hmaxd] at h1
    have hbal : |(pΔ : ℚ) * α - (nΔ : ℚ)| ≤ 1 :=
      twoWeight_bal_of_bound hw' ha (ha.trans hab) hab T hwT'
    let Δ0 := bdsDelta0 Rq α pΔ (Δ - 1)
    have hΔ0 := bdsDelta0_spec hΔ3 hRq2 α hpΔ hpd_d hdR'
    let δ := Δ0 + 1
    have hSpos : (posIndices w' T).card ≤ bdsPDelta Rq α pΔ Δ0 δ := by
      unfold bdsPDelta; rw [ite_eq_left (by omega : Δ0 < δ)]; exact le_max_right _ _
    have hSneg : (negIndices w' T).card ≤ bdsNDelta Rq α nΔ Δ0 δ := by
      unfold bdsNDelta; rw [ite_eq_left (by omega : Δ0 < δ)]
    obtain ⟨vp', fml', hsp⟩ := bds22_claim12_raw F hΔ3 hR hw' ha (ha.trans hab) hab hpΔ hbal
      hpd_d hdR' δ (by omega : 1 ≤ δ) le_rfl T hTne hwT' hSpos hSneg
    obtain ⟨vp, fml, htr⟩ := transfer_subword_part F hagree vp' fml' hsp
    have hδ_le : δ ≤ Δ - 1 := by have := hΔ0.1; omega
    have hcexp : b * δ * Rprev ≤ k * (Δ - 1) * Rprev :=
      Nat.mul_le_mul_right Rprev (Nat.mul_le_mul hbk hδ_le)
    refine hsingle vp fml fun τ => ⟨(htr τ).1, (htr τ).2.1, (htr τ).2.2.1,
      (htr τ).2.2.2.1.trans hδ_le, (htr τ).2.2.2.2.trans ?_⟩
    exact Nat.mul_le_mul
      ((Nat.pow_le_pow_left ((Finset.card_le_card hTS).trans (le_max_right _ _)) δ).trans
        (Nat.pow_le_pow_right (Nat.lt_of_lt_of_le Nat.zero_lt_one (le_max_left _ _)) hδ_le))
      (Nat.pow_le_pow_right Nat.zero_lt_two (by linarith))

/-- Shared `Claim 15` block-lifter across any `IsTwoWeightBlock` (uniform-sign leaf or `{a, -b}` /
`{b, -a}` symmetry via `flip_word_part`). -/
private theorem claim15_lift_ab_block (F : Type) [CommSemiring F] {d k Δ W E : Nat}
    (hΔ : 2 ≤ Δ) (_hk : 1 ≤ k) (hkW : k ≤ W) (hE : 3 ≤ E)
    {w : WordSig d} (S T : Finset (Fin d)) (hTS : T ⊆ S) (hblk : IsTwoWeightBlock w k T)
    (blockAB : ∀ {a b : Nat}, 1 ≤ a → a ≤ b → b ≤ k → ∀ {u : WordSig d},
      (∀ i ∈ T, u i = (a : ℤ) ∨ u i = -((b : ℤ))) → (signedWeight u T).natAbs ≤ b →
      ∃ ps : List (BDS22Part F u),
        ps.Pairwise (fun x y => Disjoint x.S y.S) ∧
        ps.foldr (fun p acc => p.S ∪ acc) ∅ = T ∧
        (∀ p ∈ ps, ∀ τ, (p.fmlOf τ).prodDepth ≤ Δ - 1 ∧
          (p.fmlOf τ).gateCount + 1 ≤ max 1 S.card ^ (Δ - 1) * 2 ^ E) ∧
        (ps.map (fun p => (signedWeight u p.S).natAbs)).sum ≤ W) :
    ∃ ps : List (BDS22Part F w),
      ps.Pairwise (fun x y => Disjoint x.S y.S) ∧
      ps.foldr (fun p acc => p.S ∪ acc) ∅ = T ∧
      (∀ p ∈ ps, ∀ τ, (p.fmlOf τ).prodDepth ≤ Δ - 1 ∧
        (p.fmlOf τ).gateCount + 1 ≤ max 1 S.card ^ (Δ - 1) * 2 ^ E) ∧
      (ps.map (fun p => (signedWeight w p.S).natAbs)).sum ≤ W := by
  classical
  by_cases hpn0 : posIndices w T = ∅ ∨ negIndices w T = ∅
  · obtain ⟨vp, fml, hsp⟩ := rankMax_uniform_or_zero_part F w T hblk.1 hpn0
    refine ⟨[⟨T, vp, fml, hblk.1, fun τ => (hsp τ).1, fun τ => (hsp τ).2.1,
        fun τ => (hsp τ).2.2.1⟩],
      List.pairwise_singleton _ _, by simp, fun p hp τ => ?_, ?_⟩
    · simp only [List.mem_singleton] at hp; subst hp
      refine ⟨(hsp τ).2.2.2.1.trans (by omega), (hsp τ).2.2.2.2.trans ?_⟩
      have hc : T.card ≤ max 1 S.card := (Finset.card_le_card hTS).trans (le_max_right _ _)
      have hsc : max 1 S.card ≤ max 1 S.card ^ (Δ - 1) := by
        have hM1 : 1 ≤ max 1 S.card ^ (Δ - 2) :=
          Nat.one_le_pow _ _ (Nat.lt_of_lt_of_le Nat.zero_lt_one (le_max_left _ _))
        calc max 1 S.card = max 1 S.card * 1 := (mul_one _).symm
          _ ≤ max 1 S.card * max 1 S.card ^ (Δ - 2) := Nat.mul_le_mul_left _ hM1
          _ = max 1 S.card ^ (Δ - 1) := by rw [show Δ - 1 = (Δ - 2) + 1 from by omega, pow_succ']
      calc T.card * 4 + 1 ≤ max 1 S.card * 4 + 1 := Nat.add_le_add_right (Nat.mul_le_mul_right 4 hc) 1
        _ ≤ max 1 S.card * 5 := by have := le_max_left 1 S.card; nlinarith
        _ ≤ max 1 S.card ^ (Δ - 1) * 2 ^ E := Nat.mul_le_mul hsc
            ((by decide : 5 ≤ 2 ^ 3).trans (Nat.pow_le_pow_right Nat.zero_lt_two hE))
    · simp only [List.map_singleton, List.sum_singleton]; exact hblk.2.1.trans hkW
  · rcases hblk.2.2 with hp | hn | ⟨a, b, ha, hab, hbk, hcases, hwb⟩
    · exfalso; apply hpn0; right
      ext i; simp only [negIndices, Finset.mem_filter, Finset.notMem_empty, iff_false, not_and]
      intro hi; have := hp i hi; omega
    · exfalso; apply hpn0; left
      ext i; simp only [posIndices, Finset.mem_filter, Finset.notMem_empty, iff_false, not_and]
      intro hi; have := hn i hi; omega
    · rcases hcases with hw1 | hw2
      · exact blockAB ha hab hbk hw1 hwb
      · have hw_neg : ∀ i ∈ T, negateWord w i = (a : ℤ) ∨ negateWord w i = -((b : ℤ)) := fun i hi =>
          by unfold negateWord; rcases hw2 i hi with h | h <;> omega
        have hwb_neg : (signedWeight (negateWord w) T).natAbs ≤ b := by
          have hs : signedWeight (negateWord w) T = -signedWeight w T := by
            unfold signedWeight negateWord; simp [Finset.sum_neg_distrib]
          simpa [hs] using hwb
        obtain ⟨psN, hpwN, hfoldN, hbN, hsumN⟩ := blockAB ha hab hbk hw_neg hwb_neg
        obtain ⟨ys, hys_m, hys_b⟩ := xformBDSParts
          (Q := fun p : BDS22Part F (negateWord w) =>
            ∀ τN, (p.fmlOf τN).prodDepth ≤ Δ - 1 ∧
              (p.fmlOf τN).gateCount + 1 ≤ max 1 S.card ^ (Δ - 1) * 2 ^ E)
          (fun p hp => flip_word_part F p.vp p.fmlOf
            fun τN => ⟨p.hwf τN, p.hbs τN, p.heval τN, hp τN⟩)
          psN hbN
        refine ⟨ys, List.pairwise_map.mp (hys_m ▸ List.pairwise_map.mpr hpwN),
          by rw [foldr_bdsPart_eq ys, hys_m, ← foldr_bdsPart_eq psN, hfoldN], hys_b, ?_⟩
        rw [sum_abs_signedWeight_map_eq hys_m (fun A _ => by
          have hs : signedWeight (negateWord w) A = -signedWeight w A := by
            unfold signedWeight negateWord; simp [Finset.sum_neg_distrib]
          simp [hs])]
        exact hsumN

/-- Shared helper for `Claim 15`: flattens a per-block `List (BDS22Part F w)` builder across a
`Lemma 14` partition into a `BDS22Formula F w` achieving maximum relative rank `(1 / 2) ^ |w S|`. -/
private theorem claim15_compose_formula (F : Type) [Field F] {d : Nat} {w : WordSig d}
    (hw_nz : IsNonzeroWord w) (S : Finset (Fin d)) (Δ M W E : Nat) (hΔ : 2 ≤ Δ) (hM : 1 ≤ M)
    (Tlist : List (Finset (Fin d))) (hpwT : Tlist.Pairwise Disjoint)
    (hfoldT : Tlist.foldr (fun T acc => T ∪ acc) ∅ = S)
    (blockFn : ∀ T : Finset (Fin d), T ⊆ S → T ∈ Tlist →
      ∃ ps : List (BDS22Part F w),
        ps.Pairwise (fun a b => Disjoint a.S b.S) ∧
        ps.foldr (fun p acc => p.S ∪ acc) ∅ = T ∧
        (∀ p ∈ ps, ∀ τ, (p.fmlOf τ).prodDepth ≤ Δ - 1 ∧ (p.fmlOf τ).gateCount + 1 ≤ M) ∧
        (ps.map (fun p => (signedWeight w p.S).natAbs)).sum ≤ W)
    (hW_bound : Tlist.length * W ≤ E)
    (hSne : S.Nonempty) :
    ∃ f0 : BDS22Formula F w,
      f0.WellFormed ∧ f0.blockSet = S ∧ f0.prodDepth ≤ Δ ∧
      f0.gateCount + 1 ≤ max 1 S.card * 2 ^ (2 * E + 2) * M ∧
      evalImbalancedRelRank F w S f0.eval = (1 / 2 : ℚ) ^ (signedWeight w S).natAbs := by
  have buildAll : ∀ ts : List (Finset (Fin d)),
      (∀ T ∈ ts, T ⊆ S ∧ T ∈ Tlist) → ts.Pairwise Disjoint →
      ∃ ps : List (BDS22Part F w),
        ps.Pairwise (fun a b => Disjoint a.S b.S) ∧
        ps.foldr (fun p acc => p.S ∪ acc) ∅ = ts.foldr (· ∪ ·) ∅ ∧
        (∀ p ∈ ps, ∀ τ, (p.fmlOf τ).prodDepth ≤ Δ - 1 ∧ (p.fmlOf τ).gateCount + 1 ≤ M) ∧
        (ps.map (fun p => (signedWeight w p.S).natAbs)).sum ≤ ts.length * W := by
    intro ts htm htpw
    induction ts with
    | nil => exact ⟨[], List.Pairwise.nil, rfl, (fun _ h => by cases h), by simp⟩
    | cons T rest ih =>
        rcases List.pairwise_cons.mp htpw with ⟨hT_disj, hpw_rest⟩
        have hT := htm T List.mem_cons_self
        obtain ⟨psT, hpwT', hfoldT', hbT, hsumT⟩ := blockFn T hT.1 hT.2
        obtain ⟨psR, hpwR, hfoldR, hbR, hsumR⟩ :=
          ih (fun U hU => htm U (List.mem_cons_of_mem _ hU)) hpw_rest
        have hcross : ∀ a ∈ psT, ∀ b ∈ psR, Disjoint a.S b.S := fun a ha b hb =>
          (disjoint_foldr_of_forall hT_disj).mono
            (hfoldT' ▸ by simpa [foldr_bdsPart_eq] using subset_foldr_of_mem (List.mem_map.mpr ⟨a, ha, rfl⟩))
            (hfoldR ▸ by simpa [foldr_bdsPart_eq] using subset_foldr_of_mem (List.mem_map.mpr ⟨b, hb, rfl⟩))
        refine ⟨psT ++ psR, List.pairwise_append.mpr ⟨hpwT', hpwR, hcross⟩, ?_,
          fun p hp τ => (List.mem_append.mp hp).elim (fun h => hbT p h τ) (fun h => hbR p h τ), ?_⟩
        · rw [foldr_bdsPart_eq (psT ++ psR), List.map_append, List.foldr_append, foldr_union_init,
            ← foldr_bdsPart_eq psT, ← foldr_bdsPart_eq psR, hfoldT', hfoldR]; rfl
        · simp only [List.map_append, List.sum_append, List.length_cons]
          calc (psT.map _).sum + (psR.map _).sum ≤ W + rest.length * W := Nat.add_le_add hsumT hsumR
            _ = (rest.length + 1) * W := by ring
  obtain ⟨ps, hpw, hfold, hb, hsum⟩ := buildAll Tlist
    (fun T hT => ⟨hfoldT ▸ subset_foldr_of_mem hT, hT⟩) hpwT
  rw [hfoldT] at hfold
  obtain ⟨vp, fml, hcomb⟩ := combinePartsToDepth F w S hSne ps hpw hfold (Δ - 1) M E hM
    (fun p hp τ => (hb p hp τ).1) (fun p hp τ => (hb p hp τ).2) (hsum.trans hW_bound)
  let f0 := fml (fun _ => false)
  have hf0 := hcomb (fun _ => false)
  have hmaxS : max 1 S.card = S.card := max_eq_right hSne.card_pos
  refine ⟨f0, hf0.1, hf0.2.1, hf0.2.2.2.1.trans (by omega), by rw [hmaxS]; exact hf0.2.2.2.2, ?_⟩
  rw [hf0.2.2.1]; exact (bds22_p1_rankMaxWordPoly F hw_nz S vp _).2

/-- Formula-level `Claim 15` (`[BDS22-E4, E5]`): builds `BDS22Formula F w` for `P_Δ` and `Q_Δ`. -/
theorem bds22_claim15_multiWeight_formula (F : Type) [Field F] {d k γ : Nat} (hk : 1 ≤ k)
    {w : WordSig d} (hw_nz : IsNonzeroWord w) (S : Finset (Fin d))
    (hbound : ∀ i ∈ S, 1 ≤ (w i).natAbs ∧ (w i).natAbs ≤ k)
    (hγ : (S.image w).card ≤ γ) (hwS : (signedWeight w S).natAbs ≤ k) :
    (∀ Δ R : Nat, 1 ≤ Δ → 3 ≤ R → (max 1 d : ℚ) ≤ (R : ℚ) ^ bdsG Δ →
      ∃ fml : BDS22Formula F w,
        fml.WellFormed ∧ fml.blockSet = S ∧ fml.prodDepth ≤ Δ ∧
        fml.gateCount + 1 ≤ max 1 S.card ^ Δ * 2 ^ (62 * k * max 1 γ * Δ * R) ∧
        evalImbalancedRelRank F w S fml.eval = (1 / 2 : ℚ) ^ (signedWeight w S).natAbs) ∧
    (∀ Δ Rprev : Nat, 2 ≤ Δ → 3 ≤ Rprev → (max 1 d : ℚ) ≤ (Rprev : ℚ) ^ bdsG (Δ - 1) →
      ∃ fml : BDS22Formula F w,
        fml.WellFormed ∧ fml.blockSet = S ∧ fml.prodDepth ≤ Δ ∧
        fml.gateCount + 1 ≤ max 1 S.card ^ Δ * 2 ^ (12 * k * (Δ - 1) * Rprev + 12 * γ * k + 2) ∧
        evalImbalancedRelRank F w S fml.eval = (1 / 2 : ℚ) ^ (signedWeight w S).natAbs) := by
  classical
  have emptyCase : ∀ (Δ E : Nat), S = ∅ → 2 ≤ 2 ^ E →
      ∃ fml : BDS22Formula F w,
        fml.WellFormed ∧ fml.blockSet = S ∧ fml.prodDepth ≤ Δ ∧
        fml.gateCount + 1 ≤ max 1 S.card ^ Δ * 2 ^ E ∧
        evalImbalancedRelRank F w S fml.eval = (1 / 2 : ℚ) ^ (signedWeight w S).natAbs := by
    intro Δ E hS0 h2E
    subst hS0
    refine ⟨BDS22Formula.const 1, by simp [BDS22Formula.WellFormed], rfl, Nat.zero_le _,
      by simpa [BDS22Formula.gateCount] using h2E, ?_⟩
    simpa [BDS22Formula.eval, rankMaxWordPoly_empty] using
      (bds22_p1_rankMaxWordPoly F hw_nz ∅ (emptyWordPairing w) (fun _ => false)).2
  constructor
  · intro Δ R hΔ hR hdR
    by_cases hSne : S.Nonempty
    · by_cases hΔ1 : Δ = 1
      · subst hΔ1
        have hSR : S.card ≤ R := by
          have h1 : (S.card : ℚ) ≤ (R : ℚ) := by
            simpa [bdsG_one] using
              (Nat.cast_le (α := ℚ) |>.mpr ((Finset.card_le_univ S).trans_eq (Fintype.card_fin d))).trans
                ((le_max_right 1 (d : ℚ)).trans hdR)
          exact Nat.cast_le.mp h1
        obtain ⟨vp⟩ := WordPairing.exists_of_set w S
        let f0 := rankMaxBaseFormula F w S vp (fun _ => false)
        have hsp := rankMaxBaseFormula_spec F w S vp (fun _ => false)
        have hJp : vp.Jplus.card ≤ 2 * k * S.card := by
          have hPw : posWeight w S ≤ k * S.card := by
            unfold posWeight
            calc ∑ i ∈ posIndices w S, (w i).natAbs
                ≤ ∑ _i ∈ posIndices w S, k := Finset.sum_le_sum fun i hi =>
                  (hbound i (Finset.mem_filter.mp hi).1).2
              _ = (posIndices w S).card * k := by simp
              _ ≤ k * S.card := by
                  rw [Nat.mul_comm]
                  exact Nat.mul_le_mul_left k (Finset.card_le_card (Finset.filter_subset _ _))
          have hmin : min (posWeight w S) (negWeight w S) ≤ k * S.card := (min_le_left _ _).trans hPw
          nlinarith [vp.card_eq.2]
        refine ⟨f0, hsp.1, hsp.2.1, hsp.2.2.2.1, ?_, ?_⟩
        · have h1 : 1 ≤ max 1 γ := le_max_left _ _
          have hkS : k * S.card ≤ k * R := Nat.mul_le_mul_left k hSR
          have hkR_g : k * R ≤ k * max 1 γ * R :=
            Nat.mul_le_mul_right R (Nat.le_mul_of_pos_right k h1)
          have hkR_pos : 1 ≤ k * max 1 γ * R :=
            Nat.mul_pos (Nat.mul_pos hk h1) (by omega)
          have hpow : 2 ^ (vp.Jplus.card + 2) ≤ 2 ^ (62 * k * max 1 γ * 1 * R) :=
            Nat.pow_le_pow_right Nat.zero_lt_two (by nlinarith)
          calc f0.gateCount + 1
              ≤ max 1 S.card * 2 ^ (vp.Jplus.card + 2) := hsp.2.2.2.2
            _ ≤ max 1 S.card ^ 1 * 2 ^ (62 * k * max 1 γ * 1 * R) := by
                rw [pow_one]; exact Nat.mul_le_mul_left _ hpow
        · rw [hsp.2.2.1]; exact (bds22_p1_rankMaxWordPoly F hw_nz S vp _).2
      · have hΔ2 : 2 ≤ Δ := by omega
        obtain ⟨δ1, hδ1⟩ : ∃ δ1, Δ = δ1 + 1 := ⟨Δ - 1, by omega⟩
        subst hδ1
        have hδ1_pos : 1 ≤ δ1 := by omega
        obtain ⟨Tlist, hTlen, hTm, hTpw, hTfold⟩ := bds22_lemma14_multiWeight hk S hbound hγ hwS
        let M := max 1 S.card ^ δ1 * 2 ^ (12 * k * δ1 * R)
        have hM1 : 1 ≤ M := Nat.mul_pos
          (Nat.pow_pos (Nat.lt_of_lt_of_le Nat.zero_lt_one (le_max_left _ _)))
          (Nat.pow_pos Nat.zero_lt_two)
        have h1 : 1 ≤ max 1 γ := le_max_left _ _
        have hkR_g : k * R ≤ k * max 1 γ * R :=
          Nat.mul_le_mul_right R (Nat.le_mul_of_pos_right k (Nat.lt_of_lt_of_le Nat.zero_lt_one h1))
        have hkm : k * δ1 * R ≤ k * max 1 γ * δ1 * R := by
          have : k ≤ k * max 1 γ := Nat.le_mul_of_pos_right k (Nat.lt_of_lt_of_le Nat.zero_lt_one h1)
          exact Nat.mul_le_mul_right R (Nat.mul_le_mul_right δ1 this)
        have hkR_pos : 1 ≤ k * max 1 γ * R := Nat.mul_pos (Nat.mul_pos hk h1) (by omega)
        have hE_le : 3 ≤ 12 * k * δ1 * R := by
          have hkr : 1 ≤ k * δ1 * R := Nat.mul_pos (Nat.mul_pos hk hδ1_pos) (by omega)
          calc 3 ≤ 12 * 1 := by decide
            _ ≤ 12 * (k * δ1 * R) := Nat.mul_le_mul_left 12 hkr
            _ = 12 * k * δ1 * R := by ring
        obtain ⟨fml, hwf, hbs, hpd, hsz, hrk⟩ := claim15_compose_formula F hw_nz S (δ1 + 1) M (5 * k * R)
          (30 * k * max 1 γ * R) hΔ2 hM1 Tlist hTpw hTfold
          (fun T hTS hT => by
            simpa [Nat.add_sub_cancel] using claim15_lift_ab_block F hΔ2 hk
              (calc k = 1 * k * 1 := by ring
                _ ≤ 5 * k * R := Nat.mul_le_mul (Nat.mul_le_mul_right k (by decide : 1 ≤ 5))
                    (by omega : 1 ≤ R))
              hE_le S T hTS (hTm T hT) fun {_a _b} ha hab hbk {_u} hw_ab hwb => by
                simpa [Nat.add_sub_cancel] using
                  claim15_pdelta_ab F hΔ2 hR ha hab hbk S T hTS (hTm T hT).1 hw_ab hwb hdR)
          (by have hle : Tlist.length ≤ 6 * max 1 γ := hTlen.trans (Nat.mul_le_mul_left 6 (le_max_right _ _))
              calc Tlist.length * (5 * k * R)
                  ≤ (6 * max 1 γ) * (5 * k * R) := Nat.mul_le_mul_right _ hle
                _ = 30 * k * max 1 γ * R := by ring)
          hSne
        refine ⟨fml, hwf, hbs, hpd, hsz.trans ?_, hrk⟩
        have hexp_le : 2 * (30 * k * max 1 γ * R) + 2 + 12 * k * δ1 * R ≤
            62 * k * max 1 γ * (δ1 + 1) * R := by
          have h12 : 12 * (k * δ1 * R) ≤ 12 * (k * max 1 γ * δ1 * R) := Nat.mul_le_mul_left 12 hkm
          have hmul : k * max 1 γ * (δ1 + 1) * R = k * max 1 γ * R + k * max 1 γ * δ1 * R := by ring
          calc 2 * (30 * k * max 1 γ * R) + 2 + 12 * k * δ1 * R
              ≤ 60 * (k * max 1 γ * R) + 2 * (k * max 1 γ * R) + 12 * (k * max 1 γ * δ1 * R) := by
                linarith
            _ ≤ 62 * (k * max 1 γ * (δ1 + 1) * R) := by linarith
            _ = 62 * k * max 1 γ * (δ1 + 1) * R := by ring
        calc max 1 S.card * 2 ^ (2 * (30 * k * max 1 γ * R) + 2) * M
            = (max 1 S.card * max 1 S.card ^ δ1) *
                (2 ^ (2 * (30 * k * max 1 γ * R) + 2) * 2 ^ (12 * k * δ1 * R)) := by
              dsimp only [M]; ac_rfl
          _ = max 1 S.card ^ (δ1 + 1) *
                2 ^ (2 * (30 * k * max 1 γ * R) + 2 + 12 * k * δ1 * R) := by
              rw [← pow_succ', ← pow_add]
          _ ≤ max 1 S.card ^ (δ1 + 1) * 2 ^ (62 * k * max 1 γ * (δ1 + 1) * R) :=
              Nat.mul_le_mul_left _ (Nat.pow_le_pow_right Nat.zero_lt_two hexp_le)
    · have h1 : 1 ≤ max 1 γ := le_max_left _ _
      have hpos : 1 ≤ k * max 1 γ * Δ * R :=
        Nat.mul_pos (Nat.mul_pos (Nat.mul_pos hk h1) hΔ) (by omega)
      have hexp1 : 1 ≤ 62 * k * max 1 γ * Δ * R := calc
        1 ≤ 62 * 1 := by decide
        _ ≤ 62 * (k * max 1 γ * Δ * R) := Nat.mul_le_mul_left 62 hpos
        _ = 62 * k * max 1 γ * Δ * R := by ring
      exact emptyCase Δ (62 * k * max 1 γ * Δ * R) (Finset.not_nonempty_iff_eq_empty.mp hSne)
        ((pow_one 2).symm ▸ Nat.pow_le_pow_right Nat.zero_lt_two hexp1)
  · intro Δ Rprev hΔ hR hdR
    by_cases hSne : S.Nonempty
    · obtain ⟨δ1, hδ1⟩ : ∃ δ1, Δ = δ1 + 1 := ⟨Δ - 1, by omega⟩
      subst hδ1
      have hδ1_pos : 1 ≤ δ1 := by omega
      have hγ1 : 1 ≤ γ := (hSne.image w).card_pos.trans_le hγ
      have hγk1 : 1 ≤ γ * k := Nat.mul_pos hγ1 hk
      obtain ⟨Tlist, hTlen, hTm, hTpw, hTfold⟩ := bds22_lemma14_multiWeight hk S hbound hγ hwS
      let M := max 1 S.card ^ δ1 * 2 ^ (12 * k * δ1 * Rprev)
      have hM1 : 1 ≤ M := Nat.mul_pos
        (Nat.pow_pos (Nat.lt_of_lt_of_le Nat.zero_lt_one (le_max_left _ _)))
        (Nat.pow_pos Nat.zero_lt_two)
      have hE_le : 3 ≤ 12 * k * δ1 * Rprev := by
        have hkr : 1 ≤ k * δ1 * Rprev := Nat.mul_pos (Nat.mul_pos hk hδ1_pos) (by omega)
        calc 3 ≤ 12 * 1 := by decide
          _ ≤ 12 * (k * δ1 * Rprev) := Nat.mul_le_mul_left 12 hkr
          _ = 12 * k * δ1 * Rprev := by ring
      obtain ⟨fml, hwf, hbs, hpd, hsz, hrk⟩ := claim15_compose_formula F hw_nz S (δ1 + 1) M k (6 * γ * k)
        hΔ hM1 Tlist hTpw hTfold
        (fun T hTS hT => by
          simpa [Nat.add_sub_cancel] using claim15_lift_ab_block F hΔ hk le_rfl hE_le
            S T hTS (hTm T hT) fun {_a _b} ha hab hbk {_u} hw_ab hwb => by
              simpa [Nat.add_sub_cancel] using
                claim15_qdelta_ab F hΔ hR ha hab hbk S T hTS (hTm T hT).1 hw_ab hwb hdR)
        (Nat.mul_le_mul_right k hTlen) hSne
      refine ⟨fml, hwf, hbs, hpd, hsz.trans (le_of_eq ?_), hrk⟩
      calc max 1 S.card * 2 ^ (2 * (6 * γ * k) + 2) * M
          = (max 1 S.card * max 1 S.card ^ δ1) *
              (2 ^ (2 * (6 * γ * k) + 2) * 2 ^ (12 * k * δ1 * Rprev)) := by
            dsimp only [M]; ac_rfl
        _ = max 1 S.card ^ (δ1 + 1) * 2 ^ (12 * k * δ1 * Rprev + 12 * γ * k + 2) := by
            rw [← pow_succ', ← pow_add]; congr 2; ring
        _ = max 1 S.card ^ (δ1 + 1) * 2 ^ (12 * k * (δ1 + 1 - 1) * Rprev + 12 * γ * k + 2) := by
            simp only [Nat.add_sub_cancel]
    · exact emptyCase Δ (12 * k * (Δ - 1) * Rprev + 12 * γ * k + 2)
        (Finset.not_nonempty_iff_eq_empty.mp hSne)
        ((pow_one 2).symm ▸ Nat.pow_le_pow_right Nat.zero_lt_two (by omega))

/-- **Claim 15 (`bds22_claim15_multiWeight`, `[BDS22-E4, E5]`):**
Given any `γ`-weight word `w` on `S ⊆ Fin d` with `1 ≤ |w i| ≤ k` on `S` and `|w S| ≤ k`:
1. **`P_Δ` (valid for all `1 ≤ Δ`):** given `R ≥ 3` with `(max 1 d : ℚ) ≤ R ^ bdsG Δ`, constructs
   `C : SetMultilinAlgCircuit F w` of product-depth `≤ Δ` and size
   `≤ max 1 S.card ^ Δ * 2 ^ (62 * k * max 1 γ * Δ * R)` achieving rank `(1 / 2) ^ |w S|`;
2. **`Q_Δ` (guarded `2 ≤ Δ`, `[BDS22-E4]`):** given `R_prev ≥ 3` with
   `(max 1 d : ℚ) ≤ R_prev ^ bdsG (Δ - 1)`, constructs `C' : SetMultilinAlgCircuit F w` of
   product-depth `≤ Δ` and size
   `≤ max 1 S.card ^ Δ * 2 ^ (12 * k * (Δ - 1) * R_prev + 12 * γ * k + 2)` achieving rank
   `(1 / 2) ^ |w S|`. -/
theorem bds22_claim15_multiWeight (F : Type) [Field F] {d k γ : Nat} (hk : 1 ≤ k) {w : WordSig d}
    (hw_nz : IsNonzeroWord w) (S : Finset (Fin d))
    (hbound : ∀ i ∈ S, 1 ≤ (w i).natAbs ∧ (w i).natAbs ≤ k)
    (hγ : (S.image w).card ≤ γ) (hwS : (signedWeight w S).natAbs ≤ k) :
    (∀ Δ R : Nat, 1 ≤ Δ → 3 ≤ R → (max 1 d : ℚ) ≤ (R : ℚ) ^ bdsG Δ →
      ∃ C : SetMultilinAlgCircuit F w,
        C.WellFormed ∧ C.wireSet C.out = S ∧ C.prodDepth ≤ Δ ∧
        C.size ≤ max 1 S.card ^ Δ * 2 ^ (62 * k * max 1 γ * Δ * R) ∧
        evalImbalancedRelRank F w S C.eval = (1 / 2 : ℚ) ^ (signedWeight w S).natAbs) ∧
    (∀ Δ Rprev : Nat, 2 ≤ Δ → 3 ≤ Rprev → (max 1 d : ℚ) ≤ (Rprev : ℚ) ^ bdsG (Δ - 1) →
      ∃ C : SetMultilinAlgCircuit F w,
        C.WellFormed ∧ C.wireSet C.out = S ∧ C.prodDepth ≤ Δ ∧
        C.size ≤ max 1 S.card ^ Δ * 2 ^ (12 * k * (Δ - 1) * Rprev + 12 * γ * k + 2) ∧
        evalImbalancedRelRank F w S C.eval = (1 / 2 : ℚ) ^ (signedWeight w S).natAbs) := by
  obtain ⟨hP, hQ⟩ := bds22_claim15_multiWeight_formula F hk hw_nz S hbound hγ hwS
  refine ⟨fun Δ R hΔ hR hdR => ?_, fun Δ Rprev hΔ hR hdR => ?_⟩
  · obtain ⟨fml, hwf, hbs, hpd, hsz, hrk⟩ := hP Δ R hΔ hR hdR
    have hc := bds22Formula_toCircuit_spec fml hwf
    exact ⟨fml.toCircuit, hc.1, hc.2.2.2.2.trans hbs, hc.2.2.2.1.trans_le hpd,
      hc.2.1.le.trans hsz, by rw [hc.2.2.1]; exact hrk⟩
  · obtain ⟨fml, hwf, hbs, hpd, hsz, hrk⟩ := hQ Δ Rprev hΔ hR hdR
    have hc := bds22Formula_toCircuit_spec fml hwf
    exact ⟨fml.toCircuit, hc.1, hc.2.2.2.2.trans hbs, hc.2.2.2.1.trans_le hpd,
      hc.2.1.le.trans hsz, by rw [hc.2.2.1]; exact hrk⟩

/-- **Claim 21 (`bds22_claim21_round4`):**
Embedding any nonzero integer word `w'` into a nonzero integer word `w` with identical signs
(`0 < w' i ↔ 0 < w i`) and `|w' i| ≤ |w i| ≤ |w' i| + 1` along `WordVar w' ↪ WordVar w` preserves
set-multilinear formula depth and size while preserving imbalanced relative rank up to `2^(-2d)`. -/
theorem bds22_claim21_round4 (F : Type) [Field F] {d : Nat} {w' w : WordSig d}
    (hw'_nz : IsNonzeroWord w') (hw_nz : IsNonzeroWord w)
    (hsign : ∀ i : Fin d, 0 < w' i ↔ 0 < w i)
    (habs : ∀ i : Fin d, (w' i).natAbs ≤ (w i).natAbs ∧ (w i).natAbs ≤ (w' i).natAbs + 1)
    (f' : BDS22Formula F w') (hf'_wf : f'.WellFormed) (hf'_uni : f'.blockSet = Finset.univ)
    (hrk' : (1 / 2 : ℚ) ^ (signedWeight w' Finset.univ).natAbs ≤
      evalImbalancedRelRank F w' Finset.univ f'.eval) :
    ∃ C : SetMultilinAlgCircuit F w,
      C.WellFormed ∧ C.wireSet C.out = Finset.univ ∧ C.prodDepth ≤ f'.prodDepth ∧
      C.size ≤ f'.gateCount + 1 ∧
      (1 / 2 : ℚ) ^ (signedWeight w Finset.univ).natAbs * (1 / 2 : ℚ) ^ (2 * d) ≤
        evalImbalancedRelRank F w Finset.univ C.eval := by
  classical
  let g : ∀ i : Fin d, Fin (4 ^ (w' i).natAbs) → Fin (4 ^ (w i).natAbs) := fun i a =>
    Fin.castLE (Nat.pow_le_pow_right (by decide : 0 < 4) (habs i).1) a
  let embed : WordVar w' → WordVar w := fun v => ⟨v.1, g v.1 v.2⟩
  have hembed_inj : Function.Injective embed := by
    intro ⟨i₁, a₁⟩ ⟨i₂, a₂⟩ heq
    have hfst : i₁ = i₂ := congrArg Sigma.fst heq
    subst hfst
    have ha : (g i₁ a₁).val = (g i₁ a₂).val :=
      congrArg Fin.val (eq_of_heq (Sigma.mk.inj heq).2)
    simp only [g, Fin.val_castLE] at ha
    exact congrArg (Sigma.mk i₁) (Fin.ext ha)
  let f := f'.renameBlocks g
  have hsp := BDS22Formula.renameBlocks_spec g f' hf'_wf
  have hc := bds22Formula_toCircuit_spec f hsp.1
  refine ⟨f.toCircuit, hc.1, hc.2.2.2.2.trans (hsp.2.1.trans hf'_uni),
    hc.2.2.2.1.trans_le hsp.2.2.1.le, by rw [hc.2.1, hsp.2.2.2.1], ?_⟩
  rw [hc.2.2.1, hsp.2.2.2.2]
  have hpos_eq : posIndices w' Finset.univ = posIndices w Finset.univ := by
    ext i; simp only [posIndices, Finset.mem_filter, Finset.mem_univ, true_and]; exact hsign i
  have hneg_eq : negIndices w' Finset.univ = negIndices w Finset.univ := by
    ext i; simp only [negIndices, Finset.mem_filter, Finset.mem_univ, true_and]
    have hp := hsign i; have h1 := hw'_nz i; have h2 := hw_nz i; omega
  let ePos : ↥(posIndices w' Finset.univ) ≃ ↥(posIndices w Finset.univ) :=
    { toFun := fun i => ⟨i.1, hpos_eq ▸ i.2⟩
      invFun := fun i => ⟨i.1, hpos_eq.symm ▸ i.2⟩
      left_inv := fun ⟨_, _⟩ => rfl
      right_inv := fun ⟨_, _⟩ => rfl }
  let eNeg : ↥(negIndices w' Finset.univ) ≃ ↥(negIndices w Finset.univ) :=
    { toFun := fun j => ⟨j.1, hneg_eq ▸ j.2⟩
      invFun := fun j => ⟨j.1, hneg_eq.symm ▸ j.2⟩
      left_inv := fun ⟨_, _⟩ => rfl
      right_inv := fun ⟨_, _⟩ => rfl }
  let embPos : PosMono w' Finset.univ → PosMono w Finset.univ := fun p i => g i.1 (p (ePos.symm i))
  let embNeg : NegMono w' Finset.univ → NegMono w Finset.univ := fun q j => g j.1 (q (eNeg.symm j))
  have hmap_exp : ∀ p' q', (combineWordMono w' Finset.univ p' q').mapDomain embed =
      combineWordMono w Finset.univ (embPos p') (embNeg q') := by
    intro p' q'
    have map_univ_sum : ∀ {ι : Type} [Fintype ι] (u : ι → WordVar w' →₀ ℕ),
        (∑ x : ι, u x).mapDomain embed = ∑ x : ι, (u x).mapDomain embed := by
      intro ι _ u
      change (Finset.univ.sum u).mapDomain embed = Finset.univ.sum fun x => (u x).mapDomain embed
      induction (Finset.univ : Finset ι) using Finset.induction_on with
      | empty => simp
      | @insert a s has ih => rw [Finset.sum_insert has, Finset.sum_insert has, Finsupp.mapDomain_add, ih]
    simp only [combineWordMono, Finsupp.mapDomain_add, posMonoExp, negMonoExp]
    rw [map_univ_sum (fun i => Finsupp.single (⟨i.1, p' i⟩ : WordVar w') 1),
      map_univ_sum (fun j => Finsupp.single (⟨j.1, q' j⟩ : WordVar w') 1)]
    congr 1
    · refine Fintype.sum_equiv ePos (fun i => (Finsupp.single (⟨i.1, p' i⟩ : WordVar w') 1).mapDomain embed)
        (fun i => Finsupp.single (⟨i.1, embPos p' i⟩ : WordVar w) 1) fun i => ?_
      rw [Finsupp.mapDomain_single]
      have hfn : ∀ {x y : ↥(posIndices w' Finset.univ)}, x = y →
          (⟨x.1, g x.1 (p' x)⟩ : WordVar w) = ⟨y.1, g y.1 (p' y)⟩ := fun {x _} h => by subst h; rfl
      exact congrArg (fun v : WordVar w => Finsupp.single v (1 : ℕ))
        (hfn (Equiv.symm_apply_apply ePos i).symm)
    · refine Fintype.sum_equiv eNeg (fun j => (Finsupp.single (⟨j.1, q' j⟩ : WordVar w') 1).mapDomain embed)
        (fun j => Finsupp.single (⟨j.1, embNeg q' j⟩ : WordVar w) 1) fun j => ?_
      rw [Finsupp.mapDomain_single]
      have hfn : ∀ {x y : ↥(negIndices w' Finset.univ)}, x = y →
          (⟨x.1, g x.1 (q' x)⟩ : WordVar w) = ⟨y.1, g y.1 (q' y)⟩ := fun {x _} h => by subst h; rfl
      exact congrArg (fun v : WordVar w => Finsupp.single v (1 : ℕ))
        (hfn (Equiv.symm_apply_apply eNeg j).symm)
  have hsub : (imbalPDMatrix w Finset.univ (MvPolynomial.rename embed f'.eval)).submatrix
      embPos embNeg = imbalPDMatrix w' Finset.univ f'.eval := by
    ext p' q'
    simp only [Matrix.submatrix_apply, imbalPDMatrix, Matrix.of_apply, ← hmap_exp p' q']
    conv_lhs => rw [f'.eval.as_sum, map_sum, MvPolynomial.coeff_sum]
    have hterm : ∀ ν ∈ f'.eval.support,
        (MvPolynomial.rename embed (MvPolynomial.monomial ν (f'.eval.coeff ν))).coeff
          ((combineWordMono w' Finset.univ p' q').mapDomain embed) =
          if ν = combineWordMono w' Finset.univ p' q' then f'.eval.coeff ν else 0 := by
      intro ν _; rw [MvPolynomial.rename_monomial, MvPolynomial.coeff_monomial]
      by_cases hvm : ν = combineWordMono w' Finset.univ p' q'
      · subst hvm; simp
      · have hneq : Finsupp.mapDomain embed ν ≠
            Finsupp.mapDomain embed (combineWordMono w' Finset.univ p' q') :=
          fun h => hvm (Finsupp.mapDomain_injective hembed_inj h)
        simp [hvm, hneq]
    rw [Finset.sum_congr rfl hterm]
    by_cases hmem : combineWordMono w' Finset.univ p' q' ∈ f'.eval.support
    · rw [Finset.sum_eq_single _ (fun _ _ hne => ite_eq_right hne) (fun h => absurd hmem h),
        ite_eq_left rfl]
    · rw [MvPolynomial.notMem_support_iff.mp hmem]
      exact Finset.sum_eq_zero fun ν hν =>
        ite_eq_right fun h : ν = combineWordMono w' Finset.univ p' q' => hmem (h ▸ hν)
  have hrank : (imbalPDMatrix w' Finset.univ f'.eval).rank ≤
      (imbalPDMatrix w Finset.univ (MvPolynomial.rename embed f'.eval)).rank := by
    rw [← hsub]; exact Matrix.rank_submatrix_le _ embPos embNeg
  have htot : totalAbsWeight w Finset.univ ≤ totalAbsWeight w' Finset.univ + d := by
    unfold totalAbsWeight
    calc ∑ i : Fin d, (w i).natAbs
        ≤ ∑ i : Fin d, ((w' i).natAbs + 1) := Finset.sum_le_sum fun i _ => (habs i).2
      _ = ∑ i : Fin d, (w' i).natAbs + d := by simp [Finset.sum_add_distrib]
  have hsgn_le : (signedWeight w' Finset.univ).natAbs ≤ (signedWeight w Finset.univ).natAbs + d := by
    have hdiff : (signedWeight w Finset.univ - signedWeight w' Finset.univ).natAbs ≤ d := by
      unfold signedWeight; rw [← Finset.sum_sub_distrib]
      have htri : ∀ s : Finset (Fin d), (∑ i ∈ s, (w i - w' i)).natAbs ≤ ∑ i ∈ s, (w i - w' i).natAbs := by
        intro s; induction s using Finset.induction_on with
        | empty => simp
        | @insert x s hxs ih =>
            rw [Finset.sum_insert hxs, Finset.sum_insert hxs]
            exact (Int.natAbs_add_le _ _).trans (Nat.add_le_add_left ih _)
      calc (∑ i : Fin d, (w i - w' i)).natAbs ≤ ∑ i : Fin d, (w i - w' i).natAbs := htri Finset.univ
        _ ≤ ∑ _i : Fin d, 1 := Finset.sum_le_sum fun i _ => by
            have hp := hsign i; have h1 := (habs i).1; have h2 := (habs i).2; omega
        _ = d := by simp
    omega
  have hrel1 : (1 / 2 : ℚ) ^ d * evalImbalancedRelRank F w' Finset.univ f'.eval ≤
      evalImbalancedRelRank F w Finset.univ (MvPolynomial.rename embed f'.eval) := by
    unfold evalImbalancedRelRank
    have hpow_tot : (2 : ℚ) ^ totalAbsWeight w Finset.univ ≤
        (2 : ℚ) ^ (totalAbsWeight w' Finset.univ + d) := pow_le_pow_right₀ (by norm_num) htot
    calc (1 / 2 : ℚ) ^ d *
          (((imbalPDMatrix w' Finset.univ f'.eval).rank : ℚ) /
            (2 : ℚ) ^ totalAbsWeight w' Finset.univ)
        = ((imbalPDMatrix w' Finset.univ f'.eval).rank : ℚ) /
            (2 : ℚ) ^ (totalAbsWeight w' Finset.univ + d) := by rw [pow_add, one_div_pow]; field_simp
      _ ≤ ((imbalPDMatrix w Finset.univ (MvPolynomial.rename embed f'.eval)).rank : ℚ) /
            (2 : ℚ) ^ (totalAbsWeight w' Finset.univ + d) :=
          div_le_div_of_nonneg_right (Nat.cast_le.mpr hrank) (by positivity)
      _ ≤ ((imbalPDMatrix w Finset.univ (MvPolynomial.rename embed f'.eval)).rank : ℚ) /
            (2 : ℚ) ^ totalAbsWeight w Finset.univ :=
          div_le_div_of_nonneg_left (Nat.cast_nonneg _) (by positivity) hpow_tot
  have hsgn_pow : (1 / 2 : ℚ) ^ (signedWeight w Finset.univ).natAbs * (1 / 2 : ℚ) ^ d ≤
      (1 / 2 : ℚ) ^ (signedWeight w' Finset.univ).natAbs := by
    rw [← pow_add]; exact pow_le_pow_of_le_one (by norm_num) (by norm_num) hsgn_le
  calc (1 / 2 : ℚ) ^ (signedWeight w Finset.univ).natAbs * (1 / 2 : ℚ) ^ (2 * d)
      = ((1 / 2 : ℚ) ^ (signedWeight w Finset.univ).natAbs * (1 / 2 : ℚ) ^ d) * (1 / 2 : ℚ) ^ d := by
        rw [two_mul, pow_add]; ring
    _ ≤ (1 / 2 : ℚ) ^ (signedWeight w' Finset.univ).natAbs * (1 / 2 : ℚ) ^ d :=
        mul_le_mul_of_nonneg_right hsgn_pow (by positivity)
    _ ≤ (1 / 2 : ℚ) ^ d * evalImbalancedRelRank F w' Finset.univ f'.eval := by
        rw [mul_comm]; exact mul_le_mul_of_nonneg_left hrk' (by positivity)
    _ ≤ evalImbalancedRelRank F w Finset.univ (MvPolynomial.rename embed f'.eval) := hrel1

end PNP.BDS22RankMaxFormulaCore
