import PNP.S12ToG1StarBitVecLaws

/-!
# Flat-Gate `G_0^*` Circuit Primitive Specifications & Mixed-Width Congruence (`S12ToG1StarCircuitSpecs`)

This module proves polynomial-size `G_0^*` derivations for the flat-gate Boolean circuit primitives
of `PNP.S12ToG1StarCircuitCore`, providing both exact bit-level wire specifications and mixed-width
congruence lemmas across arbitrary circuit extensions:

1. **Section 1 — Strict-Order Dichotomy & Masked Complement Reversal:**
   - `g0StarB_succ_le_iff_not_le`: `(v + 1 ≤ u) ↔ ¬(u ≤ v)` on abstract `LeChain` comparators.
   - `g0StarB_leComplement`: masked bitwise-complement order reversal `(~v ≤ ~u) ↔ (u ≤ v)`.
2. **Section 2 — Flat-Gate `G_0^*` Specifications & Mixed-Width Congruence:**
   - Pointwise wire equations and mixed-width congruence for `addIff`, `addIte`, `addIsZero`,
     `addBvEqFlex`, `addBvLeFlex` (`leChain_addBvLeFlex`), `addBvIte`, `addBvMin` (including
     `min(u, v) ≤ u` and `min(u, v) ≤ v`), `addSuffixOr`, `addIsBitLenVec`, and `addSmash`.
-/

set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

namespace PNP.S12ToG1Star

open PNP.PV1BoundedArithmetic
open PNP.BussS12Witnessing
open PNP.QuantifiedFregeG
open PNP.S12FreeCutElimination
open PNP.KPTStudentTeacherAndT12PLS hiding evalTermPure

/-! ## Section 1: Strict-Order Dichotomy & Masked Complement Reversal -/

/-- Strict-order dichotomy `(v + 1 ≤ u) ↔ ¬(u ≤ v)` in `G_0^*` (assuming `W_v < N`), simultaneously
yielding both `u ≤ v ∨ v + 1 ≤ u` (`leOrGt`) and `v + 1 ≤ u → ¬(u ≤ v)`. -/
def g0StarB_succ_le_iff_not_le {W₁ W₂ W₃ N P₁ P₂ : Nat}
    {u : BitVecQ W₁} {v : BitVecQ W₂} {s : BitVecQ W₃}
    (hu : BitVecAtom u) (hv : BitVecAtom v) (hs : BitVecAtom s) {Γ Δ : List QForm}
    (chUV : LeChain Γ u v N P₁) (chSU : LeChain Γ s u N P₂)
    (hW₂ : W₂ < N) (hSucc : ∀ k < N, bvSuccBit v s k ∈ Γ) :
    GStarBounded 0 Γ (qIff (chSU.wire N) (.neg (chUV.wire N)) :: Δ)
      (polyCost ((N + 1) * (P₁ + P₂ + 8000 * N + 26000) + P₁ + P₂ + 9000 * N + 28000) Γ Δ) := by
  let F : Nat → QForm := fun k =>
    .and (.imp (andPrefix v k) (chUV.wire (Nat.min k N)))
      (qIff (chSU.wire (Nat.min k N)) (.or (andPrefix v k) (.neg (chUV.wire (Nat.min k N)))))
  have hQF : ∀ k, IsQFree (F k) = true := fun k => by
    have h1 := (chUV.wire_atom _ (Nat.min_le_right k N)).1
    have h2 := (chSU.wire_atom _ (Nat.min_le_right k N)).1
    have h3 := isQFree_andPrefix hv k
    have h4 : IsQFree
        (qIff (chSU.wire (Nat.min k N)) (.or (andPrefix v k) (.neg (chUV.wire (Nat.min k N))))) = true := by
      apply isQFree_qIff h2
      simp only [IsQFree, noQuant, lcQ, Bool.and_eq_true] at h1 h3 ⊢
      exact ⟨⟨h3.1, h1.1⟩, ⟨h3.2, h1.2⟩⟩
    simp only [F, IsQFree, noQuant, lcQ, Bool.and_eq_true] at h1 h3 h4 ⊢
    exact ⟨⟨⟨h3.1, h1.1⟩, h4.1⟩, ⟨⟨h3.2, h1.2⟩, h4.2⟩⟩
  have hSz : ∀ k ≤ N, qSize (F k) ≤ 6 * N + 18 := fun k hk => by
    simp only [F, qIff, qSize, (chUV.wire_atom _ (Nat.min_le_right k N)).2,
      (chSU.wire_atom _ (Nat.min_le_right k N)).2, qSize_andPrefix hv k]; omega
  let dLoop := g0StarB_chainLoop F hQF (P₁ + P₂ + 7500 * N + 25000) (6 * N + 18) N hSz Γ
    (qIff (chSU.wire N) (.neg (chUV.wire N)) :: Δ)
    (fun Δ' =>
      have hF0 : F 0 = .and (.imp .top (chUV.wire 0)) (qIff (chSU.wire 0) (.or .top (.neg (chUV.wire 0)))) := by
        simp only [F, andPrefix, Nat.zero_min]
      (chUV.cutBase (fun _ h => h)
        (chSU.cutBase (fun _ h => List.mem_cons_of_mem _ h)
          ((g0StarBRuleR (k := 2) ![chUV.wire 0, chSU.wire 0]
            (fun r => by
              fin_cases r
              · exact (chUV.wire_atom 0 (Nat.zero_le _)).1
              · exact (chSU.wire_atom 0 (Nat.zero_le _)).1)
            [BoolForm.iff (.var 0) .top, BoolForm.iff (.var 1) .top]
            (.and (.imp .top (.var 0)) (BoolForm.iff (.var 1) (.or .top (.neg (.var 0)))))
            (qIff (chSU.wire 0) .top :: qIff (chUV.wire 0) .top :: Γ) Δ' (by decide)
            (fun g hg => by
              simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
              rcases hg with rfl | rfl
              · exact List.mem_cons_of_mem _ List.mem_cons_self
              · exact List.mem_cons_self)
            1 (Nat.le_refl 1)
            (fun r => by
              fin_cases r
              · exact Nat.le_of_eq (chUV.wire_atom 0 (Nat.zero_le _)).2
              · exact Nat.le_of_eq (chSU.wire_atom 0 (Nat.zero_le _)).2)
            (by decide) (by decide)
            ⟨(fun g hg => by
              simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
              rcases hg with rfl | rfl <;> decide),
             by decide⟩).castRPoly (by apply congrArg (· :: Δ'); rw [hF0]; rfl)))).mono (polyCost_mono (by omega) _ _))
    (fun m hm Δ' =>
      have hFm : F m = .and (.imp (andPrefix v m) (chUV.wire m))
          (qIff (chSU.wire m) (.or (andPrefix v m) (.neg (chUV.wire m)))) := by
        simp only [F, Nat.min_eq_left (Nat.le_of_lt hm)]
      have hFm1 : F (m + 1) = .and (.imp (.and (andPrefix v m) (bitAt v m)) (chUV.wire (m + 1)))
          (qIff (chSU.wire (m + 1)) (.or (.and (andPrefix v m) (bitAt v m)) (.neg (chUV.wire (m + 1))))) := by
        simp only [F, andPrefix, Nat.min_eq_left (Nat.succ_le_of_lt hm)]
      let c := andPrefix v m
      let b := qXor (bitAt v m) c
      let rhs := QForm.or (.and c (bitAt v m)) (.neg (chUV.wire (m + 1)))
      let H1 := QForm.imp (.and c (bitAt v m)) (chUV.wire (m + 1))
      let B1 := QForm.imp rhs (bvLeStepForm b (bitAt u m) (chSU.wire m))
      let B2 := QForm.imp (bvLeStepForm b (bitAt u m) (chSU.wire m)) rhs
      let H2 := qIff (chSU.wire (m + 1)) rhs
      let qUV := qIff (chUV.wire (m + 1)) (bvLeStepForm (bitAt u m) (bitAt v m) (chUV.wire m))
      let qSU := qIff (chSU.wire (m + 1)) (bvLeStepForm (bitAt s m) (bitAt u m) (chSU.wire m))
      let Γ0 := qSU :: qUV :: (accumList F (m + 1) ++ Γ)
      have hCq := isQFree_andPrefix hv m
      have hBq := isQFree_qXor (isQFree_bitAt hv m) hCq
      have hUV1q := (chUV.wire_atom (m + 1) (Nat.succ_le_of_lt hm)).1
      have hUV0q := (chUV.wire_atom m (Nat.le_of_lt hm)).1
      have hSU1q := (chSU.wire_atom (m + 1) (Nat.succ_le_of_lt hm)).1
      have hSU0q := (chSU.wire_atom m (Nat.le_of_lt hm)).1
      have hRhsQ : IsQFree rhs = true := by
        have hvq := isQFree_bitAt hv m
        simp only [rhs, IsQFree, noQuant, lcQ, Bool.and_eq_true] at hCq hvq hUV1q ⊢
        exact ⟨⟨⟨hCq.1, hvq.1⟩, hUV1q.1⟩, ⟨⟨hCq.2, hvq.2⟩, hUV1q.2⟩⟩
      have hStepBQ := isQFree_bvLeStepForm hBq (isQFree_bitAt hu m) hSU0q
      have hH1Q : IsQFree H1 = true := by
        have hvq := isQFree_bitAt hv m
        simp only [H1, IsQFree, noQuant, lcQ, Bool.and_eq_true] at hCq hvq hUV1q ⊢
        exact ⟨⟨⟨hCq.1, hvq.1⟩, hUV1q.1⟩, ⟨⟨hCq.2, hvq.2⟩, hUV1q.2⟩⟩
      have hB1Q : IsQFree B1 = true := by
        simp only [B1, IsQFree, noQuant, lcQ, Bool.and_eq_true] at hRhsQ hStepBQ ⊢
        exact ⟨⟨hRhsQ.1, hStepBQ.1⟩, ⟨hRhsQ.2, hStepBQ.2⟩⟩
      have hB2Q : IsQFree B2 = true := by
        simp only [B2, IsQFree, noQuant, lcQ, Bool.and_eq_true] at hRhsQ hStepBQ ⊢
        exact ⟨⟨hStepBQ.1, hRhsQ.1⟩, ⟨hStepBQ.2, hRhsQ.2⟩⟩
      have hH2Q : IsQFree H2 = true := isQFree_qIff hSU1q hRhsQ
      have hCs : qSize c ≤ 2 * N + 1 := by simp only [c, qSize_andPrefix hv m]; omega
      have hBs : qSize b ≤ 4 * N + 12 := by simp only [b, qSize_qXor, qSize_bitAt hv m]; omega
      have hRhsS : qSize rhs ≤ 4 * N + 12 := by
        simp only [rhs, qSize, qSize_bitAt hv m, (chUV.wire_atom (m + 1) (Nat.succ_le_of_lt hm)).2]; omega
      have hStepBS : qSize (bvLeStepForm b (bitAt u m) (chSU.wire m)) ≤ 10 * N + 40 := by
        simp only [bvLeStepForm, qSize, qSize_bitAt hu m, (chSU.wire_atom m (Nat.le_of_lt hm)).2]; omega
      have hH1S : qSize H1 ≤ 4 * N + 12 := by
        simp only [H1, qSize, qSize_bitAt hv m, (chUV.wire_atom (m + 1) (Nat.succ_le_of_lt hm)).2]; omega
      have hB1S : qSize B1 ≤ 15 * N + 60 := by simp only [B1, qSize]; omega
      have hB2S : qSize B2 ≤ 15 * N + 60 := by simp only [B2, qSize]; omega
      have hH2S : qSize H2 ≤ 8 * N + 30 := by
        simp only [H2, qIff, qSize, (chSU.wire_atom (m + 1) (Nat.succ_le_of_lt hm)).2]; omega
      let xs6 : Fin 6 → QForm := ![chUV.wire (m + 1), bitAt u m, bitAt v m, chUV.wire m, chSU.wire m, c]
      have hxs6Q : ∀ r, IsQFree (xs6 r) = true := fun r => by
        fin_cases r
        · exact hUV1q
        · exact isQFree_bitAt hu m
        · exact isQFree_bitAt hv m
        · exact hUV0q
        · exact hSU0q
        · exact hCq
      have hxs6S : ∀ r, qSize (xs6 r) ≤ 2 * N + 1 := fun r => by
        fin_cases r
        · exact Nat.le_trans (Nat.le_of_eq (chUV.wire_atom (m + 1) (Nat.succ_le_of_lt hm)).2) (by omega)
        · exact Nat.le_trans (Nat.le_of_eq (qSize_bitAt hu m)) (by omega)
        · exact Nat.le_trans (Nat.le_of_eq (qSize_bitAt hv m)) (by omega)
        · exact Nat.le_trans (Nat.le_of_eq (chUV.wire_atom m (Nat.le_of_lt hm)).2) (by omega)
        · exact Nat.le_trans (Nat.le_of_eq (chSU.wire_atom m (Nat.le_of_lt hm)).2) (by omega)
        · exact hCs
      let stepUVBF : BoolForm 6 := BoolForm.iff (.var 0) (bvLeStepBF (.var 1) (.var 2) (.var 3))
      let fmBF : BoolForm 6 :=
        .and (.imp (.var 5) (.var 3)) (BoolForm.iff (.var 4) (.or (.var 5) (.neg (.var 3))))
      let rhsBF : BoolForm 6 := .or (.and (.var 5) (.var 2)) (.neg (.var 0))
      have hFmMem : QForm.and (.imp c (chUV.wire m)) (qIff (chSU.wire m) (.or c (.neg (chUV.wire m)))) ∈
          accumList F (m + 1) := by
        rw [← hFm]; exact mem_accumList_of_lt F (Nat.lt_succ_self m)
      (chUV.cutStep hu hv m hm (fun _ h => List.mem_append_right _ h)
        (chSU.cutStep hs hu m hm (fun _ h => List.mem_cons_of_mem _ (List.mem_append_right _ h))
          (g0StarBCutPolyGen (4 * N + 12) hH1Q hH1S
            ((g0StarBRule (k := 6) xs6 hxs6Q [stepUVBF, fmBF] (.imp (.and (.var 5) (.var 2)) (.var 0))
              Γ0 (F (m + 1) :: Δ') (by decide)
              (fun g hg => by
                simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
                rcases hg with rfl | rfl
                · exact List.mem_cons_of_mem _ List.mem_cons_self
                · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_append_left _ hFmMem)))
              (2 * N + 1) (by omega) hxs6S (by decide) (by decide)
              ⟨(fun g hg => by
                simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
                rcases hg with rfl | rfl <;> decide),
               by decide⟩).castR rfl)
            (g0StarBCutPolyGen (15 * N + 60) hB1Q hB1S
              ((g0StarBRule (k := 6) xs6 hxs6Q [stepUVBF, fmBF]
                (.imp rhsBF (bvLeStepBF (qXorBF (.var 2) (.var 5)) (.var 1) (.var 4)))
                (H1 :: Γ0) (F (m + 1) :: Δ') (by decide)
                (fun g hg => by
                  simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
                  rcases hg with rfl | rfl
                  · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)
                  · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _
                      (List.mem_cons_of_mem _ (List.mem_append_left _ hFmMem))))
                (2 * N + 1) (by omega) hxs6S (by decide) (by decide)
                ⟨(fun g hg => by
                  simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
                  rcases hg with rfl | rfl <;> decide),
                 by decide⟩).castR rfl)
              (g0StarBCutPolyGen (15 * N + 60) hB2Q hB2S
                ((g0StarBRule (k := 6) xs6 hxs6Q [stepUVBF, fmBF]
                  (.imp (bvLeStepBF (qXorBF (.var 2) (.var 5)) (.var 1) (.var 4)) rhsBF)
                  (B1 :: H1 :: Γ0) (F (m + 1) :: Δ') (by decide)
                  (fun g hg => by
                    simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
                    rcases hg with rfl | rfl
                    · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
                    · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
                        (List.mem_cons_of_mem _ (List.mem_append_left _ hFmMem)))))
                  (2 * N + 1) (by omega) hxs6S (by decide) (by decide)
                  ⟨(fun g hg => by
                    simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
                    rcases hg with rfl | rfl <;> decide),
                   by decide⟩).castR rfl)
                (g0StarBCutPolyGen (8 * N + 30) hH2Q hH2S
                  ((g0StarBRule (k := 6) ![chSU.wire (m + 1), bitAt s m, b, bitAt u m, chSU.wire m, rhs]
                    (fun r => by
                      fin_cases r
                      · exact hSU1q
                      · exact isQFree_bitAt hs m
                      · exact hBq
                      · exact isQFree_bitAt hu m
                      · exact hSU0q
                      · exact hRhsQ)
                    [BoolForm.iff (.var 0) (bvLeStepBF (.var 1) (.var 3) (.var 4)),
                     BoolForm.iff (.var 1) (.var 2),
                     .imp (.var 5) (bvLeStepBF (.var 2) (.var 3) (.var 4)),
                     .imp (bvLeStepBF (.var 2) (.var 3) (.var 4)) (.var 5)]
                    (BoolForm.iff (.var 0) (.var 5))
                    (B2 :: B1 :: H1 :: Γ0) (F (m + 1) :: Δ') (by decide)
                    (fun g hg => by
                      simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
                      rcases hg with rfl | rfl | rfl | rfl
                      · exact List.mem_cons_of_mem _
                          (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
                      · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
                          (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
                            (List.mem_append_right _ (hSucc m hm))))))
                      · exact List.mem_cons_of_mem _ List.mem_cons_self
                      · exact List.mem_cons_self)
                    (4 * N + 12) (by omega)
                    (fun r => by
                      fin_cases r
                      · exact Nat.le_trans (Nat.le_of_eq (chSU.wire_atom (m + 1) (Nat.succ_le_of_lt hm)).2) (by omega)
                      · exact Nat.le_trans (Nat.le_of_eq (qSize_bitAt hs m)) (by omega)
                      · exact hBs
                      · exact Nat.le_trans (Nat.le_of_eq (qSize_bitAt hu m)) (by omega)
                      · exact Nat.le_trans (Nat.le_of_eq (chSU.wire_atom m (Nat.le_of_lt hm)).2) (by omega)
                      · exact hRhsS)
                    (by decide) (by decide)
                    ⟨(fun g hg => by
                      simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
                      rcases hg with rfl | rfl | rfl | rfl <;> decide),
                     by decide⟩).castR rfl)
                  ((g0StarBRuleR (k := 2) ![H1, H2] (fun r => by fin_cases r <;> [exact hH1Q; exact hH2Q])
                    [.var 0, .var 1] (.and (.var 0) (.var 1))
                    (H2 :: B2 :: B1 :: H1 :: Γ0) Δ' (by decide)
                    (fun g hg => by
                      simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
                      rcases hg with rfl | rfl
                      · exact List.mem_cons_of_mem _
                          (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
                      · exact List.mem_cons_self)
                    (8 * N + 30) (by omega)
                    (fun r => by fin_cases r <;> [exact Nat.le_trans hH1S (by omega); exact hH2S])
                    (by decide) (by decide)
                    ⟨(fun g hg => by
                      simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
                      rcases hg with rfl | rfl <;> decide),
                     by decide⟩).castRPoly
                    (by apply congrArg (· :: Δ'); rw [hFm1]; rfl)))))))).mono (polyCost_mono (by omega) _ _))
  have hAndN : andPrefix v N = .and (andPrefix v (N - 1)) .bot := by
    have hEq : N = (N - 1) + 1 := by omega
    conv_lhs => rw [hEq]
    simp only [andPrefix, bitAt, show ¬(N - 1 < W₂) by omega, ↓reduceDIte]
  have hFN : F N = .and (.imp (.and (andPrefix v (N - 1)) .bot) (chUV.wire N))
      (qIff (chSU.wire N) (.or (.and (andPrefix v (N - 1)) .bot) (.neg (chUV.wire N)))) := by
    simp only [F, hAndN, Nat.min_self]
  let dEnd : GStarBounded 0 (F N :: Γ) (qIff (chSU.wire N) (.neg (chUV.wire N)) :: Δ)
      (polyCost (400 * (2 * N + 1) + 1000) (F N :: Γ) Δ) :=
    g0StarBRule (k := 3) ![chUV.wire N, chSU.wire N, andPrefix v (N - 1)]
      (fun r => by
        fin_cases r
        · exact (chUV.wire_atom N (Nat.le_refl N)).1
        · exact (chSU.wire_atom N (Nat.le_refl N)).1
        · exact isQFree_andPrefix hv (N - 1))
      [.and (.imp (.and (.var 2) .bot) (.var 0))
        (BoolForm.iff (.var 1) (.or (.and (.var 2) .bot) (.neg (.var 0))))]
      (BoolForm.iff (.var 1) (.neg (.var 0))) (F N :: Γ) Δ (by decide)
      (fun g hg => by
        rcases List.mem_singleton.mp hg with rfl
        change QForm.and (.imp (.and (andPrefix v (N - 1)) .bot) (chUV.wire N))
          (qIff (chSU.wire N) (.or (.and (andPrefix v (N - 1)) .bot) (.neg (chUV.wire N)))) ∈ F N :: Γ
        rw [← hFN]; exact List.mem_cons_self)
      (2 * N + 1) (by omega)
      (fun r => by
        fin_cases r
        · exact Nat.le_trans (Nat.le_of_eq (chUV.wire_atom N (Nat.le_refl N)).2) (by omega)
        · exact Nat.le_trans (Nat.le_of_eq (chSU.wire_atom N (Nat.le_refl N)).2) (by omega)
        · exact Nat.le_trans (Nat.le_of_eq (qSize_andPrefix hv (N - 1))) (by omega))
      (by decide) (by decide) ⟨(fun g hg => by rcases List.mem_singleton.mp hg with rfl; decide), by decide⟩
  let dFin := g0StarBCutPolyGen (6 * N + 18) (hQF N) (hSz N (Nat.le_refl N))
    (dLoop.mono (polyCost_mono (chainLoop_coeff_le3 N (P₁ + P₂ + 7500 * N + 25000) (6 * N + 18)
      P₁ P₂ (8000 * N) 26000 (by omega)) Γ (qIff (chSU.wire N) (.neg (chUV.wire N)) :: Δ)))
    (dEnd.mono (polyCost_mono_consR _ _ _ _))
  refine dFin.mono ?_
  clear dFin dEnd dLoop
  have hExt := polyCost_ext
    (P₁ := ((N + 1) * (P₁ + P₂ + 8000 * N + 26000) + P₁ + P₂ + 8000 * N + 26000) +
      (400 * (2 * N + 1) + 1000) + (6 * N + 18) + 5)
    (P₂ := (N + 1) * (P₁ + P₂ + 8000 * N + 26000) + P₁ + P₂ + 9000 * N + 28000) (K := 1) (Q := 10)
    Γ Δ [] [qIff (chSU.wire N) (.neg (chUV.wire N))]
    (by simp)
    (by simp only [qListSize, qIff, qSize, (chUV.wire_atom N (Nat.le_refl N)).2,
      (chSU.wire_atom N (Nat.le_refl N)).2]; omega)
    (by omega) (by omega)
  simp only [List.nil_append, List.cons_append] at hExt
  exact Nat.le_trans hExt (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by omega)))

/-- Masked bitwise-complement order reversal `(mv ≤ mu) ↔ (u ≤ v)` in `G_0^*`, where
`u_k, v_k → mask_k` and `mu_k ↔ mask_k ∧ ¬u_k`, `mv_k ↔ mask_k ∧ ¬v_k` for all `k < N`. -/
def g0StarB_leComplement {W₁ W₂ W₃ W₄ W₅ N P₁ P₂ : Nat}
    {u : BitVecQ W₁} {v : BitVecQ W₂} {mu : BitVecQ W₃} {mv : BitVecQ W₄} {mask : BitVecQ W₅}
    (hu : BitVecAtom u) (hv : BitVecAtom v) (hmu : BitVecAtom mu) (hmv : BitVecAtom mv)
    (hmk : BitVecAtom mask) {Γ Δ : List QForm}
    (chUV : LeChain Γ u v N P₁) (chComp : LeChain Γ mv mu N P₂)
    (hUM : ∀ k < N, QForm.imp (bitAt u k) (bitAt mask k) ∈ Γ)
    (hVM : ∀ k < N, QForm.imp (bitAt v k) (bitAt mask k) ∈ Γ)
    (hMU : ∀ k < N, qIff (bitAt mu k) (.and (bitAt mask k) (.neg (bitAt u k))) ∈ Γ)
    (hMV : ∀ k < N, qIff (bitAt mv k) (.and (bitAt mask k) (.neg (bitAt v k))) ∈ Γ) :
    GStarBounded 0 Γ (qIff (chComp.wire N) (chUV.wire N) :: Δ)
      (polyCost ((N + 1) * (P₁ + P₂ + 8500) + P₁ + P₂ + 8500) Γ Δ) := by
  let F : Nat → QForm := fun k => qIff (chComp.wire (Nat.min k N)) (chUV.wire (Nat.min k N))
  have hQF : ∀ k, IsQFree (F k) = true := fun k =>
    isQFree_qIff (chComp.wire_atom _ (Nat.min_le_right k N)).1 (chUV.wire_atom _ (Nat.min_le_right k N)).1
  have hSz : ∀ k ≤ N, qSize (F k) ≤ 7 := fun k _ => by
    simp only [F, qIff, qSize, (chComp.wire_atom _ (Nat.min_le_right k N)).2,
      (chUV.wire_atom _ (Nat.min_le_right k N)).2]; exact Nat.le_refl 7
  refine (g0StarB_chainLoop F hQF (P₁ + P₂ + 8450) 7 N hSz Γ Δ
    (fun Δ' =>
      have hF0 : F 0 = qIff (chComp.wire 0) (chUV.wire 0) := by simp only [F, Nat.zero_min]
      (chComp.cutBase (fun _ h => h)
        (chUV.cutBase (fun _ h => List.mem_cons_of_mem _ h)
          ((g0StarBRuleR (k := 2) ![chComp.wire 0, chUV.wire 0]
            (fun r => by
              fin_cases r
              · exact (chComp.wire_atom 0 (Nat.zero_le _)).1
              · exact (chUV.wire_atom 0 (Nat.zero_le _)).1)
            [BoolForm.iff (.var 0) .top, BoolForm.iff (.var 1) .top] (BoolForm.iff (.var 0) (.var 1))
            (qIff (chUV.wire 0) .top :: qIff (chComp.wire 0) .top :: Γ) Δ' (by decide)
            (fun g hg => by
              simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
              rcases hg with rfl | rfl
              · exact List.mem_cons_of_mem _ List.mem_cons_self
              · exact List.mem_cons_self)
            1 (Nat.le_refl 1)
            (fun r => by
              fin_cases r
              · exact Nat.le_of_eq (chComp.wire_atom 0 (Nat.zero_le _)).2
              · exact Nat.le_of_eq (chUV.wire_atom 0 (Nat.zero_le _)).2)
            (by decide) (by decide)
            ⟨(fun g hg => by
              simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
              rcases hg with rfl | rfl <;> decide),
             by decide⟩).castRPoly (by apply congrArg (· :: Δ'); rw [hF0]; rfl)))).mono (polyCost_mono (by omega) _ _))
    (fun m hm Δ' =>
      have hFm : F m = qIff (chComp.wire m) (chUV.wire m) := by simp only [F, Nat.min_eq_left (Nat.le_of_lt hm)]
      have hFm1 : F (m + 1) = qIff (chComp.wire (m + 1)) (chUV.wire (m + 1)) := by
        simp only [F, Nat.min_eq_left (Nat.succ_le_of_lt hm)]
      let sC := bvLeStepForm (bitAt mv m) (bitAt mu m) (chComp.wire m)
      let sM := bvLeStepForm (bitAt mv m) (bitAt mu m) (chUV.wire m)
      let sU := bvLeStepForm (bitAt u m) (bitAt v m) (chUV.wire m)
      let qC := qIff (chComp.wire (m + 1)) sC
      let qU := qIff (chUV.wire (m + 1)) sU
      have hsCq := isQFree_bvLeStepForm (isQFree_bitAt hmv m) (isQFree_bitAt hmu m)
        (chComp.wire_atom m (Nat.le_of_lt hm)).1
      have hsMq := isQFree_bvLeStepForm (isQFree_bitAt hmv m) (isQFree_bitAt hmu m)
        (chUV.wire_atom m (Nat.le_of_lt hm)).1
      have hsUq := isQFree_bvLeStepForm (isQFree_bitAt hu m) (isQFree_bitAt hv m) (chUV.wire_atom m (Nat.le_of_lt hm)).1
      have hsCs := qSize_bvLeStepForm (qSize_bitAt hmv m) (qSize_bitAt hmu m) (chComp.wire_atom m (Nat.le_of_lt hm)).2
      have hsMs := qSize_bvLeStepForm (qSize_bitAt hmv m) (qSize_bitAt hmu m) (chUV.wire_atom m (Nat.le_of_lt hm)).2
      have hsUs := qSize_bvLeStepForm (qSize_bitAt hu m) (qSize_bitAt hv m) (chUV.wire_atom m (Nat.le_of_lt hm)).2
      (chComp.cutStep hmv hmu m hm (fun _ h => List.mem_append_right _ h)
        (chUV.cutStep hu hv m hm (fun _ h => List.mem_cons_of_mem _ (List.mem_append_right _ h))
          (g0StarBCutPolyGen 50 (isQFree_qIff hsCq hsMq)
            (by simp only [qIff, qSize, show qSize sC = 11 from hsCs, show qSize sM = 11 from hsMs]; omega)
            ((g0StarBRule (k := 4) ![bitAt mv m, bitAt mu m, chComp.wire m, chUV.wire m]
              (fun r => by
                fin_cases r
                · exact isQFree_bitAt hmv m
                · exact isQFree_bitAt hmu m
                · exact (chComp.wire_atom m (Nat.le_of_lt hm)).1
                · exact (chUV.wire_atom m (Nat.le_of_lt hm)).1)
              [BoolForm.iff (.var 2) (.var 3)]
              (BoolForm.iff (bvLeStepBF (.var 0) (.var 1) (.var 2)) (bvLeStepBF (.var 0) (.var 1) (.var 3)))
              (qU :: qC :: (accumList F (m + 1) ++ Γ)) (F (m + 1) :: Δ') (by decide)
              (fun g hg => by
                rcases List.mem_singleton.mp hg with rfl
                exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_append_left _ (by
                  change qIff (chComp.wire m) (chUV.wire m) ∈ accumList F (m + 1)
                  rw [← hFm]; exact mem_accumList_of_lt F (Nat.lt_succ_self m)))))
              1 (Nat.le_refl 1)
              (fun r => by
                fin_cases r
                · exact Nat.le_of_eq (qSize_bitAt hmv m)
                · exact Nat.le_of_eq (qSize_bitAt hmu m)
                · exact Nat.le_of_eq (chComp.wire_atom m (Nat.le_of_lt hm)).2
                · exact Nat.le_of_eq (chUV.wire_atom m (Nat.le_of_lt hm)).2)
              (by decide) (by decide)
              ⟨(fun g hg => by rcases List.mem_singleton.mp hg with rfl; decide), by decide⟩).castR rfl)
            (g0StarBCutPolyGen 50 (isQFree_qIff hsMq hsUq)
              (by simp only [qIff, qSize, show qSize sM = 11 from hsMs, show qSize sU = 11 from hsUs]; omega)
              ((g0StarBRule (k := 6) ![bitAt u m, bitAt v m, bitAt mu m, bitAt mv m, bitAt mask m, chUV.wire m]
                (fun r => by
                  fin_cases r
                  · exact isQFree_bitAt hu m
                  · exact isQFree_bitAt hv m
                  · exact isQFree_bitAt hmu m
                  · exact isQFree_bitAt hmv m
                  · exact isQFree_bitAt hmk m
                  · exact (chUV.wire_atom m (Nat.le_of_lt hm)).1)
                [.imp (.var 0) (.var 4), .imp (.var 1) (.var 4),
                 BoolForm.iff (.var 2) (.and (.var 4) (.neg (.var 0))),
                 BoolForm.iff (.var 3) (.and (.var 4) (.neg (.var 1)))]
                (BoolForm.iff (bvLeStepBF (.var 3) (.var 2) (.var 5)) (bvLeStepBF (.var 0) (.var 1) (.var 5)))
                (qIff sC sM :: qU :: qC :: (accumList F (m + 1) ++ Γ)) (F (m + 1) :: Δ') (by decide)
                (fun g hg => by
                  simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
                  rcases hg with rfl | rfl | rfl | rfl
                  · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _
                      (List.mem_cons_of_mem _ (List.mem_append_right _ (hUM m hm))))
                  · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _
                      (List.mem_cons_of_mem _ (List.mem_append_right _ (hVM m hm))))
                  · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _
                      (List.mem_cons_of_mem _ (List.mem_append_right _ (hMU m hm))))
                  · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _
                      (List.mem_cons_of_mem _ (List.mem_append_right _ (hMV m hm)))))
                1 (Nat.le_refl 1)
                (fun r => by
                  fin_cases r
                  · exact Nat.le_of_eq (qSize_bitAt hu m)
                  · exact Nat.le_of_eq (qSize_bitAt hv m)
                  · exact Nat.le_of_eq (qSize_bitAt hmu m)
                  · exact Nat.le_of_eq (qSize_bitAt hmv m)
                  · exact Nat.le_of_eq (qSize_bitAt hmk m)
                  · exact Nat.le_of_eq (chUV.wire_atom m (Nat.le_of_lt hm)).2)
                (by decide) (by decide)
                ⟨(fun g hg => by
                  simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
                  rcases hg with rfl | rfl | rfl | rfl <;> decide),
                 by decide⟩).castR rfl)
              ((g0StarBRuleR (k := 5) ![chComp.wire (m + 1), chUV.wire (m + 1), sC, sM, sU]
                (fun r => by
                  fin_cases r
                  · exact (chComp.wire_atom (m + 1) (Nat.succ_le_of_lt hm)).1
                  · exact (chUV.wire_atom (m + 1) (Nat.succ_le_of_lt hm)).1
                  · exact hsCq
                  · exact hsMq
                  · exact hsUq)
                [BoolForm.iff (.var 0) (.var 2), BoolForm.iff (.var 1) (.var 4),
                 BoolForm.iff (.var 2) (.var 3), BoolForm.iff (.var 3) (.var 4)]
                (BoolForm.iff (.var 0) (.var 1))
                (qIff sM sU :: qIff sC sM :: qU :: qC :: (accumList F (m + 1) ++ Γ)) Δ' (by decide)
                (fun g hg => by
                  simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
                  rcases hg with rfl | rfl | rfl | rfl
                  · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
                  · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)
                  · exact List.mem_cons_of_mem _ List.mem_cons_self
                  · exact List.mem_cons_self)
                11 (by omega)
                (fun r => by
                  fin_cases r
                  · exact Nat.le_trans (Nat.le_of_eq (chComp.wire_atom (m + 1) (Nat.succ_le_of_lt hm)).2) (by decide)
                  · exact Nat.le_trans (Nat.le_of_eq (chUV.wire_atom (m + 1) (Nat.succ_le_of_lt hm)).2) (by decide)
                  · exact Nat.le_of_eq hsCs
                  · exact Nat.le_of_eq hsMs
                  · exact Nat.le_of_eq hsUs)
                (by decide) (by decide)
                ⟨(fun g hg => by
                  simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
                  rcases hg with rfl | rfl | rfl | rfl <;> decide),
                 by decide⟩).castRPoly
                (by apply congrArg (· :: Δ'); rw [hFm1]; rfl)))))).mono (polyCost_mono (by omega) _ _))).castR
      (by simp only [F, Nat.min_self])
    |>.mono (polyCost_mono (chainLoop_coeff_le2 N (P₁ + P₂ + 8450) 7 P₁ P₂ 8500 (by omega)) Γ Δ)

/-! ## Section 2: Flat-Gate `G_0^*` Circuit Primitive Specifications -/

/-- Absorb a single succedent formula `R` (of `qSize R ≤ Rsz`) from `polyCost P Γ (R :: Δ)` into
`polyCost (P + Rsz + 2) Γ Δ`. -/
def GStarBounded.dropRPoly {r : Nat} {Γ Δ : List QForm} {R : QForm} {P Rsz : Nat}
    (hR : qSize R ≤ Rsz) (d : GStarBounded r Γ (R :: Δ) (polyCost P Γ (R :: Δ))) :
    GStarBounded r Γ (R :: Δ) (polyCost (P + Rsz + 2) Γ Δ) :=
  d.mono (by
    have hExt := polyCost_ext (P₁ := P) (P₂ := P + Rsz + 2) (K := 1) (Q := Rsz) Γ Δ [] [R]
      (by simp) (by simp only [qListSize]; omega) (by omega) (by omega)
    simp only [List.nil_append, List.cons_append] at hExt
    exact Nat.le_trans hExt (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by omega))))

/-- Absorb an appended antecedent list `E` (of length `≤ K` and `qListSize ≤ Q`) from
`polyCost P (E ++ Γ) Δ` into `polyCost (P + K + Q) Γ Δ`. -/
def GStarBounded.dropAppendLPoly {r : Nat} {Γ E Δ : List QForm} {P K Q : Nat}
    (hK : E.length ≤ K) (hQ : qListSize E ≤ Q)
    (d : GStarBounded r (E ++ Γ) Δ (polyCost P (E ++ Γ) Δ)) :
    GStarBounded r (E ++ Γ) Δ (polyCost (P + K + Q) Γ Δ) :=
  d.mono (by
    have hExt := polyCost_ext (P₁ := P) (P₂ := P + K + Q) (K := K) (Q := Q) Γ Δ E []
      (by simp only [List.length_nil]; omega) (by simp only [qListSize]; omega)
      (by omega) (by omega)
    simp only [List.nil_append] at hExt
    exact Nat.le_trans hExt (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by omega))))

/-- Combine two `polyCost` bounds on the same sequent into `polyCost (P₁ + P₂) Γ Δ`. -/
theorem polyCost_add_self {P₁ P₂ : Nat} (Γ Δ : List QForm) :
    polyCost P₁ Γ Δ + polyCost P₂ Γ Δ ≤ polyCost (P₁ + P₂) Γ Δ :=
  polyCost_add Γ Δ (Nat.le_refl _)

/-- Explicit-formula wrapper around `g0StarBCutPolyGen` avoiding metavariable delay on `Q`. -/
def g0StarBCut {Γ Δ : List QForm} (Q : QForm) {P₁ P₂ : Nat} (QSz : Nat)
    (hQF : IsQFree Q = true) (hQSz : qSize Q ≤ QSz)
    (d₁ : GStarBounded 0 Γ (Q :: Δ) (polyCost P₁ Γ Δ))
    (d₂ : GStarBounded 0 (Q :: Γ) Δ (polyCost P₂ (Q :: Γ) Δ)) :
    GStarBounded 0 Γ Δ (polyCost (P₁ + P₂ + QSz + 5) Γ Δ) :=
  g0StarBCutPolyGen (Q := Q) QSz hQF hQSz d₁ d₂

/-- Bounded `polyCost` biconditional introduction for atomic formulas `A, B` (`qSize ≤ 1`). -/
def g0StarB_iffIntroPoly {Γ Δ : List QForm} (A B : QForm) {P₁ P₂ : Nat}
    (hA : qSize A ≤ 1) (hB : qSize B ≤ 1)
    (d₁ : GStarBounded 0 (A :: Γ) (B :: Δ) (polyCost P₁ (A :: Γ) Δ))
    (d₂ : GStarBounded 0 (B :: Γ) (A :: Δ) (polyCost P₂ (B :: Γ) Δ)) :
    GStarBounded 0 Γ (qIff A B :: Δ) (polyCost (P₁ + P₂ + 20) Γ Δ) :=
  (GStarBounded.iffIntro d₁ d₂).mono (by
    let P := P₁ + P₂ + 20
    let M1 := (Γ.length + Δ.length + P + 20) ^ 2
    let M2 := seqSize Γ Δ + P + 20
    have h1 : polyCost P₁ (A :: Γ) Δ ≤ P₁ * M1 * M2 := by
      simpa only [List.nil_append, List.cons_append] using
        polyCost_ext (P₁ := P₁) (P₂ := P) (K := 1) (Q := 1) Γ Δ [A] []
          (by simp) (by simp only [qListSize]; omega) (by omega) (by omega)
    have h2 : polyCost P₂ (B :: Γ) Δ ≤ P₂ * M1 * M2 := by
      simpa only [List.nil_append, List.cons_append] using
        polyCost_ext (P₁ := P₂) (P₂ := P) (K := 1) (Q := 1) Γ Δ [B] []
          (by simp) (by simp only [qListSize]; omega) (by omega) (by omega)
    have hS : 3 * seqSize Γ Δ + 4 * qSize A + 4 * qSize B + 5 ≤ 20 * M1 * M2 := by
      have hM1 : 1 ≤ M1 := by
        have h : 1 ≤ Γ.length + Δ.length + P + 20 := by omega
        simpa only [M1, Nat.pow_two] using Nat.mul_le_mul h h
      have h3 : 3 * seqSize Γ Δ + 4 * qSize A + 4 * qSize B + 5 ≤ 20 * M2 := by
        dsimp only [M2, P]; omega
      exact Nat.le_trans h3 (by
        have := Nat.mul_le_mul_right M2 (Nat.le_mul_of_pos_right 20 hM1)
        simpa only [Nat.mul_assoc] using this)
    have hAdd : P₁ * M1 * M2 + P₂ * M1 * M2 + 20 * M1 * M2 ≤ P * M1 * M2 := by
      rw [← Nat.add_mul, ← Nat.add_mul, ← Nat.add_mul, ← Nat.add_mul]
    have hSum := Nat.add_le_add (Nat.add_le_add h1 h2) hS
    have hRe : polyCost P₁ (A :: Γ) Δ + polyCost P₂ (B :: Γ) Δ + 3 * seqSize Γ Δ +
        4 * qSize A + 4 * qSize B + 5 =
        (polyCost P₁ (A :: Γ) Δ + polyCost P₂ (B :: Γ) Δ) +
        (3 * seqSize Γ Δ + 4 * qSize A + 4 * qSize B + 5) := by omega
    rw [hRe]; exact Nat.le_trans hSum hAdd)

/-- Boolean multiplexer formula `(c ∧ t) ∨ (¬c ∧ e)`. -/
def qIte (c t e : QForm) : QForm :=
  .or (.and c t) (.and (.neg c) e)

/-- Schematic `BoolForm` version of `qIte`. -/
def qIteBF {k : Nat} (c t e : BoolForm k) : BoolForm k :=
  .or (.and c t) (.and (.neg c) e)

/-- `qIteBF` instantiates definitionally to `qIte`. -/
@[simp] theorem inst_qIteBF {k : Nat} (xs : Fin k → QForm) (c t e : BoolForm k) :
    (qIteBF c t e).inst xs = qIte (c.inst xs) (t.inst xs) (e.inst xs) := rfl

/-- `qIte` is quantifier-free for quantifier-free inputs. -/
theorem isQFree_qIte {c t e : QForm}
    (hc : IsQFree c = true) (ht : IsQFree t = true) (he : IsQFree e = true) :
    IsQFree (qIte c t e) = true := by
  simp only [qIte, IsQFree, noQuant, lcQ, Bool.and_eq_true] at hc ht he ⊢
  exact ⟨⟨⟨hc.1, ht.1⟩, ⟨hc.1, he.1⟩⟩, ⟨⟨hc.2, ht.2⟩, ⟨hc.2, he.2⟩⟩⟩

/-- `qIte` has `qSize = 6` for atomic inputs. -/
theorem qSize_qIte {c t e : QForm} (hc : qSize c = 1) (ht : qSize t = 1) (he : qSize e = 1) :
    qSize (qIte c t e) = 8 := by
  simp only [qIte, qSize, hc, ht, he]

/-- Circuit definitions of an existing gate prefix stay in `circuitDefListAux` after appending gates. -/
theorem mem_circuitDefListAux_append_right (b : Nat) :
    ∀ (extra gs : List GateOp) {φ : QForm},
      φ ∈ circuitDefListAux b gs → φ ∈ circuitDefListAux b (extra ++ gs)
  | [], _, _, h => h
  | _ :: rest, gs, _, h => List.mem_cons_of_mem _ (mem_circuitDefListAux_append_right b rest gs h)

/-- Circuit definitions are preserved monotonically under `QCircuit.Extends`. -/
theorem mem_circuitDefList_extends' {c₁ c₂ : QCircuit} (hExt : c₁.Extends c₂) {b : Nat}
    {φ : QForm} (hMem : φ ∈ circuitDefList c₁ b) : φ ∈ circuitDefList c₂ b := by
  rcases hExt with ⟨extra, hEq⟩
  simp only [circuitDefList, hEq]
  exact mem_circuitDefListAux_append_right b extra c₁.gatesRev hMem

/-- Circuit definitions are preserved monotonically under `QCircuit.LogicExtends`. -/
theorem mem_circuitDefList_of_logicExtends {c₁ c₂ : QCircuit} (hExt : c₁.LogicExtends c₂) {b : Nat}
    {φ : QForm} (hMem : φ ∈ circuitDefList c₁ b) : φ ∈ circuitDefList c₂ b :=
  mem_circuitDefList_extends' (c₁.extends_of_logicExtends hExt) hMem

/-- The newly added gate equation `fvar (b + c.size) ↔ op.toQForm b` lies in `circuitDefList`. -/
theorem mem_circuitDefList_addGate (c : QCircuit) (op : GateOp) (hwf : op.wf c.size = true) (b : Nat) :
    qIff (.fvar (b + c.size)) (op.toQForm b) ∈ circuitDefList (c.addGate op hwf).1 b :=
  List.mem_cons_self

/-- Gate equation membership for `addLogicGate` under any extending circuit `cTot`. -/
theorem mem_addLogicGate {c cTot : QCircuit} {op : GateOp} {hwf : op.wf c.size = true}
    {hlog : onlyLogicGates [op] = true} (hExt : (addLogicGate c op hwf hlog).circuit.Extends cTot)
    {b : Nat} {Γ : List QForm} (hDef : ∀ φ ∈ circuitDefList cTot b, φ ∈ Γ) :
    qIff (.fvar (b + (addLogicGate c op hwf hlog).wire)) (op.toQForm b) ∈ Γ :=
  hDef _ (mem_circuitDefList_extends' hExt (mem_circuitDefList_addGate c op hwf b))

/-- Gate equation `fvar (b + wire) ↔ ⊥` for `addConstFalse`. -/
theorem mem_addConstFalse {c cTot : QCircuit} (hExt : (addConstFalse c).circuit.Extends cTot)
    {b : Nat} {Γ : List QForm} (hDef : ∀ φ ∈ circuitDefList cTot b, φ ∈ Γ) :
    qIff (.fvar (b + (addConstFalse c).wire)) .bot ∈ Γ :=
  mem_addLogicGate hExt hDef

/-- Gate equation `fvar (b + wire) ↔ ⊤` for `addConstTrue`. -/
theorem mem_addConstTrue {c cTot : QCircuit} (hExt : (addConstTrue c).circuit.Extends cTot)
    {b : Nat} {Γ : List QForm} (hDef : ∀ φ ∈ circuitDefList cTot b, φ ∈ Γ) :
    qIff (.fvar (b + (addConstTrue c).wire)) .top ∈ Γ :=
  mem_addLogicGate hExt hDef

/-- Gate equation `fvar (b + wire) ↔ fvar (b + a)` for `addCopy`. -/
theorem mem_addCopy {c cTot : QCircuit} {a : Nat} {ha : a < c.size}
    (hExt : (addCopy c a ha).circuit.Extends cTot)
    {b : Nat} {Γ : List QForm} (hDef : ∀ φ ∈ circuitDefList cTot b, φ ∈ Γ) :
    qIff (.fvar (b + (addCopy c a ha).wire)) (.fvar (b + a)) ∈ Γ :=
  mem_addLogicGate hExt hDef

/-- Gate equation `fvar (b + wire) ↔ ¬fvar (b + a)` for `addNeg`. -/
theorem mem_addNeg {c cTot : QCircuit} {a : Nat} {ha : a < c.size}
    (hExt : (addNeg c a ha).circuit.Extends cTot)
    {b : Nat} {Γ : List QForm} (hDef : ∀ φ ∈ circuitDefList cTot b, φ ∈ Γ) :
    qIff (.fvar (b + (addNeg c a ha).wire)) (.neg (.fvar (b + a))) ∈ Γ :=
  mem_addLogicGate hExt hDef

/-- Gate equation `fvar (b + wire) ↔ fvar (b + a) ∧ fvar (b + d)` for `addAnd`. -/
theorem mem_addAnd {c cTot : QCircuit} {a d : Nat} {ha : a < c.size} {hd : d < c.size}
    (hExt : (addAnd c a d ha hd).circuit.Extends cTot)
    {b : Nat} {Γ : List QForm} (hDef : ∀ φ ∈ circuitDefList cTot b, φ ∈ Γ) :
    qIff (.fvar (b + (addAnd c a d ha hd).wire)) (.and (.fvar (b + a)) (.fvar (b + d))) ∈ Γ :=
  mem_addLogicGate hExt hDef

/-- Gate equation `fvar (b + wire) ↔ fvar (b + a) ∨ fvar (b + d)` for `addOr`. -/
theorem mem_addOr {c cTot : QCircuit} {a d : Nat} {ha : a < c.size} {hd : d < c.size}
    (hExt : (addOr c a d ha hd).circuit.Extends cTot)
    {b : Nat} {Γ : List QForm} (hDef : ∀ φ ∈ circuitDefList cTot b, φ ∈ Γ) :
    qIff (.fvar (b + (addOr c a d ha hd).wire)) (.or (.fvar (b + a)) (.fvar (b + d))) ∈ Γ :=
  mem_addLogicGate hExt hDef

/-- Every leaf wire added by `addInputVec c v` has its defining equation `fvar (b + wires j) ↔ v j`
in `Γ` whenever `(addInputVec c v).circuit` extends to `cTot`. -/
theorem mem_addInputVec : ∀ {W : Nat} {c cTot : QCircuit} (v : BitVecQ W),
    (addInputVec c v).circuit.Extends cTot → ∀ {b : Nat} {Γ : List QForm},
      (∀ φ ∈ circuitDefList cTot b, φ ∈ Γ) →
      ∀ j : Fin W, qIff (.fvar (b + (addInputVec c v).wires j)) (v j) ∈ Γ
  | 0, _, _, _, _, _, _, _, j => Fin.elim0 j
  | _ + 1, c, cTot, v, hExt, b, Γ, hDef, j => by
      dsimp only [addInputVec] at hExt ⊢
      let res := c.addGate (.input (v 0)) rfl
      let rRest := addInputVec res.1 (fun i => v i.succ)
      cases j using Fin.cases with
      | zero =>
          simp only [Fin.cases_zero]
          exact hDef _ (mem_circuitDefList_extends' (res.1.extends_trans rRest.ext hExt)
            (mem_circuitDefList_addGate c (.input (v 0)) rfl b))
      | succ i =>
          simp only [Fin.cases_succ]
          exact mem_addInputVec (fun r => v r.succ) hExt hDef i

/-- Pure arithmetic helper for `g0StarB_le_highBit_bot` budget bounds. -/
theorem highBit_bot_budget_arith (D PStep : Nat) :
    ((32 + (D + 1) + (D + 1)) + (2 * D + 1) ≤ (D + 1) * (2 * PStep + 3100) + 2 * PStep + 3100) ∧
    ((32 + (D + 1) + (D + 1)) + (8 * D + 1) ≤ (D + 1) * (2 * PStep + 3100) + 2 * PStep + 3100) ∧
    ((D * (PStep + 1445 + 7 + 2) + (PStep + 1445) + 1) + (D + 1) ≤
      (D + 1) * (2 * PStep + 3100) + 2 * PStep + 3100) ∧
    ((D + 1) * (PStep + 1445 + 1 + 2) + (PStep + 1445) + 1 ≤
      (D + 1) * (2 * PStep + 3100) + 2 * PStep + 3100) ∧
    ((32 + (D + 1) + (D + 1)) + (D * (PStep + 1445 + 7 + 2) + (PStep + 1445) + 1) +
      ((D + 1) * (PStep + 1445 + 1 + 2) + (PStep + 1445) + 1) ≤
      (D + 1) * (2 * PStep + 3100) + 2 * PStep + 3100) := by
  have hDle : D * (PStep + 1445 + 7 + 2) ≤ (D + 1) * (PStep + 1445 + 7 + 2) :=
    Nat.mul_le_mul_right _ (Nat.le_succ D)
  have h12 : 12 * (D + 1) ≤ (D + 1) * (2 * PStep + 3100) := by
    rw [Nat.mul_comm 12 (D + 1)]; exact Nat.mul_le_mul_left (D + 1) (by omega)
  have hAdd1 : (D + 1) * (PStep + 1445 + 7 + 2) + (D + 1) ≤ (D + 1) * (2 * PStep + 3100) := by
    have h1 : (D + 1) * (PStep + 1445 + 7 + 2) + (D + 1) * 1 ≤ (D + 1) * (2 * PStep + 3100) := by
      rw [← Nat.mul_add]; exact Nat.mul_le_mul_left (D + 1) (by omega)
    simpa only [Nat.mul_one] using h1
  have hC3m : (D + 1) * (PStep + 1445 + 1 + 2) ≤ (D + 1) * (2 * PStep + 3100) :=
    Nat.mul_le_mul_left (D + 1) (by omega)
  have hComb : 2 * (D + 1) + (D + 1) * (PStep + 1445 + 7 + 2) + (D + 1) * (PStep + 1445 + 1 + 2) ≤
      (D + 1) * (2 * PStep + 3100) := by
    rw [Nat.mul_comm 2 (D + 1), ← Nat.mul_add, ← Nat.mul_add]
    exact Nat.mul_le_mul_left (D + 1) (by omega)
  have hAs : (D + 1) * (2 * PStep + 3100) + (2 * PStep + 3100) =
      (D + 1) * (2 * PStep + 3100) + 2 * PStep + 3100 := by simp only [Nat.add_assoc]
  have h1Q : (32 + (D + 1) + (D + 1)) + (8 * D + 1) ≤
      (D + 1) * (2 * PStep + 3100) + 2 * PStep + 3100 := by
    rw [← hAs]
    have hL : (32 + (D + 1) + (D + 1)) + (8 * D + 1) ≤ 12 * (D + 1) + (2 * PStep + 3100) := by
      clear hDle h12 hAdd1 hC3m hComb hAs; omega
    exact Nat.le_trans hL (Nat.add_le_add_right h12 _)
  have h1K := Nat.le_trans
    (Nat.add_le_add_left (by clear hDle h12 hAdd1 hC3m hComb hAs h1Q; omega : 2 * D + 1 ≤ 8 * D + 1) _) h1Q
  have h2K : (D * (PStep + 1445 + 7 + 2) + (PStep + 1445) + 1) + (D + 1) ≤
      (D + 1) * (2 * PStep + 3100) + 2 * PStep + 3100 := by
    rw [← hAs]
    have hA := Nat.le_trans (Nat.add_le_add_right hDle _) hAdd1
    have hB : (PStep + 1445) + 1 ≤ 2 * PStep + 3100 := by
      clear hDle h12 hAdd1 hC3m hComb hAs h1Q h1K hA; omega
    have hRe : (D * (PStep + 1445 + 7 + 2) + (PStep + 1445) + 1) + (D + 1) =
        (D * (PStep + 1445 + 7 + 2) + (D + 1)) + ((PStep + 1445) + 1) := by
      rw [Nat.add_assoc (D * _), Nat.add_right_comm]
    rw [hRe]; exact Nat.add_le_add hA hB
  have h3K : (D + 1) * (PStep + 1445 + 1 + 2) + (PStep + 1445) + 1 ≤
      (D + 1) * (2 * PStep + 3100) + 2 * PStep + 3100 := by
    rw [← hAs, Nat.add_assoc]
    have hB : (PStep + 1445) + 1 ≤ 2 * PStep + 3100 := by
      clear hDle h12 hAdd1 hC3m hComb hAs h1Q h1K h2K; omega
    exact Nat.add_le_add hC3m hB
  have hSum : (32 + (D + 1) + (D + 1)) + (D * (PStep + 1445 + 7 + 2) + (PStep + 1445) + 1) +
      ((D + 1) * (PStep + 1445 + 1 + 2) + (PStep + 1445) + 1) ≤
      (D + 1) * (2 * PStep + 3100) + 2 * PStep + 3100 := by
    rw [← hAs]
    have hA := Nat.le_trans (Nat.add_le_add_right (Nat.add_le_add_left hDle _) _) hComb
    have hB : 32 + ((PStep + 1445) + 1) + ((PStep + 1445) + 1) ≤ 2 * PStep + 3100 := by
      clear hDle h12 hAdd1 hC3m hComb hAs h1Q h1K h2K h3K hA; omega
    have hEq : ∀ x y z u v w : Nat, (x + y) + (z + u) + (v + w) = (y + z + v) + (x + u + w) := by
      intro x y z u v w; clear hDle h12 hAdd1 hC3m hComb hAs h1Q h1K h2K h3K hA hB; omega
    have h2D : (D + 1) + (D + 1) = 2 * (D + 1) := by
      clear hDle h12 hAdd1 hC3m hComb hAs h1Q h1K h2K h3K hA hB hEq; omega
    rw [Nat.add_assoc 32, h2D, Nat.add_assoc (D * _), Nat.add_assoc ((D + 1) * _),
      hEq 32 (2 * (D + 1)) (D * (PStep + 1445 + 7 + 2)) ((PStep + 1445) + 1)
        ((D + 1) * (PStep + 1445 + 1 + 2)) ((PStep + 1445) + 1)]
    exact Nat.add_le_add hA hB
  exact ⟨h1K, h1Q, h2K, h3K, hSum⟩

/-- If `u ≤ v` (`ch.wire N ∈ Γ`) and all high bits `j ∈ [K, N)` of `v` are `.bot`, then every
bit `j ∈ [K, N)` of `u` is provably `⊥` in `G_0^*` (continuation style). -/
def g0StarB_le_highBit_bot {W₁ W₂ N K PStep : Nat} {u : BitVecQ W₁} {v : BitVecQ W₂}
    (hu : BitVecAtom u) (hv : BitVecAtom v) {Γ Δ : List QForm} (BCont : Nat)
    (ch : LeChain Γ u v N PStep) (hKN : K ≤ N) (hTop : ch.wire N ∈ Γ)
    (hVBot : ∀ j, K ≤ j → j < N → bitAt v j = .bot)
    (dCont : GStarBounded 0 (accumList (fun i => qIff (bitAt u (K + i)) .bot) (N - K) ++ Γ) Δ BCont) :
    GStarBounded 0 Γ Δ
      (BCont + polyCost ((N - K + 1) * (2 * PStep + 3100) + 2 * PStep + 3100) Γ Δ) := by
  let D := N - K
  let hiW : Nat → QForm := fun i => ch.wire (N - i)
  have hHiQF : ∀ i, IsQFree (hiW i) = true := fun i => (ch.wire_atom (N - i) (Nat.sub_le N i)).1
  have hHiSz : ∀ i < D + 1, qSize (hiW i) ≤ 1 := fun i _ =>
    Nat.le_of_eq (ch.wire_atom (N - i) (Nat.sub_le N i)).2
  let bitF : Nat → QForm := fun i => qIff (bitAt u (K + i)) .bot
  have hBitQF : ∀ i, IsQFree (bitF i) = true := fun i => isQFree_qIff (isQFree_bitAt hu (K + i)) rfl
  have hBitSz : ∀ i < D, qSize (bitF i) ≤ 7 := fun i _ => by
    simp only [bitF, qIff, qSize, qSize_bitAt hu (K + i)]; exact Nat.le_refl 7
  let ΓH := accumList hiW (D + 1) ++ Γ
  let dBits := g0StarBAccumCuts bitF hBitQF (PStep + 1445) 7
    (BCont + polyCost (32 + (D + 1) + (D + 1)) (accumList bitF D ++ ΓH) Δ) D hBitSz
    (fun i hi => by
      have hjLt : K + i < N := by omega
      have hSub : N - (D - (i + 1)) = (K + i) + 1 := by omega
      have hIdx : D - (i + 1) < D + 1 := by omega
      have hWireMem : ch.wire ((K + i) + 1) ∈ accumList hiW (D + 1) := by
        have hm := mem_accumList_of_lt hiW hIdx
        simp only [hiW, hSub] at hm; exact hm
      have hVb : bitAt v (K + i) = .bot := hVBot (K + i) (by omega) hjLt
      let qS := qIff (ch.wire ((K + i) + 1)) (bvLeStepForm (bitAt u (K + i)) (bitAt v (K + i)) (ch.wire (K + i)))
      have dStep := ch.cutStep hu hv (K + i) hjLt
        (fun _ h => List.mem_append_right _ (List.mem_append_right _ h))
        ((g0StarBRuleR (k := 3) ![ch.wire ((K + i) + 1), bitAt u (K + i), ch.wire (K + i)]
          (fun r => by
            fin_cases r
            · exact (ch.wire_atom ((K + i) + 1) (Nat.succ_le_of_lt hjLt)).1
            · exact isQFree_bitAt hu (K + i)
            · exact (ch.wire_atom (K + i) (Nat.le_of_lt hjLt)).1)
          [BoolForm.iff (.var 0) (bvLeStepBF (.var 1) .bot (.var 2)), .var 0]
          (BoolForm.iff (.var 1) .bot) (qS :: (accumList bitF i ++ ΓH)) Δ (by decide)
          (fun g hg => by
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
            rcases hg with rfl | rfl
            · change qIff (ch.wire ((K + i) + 1)) (bvLeStepForm (bitAt u (K + i)) .bot (ch.wire (K + i))) ∈ _
              rw [← hVb]; exact List.mem_cons_self
            · exact List.mem_cons_of_mem _ (List.mem_append_right _ (List.mem_append_left _ hWireMem)))
          1 (Nat.le_refl 1)
          (fun r => by
            fin_cases r
            · exact Nat.le_of_eq (ch.wire_atom ((K + i) + 1) (Nat.succ_le_of_lt hjLt)).2
            · exact Nat.le_of_eq (qSize_bitAt hu (K + i))
            · exact Nat.le_of_eq (ch.wire_atom (K + i) (Nat.le_of_lt hjLt)).2)
          (by decide) (by decide)
          ⟨(fun g hg => by
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
            rcases hg with rfl | rfl <;> decide), by decide⟩).castRPoly rfl)
      exact dStep.mono (by
        have hExt := polyCost_ext (P₁ := PStep + (400 * 1 + 1000) + 35) (P₂ := PStep + 1445)
          (K := 1) (Q := 7) (accumList bitF i ++ ΓH) Δ [] [bitF i]
          (by simp) (by simp only [qListSize, bitF, qIff, qSize, qSize_bitAt hu (K + i)]; omega)
          (by omega) (by omega)
        simp only [List.nil_append, List.cons_append] at hExt
        exact Nat.le_trans hExt (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by omega)))))
    (dCont.subsetPoly (K := D + 1) (Q := D + 1)
      (fun a ha => by
        rcases List.mem_append.mp ha with h1 | h2
        · exact List.mem_append_left _ h1
        · exact List.mem_append_right _ (List.mem_append_right _ h2))
      (fun _ h => h)
      (by simp only [ΓH, List.length_append, accumList_length]; omega)
      (by
        have hq := qListSize_accumList_le hiW 1 (D + 1) hHiSz
        dsimp only [bitF, D, ΓH] at hq ⊢
        simp only [seqSize, qListSize_append, Nat.mul_one] at hq ⊢; omega))
  let dAll := g0StarBAccumCuts hiW hHiQF (PStep + 1445) 1 _ (D + 1) hHiSz
    (fun m hm =>
      match m with
      | 0 => by
          have hSub0 : N - 0 = N := Nat.sub_zero N
          exact (GStarBounded.ax (hiW 0)
            (List.mem_append_right _ (by simp only [hiW, hSub0]; exact hTop))
            List.mem_cons_self).mono (by
              have hs := seqSize_le_polyCost (accumList hiW 0 ++ Γ) (hiW 0 :: Δ)
              have hExt := polyCost_ext (P₁ := 1) (P₂ := PStep + 1445) (K := 1) (Q := 1)
                (accumList hiW 0 ++ Γ) Δ [] [hiW 0]
                (by simp) (by simp only [qListSize, hiW, (ch.wire_atom _ (Nat.sub_le N 0)).2]; omega)
                (by omega) (by omega)
              simp only [List.nil_append, List.cons_append] at hExt
              exact Nat.le_trans hs (Nat.le_trans hExt
                (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by omega)))))
      | i + 1 => by
          have hjLt : N - (i + 1) < N := by omega
          have hjGe : K ≤ N - (i + 1) := by omega
          set j := N - (i + 1)
          have hJ1 : N - i = j + 1 := by omega
          have hPrevMem : ch.wire (j + 1) ∈ accumList hiW (i + 1) := by
            have hmem := mem_accumList_of_lt hiW (Nat.lt_succ_self i)
            simp only [hiW, hJ1] at hmem; exact hmem
          have hVb : bitAt v j = .bot := hVBot j hjGe hjLt
          let qS := qIff (ch.wire (j + 1)) (bvLeStepForm (bitAt u j) (bitAt v j) (ch.wire j))
          have dStep := ch.cutStep hu hv j hjLt (fun _ h => List.mem_append_right _ h)
            ((g0StarBRuleR (k := 3) ![ch.wire (j + 1), bitAt u j, ch.wire j]
              (fun r => by
                fin_cases r
                · exact (ch.wire_atom (j + 1) (Nat.succ_le_of_lt hjLt)).1
                · exact isQFree_bitAt hu j
                · exact (ch.wire_atom j (Nat.le_of_lt hjLt)).1)
              [BoolForm.iff (.var 0) (bvLeStepBF (.var 1) .bot (.var 2)), .var 0]
              (.var 2) (qS :: (accumList hiW (i + 1) ++ Γ)) Δ (by decide)
              (fun g hg => by
                simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
                rcases hg with rfl | rfl
                · change qIff (ch.wire (j + 1)) (bvLeStepForm (bitAt u j) .bot (ch.wire j)) ∈ _
                  rw [← hVb]; exact List.mem_cons_self
                · exact List.mem_cons_of_mem _ (List.mem_append_left _ hPrevMem))
              1 (Nat.le_refl 1)
              (fun r => by
                fin_cases r
                · exact Nat.le_of_eq (ch.wire_atom (j + 1) (Nat.succ_le_of_lt hjLt)).2
                · exact Nat.le_of_eq (qSize_bitAt hu j)
                · exact Nat.le_of_eq (ch.wire_atom j (Nat.le_of_lt hjLt)).2)
              (by decide) (by decide)
              ⟨(fun g hg => by
                simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
                rcases hg with rfl | rfl <;> decide), by decide⟩).castRPoly rfl)
          exact dStep.mono (by
            have hExt := polyCost_ext (P₁ := PStep + (400 * 1 + 1000) + 35) (P₂ := PStep + 1445)
              (K := 1) (Q := 1) (accumList hiW (i + 1) ++ Γ) Δ [] [hiW (i + 1)]
              (by simp) (by simp only [qListSize, hiW, (ch.wire_atom _ (Nat.sub_le N (i + 1))).2]; omega)
              (by omega) (by omega)
            simp only [List.nil_append, List.cons_append] at hExt
            exact Nat.le_trans hExt (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by omega)))))
    dBits
  refine dAll.mono ?_
  clear dAll dBits dCont
  have hLH : (accumList hiW (D + 1)).length = D + 1 := accumList_length hiW (D + 1)
  have hQH : qListSize (accumList hiW (D + 1)) ≤ D + 1 := by
    have h := qListSize_accumList_le hiW 1 (D + 1) hHiSz; simpa only [Nat.mul_one] using h
  have hLB : (accumList bitF D).length = D := accumList_length bitF D
  have hQB : qListSize (accumList bitF D) ≤ D * 7 := qListSize_accumList_le bitF 7 D hBitSz
  let P := (D + 1) * (2 * PStep + 3100) + 2 * PStep + 3100
  let A := (Γ.length + Δ.length + P + 20) ^ 2
  let M := seqSize Γ Δ + P + 20
  let C1 := 32 + (D + 1) + (D + 1)
  let C2 := D * (PStep + 1445 + 7 + 2) + (PStep + 1445) + 1
  let C3 := (D + 1) * (PStep + 1445 + 1 + 2) + (PStep + 1445) + 1
  have ⟨h1K, h1Q, h2K, h3K, hSum⟩ := highBit_bot_budget_arith D PStep
  have hP1 : polyCost C1 (accumList bitF D ++ ΓH) Δ ≤ C1 * A * M := by
    have hL : (accumList bitF D ++ accumList hiW (D + 1)).length + ([] : List QForm).length ≤ 2 * D + 1 := by
      simp only [List.length_append, hLB, hLH, List.length_nil]; omega
    have hQ : qListSize (accumList bitF D ++ accumList hiW (D + 1)) + qListSize [] ≤ 8 * D + 1 := by
      simp only [qListSize_append, qListSize]; omega
    have hAssoc : accumList bitF D ++ ΓH = (accumList bitF D ++ accumList hiW (D + 1)) ++ Γ := by
      simp only [ΓH, List.append_assoc]
    rw [hAssoc]
    simpa only [List.nil_append] using
      polyCost_ext (P₁ := C1) (P₂ := P) Γ Δ (accumList bitF D ++ accumList hiW (D + 1)) [] hL hQ h1K h1Q
  have hP2 : polyCost C2 ΓH Δ ≤ C2 * A * M := by
    have hL : (accumList hiW (D + 1)).length + ([] : List QForm).length ≤ D + 1 := by
      simp only [hLH, List.length_nil]; omega
    have hQ : qListSize (accumList hiW (D + 1)) + qListSize [] ≤ D + 1 := by
      simp only [qListSize]; omega
    simpa only [List.nil_append] using
      polyCost_ext (P₁ := C2) (P₂ := P) Γ Δ (accumList hiW (D + 1)) [] hL hQ h2K h2K
  have hP3 : polyCost C3 Γ Δ ≤ C3 * A * M := by
    simpa only [List.nil_append] using
      polyCost_ext (P₁ := C3) (P₂ := P) (K := 0) (Q := 0) Γ Δ [] [] (by simp) (by simp [qListSize]) h3K h3K
  have hAdd : C1 * A * M + C2 * A * M + C3 * A * M ≤ P * A * M := by
    rw [← Nat.add_mul, ← Nat.add_mul, ← Nat.add_mul, ← Nat.add_mul]
    exact Nat.mul_le_mul_right M (Nat.mul_le_mul_right A hSum)
  dsimp only [polyCost]
  change BCont + polyCost C1 (accumList bitF D ++ ΓH) Δ + polyCost C2 ΓH Δ + polyCost C3 Γ Δ ≤
    BCont + P * A * M
  rw [Nat.add_assoc, Nat.add_assoc]
  have h123 : polyCost C1 (accumList bitF D ++ ΓH) Δ + (polyCost C2 ΓH Δ + polyCost C3 Γ Δ) ≤
      P * A * M := by
    rw [← Nat.add_assoc]
    exact Nat.le_trans (Nat.add_le_add (Nat.add_le_add hP1 hP2) hP3) hAdd
  exact Nat.add_le_add_left h123 BCont

/-- Flat-gate `G_0^*` specification of `addIff c a d`: `fvar (b + wire) ↔ (fvar (b + a) ↔ fvar (b + d))`. -/
def g0StarB_addIff {c cTot : QCircuit} {a d : Nat} {ha : a < c.size} {hd : d < c.size}
    (hExt : (addIff c a d ha hd).circuit.Extends cTot)
    {b : Nat} {Γ Δ : List QForm} (hDef : ∀ φ ∈ circuitDefList cTot b, φ ∈ Γ) :
    GStarBounded 0 Γ
      (qIff (.fvar (b + (addIff c a d ha hd).wire)) (qIff (.fvar (b + a)) (.fvar (b + d))) :: Δ)
      (polyCost 3000 Γ Δ) := by
  dsimp only [addIff] at hExt ⊢
  let r1 := addNeg c a ha
  let h1 := c.size_le_of_extends (c.extends_of_logicExtends r1.ext)
  let r2 := addNeg r1.circuit d (Nat.lt_of_lt_of_le hd h1)
  let h2 := r1.circuit.size_le_of_extends (r1.circuit.extends_of_logicExtends r2.ext)
  let r3 := addAnd r2.circuit a d (Nat.lt_of_lt_of_le ha (Nat.le_trans h1 h2))
    (Nat.lt_of_lt_of_le hd (Nat.le_trans h1 h2))
  let h3 := r2.circuit.size_le_of_extends (r2.circuit.extends_of_logicExtends r3.ext)
  let r4 := addAnd r3.circuit r1.wire r2.wire
    (Nat.lt_of_lt_of_le r1.lt (Nat.le_trans h2 h3)) (Nat.lt_of_lt_of_le r2.lt h3)
  let h4 := r3.circuit.size_le_of_extends (r3.circuit.extends_of_logicExtends r4.ext)
  let r5 := addOr r4.circuit r3.wire r4.wire (Nat.lt_of_lt_of_le r3.lt h4) r4.lt
  have e5 : r5.circuit.Extends cTot := hExt
  have e4 : r4.circuit.Extends cTot := r4.circuit.extends_trans (r4.circuit.extends_of_logicExtends r5.ext) e5
  have e3 : r3.circuit.Extends cTot := r3.circuit.extends_trans (r3.circuit.extends_of_logicExtends r4.ext) e4
  have e2 : r2.circuit.Extends cTot := r2.circuit.extends_trans (r2.circuit.extends_of_logicExtends r3.ext) e3
  have e1 : r1.circuit.Extends cTot := r1.circuit.extends_trans (r1.circuit.extends_of_logicExtends r2.ext) e2
  have m1 := mem_addNeg e1 hDef
  have m2 := mem_addNeg e2 hDef
  have m3 := mem_addAnd e3 hDef
  have m4 := mem_addAnd e4 hDef
  have m5 := mem_addOr e5 hDef
  let mid := qIff (.fvar (b + r4.wire)) (.and (.neg (.fvar (b + a))) (.neg (.fvar (b + d))))
  have hMidQF : IsQFree mid = true := rfl
  have hMidSz : qSize mid ≤ 18 := by simp only [mid, qIff, qSize]; omega
  refine (g0StarBCut mid 18 hMidQF hMidSz
    ((g0StarBRule (k := 5) ![.fvar (b + a), .fvar (b + d), .fvar (b + r1.wire),
        .fvar (b + r2.wire), .fvar (b + r4.wire)]
      (fun r => by fin_cases r <;> rfl)
      [BoolForm.iff (.var 2) (.neg (.var 0)), BoolForm.iff (.var 3) (.neg (.var 1)),
       BoolForm.iff (.var 4) (.and (.var 2) (.var 3))]
      (BoolForm.iff (.var 4) (.and (.neg (.var 0)) (.neg (.var 1))))
      Γ (qIff (.fvar (b + r5.wire)) (qIff (.fvar (b + a)) (.fvar (b + d))) :: Δ) (by decide)
      (fun g hg => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
        rcases hg with rfl | rfl | rfl
        · exact m1
        · exact m2
        · exact m4)
      1 (Nat.le_refl 1) (fun r => by fin_cases r <;> rfl) (by decide) (by decide)
      ⟨(fun g hg => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
        rcases hg with rfl | rfl | rfl <;> decide), by decide⟩).castR rfl)
    ((g0StarBRuleR (k := 5) ![.fvar (b + a), .fvar (b + d), .fvar (b + r3.wire),
        .fvar (b + r4.wire), .fvar (b + r5.wire)]
      (fun r => by fin_cases r <;> rfl)
      [BoolForm.iff (.var 2) (.and (.var 0) (.var 1)),
       BoolForm.iff (.var 3) (.and (.neg (.var 0)) (.neg (.var 1))),
       BoolForm.iff (.var 4) (.or (.var 2) (.var 3))]
      (BoolForm.iff (.var 4) (BoolForm.iff (.var 0) (.var 1))) (mid :: Γ) Δ (by decide)
      (fun g hg => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
        rcases hg with rfl | rfl | rfl
        · exact List.mem_cons_of_mem _ m3
        · exact List.mem_cons_self
        · exact List.mem_cons_of_mem _ m5)
      1 (Nat.le_refl 1) (fun r => by fin_cases r <;> rfl) (by decide) (by decide)
      ⟨(fun g hg => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
        rcases hg with rfl | rfl | rfl <;> decide), by decide⟩).castRPoly rfl)).mono ?_
  have hExtP := polyCost_ext (P₁ := (400 * 1 + 1000) + (400 * 1 + 1000) + 18 + 5) (P₂ := 3000)
    (K := 1) (Q := 20) Γ Δ [] [qIff (.fvar (b + r5.wire)) (qIff (.fvar (b + a)) (.fvar (b + d)))]
    (by simp) (by simp only [qListSize, qIff, qSize]; omega) (by omega) (by omega)
  simp only [List.nil_append, List.cons_append] at hExtP
  exact Nat.le_trans hExtP (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by omega)))

/-- Flat-gate `G_0^*` specification of `addIte c cond t e`:
`fvar (b + wire) ↔ qIte (fvar (b + cond)) (fvar (b + t)) (fvar (b + e))`. -/
def g0StarB_addIte {c cTot : QCircuit} {cond t e : Nat}
    {hc : cond < c.size} {ht : t < c.size} {he : e < c.size}
    (hExt : (addIte c cond t e hc ht he).circuit.Extends cTot)
    {b : Nat} {Γ Δ : List QForm} (hDef : ∀ φ ∈ circuitDefList cTot b, φ ∈ Γ) :
    GStarBounded 0 Γ
      (qIff (.fvar (b + (addIte c cond t e hc ht he).wire))
        (qIte (.fvar (b + cond)) (.fvar (b + t)) (.fvar (b + e))) :: Δ)
      (polyCost 3000 Γ Δ) := by
  dsimp only [addIte] at hExt ⊢
  let r1 := addNeg c cond hc
  let h1 := c.size_le_of_extends (c.extends_of_logicExtends r1.ext)
  let r2 := addAnd r1.circuit cond t (Nat.lt_of_lt_of_le hc h1) (Nat.lt_of_lt_of_le ht h1)
  let h2 := r1.circuit.size_le_of_extends (r1.circuit.extends_of_logicExtends r2.ext)
  let r3 := addAnd r2.circuit r1.wire e (Nat.lt_of_lt_of_le r1.lt h2)
    (Nat.lt_of_lt_of_le he (Nat.le_trans h1 h2))
  let h3 := r2.circuit.size_le_of_extends (r2.circuit.extends_of_logicExtends r3.ext)
  let r4 := addOr r3.circuit r2.wire r3.wire (Nat.lt_of_lt_of_le r2.lt h3) r3.lt
  have e4 : r4.circuit.Extends cTot := hExt
  have e3 : r3.circuit.Extends cTot := r3.circuit.extends_trans (r3.circuit.extends_of_logicExtends r4.ext) e4
  have e2 : r2.circuit.Extends cTot := r2.circuit.extends_trans (r2.circuit.extends_of_logicExtends r3.ext) e3
  have e1 : r1.circuit.Extends cTot := r1.circuit.extends_trans (r1.circuit.extends_of_logicExtends r2.ext) e2
  have m1 := mem_addNeg e1 hDef
  have m2 := mem_addAnd e2 hDef
  have m3 := mem_addAnd e3 hDef
  have m4 := mem_addOr e4 hDef
  let mid := qIff (.fvar (b + r3.wire)) (.and (.neg (.fvar (b + cond))) (.fvar (b + e)))
  have hMidQF : IsQFree mid = true := rfl
  have hMidSz : qSize mid ≤ 16 := by simp only [mid, qIff, qSize]; omega
  refine (g0StarBCut mid 16 hMidQF hMidSz
    ((g0StarBRule (k := 4) ![.fvar (b + cond), .fvar (b + e), .fvar (b + r1.wire), .fvar (b + r3.wire)]
      (fun r => by fin_cases r <;> rfl)
      [BoolForm.iff (.var 2) (.neg (.var 0)), BoolForm.iff (.var 3) (.and (.var 2) (.var 1))]
      (BoolForm.iff (.var 3) (.and (.neg (.var 0)) (.var 1)))
      Γ (qIff (.fvar (b + r4.wire)) (qIte (.fvar (b + cond)) (.fvar (b + t)) (.fvar (b + e))) :: Δ) (by decide)
      (fun g hg => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
        rcases hg with rfl | rfl
        · exact m1
        · exact m3)
      1 (Nat.le_refl 1) (fun r => by fin_cases r <;> rfl) (by decide) (by decide)
      ⟨(fun g hg => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
        rcases hg with rfl | rfl <;> decide), by decide⟩).castR rfl)
    ((g0StarBRuleR (k := 6) ![.fvar (b + cond), .fvar (b + t), .fvar (b + e),
        .fvar (b + r2.wire), .fvar (b + r3.wire), .fvar (b + r4.wire)]
      (fun r => by fin_cases r <;> rfl)
      [BoolForm.iff (.var 3) (.and (.var 0) (.var 1)),
       BoolForm.iff (.var 4) (.and (.neg (.var 0)) (.var 2)),
       BoolForm.iff (.var 5) (.or (.var 3) (.var 4))]
      (BoolForm.iff (.var 5) (qIteBF (.var 0) (.var 1) (.var 2))) (mid :: Γ) Δ (by decide)
      (fun g hg => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
        rcases hg with rfl | rfl | rfl
        · exact List.mem_cons_of_mem _ m2
        · exact List.mem_cons_self
        · exact List.mem_cons_of_mem _ m4)
      1 (Nat.le_refl 1) (fun r => by fin_cases r <;> rfl) (by decide) (by decide)
      ⟨(fun g hg => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
        rcases hg with rfl | rfl | rfl <;> decide), by decide⟩).castRPoly rfl)).mono ?_
  have hExtP := polyCost_ext (P₁ := (400 * 1 + 1000) + (400 * 1 + 1000) + 16 + 5) (P₂ := 3000)
    (K := 1) (Q := 25) Γ Δ [] [qIff (.fvar (b + r4.wire)) (qIte (.fvar (b + cond)) (.fvar (b + t)) (.fvar (b + e)))]
    (by simp) (by simp only [qListSize, qIff, qIte, qSize]; omega) (by omega) (by omega)
  simp only [List.nil_append, List.cons_append] at hExtP
  exact Nat.le_trans hExtP (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by omega)))

/-- Introduction for `addIsZero`: if every bit `ws j` satisfies `fvar (b + ws j) ↔ ⊥`, then the
`addIsZero` output wire holds in `G_0^*`. -/
def g0StarB_addIsZero_intro : ∀ {W : Nat} {c cTot : QCircuit} (ws : Fin W → Nat) (hlt : ∀ j, ws j < c.size),
    (addIsZero c ws hlt).circuit.Extends cTot → ∀ {b : Nat} {Γ Δ : List QForm},
      (∀ φ ∈ circuitDefList cTot b, φ ∈ Γ) →
      (∀ j : Fin W, qIff (.fvar (b + ws j)) .bot ∈ Γ) →
      GStarBounded 0 Γ (.fvar (b + (addIsZero c ws hlt).wire) :: Δ) (polyCost (W * 1500 + 1500) Γ Δ)
  | 0, c, cTot, _, _, hExt, b, Γ, Δ, hDef, _ =>
      (g0StarBRule (k := 1) ![.fvar (b + (addConstTrue c).wire)] (fun r => by fin_cases r; rfl)
        [BoolForm.iff (.var 0) .top] (.var 0) Γ Δ (by decide)
        (fun g hg => by rcases List.mem_singleton.mp hg with rfl; exact mem_addConstTrue hExt hDef)
        1 (Nat.le_refl 1) (fun r => by fin_cases r; rfl) (by decide) (by decide)
        ⟨(fun g hg => by rcases List.mem_singleton.mp hg with rfl; decide), by decide⟩).mono
        (polyCost_mono (by omega) Γ Δ)
  | k + 1, c, cTot, ws, hlt, hExt, b, Γ, Δ, hDef, hZero => by
      dsimp only [addIsZero] at hExt ⊢
      let rRest := addIsZero c (fun j : Fin k => ws j.succ) (fun j => hlt j.succ)
      let h1 := c.size_le_of_extends (c.extends_of_logicExtends rRest.ext)
      let rNeg := addNeg rRest.circuit (ws 0) (Nat.lt_of_lt_of_le (hlt 0) h1)
      let h2 := rRest.circuit.size_le_of_extends (rRest.circuit.extends_of_logicExtends rNeg.ext)
      let rAnd := addAnd rNeg.circuit rNeg.wire rRest.wire rNeg.lt (Nat.lt_of_lt_of_le rRest.lt h2)
      have eAnd : rAnd.circuit.Extends cTot := hExt
      have eNeg : rNeg.circuit.Extends cTot :=
        rNeg.circuit.extends_trans (rNeg.circuit.extends_of_logicExtends rAnd.ext) eAnd
      have eRest : rRest.circuit.Extends cTot :=
        rRest.circuit.extends_trans (rRest.circuit.extends_of_logicExtends rNeg.ext) eNeg
      have mNeg := mem_addNeg eNeg hDef
      have mAnd := mem_addAnd eAnd hDef
      let dIH := g0StarB_addIsZero_intro (fun j : Fin k => ws j.succ) (fun j => hlt j.succ) eRest
        (Δ := .fvar (b + rAnd.wire) :: Δ) hDef (fun j => hZero j.succ)
      let dStep := g0StarBRuleR (k := 4)
        ![.fvar (b + ws 0), .fvar (b + rNeg.wire), .fvar (b + rRest.wire), .fvar (b + rAnd.wire)]
        (fun r => by fin_cases r <;> rfl)
        [BoolForm.iff (.var 0) .bot, BoolForm.iff (.var 1) (.neg (.var 0)),
         BoolForm.iff (.var 3) (.and (.var 1) (.var 2)), .var 2]
        (.var 3) (.fvar (b + rRest.wire) :: Γ) Δ (by decide)
        (fun g hg => by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
          rcases hg with rfl | rfl | rfl | rfl
          · exact List.mem_cons_of_mem _ (hZero 0)
          · exact List.mem_cons_of_mem _ mNeg
          · exact List.mem_cons_of_mem _ mAnd
          · exact List.mem_cons_self)
        1 (Nat.le_refl 1) (fun r => by fin_cases r <;> rfl) (by decide) (by decide)
        ⟨(fun g hg => by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
          rcases hg with rfl | rfl | rfl | rfl <;> decide), by decide⟩
      let dCut := g0StarBCut (.fvar (b + rRest.wire)) 1 rfl (Nat.le_refl 1) dIH dStep
      refine dCut.mono ?_
      clear dCut dStep dIH
      have hExtP := polyCost_ext (P₁ := (k * 1500 + 1500) + (400 * 1 + 1000) + 1 + 5)
        (P₂ := (k + 1) * 1500 + 1500) (K := 1) (Q := 1) Γ Δ [] [.fvar (b + rAnd.wire)]
        (by simp) (by simp only [qListSize, qSize]; omega) (by omega) (by omega)
      simp only [List.nil_append, List.cons_append] at hExtP
      exact Nat.le_trans hExtP (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by omega)))

/-- Elimination for `addIsZero`: from `.fvar (b + (addIsZero c ws hlt).wire) ∈ Γ`, derive
`qIff (.fvar (b + ws j)) .bot` for any `j : Fin W` in `G_0^*`. -/
def g0StarB_addIsZero_elim_bit : ∀ {W : Nat} {c cTot : QCircuit} (ws : Fin W → Nat) (hlt : ∀ j, ws j < c.size),
    (addIsZero c ws hlt).circuit.Extends cTot → ∀ {b : Nat} {Γ Δ : List QForm},
      (∀ φ ∈ circuitDefList cTot b, φ ∈ Γ) →
      .fvar (b + (addIsZero c ws hlt).wire) ∈ Γ →
      ∀ j : Fin W, GStarBounded 0 Γ (qIff (.fvar (b + ws j)) .bot :: Δ) (polyCost (W * 1500 + 1500) Γ Δ)
  | 0, _, _, _, _, _, _, _, _, _, _, j => Fin.elim0 j
  | k + 1, c, cTot, ws, hlt, hExt, b, Γ, Δ, hDef, hIn, j => by
      dsimp only [addIsZero] at hExt hIn ⊢
      let rRest := addIsZero c (fun i : Fin k => ws i.succ) (fun i => hlt i.succ)
      let h1 := c.size_le_of_extends (c.extends_of_logicExtends rRest.ext)
      let rNeg := addNeg rRest.circuit (ws 0) (Nat.lt_of_lt_of_le (hlt 0) h1)
      let h2 := rRest.circuit.size_le_of_extends (rRest.circuit.extends_of_logicExtends rNeg.ext)
      let rAnd := addAnd rNeg.circuit rNeg.wire rRest.wire rNeg.lt (Nat.lt_of_lt_of_le rRest.lt h2)
      have eAnd : rAnd.circuit.Extends cTot := hExt
      have eNeg : rNeg.circuit.Extends cTot :=
        rNeg.circuit.extends_trans (rNeg.circuit.extends_of_logicExtends rAnd.ext) eAnd
      have eRest : rRest.circuit.Extends cTot :=
        rRest.circuit.extends_trans (rRest.circuit.extends_of_logicExtends rNeg.ext) eNeg
      have mNeg := mem_addNeg eNeg hDef
      have mAnd := mem_addAnd eAnd hDef
      cases j using Fin.cases with
      | zero =>
          exact (g0StarBRule (k := 4)
            ![.fvar (b + ws 0), .fvar (b + rNeg.wire), .fvar (b + rRest.wire), .fvar (b + rAnd.wire)]
            (fun r => by fin_cases r <;> rfl)
            [BoolForm.iff (.var 1) (.neg (.var 0)), BoolForm.iff (.var 3) (.and (.var 1) (.var 2)), .var 3]
            (BoolForm.iff (.var 0) .bot) Γ Δ (by decide)
            (fun g hg => by
              simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
              rcases hg with rfl | rfl | rfl
              · exact mNeg
              · exact mAnd
              · exact hIn)
            1 (Nat.le_refl 1) (fun r => by fin_cases r <;> rfl) (by decide) (by decide)
            ⟨(fun g hg => by
              simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
              rcases hg with rfl | rfl | rfl <;> decide), by decide⟩).mono
            (polyCost_mono (by omega) Γ Δ)
      | succ i =>
          let dRestW := g0StarBRule (k := 3)
            ![.fvar (b + rNeg.wire), .fvar (b + rRest.wire), .fvar (b + rAnd.wire)]
            (fun r => by fin_cases r <;> rfl)
            [BoolForm.iff (.var 2) (.and (.var 0) (.var 1)), .var 2] (.var 1)
            Γ (qIff (.fvar (b + ws i.succ)) .bot :: Δ) (by decide)
            (fun g hg => by
              simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
              rcases hg with rfl | rfl
              · exact mAnd
              · exact hIn)
            1 (Nat.le_refl 1) (fun r => by fin_cases r <;> rfl) (by decide) (by decide)
            ⟨(fun g hg => by
              simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
              rcases hg with rfl | rfl <;> decide), by decide⟩
          let dIH := g0StarB_addIsZero_elim_bit (fun r : Fin k => ws r.succ) (fun r => hlt r.succ) eRest
            (Γ := .fvar (b + rRest.wire) :: Γ) (Δ := Δ)
            (fun φ hφ => List.mem_cons_of_mem _ (hDef φ hφ)) List.mem_cons_self i
          let dCut := g0StarBCut (.fvar (b + rRest.wire)) 1 rfl (Nat.le_refl 1) dRestW
            (dIH.mono (polyCost_mono_consR _ _ _ _))
          refine dCut.mono ?_
          clear dCut dIH dRestW
          have hExtP := polyCost_ext (P₁ := (400 * 1 + 1000) + (k * 1500 + 1500) + 1 + 5)
            (P₂ := (k + 1) * 1500 + 1500) (K := 1) (Q := 7) Γ Δ [] [qIff (.fvar (b + ws i.succ)) .bot]
            (by simp) (by simp only [qListSize, qIff, qSize]; omega) (by omega) (by omega)
          simp only [List.nil_append, List.cons_append] at hExtP
          exact Nat.le_trans hExtP (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by omega)))

/-- Pure 5-term addition reassociation helper. -/
theorem add_reassoc_5 (a b c d e : Nat) : (a + b) + (c + d) + e = (a + c) + (b + d + e) := by
  omega

/-- Pure arithmetic helper for `g0StarB_addIsZero_congr` (direction budget). -/
theorem addIsZero_dir_arith (Wa Wb : Nat) :
    (((Wb * 1500 + 1500) + Wb + Wb * 7) +
      (Wb * (Wa * 1500 + 2950 + 7 + 2) + (Wa * 1500 + 2950) + 1)) + 1 + 2 ≤
      (Wa + Wb + 1) * (Wa + Wb + 1) * 7500 := by
  have h1 : Wa * 1500 + 2950 + 7 + 2 ≤ (Wa + Wb + 1) * 2960 := by omega
  have h2 : Wb * (Wa * 1500 + 2950 + 7 + 2) ≤ (Wa + Wb + 1) * ((Wa + Wb + 1) * 2960) :=
    Nat.mul_le_mul (by omega : Wb ≤ Wa + Wb + 1) h1
  have hS : Wa + Wb + 1 ≤ (Wa + Wb + 1) * (Wa + Wb + 1) :=
    Nat.le_mul_of_pos_left _ (by omega)
  have h2' : Wb * (Wa * 1500 + 2950 + 7 + 2) ≤ (Wa + Wb + 1) * (Wa + Wb + 1) * 2960 := by
    simpa only [Nat.mul_assoc] using h2
  have hLin : ∀ (Y Z : Nat), Wa + Wb + 1 ≤ Z → Y ≤ Z * 2960 →
      (((Wb * 1500 + 1500) + Wb + Wb * 7) + (Y + (Wa * 1500 + 2950) + 1)) + 1 + 2 ≤ Z * 7500 := by
    intro Y Z _ _; clear h1 h2 hS h2'; omega
  exact hLin _ _ hS h2'

/-- Pure arithmetic helper for `g0StarB_addIsZero_congr` (biconditional + symmetry budget). -/
theorem addIsZero_sym_arith (W₁ W₂ : Nat) :
    ((((W₁ + W₂ + 1) * (W₁ + W₂ + 1) * 7500 + (W₂ + W₁ + 1) * (W₂ + W₁ + 1) * 7500 + 20 +
      Nat.max W₂ W₁ + Nat.max W₂ W₁ * 7) + (Nat.max W₁ W₂ * 1409 + 1401)) + 7 + 2) ≤
      (W₁ + W₂ + 1) * (W₁ + W₂ + 1) * 18000 := by
  have hc : W₂ + W₁ = W₁ + W₂ := Nat.add_comm W₂ W₁
  rw [hc]
  have hm1 : Nat.max W₂ W₁ ≤ W₁ + W₂ := Nat.max_le.mpr ⟨Nat.le_add_left _ _, Nat.le_add_right _ _⟩
  have hm2 : Nat.max W₁ W₂ ≤ W₁ + W₂ := Nat.max_le.mpr ⟨Nat.le_add_right _ _, Nat.le_add_left _ _⟩
  have hSq : W₁ + W₂ + 1 ≤ (W₁ + W₂ + 1) * (W₁ + W₂ + 1) :=
    Nat.le_mul_of_pos_left _ (by omega)
  have hLin : ∀ S : Nat, W₁ + W₂ + 1 ≤ S →
      ((((S * 7500 + S * 7500 + 20 + Nat.max W₂ W₁ + Nat.max W₂ W₁ * 7) +
        (Nat.max W₁ W₂ * 1409 + 1401)) + 7 + 2)) ≤ S * 18000 := by
    intro S _; clear hc hSq; omega
  exact hLin _ hSq

/-- Mixed-width congruence for `addIsZero`: if `u` and `v` agree bit-for-bit up to `max W₁ W₂`,
then `addIsZero u ↔ addIsZero v` in `G_0^*`. -/
def g0StarB_addIsZero_congr {W₁ W₂ : Nat} {c₁ c₂ cTot₁ cTot₂ : QCircuit}
    {u : Fin W₁ → Nat} {v : Fin W₂ → Nat} {hu : ∀ j, u j < c₁.size} {hv : ∀ j, v j < c₂.size}
    (hExt₁ : (addIsZero c₁ u hu).circuit.Extends cTot₁)
    (hExt₂ : (addIsZero c₂ v hv).circuit.Extends cTot₂)
    {b₁ b₂ : Nat} {Γ Δ : List QForm}
    (hDef₁ : ∀ φ ∈ circuitDefList cTot₁ b₁, φ ∈ Γ) (hDef₂ : ∀ φ ∈ circuitDefList cTot₂ b₂, φ ∈ Γ)
    (hEq : ∀ k < Nat.max W₁ W₂, bvBitEq (circuitBitVec b₁ u) (circuitBitVec b₂ v) k ∈ Γ) :
    GStarBounded 0 Γ
      (qIff (.fvar (b₁ + (addIsZero c₁ u hu).wire)) (.fvar (b₂ + (addIsZero c₂ v hv).wire)) :: Δ)
      (polyCost ((W₁ + W₂ + 1) * (W₁ + W₂ + 1) * 18000) Γ Δ) := by
  have mkDir : ∀ {Wa Wb : Nat} {ca cb cTa cTb : QCircuit}
      (ua : Fin Wa → Nat) (ub : Fin Wb → Nat) (hua : ∀ j, ua j < ca.size) (hub : ∀ j, ub j < cb.size)
      (hEa : (addIsZero ca ua hua).circuit.Extends cTa) (hEb : (addIsZero cb ub hub).circuit.Extends cTb)
      (ba bb : Nat) {Γ₀ : List QForm},
      (∀ φ ∈ circuitDefList cTa ba, φ ∈ Γ₀) → (∀ φ ∈ circuitDefList cTb bb, φ ∈ Γ₀) →
      (∀ k < Nat.max Wa Wb, bvBitEq (circuitBitVec ba ua) (circuitBitVec bb ub) k ∈ Γ₀) →
      GStarBounded 0 (.fvar (ba + (addIsZero ca ua hua).wire) :: Γ₀)
        (.fvar (bb + (addIsZero cb ub hub).wire) :: Δ)
        (polyCost ((Wa + Wb + 1) * (Wa + Wb + 1) * 7500)
          (.fvar (ba + (addIsZero ca ua hua).wire) :: Γ₀) Δ) := by
    intro Wa Wb ca cb cTa cTb ua ub hua hub hEa hEb ba bb Γ₀ hDa hDb hE
    let Γ1 := QForm.fvar (ba + (addIsZero ca ua hua).wire) :: Γ₀
    let Δ1 := QForm.fvar (bb + (addIsZero cb ub hub).wire) :: Δ
    let F : Nat → QForm := fun k => qIff (bitAt (circuitBitVec bb ub) k) .bot
    have hQF : ∀ k, IsQFree (F k) = true := fun k =>
      isQFree_qIff (isQFree_bitAt (bitVecAtom_circuitBitVec bb ub) k) rfl
    have hSz : ∀ k < Wb, qSize (F k) ≤ 7 := fun k _ => by
      simp only [F, qIff, qSize, qSize_bitAt (bitVecAtom_circuitBitVec bb ub) k]; exact Nat.le_refl 7
    let dIntro := ((g0StarB_addIsZero_intro ub hub hEb (Γ := accumList F Wb ++ Γ1) (Δ := Δ)
      (fun φ hφ => List.mem_append_right _ (List.mem_cons_of_mem _ (hDb φ hφ)))
      (fun j => by
        have hmem := mem_accumList_of_lt F j.isLt
        dsimp only [F, bitAt, circuitBitVec] at hmem
        simp only [j.isLt, ↓reduceDIte] at hmem
        exact List.mem_append_left _ hmem)).mono (polyCost_mono_consR _ _ _ _)).dropAppendLPoly
          (Γ := Γ1) (E := accumList F Wb) (K := Wb) (Q := Wb * 7)
          (Nat.le_of_eq (accumList_length F Wb)) (qListSize_accumList_le F 7 Wb hSz)
    let dAcc := g0StarBAccumCuts F hQF (Wa * 1500 + 2950) 7 _ Wb hSz
      (fun k hk => by
        have hkMax : k < Nat.max Wa Wb := Nat.lt_of_lt_of_le hk (Nat.le_max_right Wa Wb)
        let Γk := accumList F k ++ Γ1
        have dUa : GStarBounded 0 Γk (qIff (bitAt (circuitBitVec ba ua) k) .bot :: (F k :: Δ1))
            (polyCost (Wa * 1500 + 1500) Γk (F k :: Δ1)) :=
          if hka : k < Wa then
            (g0StarB_addIsZero_elim_bit ua hua hEa (Γ := Γk) (Δ := F k :: Δ1)
              (fun φ hφ => List.mem_append_right _ (List.mem_cons_of_mem _ (hDa φ hφ)))
              (List.mem_append_right _ List.mem_cons_self) ⟨k, hka⟩).castR (by
                simp only [bitAt, circuitBitVec, hka, ↓reduceDIte])
          else
            ((g0StarBRule (k := 1) ![.bot] (fun r => by fin_cases r; rfl) []
              (BoolForm.iff .bot .bot) Γk (F k :: Δ1) (by decide) (fun _ h => nomatch h)
              1 (Nat.le_refl 1) (fun r => by fin_cases r; rfl) (by decide) (by decide)
              ⟨(fun _ h => nomatch h), by decide⟩).castR (by
                simp only [BoolForm.inst, bitAt, hka, ↓reduceDIte]; rfl)).mono
              (polyCost_mono (P₂ := Wa * 1500 + 1500) (by omega) _ _)
        let dStep := g0StarBRuleR (k := 2) ![bitAt (circuitBitVec ba ua) k, bitAt (circuitBitVec bb ub) k]
          (fun r => by
            fin_cases r
            · exact isQFree_bitAt (bitVecAtom_circuitBitVec ba ua) k
            · exact isQFree_bitAt (bitVecAtom_circuitBitVec bb ub) k)
          [BoolForm.iff (.var 0) .bot, BoolForm.iff (.var 0) (.var 1)] (BoolForm.iff (.var 1) .bot)
          (qIff (bitAt (circuitBitVec ba ua) k) .bot :: Γk) Δ1 (by decide)
          (fun g hg => by
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
            rcases hg with rfl | rfl
            · exact List.mem_cons_self
            · exact List.mem_cons_of_mem _ (List.mem_append_right _ (List.mem_cons_of_mem _ (hE k hkMax))))
          1 (Nat.le_refl 1)
          (fun r => by
            fin_cases r
            · exact Nat.le_of_eq (qSize_bitAt (bitVecAtom_circuitBitVec ba ua) k)
            · exact Nat.le_of_eq (qSize_bitAt (bitVecAtom_circuitBitVec bb ub) k))
          (by decide) (by decide)
          ⟨(fun g hg => by
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
            rcases hg with rfl | rfl <;> decide), by decide⟩
        exact ((g0StarBCut (qIff (bitAt (circuitBitVec ba ua) k) .bot) 7
          (isQFree_qIff (isQFree_bitAt (bitVecAtom_circuitBitVec ba ua) k) rfl)
          (by simp only [qIff, qSize, qSize_bitAt (bitVecAtom_circuitBitVec ba ua) k]; omega)
          dUa (dStep.castRPoly rfl)).dropRPoly (R := F k) (Rsz := 7) (hSz k hk)).mono
          (polyCost_mono (P₂ := Wa * 1500 + 2950) (by omega) Γk Δ1))
      dIntro
    exact ((dAcc.mono (polyCost_add_self _ _)).dropRPoly
      (R := .fvar (bb + (addIsZero cb ub hub).wire)) (Rsz := 1) (Nat.le_refl 1)).mono
      (polyCost_mono (addIsZero_dir_arith Wa Wb) Γ1 Δ)
  let U := circuitBitVec b₁ u; let V := circuitBitVec b₂ v
  have hU := bitVecAtom_circuitBitVec b₁ u; have hV := bitVecAtom_circuitBitVec b₂ v
  let Γ2 := bvEqList V U ++ Γ
  let d1 := mkDir u v hu hv hExt₁ hExt₂ b₁ b₂ (Γ₀ := Γ2)
    (fun φ hφ => List.mem_append_right _ (hDef₁ φ hφ))
    (fun φ hφ => List.mem_append_right _ (hDef₂ φ hφ))
    (fun k hk => List.mem_append_right _ (hEq k hk))
  let d2 := mkDir v u hv hu hExt₂ hExt₁ b₂ b₁ (Γ₀ := Γ2)
    (fun φ hφ => List.mem_append_right _ (hDef₂ φ hφ))
    (fun φ hφ => List.mem_append_right _ (hDef₁ φ hφ))
    (fun k hk => List.mem_append_left _ (mem_accumList_of_lt _ hk))
  let goal := qIff (.fvar (b₁ + (addIsZero c₁ u hu).wire)) (.fvar (b₂ + (addIsZero c₂ v hv).wire))
  let dIff := ((g0StarB_iffIntroPoly (.fvar (b₁ + (addIsZero c₁ u hu).wire))
    (.fvar (b₂ + (addIsZero c₂ v hv).wire)) (Nat.le_refl 1) (Nat.le_refl 1) d1 d2).mono
      (polyCost_mono_consR _ _ _ _)).dropAppendLPoly
      (Γ := Γ) (E := bvEqList V U) (K := Nat.max W₂ W₁) (Q := Nat.max W₂ W₁ * 7)
      (Nat.le_of_eq (accumList_length _ _))
      (qListSize_accumList_le _ 7 _ (fun k _ => Nat.le_of_eq (qSize_bvBitEq hV hU k)))
  let dSym := ((g0StarB_bvEq_symm hU hV Γ (goal :: Δ) _ hEq dIff).mono
    (polyCost_add_self _ _)).dropRPoly (R := goal) (Rsz := 7) (by dsimp only [goal]; simp only [qIff, qSize]; omega)
  exact dSym.mono (polyCost_mono (addIsZero_sym_arith W₁ W₂) Γ Δ)

/-- Local zero-padded wire lookup matching `CircuitCore`'s padded bit accessor definitionally. -/
def padBitW {W : Nat} (u : Fin W → Nat) (zWire k : Nat) : Nat :=
  if h : k < W then u ⟨k, h⟩ else zWire

/-- `padBitW u zWire k` stays strictly below `c.size` whenever `u` and `zWire` do. -/
theorem padBitW_lt {c : QCircuit} {W : Nat} {u : Fin W → Nat} {zWire : Nat}
    (hu : ∀ j, u j < c.size) (hz : zWire < c.size) (k : Nat) : padBitW u zWire k < c.size := by
  dsimp only [padBitW]; split
  · exact hu _
  · exact hz

/-- `fvar (b + padBitW u zWire k) ↔ bitAt (circuitBitVec b u) k` in `G_0^*` whenever
`fvar (b + zWire) ↔ ⊥` lies in `Γ`. -/
def g0StarB_padBitW {W : Nat} (u : Fin W → Nat) (zWire b k : Nat) {Γ Δ : List QForm}
    (hZ : qIff (.fvar (b + zWire)) .bot ∈ Γ) :
    GStarBounded 0 Γ (qIff (.fvar (b + padBitW u zWire k)) (bitAt (circuitBitVec b u) k) :: Δ)
      (polyCost 1400 Γ Δ) :=
  if hk : k < W then
    (g0StarBRule (k := 1) ![.fvar (b + u ⟨k, hk⟩)] (fun r => by fin_cases r; rfl)
      [] (BoolForm.iff (.var 0) (.var 0)) Γ Δ (by decide) (fun _ h => nomatch h)
      1 (Nat.le_refl 1) (fun r => by fin_cases r; rfl) (by decide) (by decide)
      ⟨(fun _ h => nomatch h), by decide⟩).castR (by
        simp only [BoolForm.inst, padBitW, bitAt, circuitBitVec, hk, ↓reduceDIte]; rfl)
  else
    (GStarBounded.ax (Δ := qIff (.fvar (b + padBitW u zWire k)) (bitAt (circuitBitVec b u) k) :: Δ)
      (qIff (.fvar (b + zWire)) .bot) hZ (by
        simp only [padBitW, bitAt, hk, ↓reduceDIte]; exact List.mem_cons_self)).mono (by
      have hs := seqSize_le_polyCost Γ (qIff (.fvar (b + padBitW u zWire k)) (bitAt (circuitBitVec b u) k) :: Δ)
      have hExt := polyCost_ext (P₁ := 1) (P₂ := 1400) (K := 1) (Q := 7) Γ Δ []
        [qIff (.fvar (b + padBitW u zWire k)) (bitAt (circuitBitVec b u) k)]
        (by simp)
        (by simp only [qListSize, qIff, qSize, qSize_bitAt (bitVecAtom_circuitBitVec b u) k]; omega)
        (by omega) (by omega)
      simp only [List.nil_append, List.cons_append] at hExt
      exact Nat.le_trans hs (Nat.le_trans hExt (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by omega)))))

/-- Single-bit step equation for `addBvEqAux`:
`wire (k + 1) ↔ (bvBitEq u v k ∧ wire k)` in `G_0^*`. -/
def g0StarB_addBvEqAux_step {W₁ W₂ : Nat} {c cTot : QCircuit}
    (u : Fin W₁ → Nat) (v : Fin W₂ → Nat) (zWire : Nat)
    (hu : ∀ j, u j < c.size) (hv : ∀ j, v j < c.size) (hz : zWire < c.size) (k : Nat)
    (hExt : (addBvEqAux c u v zWire hu hv hz (k + 1)).circuit.Extends cTot)
    {b : Nat} {Γ Δ : List QForm} (hDef : ∀ φ ∈ circuitDefList cTot b, φ ∈ Γ)
    (hZ : qIff (.fvar (b + zWire)) .bot ∈ Γ) :
    GStarBounded 0 Γ
      (qIff (.fvar (b + (addBvEqAux c u v zWire hu hv hz (k + 1)).wire))
        (.and (bvBitEq (circuitBitVec b u) (circuitBitVec b v) k)
          (.fvar (b + (addBvEqAux c u v zWire hu hv hz k).wire))) :: Δ)
      (polyCost 9000 Γ Δ) := by
  dsimp only [addBvEqAux] at hExt ⊢
  let rPrev := addBvEqAux c u v zWire hu hv hz k
  let h1 := c.size_le_of_extends (c.extends_of_logicExtends rPrev.ext)
  let uk := padBitW u zWire k
  let vk := padBitW v zWire k
  have huk : uk < rPrev.circuit.size := by
    dsimp only [uk, padBitW]; split
    · exact Nat.lt_of_lt_of_le (hu _) h1
    · exact Nat.lt_of_lt_of_le hz h1
  have hvk : vk < rPrev.circuit.size := by
    dsimp only [vk, padBitW]; split
    · exact Nat.lt_of_lt_of_le (hv _) h1
    · exact Nat.lt_of_lt_of_le hz h1
  let rEq := addIff rPrev.circuit uk vk huk hvk
  let h2 := rPrev.circuit.size_le_of_extends (rPrev.circuit.extends_of_logicExtends rEq.ext)
  let rAnd := addAnd rEq.circuit rEq.wire rPrev.wire rEq.lt (Nat.lt_of_lt_of_le rPrev.lt h2)
  have eAnd : rAnd.circuit.Extends cTot := hExt
  have eEq : rEq.circuit.Extends cTot :=
    rEq.circuit.extends_trans (rEq.circuit.extends_of_logicExtends rAnd.ext) eAnd
  have mAnd := mem_addAnd eAnd hDef
  let goalF := qIff (.fvar (b + rAnd.wire))
    (.and (bvBitEq (circuitBitVec b u) (circuitBitVec b v) k) (.fvar (b + rPrev.wire)))
  let qIffW := qIff (.fvar (b + rEq.wire)) (qIff (.fvar (b + uk)) (.fvar (b + vk)))
  let qPadU := qIff (.fvar (b + uk)) (bitAt (circuitBitVec b u) k)
  let qPadV := qIff (.fvar (b + vk)) (bitAt (circuitBitVec b v) k)
  have dIff := g0StarB_addIff (c := rPrev.circuit) (a := uk) (d := vk) (ha := huk) (hd := hvk)
    eEq (Δ := goalF :: Δ) hDef
  have dPU := g0StarB_padBitW u zWire b k (Γ := qIffW :: Γ) (Δ := goalF :: Δ)
    (List.mem_cons_of_mem _ hZ)
  have dPV := g0StarB_padBitW v zWire b k (Γ := qPadU :: qIffW :: Γ) (Δ := goalF :: Δ)
    (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hZ))
  have dStep := g0StarBRuleR (k := 6)
    ![.fvar (b + rAnd.wire), .fvar (b + rEq.wire), .fvar (b + rPrev.wire),
      .fvar (b + uk), .fvar (b + vk), bitAt (circuitBitVec b u) k]
    (fun r => by fin_cases r <;> first | rfl | exact isQFree_bitAt (bitVecAtom_circuitBitVec b u) k)
    [BoolForm.iff (.var 1) (BoolForm.iff (.var 3) (.var 4)), BoolForm.iff (.var 3) (.var 5)]
    (BoolForm.iff (.var 1) (BoolForm.iff (.var 5) (.var 4)))
    (qPadV :: qPadU :: qIffW :: Γ) (goalF :: Δ) (by decide)
    (fun g hg => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
      rcases hg with rfl | rfl
      · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)
      · exact List.mem_cons_of_mem _ List.mem_cons_self)
    1 (Nat.le_refl 1)
    (fun r => by
      fin_cases r <;> first | rfl | exact Nat.le_of_eq (qSize_bitAt (bitVecAtom_circuitBitVec b u) k))
    (by decide) (by decide)
    ⟨(fun g hg => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
      rcases hg with rfl | rfl <;> decide), by decide⟩
  let midF := qIff (.fvar (b + rEq.wire)) (qIff (bitAt (circuitBitVec b u) k) (.fvar (b + vk)))
  have dFin := g0StarBRuleR (k := 6)
    ![.fvar (b + rAnd.wire), .fvar (b + rEq.wire), .fvar (b + rPrev.wire),
      bitAt (circuitBitVec b u) k, .fvar (b + vk), bitAt (circuitBitVec b v) k]
    (fun r => by
      fin_cases r <;> (first
        | rfl
        | exact isQFree_bitAt (bitVecAtom_circuitBitVec b u) k
        | exact isQFree_bitAt (bitVecAtom_circuitBitVec b v) k))
    [BoolForm.iff (.var 0) (.and (.var 1) (.var 2)),
     BoolForm.iff (.var 1) (BoolForm.iff (.var 3) (.var 4)),
     BoolForm.iff (.var 4) (.var 5)]
    (BoolForm.iff (.var 0) (.and (BoolForm.iff (.var 3) (.var 5)) (.var 2)))
    (midF :: qPadV :: qPadU :: qIffW :: Γ) Δ (by decide)
    (fun g hg => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
      rcases hg with rfl | rfl | rfl
      · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ mAnd)))
      · exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ List.mem_cons_self)
    1 (Nat.le_refl 1)
    (fun r => by
      fin_cases r <;> (first
        | rfl
        | exact Nat.le_of_eq (qSize_bitAt (bitVecAtom_circuitBitVec b u) k)
        | exact Nat.le_of_eq (qSize_bitAt (bitVecAtom_circuitBitVec b v) k)))
    (by decide) (by decide)
    ⟨(fun g hg => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
      rcases hg with rfl | rfl | rfl <;> decide), by decide⟩
  have hMidQF : IsQFree midF = true :=
    isQFree_qIff rfl (isQFree_qIff (isQFree_bitAt (bitVecAtom_circuitBitVec b u) k) rfl)
  have hMidSz : qSize midF ≤ 20 := by
    dsimp only [midF]; simp only [qIff, qSize, qSize_bitAt (bitVecAtom_circuitBitVec b u) k]; omega
  have dAll := g0StarBCut qIffW 20 rfl (by dsimp only [qIffW]; simp only [qIff, qSize]; omega) dIff
    (g0StarBCut qPadU 7 (isQFree_qIff rfl (isQFree_bitAt (bitVecAtom_circuitBitVec b u) k))
      (by dsimp only [qPadU]; simp only [qIff, qSize, qSize_bitAt (bitVecAtom_circuitBitVec b u) k]; omega) dPU
      (g0StarBCut qPadV 7 (isQFree_qIff rfl (isQFree_bitAt (bitVecAtom_circuitBitVec b v) k))
        (by dsimp only [qPadV]; simp only [qIff, qSize, qSize_bitAt (bitVecAtom_circuitBitVec b v) k]; omega) dPV
        (g0StarBCut midF 20 hMidQF hMidSz (dStep.dropRPoly (Rsz := 20) hMidSz) dFin)))
  exact (dAll.dropRPoly (Rsz := 25) (by
    dsimp only [goalF]
    simp only [bvBitEq, qIff, qSize, qSize_bitAt (bitVecAtom_circuitBitVec b u) k,
      qSize_bitAt (bitVecAtom_circuitBitVec b v) k]; omega)).mono (polyCost_mono (by omega) Γ Δ)

/-- Introduction for `addBvEqFlex`: if `bvBitEq u v k ∈ Γ` for all `k < max W₁ W₂`, then the
`addBvEqFlex` output wire holds in `G_0^*`. -/
def g0StarB_addBvEqFlex_intro {W₁ W₂ : Nat} {c cTot : QCircuit}
    {u : Fin W₁ → Nat} {v : Fin W₂ → Nat} {hu : ∀ j, u j < c.size} {hv : ∀ j, v j < c.size}
    (hExt : (addBvEqFlex c u v hu hv).circuit.Extends cTot)
    {b : Nat} {Γ Δ : List QForm} (hDef : ∀ φ ∈ circuitDefList cTot b, φ ∈ Γ)
    (hEq : ∀ k < Nat.max W₁ W₂, bvBitEq (circuitBitVec b u) (circuitBitVec b v) k ∈ Γ) :
    GStarBounded 0 Γ (.fvar (b + (addBvEqFlex c u v hu hv).wire) :: Δ)
      (polyCost ((Nat.max W₁ W₂ + 1) * 10550 + 10550) Γ Δ) := by
  dsimp only [addBvEqFlex] at hExt ⊢
  let rz := addConstFalse c
  let hz := c.size_le_of_extends (c.extends_of_logicExtends rz.ext)
  let hu' : ∀ j, u j < rz.circuit.size := fun j => Nat.lt_of_lt_of_le (hu j) hz
  let hv' : ∀ j, v j < rz.circuit.size := fun j => Nat.lt_of_lt_of_le (hv j) hz
  let N := Nat.max W₁ W₂
  let rAux : (k : Nat) → CWire rz.circuit := addBvEqAux rz.circuit u v rz.wire hu' hv' rz.lt
  have hAuxExt : ∀ k ≤ N, (rAux k).circuit.Extends cTot := by
    have hStepE : ∀ k, (rAux k).circuit.LogicExtends (rAux (k + 1)).circuit := fun k => by
      dsimp only [rAux, addBvEqAux]
      let rP := addBvEqAux rz.circuit u v rz.wire hu' hv' rz.lt k
      let h1 := rz.circuit.size_le_of_extends (rz.circuit.extends_of_logicExtends rP.ext)
      let rE := addIff rP.circuit (padBitW u rz.wire k) (padBitW v rz.wire k)
        (Nat.lt_of_lt_of_le (padBitW_lt hu' rz.lt k) h1)
        (Nat.lt_of_lt_of_le (padBitW_lt hv' rz.lt k) h1)
      let h2 := rP.circuit.size_le_of_extends (rP.circuit.extends_of_logicExtends rE.ext)
      let rA := addAnd rE.circuit rE.wire rP.wire rE.lt (Nat.lt_of_lt_of_le rP.lt h2)
      exact rP.circuit.logicExtends_trans rE.ext rA.ext
    have hLe : ∀ k n, k ≤ n → (rAux k).circuit.LogicExtends (rAux n).circuit := by
      intro k n hkn
      induction n with
      | zero =>
          have hk0 : k = 0 := by omega
          subst hk0; exact (rAux 0).circuit.logicExtends_refl
      | succ m ih =>
          if hkm : k ≤ m then
            exact (rAux k).circuit.logicExtends_trans (ih hkm) (hStepE m)
          else
            have hke : k = m + 1 := by omega
            subst hke; exact (rAux (m + 1)).circuit.logicExtends_refl
    intro k hk
    exact (rAux k).circuit.extends_trans ((rAux k).circuit.extends_of_logicExtends (hLe k N hk)) hExt
  have hZ : qIff (.fvar (b + rz.wire)) .bot ∈ Γ :=
    mem_addConstFalse (rz.circuit.extends_trans (rz.circuit.extends_of_logicExtends (rAux N).ext) hExt) hDef
  let F : Nat → QForm := fun k => .fvar (b + (rAux (Nat.min k N)).wire)
  have hQF : ∀ k, IsQFree (F k) = true := fun _ => rfl
  have hSz : ∀ k ≤ N, qSize (F k) ≤ 1 := fun _ _ => Nat.le_refl 1
  refine (g0StarB_chainLoop F hQF 10500 1 N hSz Γ Δ
    (fun Δ' =>
      have hF0 : F 0 = .fvar (b + (rAux 0).wire) := by simp only [F, Nat.zero_min]
      have mT := mem_addConstTrue (hAuxExt 0 (Nat.zero_le N)) hDef
      ((g0StarBRuleR (k := 1) ![.fvar (b + (rAux 0).wire)] (fun r => by fin_cases r; rfl)
        [BoolForm.iff (.var 0) .top] (.var 0) Γ Δ' (by decide)
        (fun g hg => by rcases List.mem_singleton.mp hg with rfl; exact mT)
        1 (Nat.le_refl 1) (fun r => by fin_cases r; rfl) (by decide) (by decide)
        ⟨(fun g hg => by rcases List.mem_singleton.mp hg with rfl; decide), by decide⟩).castRPoly
        (by simp only [BoolForm.inst, hF0]; rfl)).mono
        (polyCost_mono (P₂ := 10500) (by omega) _ _))
    (fun m hm Δ' =>
      have hFm : F m = .fvar (b + (rAux m).wire) := by simp only [F, Nat.min_eq_left (Nat.le_of_lt hm)]
      have hFm1 : F (m + 1) = .fvar (b + (rAux (m + 1)).wire) := by
        simp only [F, Nat.min_eq_left (Nat.succ_le_of_lt hm)]
      let Γm := accumList F (m + 1) ++ Γ
      let qStep := qIff (.fvar (b + (rAux (m + 1)).wire))
        (.and (bvBitEq (circuitBitVec b u) (circuitBitVec b v) m) (.fvar (b + (rAux m).wire)))
      have dEqS := g0StarB_addBvEqAux_step u v rz.wire hu' hv' rz.lt m
        (hAuxExt (m + 1) (Nat.succ_le_of_lt hm)) (Γ := Γm) (Δ := F (m + 1) :: Δ')
        (fun φ hφ => List.mem_append_right _ (hDef φ hφ)) (List.mem_append_right _ hZ)
      have dStep := g0StarBRuleR (k := 4)
        ![.fvar (b + (rAux (m + 1)).wire), bitAt (circuitBitVec b u) m,
          bitAt (circuitBitVec b v) m, .fvar (b + (rAux m).wire)]
        (fun r => by
          fin_cases r <;> (first
            | rfl
            | exact isQFree_bitAt (bitVecAtom_circuitBitVec b u) m
            | exact isQFree_bitAt (bitVecAtom_circuitBitVec b v) m))
        [BoolForm.iff (.var 0) (.and (BoolForm.iff (.var 1) (.var 2)) (.var 3)),
         BoolForm.iff (.var 1) (.var 2), .var 3] (.var 0) (qStep :: Γm) Δ' (by decide)
        (fun g hg => by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
          rcases hg with rfl | rfl | rfl
          · exact List.mem_cons_self
          · exact List.mem_cons_of_mem _ (List.mem_append_right _ (hEq m hm))
          · exact List.mem_cons_of_mem _ (List.mem_append_left _ (by
              change QForm.fvar (b + (rAux m).wire) ∈ accumList F (m + 1)
              rw [← hFm]; exact mem_accumList_of_lt F (Nat.lt_succ_self m))))
        1 (Nat.le_refl 1)
        (fun r => by
          fin_cases r <;> (first
            | rfl
            | exact Nat.le_of_eq (qSize_bitAt (bitVecAtom_circuitBitVec b u) m)
            | exact Nat.le_of_eq (qSize_bitAt (bitVecAtom_circuitBitVec b v) m)))
        (by decide) (by decide)
        ⟨(fun g hg => by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
          rcases hg with rfl | rfl | rfl <;> decide), by decide⟩
      (g0StarBCut qStep 25
        (isQFree_qIff rfl (by
          have hb := isQFree_bvBitEq (bitVecAtom_circuitBitVec b u) (bitVecAtom_circuitBitVec b v) m
          simp only [IsQFree, noQuant, lcQ, Bool.and_eq_true] at hb ⊢
          exact ⟨⟨hb.1, trivial⟩, ⟨hb.2, trivial⟩⟩))
        (by
          dsimp only [qStep]
          simp only [bvBitEq, qIff, qSize, qSize_bitAt (bitVecAtom_circuitBitVec b u) m,
            qSize_bitAt (bitVecAtom_circuitBitVec b v) m]; omega)
        dEqS (dStep.castRPoly (by simp only [BoolForm.inst, hFm1]; rfl))).mono
        (polyCost_mono (P₂ := 10500) (by omega) _ _))).castR
        (by dsimp only [F, rAux, N, rz, hz, hu', hv']; simp only [Nat.min_self])
    |>.mono (polyCost_mono (chainLoop_coeff_le N 10500 1 0 10550 (by omega)) Γ Δ)

/-- Elimination for `addBvEqFlex`: from `.fvar (b + (addBvEqFlex c u v hu hv).wire) ∈ Γ`,
expose `bvEqList (circuitBitVec b u) (circuitBitVec b v) ++ Γ` in `G_0^*` (continuation style). -/
def g0StarB_addBvEqFlex_elim {W₁ W₂ : Nat} {c cTot : QCircuit}
    {u : Fin W₁ → Nat} {v : Fin W₂ → Nat} {hu : ∀ j, u j < c.size} {hv : ∀ j, v j < c.size}
    (hExt : (addBvEqFlex c u v hu hv).circuit.Extends cTot)
    {b : Nat} {Γ Δ : List QForm} (BCont : Nat)
    (hDef : ∀ φ ∈ circuitDefList cTot b, φ ∈ Γ)
    (hIn : .fvar (b + (addBvEqFlex c u v hu hv).wire) ∈ Γ)
    (dCont : GStarBounded 0 (bvEqList (circuitBitVec b u) (circuitBitVec b v) ++ Γ) Δ BCont) :
    GStarBounded 0 Γ Δ (BCont + polyCost ((Nat.max W₁ W₂ + 1) * 21500 + 21500) Γ Δ) := by
  dsimp only [addBvEqFlex] at hExt hIn
  let rz := addConstFalse c
  let hz := c.size_le_of_extends (c.extends_of_logicExtends rz.ext)
  let hu' : ∀ j, u j < rz.circuit.size := fun j => Nat.lt_of_lt_of_le (hu j) hz
  let hv' : ∀ j, v j < rz.circuit.size := fun j => Nat.lt_of_lt_of_le (hv j) hz
  let N := Nat.max W₁ W₂
  let rAux : (k : Nat) → CWire rz.circuit := addBvEqAux rz.circuit u v rz.wire hu' hv' rz.lt
  have hAuxExt : ∀ k ≤ N, (rAux k).circuit.Extends cTot := by
    have hStepE : ∀ k, (rAux k).circuit.LogicExtends (rAux (k + 1)).circuit := fun k => by
      dsimp only [rAux, addBvEqAux]
      let rP := addBvEqAux rz.circuit u v rz.wire hu' hv' rz.lt k
      let h1 := rz.circuit.size_le_of_extends (rz.circuit.extends_of_logicExtends rP.ext)
      let rE := addIff rP.circuit (padBitW u rz.wire k) (padBitW v rz.wire k)
        (Nat.lt_of_lt_of_le (padBitW_lt hu' rz.lt k) h1)
        (Nat.lt_of_lt_of_le (padBitW_lt hv' rz.lt k) h1)
      let h2 := rP.circuit.size_le_of_extends (rP.circuit.extends_of_logicExtends rE.ext)
      let rA := addAnd rE.circuit rE.wire rP.wire rE.lt (Nat.lt_of_lt_of_le rP.lt h2)
      exact rP.circuit.logicExtends_trans rE.ext rA.ext
    have hLe : ∀ k n, k ≤ n → (rAux k).circuit.LogicExtends (rAux n).circuit := by
      intro k n hkn
      induction n with
      | zero =>
          have hk0 : k = 0 := by omega
          subst hk0; exact (rAux 0).circuit.logicExtends_refl
      | succ m ih =>
          if hkm : k ≤ m then
            exact (rAux k).circuit.logicExtends_trans (ih hkm) (hStepE m)
          else
            have hke : k = m + 1 := by omega
            subst hke; exact (rAux (m + 1)).circuit.logicExtends_refl
    intro k hk
    exact (rAux k).circuit.extends_trans ((rAux k).circuit.extends_of_logicExtends (hLe k N hk)) hExt
  have hZ : qIff (.fvar (b + rz.wire)) .bot ∈ Γ :=
    mem_addConstFalse (rz.circuit.extends_trans (rz.circuit.extends_of_logicExtends (rAux N).ext) hExt) hDef
  let hiW : Nat → QForm := fun i => .fvar (b + (rAux (N - i)).wire)
  have hHiQF : ∀ i, IsQFree (hiW i) = true := fun _ => rfl
  have hHiSz : ∀ i < N + 1, qSize (hiW i) ≤ 1 := fun _ _ => Nat.le_refl 1
  let ΓH := accumList hiW (N + 1) ++ Γ
  let dBits := g0StarBAccumCuts (bvBitEq (circuitBitVec b u) (circuitBitVec b v))
    (isQFree_bvBitEq (bitVecAtom_circuitBitVec b u) (bitVecAtom_circuitBitVec b v)) 10500 7
    (BCont + polyCost (32 + (N + 1) + (N + 1)) (bvEqList (circuitBitVec b u) (circuitBitVec b v) ++ ΓH) Δ) N
    (fun k _ => Nat.le_of_eq (qSize_bvBitEq (bitVecAtom_circuitBitVec b u) (bitVecAtom_circuitBitVec b v) k))
    (fun k hk => by
      have hSub : N - (N - (k + 1)) = k + 1 := by omega
      have hIdx : N - (k + 1) < N + 1 := by omega
      have hWireMem : QForm.fvar (b + (rAux (k + 1)).wire) ∈ accumList hiW (N + 1) := by
        have hm := mem_accumList_of_lt hiW hIdx
        simp only [hiW, hSub] at hm; exact hm
      let Γk := accumList (bvBitEq (circuitBitVec b u) (circuitBitVec b v)) k ++ ΓH
      let qStep := qIff (.fvar (b + (rAux (k + 1)).wire))
        (.and (bvBitEq (circuitBitVec b u) (circuitBitVec b v) k) (.fvar (b + (rAux k).wire)))
      have dEqS := g0StarB_addBvEqAux_step u v rz.wire hu' hv' rz.lt k
        (hAuxExt (k + 1) (Nat.succ_le_of_lt hk)) (Γ := Γk)
        (Δ := bvBitEq (circuitBitVec b u) (circuitBitVec b v) k :: Δ)
        (fun φ hφ => List.mem_append_right _ (List.mem_append_right _ (hDef φ hφ)))
        (List.mem_append_right _ (List.mem_append_right _ hZ))
      have dStep := g0StarBRuleR (k := 4)
        ![.fvar (b + (rAux (k + 1)).wire), bitAt (circuitBitVec b u) k,
          bitAt (circuitBitVec b v) k, .fvar (b + (rAux k).wire)]
        (fun r => by
          fin_cases r <;> (first
            | rfl
            | exact isQFree_bitAt (bitVecAtom_circuitBitVec b u) k
            | exact isQFree_bitAt (bitVecAtom_circuitBitVec b v) k))
        [BoolForm.iff (.var 0) (.and (BoolForm.iff (.var 1) (.var 2)) (.var 3)), .var 0]
        (BoolForm.iff (.var 1) (.var 2)) (qStep :: Γk) Δ (by decide)
        (fun g hg => by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
          rcases hg with rfl | rfl
          · exact List.mem_cons_self
          · exact List.mem_cons_of_mem _ (List.mem_append_right _ (List.mem_append_left _ hWireMem)))
        1 (Nat.le_refl 1)
        (fun r => by
          fin_cases r <;> (first
            | rfl
            | exact Nat.le_of_eq (qSize_bitAt (bitVecAtom_circuitBitVec b u) k)
            | exact Nat.le_of_eq (qSize_bitAt (bitVecAtom_circuitBitVec b v) k)))
        (by decide) (by decide)
        ⟨(fun g hg => by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
          rcases hg with rfl | rfl <;> decide), by decide⟩
      exact ((g0StarBCut qStep 25
        (isQFree_qIff rfl (by
          have hb := isQFree_bvBitEq (bitVecAtom_circuitBitVec b u) (bitVecAtom_circuitBitVec b v) k
          simp only [IsQFree, noQuant, lcQ, Bool.and_eq_true] at hb ⊢
          exact ⟨⟨hb.1, trivial⟩, ⟨hb.2, trivial⟩⟩))
        (by
          dsimp only [qStep]
          simp only [bvBitEq, qIff, qSize, qSize_bitAt (bitVecAtom_circuitBitVec b u) k,
            qSize_bitAt (bitVecAtom_circuitBitVec b v) k]; omega)
        dEqS dStep).dropRPoly (Rsz := 7)
          (Nat.le_of_eq (qSize_bvBitEq (bitVecAtom_circuitBitVec b u) (bitVecAtom_circuitBitVec b v) k))).mono
        (polyCost_mono (P₂ := 10500) (by omega) _ _))
    (dCont.subsetPoly (K := N + 1) (Q := N + 1)
      (fun a ha => by
        rcases List.mem_append.mp ha with h1 | h2
        · exact List.mem_append_left _ h1
        · exact List.mem_append_right _ (List.mem_append_right _ h2))
      (fun _ h => h)
      (by dsimp only [bvEqList, bvEqListN, N, ΓH]; simp only [List.length_append, accumList_length]; omega)
      (by
        have hq := qListSize_accumList_le hiW 1 (N + 1) hHiSz
        dsimp only [bvEqList, bvEqListN, N, ΓH] at hq ⊢
        simp only [seqSize, qListSize_append, Nat.mul_one] at hq ⊢; omega))
  let dAll := g0StarBAccumCuts hiW hHiQF 10500 1 _ (N + 1) hHiSz
    (fun m hm =>
      match m with
      | 0 => by
          have hSub0 : N - 0 = N := Nat.sub_zero N
          exact (GStarBounded.ax (hiW 0)
            (List.mem_append_right _ (by simp only [hiW, hSub0]; exact hIn))
            List.mem_cons_self).mono (by
              have hs := seqSize_le_polyCost (accumList hiW 0 ++ Γ) (hiW 0 :: Δ)
              have hExtP := polyCost_ext (P₁ := 1) (P₂ := 10500) (K := 1) (Q := 1)
                (accumList hiW 0 ++ Γ) Δ [] [hiW 0]
                (by simp) (by simp only [qListSize, hiW, qSize]; omega) (by omega) (by omega)
              simp only [List.nil_append, List.cons_append] at hExtP
              exact Nat.le_trans hs (Nat.le_trans hExtP
                (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by omega)))))
      | i + 1 => by
          have hjLt : N - (i + 1) < N := by omega
          set j := N - (i + 1)
          have hJ1 : N - i = j + 1 := by omega
          have hPrevMem : QForm.fvar (b + (rAux (j + 1)).wire) ∈ accumList hiW (i + 1) := by
            have hmem := mem_accumList_of_lt hiW (Nat.lt_succ_self i)
            simp only [hiW, hJ1] at hmem; exact hmem
          let Γi := accumList hiW (i + 1) ++ Γ
          let qStep := qIff (.fvar (b + (rAux (j + 1)).wire))
            (.and (bvBitEq (circuitBitVec b u) (circuitBitVec b v) j) (.fvar (b + (rAux j).wire)))
          have dEqS := g0StarB_addBvEqAux_step u v rz.wire hu' hv' rz.lt j
            (hAuxExt (j + 1) (Nat.succ_le_of_lt hjLt)) (Γ := Γi) (Δ := hiW (i + 1) :: Δ)
            (fun φ hφ => List.mem_append_right _ (hDef φ hφ)) (List.mem_append_right _ hZ)
          have dStep := g0StarBRuleR (k := 4)
            ![.fvar (b + (rAux (j + 1)).wire), bitAt (circuitBitVec b u) j,
              bitAt (circuitBitVec b v) j, .fvar (b + (rAux j).wire)]
            (fun r => by
              fin_cases r <;> (first
                | rfl
                | exact isQFree_bitAt (bitVecAtom_circuitBitVec b u) j
                | exact isQFree_bitAt (bitVecAtom_circuitBitVec b v) j))
            [BoolForm.iff (.var 0) (.and (BoolForm.iff (.var 1) (.var 2)) (.var 3)), .var 0]
            (.var 3) (qStep :: Γi) Δ (by decide)
            (fun g hg => by
              simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
              rcases hg with rfl | rfl
              · exact List.mem_cons_self
              · exact List.mem_cons_of_mem _ (List.mem_append_left _ hPrevMem))
            1 (Nat.le_refl 1)
            (fun r => by
              fin_cases r <;> (first
                | rfl
                | exact Nat.le_of_eq (qSize_bitAt (bitVecAtom_circuitBitVec b u) j)
                | exact Nat.le_of_eq (qSize_bitAt (bitVecAtom_circuitBitVec b v) j)))
            (by decide) (by decide)
            ⟨(fun g hg => by
              simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
              rcases hg with rfl | rfl <;> decide), by decide⟩
          exact ((g0StarBCut qStep 25
            (isQFree_qIff rfl (by
              have hb := isQFree_bvBitEq (bitVecAtom_circuitBitVec b u) (bitVecAtom_circuitBitVec b v) j
              simp only [IsQFree, noQuant, lcQ, Bool.and_eq_true] at hb ⊢
              exact ⟨⟨hb.1, trivial⟩, ⟨hb.2, trivial⟩⟩))
            (by
              dsimp only [qStep]
              simp only [bvBitEq, qIff, qSize, qSize_bitAt (bitVecAtom_circuitBitVec b u) j,
                qSize_bitAt (bitVecAtom_circuitBitVec b v) j]; omega)
            dEqS (dStep.castRPoly rfl)).dropRPoly (Rsz := 1)
              (by dsimp only [hiW, qSize]; exact Nat.le_refl 1)).mono
            (polyCost_mono (P₂ := 10500) (by omega) _ _))
    dBits
  refine dAll.mono ?_
  clear dAll dBits dCont
  have hLH : (accumList hiW (N + 1)).length = N + 1 := accumList_length hiW (N + 1)
  have hQH : qListSize (accumList hiW (N + 1)) ≤ N + 1 := by
    have h := qListSize_accumList_le hiW 1 (N + 1) hHiSz; simpa only [Nat.mul_one] using h
  have hLE : (bvEqList (circuitBitVec b u) (circuitBitVec b v)).length = N :=
    accumList_length _ N
  have hQE : qListSize (bvEqList (circuitBitVec b u) (circuitBitVec b v)) ≤ N * 7 :=
    qListSize_accumList_le _ 7 N
      (fun k _ => Nat.le_of_eq (qSize_bvBitEq (bitVecAtom_circuitBitVec b u) (bitVecAtom_circuitBitVec b v) k))
  let P := (N + 1) * 21500 + 21500
  let A := (Γ.length + Δ.length + P + 20) ^ 2
  let M := seqSize Γ Δ + P + 20
  let C1 := 32 + (N + 1) + (N + 1)
  let C2 := N * (10500 + 7 + 2) + 10500 + 1
  let C3 := (N + 1) * (10500 + 1 + 2) + 10500 + 1
  have hP1 : polyCost C1 (bvEqList (circuitBitVec b u) (circuitBitVec b v) ++ ΓH) Δ ≤ C1 * A * M := by
    have hL : (bvEqList (circuitBitVec b u) (circuitBitVec b v) ++ accumList hiW (N + 1)).length +
        ([] : List QForm).length ≤ 2 * N + 1 := by
      simp only [List.length_append, hLE, hLH, List.length_nil]; omega
    have hQ : qListSize (bvEqList (circuitBitVec b u) (circuitBitVec b v) ++ accumList hiW (N + 1)) +
        qListSize [] ≤ 8 * N + 1 := by
      simp only [qListSize_append, qListSize]; omega
    have hAssoc : bvEqList (circuitBitVec b u) (circuitBitVec b v) ++ ΓH =
        (bvEqList (circuitBitVec b u) (circuitBitVec b v) ++ accumList hiW (N + 1)) ++ Γ := by
      simp only [ΓH, List.append_assoc]
    rw [hAssoc]
    simpa only [List.nil_append] using
      polyCost_ext (P₁ := C1) (P₂ := P) Γ Δ
        (bvEqList (circuitBitVec b u) (circuitBitVec b v) ++ accumList hiW (N + 1)) []
        hL hQ (by dsimp only [C1, P]; omega) (by dsimp only [C1, P]; omega)
  have hP2 : polyCost C2 ΓH Δ ≤ C2 * A * M := by
    have hL : (accumList hiW (N + 1)).length + ([] : List QForm).length ≤ N + 1 := by
      simp only [hLH, List.length_nil]; omega
    have hQ : qListSize (accumList hiW (N + 1)) + qListSize [] ≤ N + 1 := by
      simp only [qListSize]; omega
    simpa only [List.nil_append] using
      polyCost_ext (P₁ := C2) (P₂ := P) Γ Δ (accumList hiW (N + 1)) []
        hL hQ (by dsimp only [C2, P]; omega) (by dsimp only [C2, P]; omega)
  have hP3 : polyCost C3 Γ Δ ≤ C3 * A * M := by
    simpa only [List.nil_append] using
      polyCost_ext (P₁ := C3) (P₂ := P) (K := 0) (Q := 0) Γ Δ [] [] (by simp) (by simp [qListSize])
        (by dsimp only [C3, P]; omega) (by dsimp only [C3, P]; omega)
  have hAdd : C1 * A * M + C2 * A * M + C3 * A * M ≤ P * A * M := by
    rw [← Nat.add_mul, ← Nat.add_mul, ← Nat.add_mul, ← Nat.add_mul]
    exact Nat.mul_le_mul_right M (Nat.mul_le_mul_right A (by dsimp only [C1, C2, C3, P]; omega))
  dsimp only [polyCost]
  change BCont + polyCost C1 _ Δ + polyCost C2 ΓH Δ + polyCost C3 Γ Δ ≤ BCont + P * A * M
  rw [Nat.add_assoc, Nat.add_assoc]
  have h123 : polyCost C1 (bvEqList (circuitBitVec b u) (circuitBitVec b v) ++ ΓH) Δ +
      (polyCost C2 ΓH Δ + polyCost C3 Γ Δ) ≤ P * A * M := by
    rw [← Nat.add_assoc]
    exact Nat.le_trans (Nat.add_le_add (Nat.add_le_add hP1 hP2) hP3) hAdd
  exact Nat.add_le_add_left h123 BCont

/-- Four-way mixed-width bit-vector equality congruence: from `u₁ = u₂` (or `u₂ = u₁`),
`v₁ = v₂` (or `v₂ = v₁`), and `u₁ = v₁`, derive `bvEqList u₂ v₂` in `G_0^*` (continuation style). -/
def g0StarB_bvEq_congr4 {W₁ W₂ W₃ W₄ : Nat}
    {u₁ : BitVecQ W₁} {v₁ : BitVecQ W₂} {u₂ : BitVecQ W₃} {v₂ : BitVecQ W₄}
    (hu₁ : BitVecAtom u₁) (hv₁ : BitVecAtom v₁) (hu₂ : BitVecAtom u₂) (hv₂ : BitVecAtom v₂)
    (Γ Δ : List QForm) (BCont : Nat)
    (hUV₁ : ∀ k < Nat.max W₁ W₂, bvBitEq u₁ v₁ k ∈ Γ)
    (hU : ∀ k < Nat.max W₁ W₃, bvBitEq u₁ u₂ k ∈ Γ)
    (hV : ∀ k < Nat.max W₂ W₄, bvBitEq v₁ v₂ k ∈ Γ)
    (dCont : GStarBounded 0 (bvEqList u₂ v₂ ++ Γ) Δ BCont) :
    GStarBounded 0 Γ Δ (BCont + polyCost (Nat.max W₃ W₄ * 5800 + 5800) Γ Δ) :=
  (g0StarBAccumCuts (bvBitEq u₂ v₂) (isQFree_bvBitEq hu₂ hv₂) 5750 7 BCont (Nat.max W₃ W₄)
    (fun k _ => Nat.le_of_eq (qSize_bvBitEq hu₂ hv₂ k))
    (fun k _ => by
      let Γk := accumList (bvBitEq u₂ v₂) k ++ Γ
      let goal := bvBitEq u₂ v₂ k
      have d1 := g0StarB_bvBitEq_any hu₁ hv₁ Γk (goal :: Δ)
        (fun j hj => List.mem_append_right _ (hUV₁ j hj)) k
      have d2 := g0StarB_bvBitEq_any hu₁ hu₂ (bvBitEq u₁ v₁ k :: Γk) (goal :: Δ)
        (fun j hj => List.mem_cons_of_mem _ (List.mem_append_right _ (hU j hj))) k
      have d3 := g0StarB_bvBitEq_any hv₁ hv₂ (bvBitEq u₁ u₂ k :: bvBitEq u₁ v₁ k :: Γk) (goal :: Δ)
        (fun j hj => List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_append_right _ (hV j hj)))) k
      have d4 := g0StarBRuleR (k := 4) ![bitAt u₁ k, bitAt v₁ k, bitAt u₂ k, bitAt v₂ k]
        (fun r => by
          fin_cases r
          · exact isQFree_bitAt hu₁ k
          · exact isQFree_bitAt hv₁ k
          · exact isQFree_bitAt hu₂ k
          · exact isQFree_bitAt hv₂ k)
        [BoolForm.iff (.var 0) (.var 1), BoolForm.iff (.var 0) (.var 2), BoolForm.iff (.var 1) (.var 3)]
        (BoolForm.iff (.var 2) (.var 3))
        (bvBitEq v₁ v₂ k :: bvBitEq u₁ u₂ k :: bvBitEq u₁ v₁ k :: Γk) Δ (by decide)
        (fun g hg => by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
          rcases hg with rfl | rfl | rfl
          · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)
          · exact List.mem_cons_of_mem _ List.mem_cons_self
          · exact List.mem_cons_self)
        1 (Nat.le_refl 1)
        (fun r => by
          fin_cases r
          · exact Nat.le_of_eq (qSize_bitAt hu₁ k)
          · exact Nat.le_of_eq (qSize_bitAt hv₁ k)
          · exact Nat.le_of_eq (qSize_bitAt hu₂ k)
          · exact Nat.le_of_eq (qSize_bitAt hv₂ k))
        (by decide) (by decide)
        ⟨(fun g hg => by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
          rcases hg with rfl | rfl | rfl <;> decide), by decide⟩
      have dAll := g0StarBCut (bvBitEq u₁ v₁ k) 7 (isQFree_bvBitEq hu₁ hv₁ k)
        (Nat.le_of_eq (qSize_bvBitEq hu₁ hv₁ k)) d1
        (g0StarBCut (bvBitEq u₁ u₂ k) 7 (isQFree_bvBitEq hu₁ hu₂ k) (Nat.le_of_eq (qSize_bvBitEq hu₁ hu₂ k)) d2
          (g0StarBCut (bvBitEq v₁ v₂ k) 7 (isQFree_bvBitEq hv₁ hv₂ k) (Nat.le_of_eq (qSize_bvBitEq hv₁ hv₂ k)) d3 d4))
      exact (dAll.dropRPoly (Rsz := 7) (Nat.le_of_eq (qSize_bvBitEq hu₂ hv₂ k))).mono
        (polyCost_mono (by omega) Γk Δ))
    dCont).mono (by apply Nat.add_le_add_left; exact polyCost_mono (by omega) Γ Δ)

/-- Mixed-width congruence for `addBvEqFlex`: if `u₁ = u₂` and `v₁ = v₂`, then
`addBvEqFlex u₁ v₁ ↔ addBvEqFlex u₂ v₂` in `G_0^*`. -/
def g0StarB_addBvEqFlex_congr {W₁ W₂ W₃ W₄ : Nat} {c₁ c₂ cTot₁ cTot₂ : QCircuit}
    {u₁ : Fin W₁ → Nat} {v₁ : Fin W₂ → Nat} {u₂ : Fin W₃ → Nat} {v₂ : Fin W₄ → Nat}
    {hu₁ : ∀ j, u₁ j < c₁.size} {hv₁ : ∀ j, v₁ j < c₁.size}
    {hu₂ : ∀ j, u₂ j < c₂.size} {hv₂ : ∀ j, v₂ j < c₂.size}
    (hExt₁ : (addBvEqFlex c₁ u₁ v₁ hu₁ hv₁).circuit.Extends cTot₁)
    (hExt₂ : (addBvEqFlex c₂ u₂ v₂ hu₂ hv₂).circuit.Extends cTot₂)
    {b₁ b₂ : Nat} {Γ Δ : List QForm}
    (hDef₁ : ∀ φ ∈ circuitDefList cTot₁ b₁, φ ∈ Γ) (hDef₂ : ∀ φ ∈ circuitDefList cTot₂ b₂, φ ∈ Γ)
    (hU : ∀ k < Nat.max W₁ W₃, bvBitEq (circuitBitVec b₁ u₁) (circuitBitVec b₂ u₂) k ∈ Γ)
    (hV : ∀ k < Nat.max W₂ W₄, bvBitEq (circuitBitVec b₁ v₁) (circuitBitVec b₂ v₂) k ∈ Γ) :
    GStarBounded 0 Γ
      (qIff (.fvar (b₁ + (addBvEqFlex c₁ u₁ v₁ hu₁ hv₁).wire))
        (.fvar (b₂ + (addBvEqFlex c₂ u₂ v₂ hu₂ hv₂).wire)) :: Δ)
      (polyCost ((W₁ + W₂ + W₃ + W₄ + 1) * 85000 + 85000) Γ Δ) := by
  have mkDir : ∀ {Wa Wb Wc Wd : Nat} {ca cb cTa cTb : QCircuit}
      (ua : Fin Wa → Nat) (va : Fin Wb → Nat) (ub : Fin Wc → Nat) (vb : Fin Wd → Nat)
      (hua : ∀ j, ua j < ca.size) (hva : ∀ j, va j < ca.size)
      (hub : ∀ j, ub j < cb.size) (hvb : ∀ j, vb j < cb.size)
      (hEa : (addBvEqFlex ca ua va hua hva).circuit.Extends cTa)
      (hEb : (addBvEqFlex cb ub vb hub hvb).circuit.Extends cTb) (ba bb : Nat) {Γ₀ : List QForm},
      (∀ φ ∈ circuitDefList cTa ba, φ ∈ Γ₀) → (∀ φ ∈ circuitDefList cTb bb, φ ∈ Γ₀) →
      (∀ k < Nat.max Wa Wc, bvBitEq (circuitBitVec ba ua) (circuitBitVec bb ub) k ∈ Γ₀) →
      (∀ k < Nat.max Wb Wd, bvBitEq (circuitBitVec ba va) (circuitBitVec bb vb) k ∈ Γ₀) →
      GStarBounded 0 (.fvar (ba + (addBvEqFlex ca ua va hua hva).wire) :: Γ₀)
        (.fvar (bb + (addBvEqFlex cb ub vb hub hvb).wire) :: Δ)
        (polyCost ((Wa + Wb + Wc + Wd + 1) * 40000 + 40000)
          (.fvar (ba + (addBvEqFlex ca ua va hua hva).wire) :: Γ₀) Δ) := by
    intro Wa Wb Wc Wd ca cb cTa cTb ua va ub vb hua hva hub hvb hEa hEb ba bb Γ₀ hDa hDb hUE hVE
    let Γ1 := QForm.fvar (ba + (addBvEqFlex ca ua va hua hva).wire) :: Γ₀
    let Ua := circuitBitVec ba ua; let Va := circuitBitVec ba va
    let Ub := circuitBitVec bb ub; let Vb := circuitBitVec bb vb
    have hUa := bitVecAtom_circuitBitVec ba ua; have hVa := bitVecAtom_circuitBitVec ba va
    have hUb := bitVecAtom_circuitBitVec bb ub; have hVb := bitVecAtom_circuitBitVec bb vb
    let Γ2 := bvEqList Ua Va ++ Γ1
    let Γ3 := bvEqList Ub Vb ++ Γ2
    let dIntro : GStarBounded 0 Γ3 (.fvar (bb + (addBvEqFlex cb ub vb hub hvb).wire) :: Δ)
        (polyCost ((Wc + Wd + 1) * 10560 + 10560) Γ2 (.fvar (bb + (addBvEqFlex cb ub vb hub hvb).wire) :: Δ)) :=
      ((g0StarB_addBvEqFlex_intro hEb (Γ := Γ3) (Δ := Δ)
        (fun φ hφ => List.mem_append_right _ (List.mem_append_right _ (List.mem_cons_of_mem _ (hDb φ hφ))))
        (fun k hk => List.mem_append_left _ (mem_accumList_of_lt _ hk))).mono
          (polyCost_mono_consR _ _ _ _)).dropAppendLPoly
          (K := Nat.max Wc Wd) (Q := Nat.max Wc Wd * 7)
          (Nat.le_of_eq (accumList_length _ _))
          (qListSize_accumList_le _ 7 _ (fun k _ => Nat.le_of_eq (qSize_bvBitEq hUb hVb k)))
        |>.mono (polyCost_mono (by
          have hm : Nat.max Wc Wd ≤ Wc + Wd := Nat.max_le.mpr ⟨Nat.le_add_right _ _, Nat.le_add_left _ _⟩
          omega) Γ2 _)
    let dC4 : GStarBounded 0 Γ2 (.fvar (bb + (addBvEqFlex cb ub vb hub hvb).wire) :: Δ)
        (polyCost ((Wa + Wb + Wc + Wd + 1) * 17000 + 17000) Γ1
          (.fvar (bb + (addBvEqFlex cb ub vb hub hvb).wire) :: Δ)) :=
      ((g0StarB_bvEq_congr4 hUa hVa hUb hVb Γ2 (.fvar (bb + (addBvEqFlex cb ub vb hub hvb).wire) :: Δ) _
        (fun k hk => List.mem_append_left _ (mem_accumList_of_lt _ hk))
        (fun k hk => List.mem_append_right _ (List.mem_cons_of_mem _ (hUE k hk)))
        (fun k hk => List.mem_append_right _ (List.mem_cons_of_mem _ (hVE k hk)))
        dIntro).mono (polyCost_add_self _ _)).dropAppendLPoly
          (K := Nat.max Wa Wb) (Q := Nat.max Wa Wb * 7)
          (Nat.le_of_eq (accumList_length _ _))
          (qListSize_accumList_le _ 7 _ (fun k _ => Nat.le_of_eq (qSize_bvBitEq hUa hVa k)))
        |>.mono (polyCost_mono (by
          have hm1 : Nat.max Wc Wd ≤ Wc + Wd := Nat.max_le.mpr ⟨Nat.le_add_right _ _, Nat.le_add_left _ _⟩
          have hm2 : Nat.max Wa Wb ≤ Wa + Wb := Nat.max_le.mpr ⟨Nat.le_add_right _ _, Nat.le_add_left _ _⟩
          omega) Γ1 _)
    let dEl := ((g0StarB_addBvEqFlex_elim hEa (Γ := Γ1)
      (Δ := .fvar (bb + (addBvEqFlex cb ub vb hub hvb).wire) :: Δ) _
      (fun φ hφ => List.mem_cons_of_mem _ (hDa φ hφ)) List.mem_cons_self dC4).mono
      (polyCost_add_self _ _)).dropRPoly
        (R := .fvar (bb + (addBvEqFlex cb ub vb hub hvb).wire)) (Rsz := 1) (Nat.le_refl 1)
    exact dEl.mono (polyCost_mono (by
      have hm : Nat.max Wa Wb ≤ Wa + Wb := Nat.max_le.mpr ⟨Nat.le_add_right _ _, Nat.le_add_left _ _⟩
      omega) Γ1 Δ)
  let U₁ := circuitBitVec b₁ u₁; let V₁ := circuitBitVec b₁ v₁
  let U₂ := circuitBitVec b₂ u₂; let V₂ := circuitBitVec b₂ v₂
  have hU₁ := bitVecAtom_circuitBitVec b₁ u₁; have hV₁ := bitVecAtom_circuitBitVec b₁ v₁
  have hU₂ := bitVecAtom_circuitBitVec b₂ u₂; have hV₂ := bitVecAtom_circuitBitVec b₂ v₂
  let Γ2 := bvEqList U₂ U₁ ++ Γ
  let Γ3 := bvEqList V₂ V₁ ++ Γ2
  let d1 := mkDir u₁ v₁ u₂ v₂ hu₁ hv₁ hu₂ hv₂ hExt₁ hExt₂ b₁ b₂
    (Γ₀ := Γ3)
    (fun φ hφ => List.mem_append_right _ (List.mem_append_right _ (hDef₁ φ hφ)))
    (fun φ hφ => List.mem_append_right _ (List.mem_append_right _ (hDef₂ φ hφ)))
    (fun k hk => List.mem_append_right _ (List.mem_append_right _ (hU k hk)))
    (fun k hk => List.mem_append_right _ (List.mem_append_right _ (hV k hk)))
  let d2 := mkDir u₂ v₂ u₁ v₁ hu₂ hv₂ hu₁ hv₁ hExt₂ hExt₁ b₂ b₁
    (Γ₀ := Γ3)
    (fun φ hφ => List.mem_append_right _ (List.mem_append_right _ (hDef₂ φ hφ)))
    (fun φ hφ => List.mem_append_right _ (List.mem_append_right _ (hDef₁ φ hφ)))
    (fun k hk => List.mem_append_right _ (List.mem_append_left _ (mem_accumList_of_lt _ hk)))
    (fun k hk => List.mem_append_left _ (mem_accumList_of_lt _ hk))
  let goal := qIff (.fvar (b₁ + (addBvEqFlex c₁ u₁ v₁ hu₁ hv₁).wire))
    (.fvar (b₂ + (addBvEqFlex c₂ u₂ v₂ hu₂ hv₂).wire))
  let dIff3 : GStarBounded 0 Γ3 (goal :: Δ)
      (polyCost ((W₁ + W₂ + W₃ + W₄ + 1) * 80500 + 80500) Γ2 (goal :: Δ)) :=
    ((g0StarB_iffIntroPoly (.fvar (b₁ + (addBvEqFlex c₁ u₁ v₁ hu₁ hv₁).wire))
      (.fvar (b₂ + (addBvEqFlex c₂ u₂ v₂ hu₂ hv₂).wire)) (Nat.le_refl 1) (Nat.le_refl 1) d1 d2).mono
      (polyCost_mono_consR _ _ _ _)).dropAppendLPoly
        (K := Nat.max W₄ W₂) (Q := Nat.max W₄ W₂ * 7)
        (Nat.le_of_eq (accumList_length _ _))
        (qListSize_accumList_le _ 7 _ (fun k _ => Nat.le_of_eq (qSize_bvBitEq hV₂ hV₁ k)))
      |>.mono (polyCost_mono (by
        have hm : Nat.max W₄ W₂ ≤ W₄ + W₂ := Nat.max_le.mpr ⟨Nat.le_add_right _ _, Nat.le_add_left _ _⟩
        omega) Γ2 _)
  let dSymV : GStarBounded 0 Γ2 (goal :: Δ)
      (polyCost ((W₁ + W₂ + W₃ + W₄ + 1) * 83000 + 83000) Γ (goal :: Δ)) :=
    ((g0StarB_bvEq_symm hV₁ hV₂ Γ2 (goal :: Δ) _
      (fun k hk => List.mem_append_right _ (hV k hk)) dIff3).mono (polyCost_add_self _ _)).dropAppendLPoly
        (K := Nat.max W₃ W₁) (Q := Nat.max W₃ W₁ * 7)
        (Nat.le_of_eq (accumList_length _ _))
        (qListSize_accumList_le _ 7 _ (fun k _ => Nat.le_of_eq (qSize_bvBitEq hU₂ hU₁ k)))
      |>.mono (polyCost_mono (by
        have hm1 : Nat.max W₃ W₁ ≤ W₃ + W₁ := Nat.max_le.mpr ⟨Nat.le_add_right _ _, Nat.le_add_left _ _⟩
        have hm2 : Nat.max W₂ W₄ ≤ W₂ + W₄ := Nat.max_le.mpr ⟨Nat.le_add_right _ _, Nat.le_add_left _ _⟩
        omega) Γ _)
  let dSymU := ((g0StarB_bvEq_symm hU₁ hU₂ Γ (goal :: Δ) _ hU dSymV).mono
    (polyCost_add_self _ _)).dropRPoly (Rsz := 7) (by dsimp only [goal]; simp only [qIff, qSize]; omega)
  exact dSymU.mono (polyCost_mono (by
    have hm : Nat.max W₁ W₃ ≤ W₁ + W₃ := Nat.max_le.mpr ⟨Nat.le_add_right _ _, Nat.le_add_left _ _⟩
    omega) Γ Δ)

/-- Package `addBvLeFlex c u v hu hv` as an abstract `LeChain` in `G_0^*` whose final wire
`wire (max W₁ W₂)` is definitionally `.fvar (b + (addBvLeFlex c u v hu hv).wire)`. -/
def leChain_addBvLeFlex {W₁ W₂ : Nat} {c cTot : QCircuit}
    (u : Fin W₁ → Nat) (v : Fin W₂ → Nat) (hu : ∀ j, u j < c.size) (hv : ∀ j, v j < c.size)
    (hExt : (addBvLeFlex c u v hu hv).circuit.Extends cTot)
    (b : Nat) (Γ : List QForm) (hDef : ∀ φ ∈ circuitDefList cTot b, φ ∈ Γ) :
    LeChain Γ (circuitBitVec b u) (circuitBitVec b v) (Nat.max W₁ W₂) 9000 := by
  let rz := addConstFalse c
  let hz := c.size_le_of_extends (c.extends_of_logicExtends rz.ext)
  let hu' : ∀ j, u j < rz.circuit.size := fun j => Nat.lt_of_lt_of_le (hu j) hz
  let hv' : ∀ j, v j < rz.circuit.size := fun j => Nat.lt_of_lt_of_le (hv j) hz
  let N := Nat.max W₁ W₂
  let rAux : (k : Nat) → CWire rz.circuit := addBvLeAux rz.circuit u v rz.wire hu' hv' rz.lt
  have hAuxExt : ∀ k ≤ N, (rAux k).circuit.Extends cTot := by
    have hStepE : ∀ k, (rAux k).circuit.LogicExtends (rAux (k + 1)).circuit := fun k => by
      dsimp only [rAux, addBvLeAux]
      let rP := addBvLeAux rz.circuit u v rz.wire hu' hv' rz.lt k
      let h1 := rz.circuit.size_le_of_extends (rz.circuit.extends_of_logicExtends rP.ext)
      let uk := padBitW u rz.wire k; let vk := padBitW v rz.wire k
      have huk : uk < rP.circuit.size := by
        dsimp only [uk, padBitW]; split
        · exact Nat.lt_of_lt_of_le (hu' _) h1
        · exact Nat.lt_of_lt_of_le rz.lt h1
      have hvk : vk < rP.circuit.size := by
        dsimp only [vk, padBitW]; split
        · exact Nat.lt_of_lt_of_le (hv' _) h1
        · exact Nat.lt_of_lt_of_le rz.lt h1
      let rNu := addNeg rP.circuit uk huk
      let h2 := rP.circuit.size_le_of_extends (rP.circuit.extends_of_logicExtends rNu.ext)
      let rLt := addAnd rNu.circuit rNu.wire vk rNu.lt (Nat.lt_of_lt_of_le hvk h2)
      let h3 := rNu.circuit.size_le_of_extends (rNu.circuit.extends_of_logicExtends rLt.ext)
      let rImp := addOr rLt.circuit rNu.wire vk (Nat.lt_of_lt_of_le rNu.lt h3)
        (Nat.lt_of_lt_of_le hvk (Nat.le_trans h2 h3))
      let h4 := rLt.circuit.size_le_of_extends (rLt.circuit.extends_of_logicExtends rImp.ext)
      let rEqLe := addAnd rImp.circuit rImp.wire rP.wire rImp.lt
        (Nat.lt_of_lt_of_le rP.lt (Nat.le_trans h2 (Nat.le_trans h3 h4)))
      let h5 := rImp.circuit.size_le_of_extends (rImp.circuit.extends_of_logicExtends rEqLe.ext)
      let rRes := addOr rEqLe.circuit rLt.wire rEqLe.wire (Nat.lt_of_lt_of_le rLt.lt (Nat.le_trans h4 h5)) rEqLe.lt
      exact rP.circuit.logicExtends_trans rNu.ext
        (rNu.circuit.logicExtends_trans rLt.ext (rLt.circuit.logicExtends_trans rImp.ext
          (rImp.circuit.logicExtends_trans rEqLe.ext rRes.ext)))
    have hLe : ∀ k n, k ≤ n → (rAux k).circuit.LogicExtends (rAux n).circuit := by
      intro k n hkn
      induction n with
      | zero =>
          have hk0 : k = 0 := by omega
          subst hk0; exact (rAux 0).circuit.logicExtends_refl
      | succ m ih =>
          if hkm : k ≤ m then
            exact (rAux k).circuit.logicExtends_trans (ih hkm) (hStepE m)
          else
            have hke : k = m + 1 := by omega
            subst hke; exact (rAux (m + 1)).circuit.logicExtends_refl
    intro k hk
    exact (rAux k).circuit.extends_trans ((rAux k).circuit.extends_of_logicExtends (hLe k N hk)) hExt
  have hZ : qIff (.fvar (b + rz.wire)) .bot ∈ Γ :=
    mem_addConstFalse (rz.circuit.extends_trans (rz.circuit.extends_of_logicExtends (rAux N).ext) hExt) hDef
  exact
    { wire := fun k => .fvar (b + (rAux k).wire)
      wire_atom := fun _ _ => ⟨rfl, rfl⟩
      base := fun Γ' Δ' hSub =>
        have mT := hSub _ (mem_addConstTrue (hAuxExt 0 (Nat.zero_le N)) hDef)
        (GStarBounded.ax (qIff (.fvar (b + (rAux 0).wire)) .top) mT List.mem_cons_self).mono (by
          have hs := seqSize_le_polyCost Γ' (qIff (.fvar (b + (rAux 0).wire)) .top :: Δ')
          have hE := polyCost_ext (P₁ := 1) (P₂ := 9000) (K := 1) (Q := 7) Γ' Δ' []
            [qIff (.fvar (b + (rAux 0).wire)) .top]
            (by simp) (by simp only [qListSize, qIff, qSize]; omega) (by omega) (by omega)
          simp only [List.nil_append, List.cons_append] at hE
          exact Nat.le_trans hs (Nat.le_trans hE (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by omega)))))
      step := fun k hk Γ' Δ' hSub => by
        have hDef' : ∀ φ ∈ circuitDefList cTot b, φ ∈ Γ' := fun φ hφ => hSub φ (hDef φ hφ)
        have hZ' : qIff (.fvar (b + rz.wire)) .bot ∈ Γ' := hSub _ hZ
        have eK1 : (rAux (k + 1)).circuit.Extends cTot := hAuxExt (k + 1) (Nat.succ_le_of_lt hk)
        dsimp only [rAux, addBvLeAux] at eK1 ⊢
        let rP := addBvLeAux rz.circuit u v rz.wire hu' hv' rz.lt k
        let h1 := rz.circuit.size_le_of_extends (rz.circuit.extends_of_logicExtends rP.ext)
        let uk := padBitW u rz.wire k; let vk := padBitW v rz.wire k
        have huk : uk < rP.circuit.size := by
          dsimp only [uk, padBitW]; split
          · exact Nat.lt_of_lt_of_le (hu' _) h1
          · exact Nat.lt_of_lt_of_le rz.lt h1
        have hvk : vk < rP.circuit.size := by
          dsimp only [vk, padBitW]; split
          · exact Nat.lt_of_lt_of_le (hv' _) h1
          · exact Nat.lt_of_lt_of_le rz.lt h1
        let rNu := addNeg rP.circuit uk huk
        let h2 := rP.circuit.size_le_of_extends (rP.circuit.extends_of_logicExtends rNu.ext)
        let rLt := addAnd rNu.circuit rNu.wire vk rNu.lt (Nat.lt_of_lt_of_le hvk h2)
        let h3 := rNu.circuit.size_le_of_extends (rNu.circuit.extends_of_logicExtends rLt.ext)
        let rImp := addOr rLt.circuit rNu.wire vk (Nat.lt_of_lt_of_le rNu.lt h3)
          (Nat.lt_of_lt_of_le hvk (Nat.le_trans h2 h3))
        let h4 := rLt.circuit.size_le_of_extends (rLt.circuit.extends_of_logicExtends rImp.ext)
        let rEqLe := addAnd rImp.circuit rImp.wire rP.wire rImp.lt
          (Nat.lt_of_lt_of_le rP.lt (Nat.le_trans h2 (Nat.le_trans h3 h4)))
        let h5 := rImp.circuit.size_le_of_extends (rImp.circuit.extends_of_logicExtends rEqLe.ext)
        let rRes := addOr rEqLe.circuit rLt.wire rEqLe.wire
          (Nat.lt_of_lt_of_le rLt.lt (Nat.le_trans h4 h5)) rEqLe.lt
        have eRes : rRes.circuit.Extends cTot := eK1
        have eEqLe : rEqLe.circuit.Extends cTot :=
          rEqLe.circuit.extends_trans (rEqLe.circuit.extends_of_logicExtends rRes.ext) eRes
        have eImp : rImp.circuit.Extends cTot :=
          rImp.circuit.extends_trans (rImp.circuit.extends_of_logicExtends rEqLe.ext) eEqLe
        have eLt : rLt.circuit.Extends cTot :=
          rLt.circuit.extends_trans (rLt.circuit.extends_of_logicExtends rImp.ext) eImp
        have eNu : rNu.circuit.Extends cTot :=
          rNu.circuit.extends_trans (rNu.circuit.extends_of_logicExtends rLt.ext) eLt
        have mNu := mem_addNeg eNu hDef'
        have mLt := mem_addAnd eLt hDef'
        have mImp := mem_addOr eImp hDef'
        have mEqLe := mem_addAnd eEqLe hDef'
        have mRes := mem_addOr eRes hDef'
        let goalF := qIff (.fvar (b + rRes.wire))
          (bvLeStepForm (bitAt (circuitBitVec b u) k) (bitAt (circuitBitVec b v) k) (.fvar (b + rP.wire)))
        let mid1 := qIff (.fvar (b + rRes.wire))
          (bvLeStepForm (.fvar (b + uk)) (.fvar (b + vk)) (.fvar (b + rP.wire)))
        let midLt := qIff (.fvar (b + rLt.wire)) (.and (.neg (.fvar (b + uk))) (.fvar (b + vk)))
        let midEq := qIff (.fvar (b + rEqLe.wire))
          (.and (.or (.neg (.fvar (b + uk))) (.fvar (b + vk))) (.fvar (b + rP.wire)))
        let qPU := qIff (.fvar (b + uk)) (bitAt (circuitBitVec b u) k)
        let qPV := qIff (.fvar (b + vk)) (bitAt (circuitBitVec b v) k)
        have dLt := g0StarBRule (k := 4) ![.fvar (b + uk), .fvar (b + vk), .fvar (b + rNu.wire), .fvar (b + rLt.wire)]
          (fun r => by fin_cases r <;> rfl)
          [BoolForm.iff (.var 2) (.neg (.var 0)), BoolForm.iff (.var 3) (.and (.var 2) (.var 1))]
          (BoolForm.iff (.var 3) (.and (.neg (.var 0)) (.var 1))) Γ' (goalF :: Δ') (by decide)
          (fun g hg => by
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
            rcases hg with rfl | rfl
            · exact mNu
            · exact mLt)
          1 (Nat.le_refl 1) (fun r => by fin_cases r <;> rfl) (by decide) (by decide)
          ⟨(fun g hg => by
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
            rcases hg with rfl | rfl <;> decide), by decide⟩
        have dEq := g0StarBRule (k := 6)
          ![.fvar (b + uk), .fvar (b + vk), .fvar (b + rP.wire),
            .fvar (b + rNu.wire), .fvar (b + rImp.wire), .fvar (b + rEqLe.wire)]
          (fun r => by fin_cases r <;> rfl)
          [BoolForm.iff (.var 3) (.neg (.var 0)),
           BoolForm.iff (.var 4) (.or (.var 3) (.var 1)),
           BoolForm.iff (.var 5) (.and (.var 4) (.var 2))]
          (BoolForm.iff (.var 5) (.and (.or (.neg (.var 0)) (.var 1)) (.var 2)))
          (midLt :: Γ') (goalF :: Δ') (by decide)
          (fun g hg => by
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
            rcases hg with rfl | rfl | rfl
            · exact List.mem_cons_of_mem _ mNu
            · exact List.mem_cons_of_mem _ mImp
            · exact List.mem_cons_of_mem _ mEqLe)
          1 (Nat.le_refl 1) (fun r => by fin_cases r <;> rfl) (by decide) (by decide)
          ⟨(fun g hg => by
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
            rcases hg with rfl | rfl | rfl <;> decide), by decide⟩
        have dMid1 := g0StarBRule (k := 6)
          ![.fvar (b + uk), .fvar (b + vk), .fvar (b + rP.wire),
            .fvar (b + rLt.wire), .fvar (b + rEqLe.wire), .fvar (b + rRes.wire)]
          (fun r => by fin_cases r <;> rfl)
          [BoolForm.iff (.var 3) (.and (.neg (.var 0)) (.var 1)),
           BoolForm.iff (.var 4) (.and (.or (.neg (.var 0)) (.var 1)) (.var 2)),
           BoolForm.iff (.var 5) (.or (.var 3) (.var 4))]
          (BoolForm.iff (.var 5) (bvLeStepBF (.var 0) (.var 1) (.var 2)))
          (midEq :: midLt :: Γ') (goalF :: Δ') (by decide)
          (fun g hg => by
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
            rcases hg with rfl | rfl | rfl
            · exact List.mem_cons_of_mem _ List.mem_cons_self
            · exact List.mem_cons_self
            · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ mRes))
          1 (Nat.le_refl 1) (fun r => by fin_cases r <;> rfl) (by decide) (by decide)
          ⟨(fun g hg => by
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
            rcases hg with rfl | rfl | rfl <;> decide), by decide⟩
        have dPU := g0StarB_padBitW u rz.wire b k (Γ := mid1 :: midEq :: midLt :: Γ') (Δ := goalF :: Δ')
          (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hZ')))
        have dPV := g0StarB_padBitW v rz.wire b k (Γ := qPU :: mid1 :: midEq :: midLt :: Γ') (Δ := goalF :: Δ')
          (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hZ'))))
        have dFin := g0StarBRuleR (k := 6)
          ![.fvar (b + rRes.wire), .fvar (b + uk), .fvar (b + vk), .fvar (b + rP.wire),
            bitAt (circuitBitVec b u) k, bitAt (circuitBitVec b v) k]
          (fun r => by
            fin_cases r <;> (first
              | rfl
              | exact isQFree_bitAt (bitVecAtom_circuitBitVec b u) k
              | exact isQFree_bitAt (bitVecAtom_circuitBitVec b v) k))
          [BoolForm.iff (.var 0) (bvLeStepBF (.var 1) (.var 2) (.var 3)),
           BoolForm.iff (.var 1) (.var 4), BoolForm.iff (.var 2) (.var 5)]
          (BoolForm.iff (.var 0) (bvLeStepBF (.var 4) (.var 5) (.var 3)))
          (qPV :: qPU :: mid1 :: midEq :: midLt :: Γ') Δ' (by decide)
          (fun g hg => by
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
            rcases hg with rfl | rfl | rfl
            · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)
            · exact List.mem_cons_of_mem _ List.mem_cons_self
            · exact List.mem_cons_self)
          1 (Nat.le_refl 1)
          (fun r => by
            fin_cases r <;> (first
              | rfl
              | exact Nat.le_of_eq (qSize_bitAt (bitVecAtom_circuitBitVec b u) k)
              | exact Nat.le_of_eq (qSize_bitAt (bitVecAtom_circuitBitVec b v) k)))
          (by decide) (by decide)
          ⟨(fun g hg => by
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
            rcases hg with rfl | rfl | rfl <;> decide), by decide⟩
        have dAll := g0StarBCut midLt 16 rfl (by dsimp only [midLt]; simp only [qIff, qSize]; omega) dLt
          (g0StarBCut midEq 22 rfl (by dsimp only [midEq]; simp only [qIff, qSize]; omega) dEq
            (g0StarBCut mid1 30 rfl (by dsimp only [mid1]; simp only [qIff, bvLeStepForm, qSize]; omega) dMid1
              (g0StarBCut qPU 7 (isQFree_qIff rfl (isQFree_bitAt (bitVecAtom_circuitBitVec b u) k))
                (by dsimp only [qPU]; simp only [qIff, qSize, qSize_bitAt (bitVecAtom_circuitBitVec b u) k]; omega) dPU
                (g0StarBCut qPV 7 (isQFree_qIff rfl (isQFree_bitAt (bitVecAtom_circuitBitVec b v) k))
                  (by
                    dsimp only [qPV]
                    simp only [qIff, qSize, qSize_bitAt (bitVecAtom_circuitBitVec b v) k]; omega) dPV
                  dFin))))
        exact (dAll.dropRPoly (Rsz := 30) (by
          dsimp only [goalF]
          simp only [qIff, bvLeStepForm, qSize, qSize_bitAt (bitVecAtom_circuitBitVec b u) k,
            qSize_bitAt (bitVecAtom_circuitBitVec b v) k]; omega)).mono (polyCost_mono (by omega) Γ' Δ') }

/-- The final wire of `leChain_addBvLeFlex` equals `.fvar (b + (addBvLeFlex c u v hu hv).wire)`. -/
@[simp] theorem leChain_addBvLeFlex_wire_top {W₁ W₂ : Nat} {c cTot : QCircuit}
    (u : Fin W₁ → Nat) (v : Fin W₂ → Nat) (hu : ∀ j, u j < c.size) (hv : ∀ j, v j < c.size)
    (hExt : (addBvLeFlex c u v hu hv).circuit.Extends cTot)
    (b : Nat) (Γ : List QForm) (hDef : ∀ φ ∈ circuitDefList cTot b, φ ∈ Γ) :
    (leChain_addBvLeFlex u v hu hv hExt b Γ hDef).wire (Nat.max W₁ W₂) =
      .fvar (b + (addBvLeFlex c u v hu hv).wire) := rfl

/-- Constructive case-split combinator in `G_r^*`: from `A :: Γ ⊢ Δ` and `¬A :: Γ ⊢ Δ` (with
`IsSigmaQ r (¬A)`), derive `Γ ⊢ Δ` via `negR` + `cut`. -/
def gStarB_caseSplit {r : Nat} {Γ Δ : List QForm} (A : QForm) {P₁ P₂ : Nat} (ASz : Nat)
    (hSigNeg : IsSigmaQ r (.neg A) = true) (hSz : qSize A ≤ ASz)
    (d₁ : GStarBounded r (A :: Γ) Δ (polyCost P₁ (A :: Γ) Δ))
    (d₂ : GStarBounded r (.neg A :: Γ) Δ (polyCost P₂ (.neg A :: Γ) Δ)) :
    GStarBounded r Γ Δ (polyCost (P₁ + P₂ + ASz + 10) Γ Δ) := by
  let dNegR : GStarBounded r Γ (.neg A :: Δ) (seqSize Γ (.neg A :: Δ) + polyCost P₁ (A :: Γ) Δ) :=
    ⟨.negR A d₁.proof, by
      have h1 := d₁.size_le
      simp only [gStarSize]; omega⟩
  refine (GStarBounded.cut (.neg A) hSigNeg dNegR d₂).mono ?_
  let P := P₁ + P₂ + ASz + 10
  let M1 := (Γ.length + Δ.length + P + 20) ^ 2
  let M2 := seqSize Γ Δ + P + 20
  have hM1 : 1 ≤ M1 := by
    have h : 1 ≤ Γ.length + Δ.length + P + 20 := by omega
    simpa only [M1, Nat.pow_two] using Nat.mul_le_mul h h
  have hSeq : seqSize Γ Δ + seqSize Γ (.neg A :: Δ) ≤ 3 * M1 * M2 := by
    have h0 : seqSize Γ Δ + seqSize Γ (.neg A :: Δ) ≤ 3 * M2 := by
      dsimp only [M2, P]; simp only [seqSize, qListSize, qSize]; omega
    exact Nat.le_trans h0 (by
      have := Nat.mul_le_mul_right M2 (Nat.le_mul_of_pos_right 3 hM1)
      simpa only [Nat.mul_assoc] using this)
  have h1 : polyCost P₁ (A :: Γ) Δ ≤ P₁ * M1 * M2 := by
    simpa only [List.nil_append, List.cons_append] using
      polyCost_ext (P₁ := P₁) (P₂ := P) (K := 1) (Q := ASz) Γ Δ [A] []
        (by simp) (by simp only [qListSize]; omega) (by dsimp only [P]; omega) (by dsimp only [P]; omega)
  have h2 : polyCost P₂ (.neg A :: Γ) Δ ≤ P₂ * M1 * M2 := by
    simpa only [List.nil_append, List.cons_append] using
      polyCost_ext (P₁ := P₂) (P₂ := P) (K := 1) (Q := ASz + 1) Γ Δ [.neg A] []
        (by simp) (by simp only [qListSize, qSize]; omega) (by dsimp only [P]; omega) (by dsimp only [P]; omega)
  have hAdd : 3 * M1 * M2 + P₁ * M1 * M2 + P₂ * M1 * M2 ≤ P * M1 * M2 := by
    rw [← Nat.add_mul, ← Nat.add_mul, ← Nat.add_mul, ← Nat.add_mul]
    exact Nat.mul_le_mul_right M2 (Nat.mul_le_mul_right M1 (by dsimp only [P]; omega))
  dsimp only [polyCost]
  change seqSize Γ Δ + (seqSize Γ (.neg A :: Δ) + polyCost P₁ (A :: Γ) Δ) +
    polyCost P₂ (.neg A :: Γ) Δ ≤ P * M1 * M2
  rw [← Nat.add_assoc (seqSize Γ Δ)]
  exact Nat.le_trans (Nat.add_le_add (Nat.add_le_add hSeq h1) h2) hAdd

/-- Quantifier-free `G_0^*` specialization of `gStarB_caseSplit`. -/
def g0StarB_caseSplit {Γ Δ : List QForm} (A : QForm) {P₁ P₂ : Nat} (ASz : Nat)
    (hQF : IsQFree A = true) (hSz : qSize A ≤ ASz)
    (d₁ : GStarBounded 0 (A :: Γ) Δ (polyCost P₁ (A :: Γ) Δ))
    (d₂ : GStarBounded 0 (.neg A :: Γ) Δ (polyCost P₂ (.neg A :: Γ) Δ)) :
    GStarBounded 0 Γ Δ (polyCost (P₁ + P₂ + ASz + 10) Γ Δ) :=
  gStarB_caseSplit A ASz
    (isSigmaQ_of_isQFree 0 (by
      simp only [IsQFree, noQuant, lcQ, Bool.and_eq_true] at hQF ⊢
      exact hQF))
    hSz d₁ d₂

/-- Mixed-width congruence for `addBvLeFlex`: if `u₁ = u₂` and `v₁ = v₂`, then
`addBvLeFlex u₁ v₁ ↔ addBvLeFlex u₂ v₂` in `G_0^*`. -/
def g0StarB_addBvLeFlex_congr {W₁ W₂ W₃ W₄ : Nat} {c₁ c₂ cTot₁ cTot₂ : QCircuit}
    {u₁ : Fin W₁ → Nat} {v₁ : Fin W₂ → Nat} {u₂ : Fin W₃ → Nat} {v₂ : Fin W₄ → Nat}
    {hu₁ : ∀ j, u₁ j < c₁.size} {hv₁ : ∀ j, v₁ j < c₁.size}
    {hu₂ : ∀ j, u₂ j < c₂.size} {hv₂ : ∀ j, v₂ j < c₂.size}
    (hExt₁ : (addBvLeFlex c₁ u₁ v₁ hu₁ hv₁).circuit.Extends cTot₁)
    (hExt₂ : (addBvLeFlex c₂ u₂ v₂ hu₂ hv₂).circuit.Extends cTot₂)
    {b₁ b₂ : Nat} {Γ Δ : List QForm}
    (hDef₁ : ∀ φ ∈ circuitDefList cTot₁ b₁, φ ∈ Γ) (hDef₂ : ∀ φ ∈ circuitDefList cTot₂ b₂, φ ∈ Γ)
    (hU : ∀ k < Nat.max W₁ W₃, bvBitEq (circuitBitVec b₁ u₁) (circuitBitVec b₂ u₂) k ∈ Γ)
    (hV : ∀ k < Nat.max W₂ W₄, bvBitEq (circuitBitVec b₁ v₁) (circuitBitVec b₂ v₂) k ∈ Γ) :
    GStarBounded 0 Γ
      (qIff (.fvar (b₁ + (addBvLeFlex c₁ u₁ v₁ hu₁ hv₁).wire))
        (.fvar (b₂ + (addBvLeFlex c₂ u₂ v₂ hu₂ hv₂).wire)) :: Δ)
      (polyCost ((W₁ + W₂ + W₃ + W₄ + 1) * 32000 + 32000) Γ Δ) := by
  let U₁ := circuitBitVec b₁ u₁; let V₁ := circuitBitVec b₁ v₁
  let U₂ := circuitBitVec b₂ u₂; let V₂ := circuitBitVec b₂ v₂
  have hU₁ := bitVecAtom_circuitBitVec b₁ u₁; have hV₁ := bitVecAtom_circuitBitVec b₁ v₁
  have hU₂ := bitVecAtom_circuitBitVec b₂ u₂; have hV₂ := bitVecAtom_circuitBitVec b₂ v₂
  let M := Nat.max (Nat.max W₁ W₂) (Nat.max W₃ W₄)
  let ΓU := accumList (bvBitEq U₁ U₂) M ++ Γ
  let ΓUV := accumList (bvBitEq V₁ V₂) M ++ ΓU
  let ch₁ := (leChain_addBvLeFlex u₁ v₁ hu₁ hv₁ hExt₁ b₁ ΓUV
    (fun φ hφ => List.mem_append_right _ (List.mem_append_right _ (hDef₁ φ hφ)))).extend
    (Nat.le_refl _) M (Nat.le_max_left _ _)
  let ch₂ := (leChain_addBvLeFlex u₂ v₂ hu₂ hv₂ hExt₂ b₂ ΓUV
    (fun φ hφ => List.mem_append_right _ (List.mem_append_right _ (hDef₂ φ hφ)))).extend
    (Nat.le_refl _) M (Nat.le_max_right _ _)
  have hw1 : ch₁.wire M = .fvar (b₁ + (addBvLeFlex c₁ u₁ v₁ hu₁ hv₁).wire) := by
    have hm : ∀ a d : Nat, Nat.min (Nat.max a d) a = a := fun a d => by
      simp only [Nat.min_def, Nat.max_def]; split <;> split <;> omega
    dsimp only [ch₁, LeChain.extend, M]
    rw [hm]; rfl
  have hw2 : ch₂.wire M = .fvar (b₂ + (addBvLeFlex c₂ u₂ v₂ hu₂ hv₂).wire) := by
    have hm : ∀ a d : Nat, Nat.min (Nat.max a d) d = d := fun a d => by
      simp only [Nat.min_def, Nat.max_def]
      split
      · split <;> omega
      · rfl
    dsimp only [ch₂, LeChain.extend, M]
    rw [hm]; rfl
  let goal := qIff (.fvar (b₁ + (addBvLeFlex c₁ u₁ v₁ hu₁ hv₁).wire))
    (.fvar (b₂ + (addBvLeFlex c₂ u₂ v₂ hu₂ hv₂).wire))
  have hMax9 : Nat.max 9000 1400 = 9000 := by decide
  let dCore : GStarBounded 0 ΓUV (goal :: Δ)
      (polyCost ((M + 1) * 25010 + 25010) ΓU (goal :: Δ)) :=
    (((g0StarB_leCongr hU₁ hV₁ hU₂ hV₂ ch₁ ch₂
      (fun k hk => List.mem_append_right _ (List.mem_append_left _ (mem_accumList_of_lt _ hk)))
      (fun k hk => List.mem_append_left _ (mem_accumList_of_lt _ hk))).castR
      (by rw [hw1, hw2])).mono (polyCost_mono_consR _ _ _ _)).dropAppendLPoly
        (K := M) (Q := M * 7)
        (Nat.le_of_eq (accumList_length _ M))
        (qListSize_accumList_le _ 7 M (fun k _ => Nat.le_of_eq (qSize_bvBitEq hV₁ hV₂ k)))
      |>.mono (polyCost_mono (by rw [hMax9]; omega) ΓU _)
  let dV : GStarBounded 0 ΓU (goal :: Δ)
      (polyCost ((M + 1) * 26500 + 26500) Γ (goal :: Δ)) :=
    ((g0StarBAccumCuts (bvBitEq V₁ V₂) (isQFree_bvBitEq hV₁ hV₂) 1400 7 _ M
      (fun k _ => Nat.le_of_eq (qSize_bvBitEq hV₁ hV₂ k))
      (fun k _ => g0StarB_bvBitEq_any hV₁ hV₂ _ _
        (fun j hj => List.mem_append_right _ (List.mem_append_right _ (hV j hj))) k)
      dCore).mono (polyCost_add_self _ _)).dropAppendLPoly
        (K := M) (Q := M * 7)
        (Nat.le_of_eq (accumList_length _ M))
        (qListSize_accumList_le _ 7 M (fun k _ => Nat.le_of_eq (qSize_bvBitEq hU₁ hU₂ k)))
      |>.mono (polyCost_mono (by omega) Γ _)
  let dU := ((g0StarBAccumCuts (bvBitEq U₁ U₂) (isQFree_bvBitEq hU₁ hU₂) 1400 7 _ M
    (fun k _ => Nat.le_of_eq (qSize_bvBitEq hU₁ hU₂ k))
    (fun k _ => g0StarB_bvBitEq_any hU₁ hU₂ _ _
      (fun j hj => List.mem_append_right _ (hU j hj)) k)
    dV).mono (polyCost_add_self _ _)).dropRPoly (Rsz := 7)
      (by dsimp only [goal]; simp only [qIff, qSize]; omega)
  exact dU.mono (polyCost_mono (by
    have hM : M ≤ W₁ + W₂ + W₃ + W₄ := by
      dsimp only [M]
      exact Nat.max_le.mpr
        ⟨Nat.max_le.mpr ⟨by omega, by omega⟩, Nat.max_le.mpr ⟨by omega, by omega⟩⟩
    omega) Γ Δ)

/-- Internal wire specification for `addBvIteAux`: each wire `j : Fin W` satisfies
`fvar (b + wires j) ↔ qIte (fvar (b + cond)) (bitAt t j) (bitAt e j)` in `O(1)` (`polyCost 8500`). -/
def g0StarB_addBvIteAux_wire : ∀ (W : Nat) {W₁ W₂ : Nat} {c cTot : QCircuit}
    (cond : Nat) (t : Fin W₁ → Nat) (e : Fin W₂ → Nat) (zWire : Nat)
    (hc : cond < c.size) (ht : ∀ j, t j < c.size) (he : ∀ j, e j < c.size) (hz : zWire < c.size),
    (addBvIteAux c cond t e zWire hc ht he hz W).circuit.Extends cTot →
    ∀ {b : Nat} {Γ Δ : List QForm},
      (∀ φ ∈ circuitDefList cTot b, φ ∈ Γ) →
      qIff (.fvar (b + zWire)) .bot ∈ Γ →
      ∀ j : Fin W,
        GStarBounded 0 Γ
          (qIff (.fvar (b + (addBvIteAux c cond t e zWire hc ht he hz W).wires j))
            (qIte (.fvar (b + cond))
              (bitAt (circuitBitVec b t) j.val) (bitAt (circuitBitVec b e) j.val)) :: Δ)
          (polyCost 8500 Γ Δ)
  | 0, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, j => Fin.elim0 j
  | k + 1, _, _, c, cTot, cond, t, e, zWire, hc, ht, he, hz, hExt, b, Γ, Δ, hDef, hZ, j => by
      dsimp only [addBvIteAux] at hExt ⊢
      let rPrev := addBvIteAux c cond t e zWire hc ht he hz k
      let h1 := c.size_le_of_extends (c.extends_of_logicExtends rPrev.ext)
      let tk := padBitW t zWire k; let ek := padBitW e zWire k
      have htk : tk < rPrev.circuit.size := Nat.lt_of_lt_of_le (padBitW_lt ht hz k) h1
      have hek : ek < rPrev.circuit.size := Nat.lt_of_lt_of_le (padBitW_lt he hz k) h1
      let rBit := addIte rPrev.circuit cond tk ek (Nat.lt_of_lt_of_le hc h1) htk hek
      have eBit : rBit.circuit.Extends cTot := hExt
      have ePrev : rPrev.circuit.Extends cTot :=
        rPrev.circuit.extends_trans (rPrev.circuit.extends_of_logicExtends rBit.ext) eBit
      if hjk : j.val < k then
        exact (g0StarB_addBvIteAux_wire k cond t e zWire hc ht he hz ePrev hDef hZ ⟨j.val, hjk⟩).castR
          (by simp only [hjk, ↓reduceDIte])
      else
        have hjeq : j.val = k := by omega
        let goalF := qIff (.fvar (b + rBit.wire))
          (qIte (.fvar (b + cond)) (bitAt (circuitBitVec b t) k) (bitAt (circuitBitVec b e) k))
        let qI := qIff (.fvar (b + rBit.wire)) (qIte (.fvar (b + cond)) (.fvar (b + tk)) (.fvar (b + ek)))
        let qPT := qIff (.fvar (b + tk)) (bitAt (circuitBitVec b t) k)
        let qPE := qIff (.fvar (b + ek)) (bitAt (circuitBitVec b e) k)
        have dI := g0StarB_addIte (c := rPrev.circuit) (cond := cond) (t := tk) (e := ek)
          (hc := Nat.lt_of_lt_of_le hc h1) (ht := htk) (he := hek) eBit (Δ := goalF :: Δ) hDef
        have dPT := g0StarB_padBitW t zWire b k (Γ := qI :: Γ) (Δ := goalF :: Δ)
          (List.mem_cons_of_mem _ hZ)
        have dPE := g0StarB_padBitW e zWire b k (Γ := qPT :: qI :: Γ) (Δ := goalF :: Δ)
          (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hZ))
        have dFin := g0StarBRuleR (k := 6)
          ![.fvar (b + rBit.wire), .fvar (b + cond), .fvar (b + tk), .fvar (b + ek),
            bitAt (circuitBitVec b t) k, bitAt (circuitBitVec b e) k]
          (fun r => by
            fin_cases r <;> (first
              | rfl
              | exact isQFree_bitAt (bitVecAtom_circuitBitVec b t) k
              | exact isQFree_bitAt (bitVecAtom_circuitBitVec b e) k))
          [BoolForm.iff (.var 0) (qIteBF (.var 1) (.var 2) (.var 3)),
           BoolForm.iff (.var 2) (.var 4), BoolForm.iff (.var 3) (.var 5)]
          (BoolForm.iff (.var 0) (qIteBF (.var 1) (.var 4) (.var 5)))
          (qPE :: qPT :: qI :: Γ) Δ (by decide)
          (fun g hg => by
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
            rcases hg with rfl | rfl | rfl
            · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)
            · exact List.mem_cons_of_mem _ List.mem_cons_self
            · exact List.mem_cons_self)
          1 (Nat.le_refl 1)
          (fun r => by
            fin_cases r <;> (first
              | rfl
              | exact Nat.le_of_eq (qSize_bitAt (bitVecAtom_circuitBitVec b t) k)
              | exact Nat.le_of_eq (qSize_bitAt (bitVecAtom_circuitBitVec b e) k)))
          (by decide) (by decide)
          ⟨(fun g hg => by
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
            rcases hg with rfl | rfl | rfl <;> decide), by decide⟩
        have dAll := g0StarBCut qI 25 rfl (by dsimp only [qI]; simp only [qIff, qIte, qSize]; omega) dI
          (g0StarBCut qPT 7 (isQFree_qIff rfl (isQFree_bitAt (bitVecAtom_circuitBitVec b t) k))
            (by dsimp only [qPT]; simp only [qIff, qSize, qSize_bitAt (bitVecAtom_circuitBitVec b t) k]; omega) dPT
            (g0StarBCut qPE 7 (isQFree_qIff rfl (isQFree_bitAt (bitVecAtom_circuitBitVec b e) k))
              (by dsimp only [qPE]; simp only [qIff, qSize, qSize_bitAt (bitVecAtom_circuitBitVec b e) k]; omega) dPE
              dFin))
        exact ((dAll.dropRPoly (Rsz := 25) (by
          dsimp only [goalF]
          simp only [qIff, qIte, qSize, qSize_bitAt (bitVecAtom_circuitBitVec b t) k,
            qSize_bitAt (bitVecAtom_circuitBitVec b e) k]; omega)).mono
          (polyCost_mono (P₂ := 8500) (by omega) Γ Δ)).castR (by
          cases j with
          | mk jv hjlt =>
              have hjv : jv = k := by omega
              subst hjv
              dsimp only [goalF]
              simp only [Nat.lt_irrefl, ↓reduceDIte]
              rfl)

/-- Pointwise wire specification of `addBvIte` for `j : Fin W` in `G_0^*`. -/
def g0StarB_addBvIte_wire {W W₁ W₂ : Nat} {c cTot : QCircuit}
    {cond : Nat} {t : Fin W₁ → Nat} {e : Fin W₂ → Nat}
    {hc : cond < c.size} {ht : ∀ j, t j < c.size} {he : ∀ j, e j < c.size}
    (hExt : (addBvIte c W cond t e hc ht he).circuit.Extends cTot)
    {b : Nat} {Γ Δ : List QForm} (hDef : ∀ φ ∈ circuitDefList cTot b, φ ∈ Γ) (j : Fin W) :
    GStarBounded 0 Γ
      (qIff (.fvar (b + (addBvIte c W cond t e hc ht he).wires j))
        (qIte (.fvar (b + cond))
          (bitAt (circuitBitVec b t) j.val) (bitAt (circuitBitVec b e) j.val)) :: Δ)
      (polyCost 8500 Γ Δ) := by
  dsimp only [addBvIte] at hExt ⊢
  let rz := addConstFalse c
  let hz := c.size_le_of_extends (c.extends_of_logicExtends rz.ext)
  let rVec := addBvIteAux rz.circuit cond t e rz.wire (Nat.lt_of_lt_of_le hc hz)
    (fun i => Nat.lt_of_lt_of_le (ht i) hz) (fun i => Nat.lt_of_lt_of_le (he i) hz) rz.lt W
  have hZ : qIff (.fvar (b + rz.wire)) .bot ∈ Γ :=
    mem_addConstFalse (rz.circuit.extends_trans (rz.circuit.extends_of_logicExtends rVec.ext) hExt) hDef
  exact g0StarB_addBvIteAux_wire W cond t e rz.wire (Nat.lt_of_lt_of_le hc hz)
    (fun i => Nat.lt_of_lt_of_le (ht i) hz) (fun i => Nat.lt_of_lt_of_le (he i) hz)
    rz.lt hExt hDef hZ j

/-- Uniform `bitAt` specification of `addBvIte` for ALL bit indices `k : Nat` whenever both
branches fit in width `W` (`W₁ ≤ W` and `W₂ ≤ W`). -/
def g0StarB_addBvIte_bit {W W₁ W₂ : Nat} {c cTot : QCircuit}
    {cond : Nat} {t : Fin W₁ → Nat} {e : Fin W₂ → Nat}
    {hc : cond < c.size} {ht : ∀ j, t j < c.size} {he : ∀ j, e j < c.size}
    (hW₁ : W₁ ≤ W) (hW₂ : W₂ ≤ W)
    (hExt : (addBvIte c W cond t e hc ht he).circuit.Extends cTot)
    {b : Nat} {Γ Δ : List QForm} (hDef : ∀ φ ∈ circuitDefList cTot b, φ ∈ Γ) (k : Nat) :
    GStarBounded 0 Γ
      (qIff (bitAt (circuitBitVec b (addBvIte c W cond t e hc ht he).wires) k)
        (qIte (.fvar (b + cond))
          (bitAt (circuitBitVec b t) k) (bitAt (circuitBitVec b e) k)) :: Δ)
      (polyCost 8500 Γ Δ) :=
  if hk : k < W then
    (g0StarB_addBvIte_wire hExt hDef ⟨k, hk⟩).castR (by
      simp only [bitAt, circuitBitVec, hk, ↓reduceDIte])
  else by
    have hk1 : ¬(k < W₁) := by omega
    have hk2 : ¬(k < W₂) := by omega
    exact ((g0StarBRule (k := 1) ![.fvar (b + cond)] (fun r => by fin_cases r; rfl)
      [] (BoolForm.iff .bot (qIteBF (.var 0) .bot .bot)) Γ Δ (by decide) (fun _ h => nomatch h)
      1 (Nat.le_refl 1) (fun r => by fin_cases r; rfl) (by decide) (by decide)
      ⟨(fun _ h => nomatch h), by decide⟩).castR (by
        simp only [BoolForm.inst, inst_qIteBF, bitAt, hk, hk1, hk2, ↓reduceDIte]; rfl)).mono
      (polyCost_mono (P₂ := 8500) (by omega) Γ Δ)

/-- `true`-branch evaluation of `addBvIte`: from `.fvar (b + cond) ∈ Γ` and `W₁ ≤ W`, expose
`bvEqList (addBvIte ...).wires t ++ Γ` in `G_0^*` (continuation style). -/
def g0StarB_addBvIte_true {W W₁ W₂ : Nat} {c cTot : QCircuit}
    {cond : Nat} {t : Fin W₁ → Nat} {e : Fin W₂ → Nat}
    {hc : cond < c.size} {ht : ∀ j, t j < c.size} {he : ∀ j, e j < c.size}
    (hW₁ : W₁ ≤ W) (hExt : (addBvIte c W cond t e hc ht he).circuit.Extends cTot)
    {b : Nat} {Γ Δ : List QForm} (BCont : Nat)
    (hDef : ∀ φ ∈ circuitDefList cTot b, φ ∈ Γ) (hCond : .fvar (b + cond) ∈ Γ)
    (dCont : GStarBounded 0
      (bvEqList (circuitBitVec b (addBvIte c W cond t e hc ht he).wires) (circuitBitVec b t) ++ Γ)
      Δ BCont) :
    GStarBounded 0 Γ Δ (BCont + polyCost ((W + 1) * 10500 + 10500) Γ Δ) := by
  let outV := circuitBitVec b (addBvIte c W cond t e hc ht he).wires
  let tV := circuitBitVec b t; let eV := circuitBitVec b e
  have hOut := bitVecAtom_circuitBitVec b (addBvIte c W cond t e hc ht he).wires
  have hT := bitVecAtom_circuitBitVec b t; have hE := bitVecAtom_circuitBitVec b e
  have hMaxW : Nat.max W W₁ = W := Nat.max_eq_left hW₁
  exact (g0StarBAccumCuts (bvBitEq outV tV) (isQFree_bvBitEq hOut hT) 10400 7 BCont (Nat.max W W₁)
    (fun k _ => Nat.le_of_eq (qSize_bvBitEq hOut hT k))
    (fun k hk => by
      have hkW : k < W := by omega
      let Γk := accumList (bvBitEq outV tV) k ++ Γ
      let qS := qIff (.fvar (b + (addBvIte c W cond t e hc ht he).wires ⟨k, hkW⟩))
        (qIte (.fvar (b + cond)) (bitAt tV k) (bitAt eV k))
      have dW := g0StarB_addBvIte_wire hExt (Γ := Γk) (Δ := bvBitEq outV tV k :: Δ)
        (fun φ hφ => List.mem_append_right _ (hDef φ hφ)) ⟨k, hkW⟩
      have dStep := g0StarBRuleR (k := 4)
        ![.fvar (b + (addBvIte c W cond t e hc ht he).wires ⟨k, hkW⟩),
          .fvar (b + cond), bitAt tV k, bitAt eV k]
        (fun r => by fin_cases r <;> (first | rfl | exact isQFree_bitAt hT k | exact isQFree_bitAt hE k))
        [BoolForm.iff (.var 0) (qIteBF (.var 1) (.var 2) (.var 3)), .var 1]
        (BoolForm.iff (.var 0) (.var 2)) (qS :: Γk) Δ (by decide)
        (fun g hg => by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
          rcases hg with rfl | rfl
          · exact List.mem_cons_self
          · exact List.mem_cons_of_mem _ (List.mem_append_right _ hCond))
        1 (Nat.le_refl 1)
        (fun r => by
          fin_cases r <;> (first | rfl | exact Nat.le_of_eq (qSize_bitAt hT k) | exact Nat.le_of_eq (qSize_bitAt hE k)))
        (by decide) (by decide)
        ⟨(fun g hg => by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
          rcases hg with rfl | rfl <;> decide), by decide⟩
      exact ((g0StarBCut qS 25
        (isQFree_qIff rfl (isQFree_qIte rfl (isQFree_bitAt hT k) (isQFree_bitAt hE k)))
        (by dsimp only [qS, tV, eV]; simp only [qIff, qIte, qSize, qSize_bitAt hT k, qSize_bitAt hE k]; omega)
        dW (dStep.castRPoly (by
          simp only [BoolForm.inst, bvBitEq, outV, bitAt, circuitBitVec, hkW, ↓reduceDIte]; rfl))).dropRPoly
          (Rsz := 7) (Nat.le_of_eq (qSize_bvBitEq hOut hT k))).mono
        (polyCost_mono (P₂ := 10400) (by omega) Γk Δ))
    dCont).mono (by apply Nat.add_le_add_left; rw [hMaxW]; exact polyCost_mono (by omega) Γ Δ)

/-- `false`-branch evaluation of `addBvIte`: from `.neg (.fvar (b + cond)) ∈ Γ` and `W₂ ≤ W`, expose
`bvEqList (addBvIte ...).wires e ++ Γ` in `G_0^*` (continuation style). -/
def g0StarB_addBvIte_false {W W₁ W₂ : Nat} {c cTot : QCircuit}
    {cond : Nat} {t : Fin W₁ → Nat} {e : Fin W₂ → Nat}
    {hc : cond < c.size} {ht : ∀ j, t j < c.size} {he : ∀ j, e j < c.size}
    (hW₂ : W₂ ≤ W) (hExt : (addBvIte c W cond t e hc ht he).circuit.Extends cTot)
    {b : Nat} {Γ Δ : List QForm} (BCont : Nat)
    (hDef : ∀ φ ∈ circuitDefList cTot b, φ ∈ Γ) (hNotCond : .neg (.fvar (b + cond)) ∈ Γ)
    (dCont : GStarBounded 0
      (bvEqList (circuitBitVec b (addBvIte c W cond t e hc ht he).wires) (circuitBitVec b e) ++ Γ)
      Δ BCont) :
    GStarBounded 0 Γ Δ (BCont + polyCost ((W + 1) * 10500 + 10500) Γ Δ) := by
  let outV := circuitBitVec b (addBvIte c W cond t e hc ht he).wires
  let tV := circuitBitVec b t; let eV := circuitBitVec b e
  have hOut := bitVecAtom_circuitBitVec b (addBvIte c W cond t e hc ht he).wires
  have hT := bitVecAtom_circuitBitVec b t; have hE := bitVecAtom_circuitBitVec b e
  have hMaxW : Nat.max W W₂ = W := Nat.max_eq_left hW₂
  exact (g0StarBAccumCuts (bvBitEq outV eV) (isQFree_bvBitEq hOut hE) 10400 7 BCont (Nat.max W W₂)
    (fun k _ => Nat.le_of_eq (qSize_bvBitEq hOut hE k))
    (fun k hk => by
      have hkW : k < W := by omega
      let Γk := accumList (bvBitEq outV eV) k ++ Γ
      let qS := qIff (.fvar (b + (addBvIte c W cond t e hc ht he).wires ⟨k, hkW⟩))
        (qIte (.fvar (b + cond)) (bitAt tV k) (bitAt eV k))
      have dW := g0StarB_addBvIte_wire hExt (Γ := Γk) (Δ := bvBitEq outV eV k :: Δ)
        (fun φ hφ => List.mem_append_right _ (hDef φ hφ)) ⟨k, hkW⟩
      have dStep := g0StarBRuleR (k := 4)
        ![.fvar (b + (addBvIte c W cond t e hc ht he).wires ⟨k, hkW⟩),
          .fvar (b + cond), bitAt tV k, bitAt eV k]
        (fun r => by fin_cases r <;> (first | rfl | exact isQFree_bitAt hT k | exact isQFree_bitAt hE k))
        [BoolForm.iff (.var 0) (qIteBF (.var 1) (.var 2) (.var 3)), .neg (.var 1)]
        (BoolForm.iff (.var 0) (.var 3)) (qS :: Γk) Δ (by decide)
        (fun g hg => by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
          rcases hg with rfl | rfl
          · exact List.mem_cons_self
          · exact List.mem_cons_of_mem _ (List.mem_append_right _ hNotCond))
        1 (Nat.le_refl 1)
        (fun r => by
          fin_cases r <;> (first | rfl | exact Nat.le_of_eq (qSize_bitAt hT k) | exact Nat.le_of_eq (qSize_bitAt hE k)))
        (by decide) (by decide)
        ⟨(fun g hg => by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
          rcases hg with rfl | rfl <;> decide), by decide⟩
      exact ((g0StarBCut qS 25
        (isQFree_qIff rfl (isQFree_qIte rfl (isQFree_bitAt hT k) (isQFree_bitAt hE k)))
        (by dsimp only [qS, tV, eV]; simp only [qIff, qIte, qSize, qSize_bitAt hT k, qSize_bitAt hE k]; omega)
        dW (dStep.castRPoly (by
          simp only [BoolForm.inst, bvBitEq, outV, bitAt, circuitBitVec, hkW, ↓reduceDIte]; rfl))).dropRPoly
          (Rsz := 7) (Nat.le_of_eq (qSize_bvBitEq hOut hE k))).mono
        (polyCost_mono (P₂ := 10400) (by omega) Γk Δ))
    dCont).mono (by apply Nat.add_le_add_left; rw [hMaxW]; exact polyCost_mono (by omega) Γ Δ)

/-- Mixed-width congruence for `addBvIte` when both branches fit in their respective output widths:
from `cond₁ ↔ cond₂`, `t₁ = t₂`, and `e₁ = e₂`, expose `bvEqList out₁ out₂ ++ Γ` (continuation style). -/
def g0StarB_addBvIte_congr {Wa W₁a W₂a Wb W₁b W₂b : Nat} {ca cb cTa cTb : QCircuit}
    {conda condb : Nat} {ta : Fin W₁a → Nat} {ea : Fin W₂a → Nat}
    {tb : Fin W₁b → Nat} {eb : Fin W₂b → Nat}
    {hca : conda < ca.size} {hta : ∀ j, ta j < ca.size} {hea : ∀ j, ea j < ca.size}
    {hcb : condb < cb.size} {htb : ∀ j, tb j < cb.size} {heb : ∀ j, eb j < cb.size}
    (hW₁a : W₁a ≤ Wa) (hW₂a : W₂a ≤ Wa) (hW₁b : W₁b ≤ Wb) (hW₂b : W₂b ≤ Wb)
    (hEa : (addBvIte ca Wa conda ta ea hca hta hea).circuit.Extends cTa)
    (hEb : (addBvIte cb Wb condb tb eb hcb htb heb).circuit.Extends cTb)
    {ba bb : Nat} {Γ Δ : List QForm} (BCont : Nat)
    (hDa : ∀ φ ∈ circuitDefList cTa ba, φ ∈ Γ) (hDb : ∀ φ ∈ circuitDefList cTb bb, φ ∈ Γ)
    (hCond : qIff (.fvar (ba + conda)) (.fvar (bb + condb)) ∈ Γ)
    (hT : ∀ k < Nat.max W₁a W₁b, bvBitEq (circuitBitVec ba ta) (circuitBitVec bb tb) k ∈ Γ)
    (hE : ∀ k < Nat.max W₂a W₂b, bvBitEq (circuitBitVec ba ea) (circuitBitVec bb eb) k ∈ Γ)
    (dCont : GStarBounded 0
      (bvEqList (circuitBitVec ba (addBvIte ca Wa conda ta ea hca hta hea).wires)
        (circuitBitVec bb (addBvIte cb Wb condb tb eb hcb htb heb).wires) ++ Γ) Δ BCont) :
    GStarBounded 0 Γ Δ (BCont + polyCost ((Nat.max Wa Wb + 1) * 26200 + 26200) Γ Δ) := by
  let outA := circuitBitVec ba (addBvIte ca Wa conda ta ea hca hta hea).wires
  let outB := circuitBitVec bb (addBvIte cb Wb condb tb eb hcb htb heb).wires
  let tA := circuitBitVec ba ta; let eA := circuitBitVec ba ea
  let tB := circuitBitVec bb tb; let eB := circuitBitVec bb eb
  have hOutA := bitVecAtom_circuitBitVec ba (addBvIte ca Wa conda ta ea hca hta hea).wires
  have hOutB := bitVecAtom_circuitBitVec bb (addBvIte cb Wb condb tb eb hcb htb heb).wires
  have hTA := bitVecAtom_circuitBitVec ba ta; have hEA := bitVecAtom_circuitBitVec ba ea
  have hTB := bitVecAtom_circuitBitVec bb tb; have hEB := bitVecAtom_circuitBitVec bb eb
  exact (g0StarBAccumCuts (bvBitEq outA outB) (isQFree_bvBitEq hOutA hOutB) 26000 7 BCont
    (Nat.max Wa Wb) (fun k _ => Nat.le_of_eq (qSize_bvBitEq hOutA hOutB k))
    (fun k _ => by
      let Γk := accumList (bvBitEq outA outB) k ++ Γ
      let goal := bvBitEq outA outB k
      let iteA := qIte (.fvar (ba + conda)) (bitAt tA k) (bitAt eA k)
      let iteB := qIte (.fvar (bb + condb)) (bitAt tB k) (bitAt eB k)
      let qSA := qIff (bitAt outA k) iteA
      let qSB := qIff (bitAt outB k) iteB
      let qT := bvBitEq tA tB k
      let qE := bvBitEq eA eB k
      let qMid := qIff iteA iteB
      have dSA := g0StarB_addBvIte_bit hW₁a hW₂a hEa (Γ := Γk) (Δ := goal :: Δ)
        (fun φ hφ => List.mem_append_right _ (hDa φ hφ)) k
      have dSB := g0StarB_addBvIte_bit hW₁b hW₂b hEb (Γ := qSA :: Γk) (Δ := goal :: Δ)
        (fun φ hφ => List.mem_cons_of_mem _ (List.mem_append_right _ (hDb φ hφ))) k
      have dT := g0StarB_bvBitEq_any hTA hTB (qSB :: qSA :: Γk) (goal :: Δ)
        (fun j hj => List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_append_right _ (hT j hj)))) k
      have dE := g0StarB_bvBitEq_any hEA hEB (qT :: qSB :: qSA :: Γk) (goal :: Δ)
        (fun j hj => List.mem_cons_of_mem _ (List.mem_cons_of_mem _
          (List.mem_cons_of_mem _ (List.mem_append_right _ (hE j hj))))) k
      have dMid := g0StarBRuleR (k := 6)
        ![.fvar (ba + conda), .fvar (bb + condb), bitAt tA k, bitAt tB k, bitAt eA k, bitAt eB k]
        (fun r => by
          fin_cases r <;> (first
            | rfl
            | exact isQFree_bitAt hTA k | exact isQFree_bitAt hTB k
            | exact isQFree_bitAt hEA k | exact isQFree_bitAt hEB k))
        [BoolForm.iff (.var 0) (.var 1), BoolForm.iff (.var 2) (.var 3), BoolForm.iff (.var 4) (.var 5)]
        (BoolForm.iff (qIteBF (.var 0) (.var 2) (.var 4)) (qIteBF (.var 1) (.var 3) (.var 5)))
        (qE :: qT :: qSB :: qSA :: Γk) (goal :: Δ) (by decide)
        (fun g hg => by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
          rcases hg with rfl | rfl | rfl
          · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _
              (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_append_right _ hCond))))
          · exact List.mem_cons_of_mem _ List.mem_cons_self
          · exact List.mem_cons_self)
        1 (Nat.le_refl 1)
        (fun r => by
          fin_cases r <;> (first
            | rfl
            | exact Nat.le_of_eq (qSize_bitAt hTA k) | exact Nat.le_of_eq (qSize_bitAt hTB k)
            | exact Nat.le_of_eq (qSize_bitAt hEA k) | exact Nat.le_of_eq (qSize_bitAt hEB k)))
        (by decide) (by decide)
        ⟨(fun g hg => by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
          rcases hg with rfl | rfl | rfl <;> decide), by decide⟩
      have hIAQF : IsQFree iteA = true := isQFree_qIte rfl (isQFree_bitAt hTA k) (isQFree_bitAt hEA k)
      have hIBQF : IsQFree iteB = true := isQFree_qIte rfl (isQFree_bitAt hTB k) (isQFree_bitAt hEB k)
      have hIASz : qSize iteA ≤ 8 := by
        dsimp only [iteA, tA, eA]; simp only [qIte, qSize, qSize_bitAt hTA k, qSize_bitAt hEA k]; omega
      have hIBSz : qSize iteB ≤ 8 := by
        dsimp only [iteB, tB, eB]; simp only [qIte, qSize, qSize_bitAt hTB k, qSize_bitAt hEB k]; omega
      have dFin := g0StarBRuleR (k := 4)
        ![bitAt outA k, bitAt outB k, iteA, iteB]
        (fun r => by fin_cases r; exact isQFree_bitAt hOutA k; exact isQFree_bitAt hOutB k; exact hIAQF; exact hIBQF)
        [BoolForm.iff (.var 0) (.var 2), BoolForm.iff (.var 1) (.var 3), BoolForm.iff (.var 2) (.var 3)]
        (BoolForm.iff (.var 0) (.var 1))
        (qMid :: qE :: qT :: qSB :: qSA :: Γk) Δ (by decide)
        (fun g hg => by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
          rcases hg with rfl | rfl | rfl
          · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _
              (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))
          · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
          · exact List.mem_cons_self)
        8 (by omega)
        (fun r => by
          fin_cases r
          · exact Nat.le_trans (Nat.le_of_eq (qSize_bitAt hOutA k)) (by omega)
          · exact Nat.le_trans (Nat.le_of_eq (qSize_bitAt hOutB k)) (by omega)
          · exact hIASz
          · exact hIBSz)
        (by decide) (by decide)
        ⟨(fun g hg => by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
          rcases hg with rfl | rfl | rfl <;> decide), by decide⟩
      have hMidSz : qSize qMid ≤ 38 := by dsimp only [qMid]; simp only [qIff, qSize]; omega
      have dAll := g0StarBCut qSA 25 (isQFree_qIff (isQFree_bitAt hOutA k) hIAQF)
        (by dsimp only [qSA, outA]; simp only [qIff, qSize, qSize_bitAt hOutA k]; omega) dSA
        (g0StarBCut qSB 25 (isQFree_qIff (isQFree_bitAt hOutB k) hIBQF)
          (by dsimp only [qSB, outB]; simp only [qIff, qSize, qSize_bitAt hOutB k]; omega) dSB
          (g0StarBCut qT 7 (isQFree_bvBitEq hTA hTB k) (Nat.le_of_eq (qSize_bvBitEq hTA hTB k)) dT
            (g0StarBCut qE 7 (isQFree_bvBitEq hEA hEB k) (Nat.le_of_eq (qSize_bvBitEq hEA hEB k)) dE
              (g0StarBCut qMid 38 (isQFree_qIff hIAQF hIBQF) hMidSz
                (dMid.dropRPoly (Rsz := 38) hMidSz) dFin))))
      exact (dAll.dropRPoly (Rsz := 7) (Nat.le_of_eq (qSize_bvBitEq hOutA hOutB k))).mono
        (polyCost_mono (P₂ := 26000) (by omega) Γk Δ))
    dCont).mono (by apply Nat.add_le_add_left; exact polyCost_mono (by omega) Γ Δ)

/-- Pure arithmetic helper for `g0StarB_addBvMin_bit`. -/
theorem addBvMin_bit_arith (W₁ W₂ : Nat) :
    (((W₁ + W₂ + 1) * 22500 + 22500) + 1400 + 1 + 10) + 25 + 2 ≤
      (W₁ + W₂ + 1) * 24500 + 24500 := by
  omega

/-- Uniform `bitAt` specification of `addBvMin c W u v` for ALL bit indices `k : Nat` whenever
`W₂ ≤ W` (no high-bit truncation on `u` when `u ≤ v`, by `g0StarB_le_highBit_bot`). -/
def g0StarB_addBvMin_bit {W W₁ W₂ : Nat} {c cTot : QCircuit}
    {u : Fin W₁ → Nat} {v : Fin W₂ → Nat} {hu : ∀ j, u j < c.size} {hv : ∀ j, v j < c.size}
    (hW₂ : W₂ ≤ W) (hExt : (addBvMin c W u v hu hv).circuit.Extends cTot)
    {b : Nat} {Γ Δ : List QForm} (hDef : ∀ φ ∈ circuitDefList cTot b, φ ∈ Γ) (k : Nat) :
    GStarBounded 0 Γ
      (qIff (bitAt (circuitBitVec b (addBvMin c W u v hu hv).wires) k)
        (qIte (.fvar (b + (addBvLeFlex c u v hu hv).wire))
          (bitAt (circuitBitVec b u) k) (bitAt (circuitBitVec b v) k)) :: Δ)
      (polyCost ((W₁ + W₂ + 1) * 24500 + 24500) Γ Δ) := by
  dsimp only [addBvMin] at hExt ⊢
  let rLe := addBvLeFlex c u v hu hv
  let h1 := c.size_le_of_extends (c.extends_of_logicExtends rLe.ext)
  let rIte := addBvIte rLe.circuit W rLe.wire u v rLe.lt
    (fun j => Nat.lt_of_lt_of_le (hu j) h1) (fun j => Nat.lt_of_lt_of_le (hv j) h1)
  have eIte : rIte.circuit.Extends cTot := hExt
  have eLe : rLe.circuit.Extends cTot :=
    rLe.circuit.extends_trans (rLe.circuit.extends_of_logicExtends rIte.ext) eIte
  if hk : k < W then
    exact ((g0StarB_addBvIte_wire eIte (Δ := Δ) hDef ⟨k, hk⟩).castR (by
      simp only [bitAt, circuitBitVec, hk, ↓reduceDIte]; rfl)).mono
      (polyCost_mono (by omega) Γ Δ)
  else
    have hvk : ¬(k < W₂) := by omega
    if hk1 : k < W₁ then
      let uV := circuitBitVec b u; let vV := circuitBitVec b v
      have hU := bitVecAtom_circuitBitVec b u; have hV := bitVecAtom_circuitBitVec b v
      let goal := qIff .bot (qIte (.fvar (b + rLe.wire)) (bitAt uV k) .bot)
      have hGoalSz : qSize goal ≤ 25 := by
        dsimp only [goal, uV]; simp only [qIff, qIte, qSize, qSize_bitAt hU k]; omega
      let N := Nat.max W₁ W₂
      have hkN : k < N := Nat.lt_of_lt_of_le hk1 (Nat.le_max_left W₁ W₂)
      let ΓT := QForm.fvar (b + rLe.wire) :: Γ
      let ch := leChain_addBvLeFlex u v hu hv eLe b ΓT
        (fun φ hφ => List.mem_cons_of_mem _ (hDef φ hφ))
      let bitF : Nat → QForm := fun i => qIff (bitAt uV (k + i)) .bot
      have hBitSz : ∀ i < N - k, qSize (bitF i) ≤ 7 := fun i _ => by
        dsimp only [bitF, uV]; simp only [qIff, qSize, qSize_bitAt hU (k + i)]; exact Nat.le_refl 7
      let dIn : GStarBounded 0 (accumList bitF (N - k) ++ ΓT) (goal :: Δ)
          (polyCost ((N - k) * 8 + 1400) ΓT (goal :: Δ)) :=
        ((g0StarBRule (k := 2) ![.fvar (b + rLe.wire), bitAt uV k]
          (fun r => by fin_cases r; rfl; exact isQFree_bitAt hU k)
          [BoolForm.iff (.var 1) .bot]
          (BoolForm.iff .bot (qIteBF (.var 0) (.var 1) .bot))
          (accumList bitF (N - k) ++ ΓT) Δ (by decide)
          (fun g hg => by
            rcases List.mem_singleton.mp hg with rfl
            have hm : bitF 0 ∈ accumList bitF (N - k) := mem_accumList_of_lt bitF (by omega : 0 < N - k)
            have h0 : bitF 0 = qIff (bitAt uV k) .bot := by dsimp only [bitF]; rw [Nat.add_zero]
            change qIff (bitAt uV k) .bot ∈ accumList bitF (N - k) ++ ΓT
            rw [← h0]; exact List.mem_append_left _ hm)
          1 (Nat.le_refl 1)
          (fun r => by fin_cases r; rfl; exact Nat.le_of_eq (qSize_bitAt hU k))
          (by decide) (by decide)
          ⟨(fun g hg => by rcases List.mem_singleton.mp hg with rfl; decide), by decide⟩).mono
          (polyCost_mono_consR _ _ _ _)).dropAppendLPoly
            (K := N - k) (Q := (N - k) * 7)
            (Nat.le_of_eq (accumList_length bitF (N - k)))
            (qListSize_accumList_le bitF 7 (N - k) hBitSz)
          |>.mono (polyCost_mono (by omega) ΓT _)
      let dTrue : GStarBounded 0 ΓT (goal :: Δ)
          (polyCost ((W₁ + W₂ + 1) * 22500 + 22500) ΓT (goal :: Δ)) :=
        ((g0StarB_le_highBit_bot hU hV (polyCost ((N - k) * 8 + 1400) ΓT (goal :: Δ))
          ch (Nat.le_of_lt hkN) List.mem_cons_self
          (fun j hkj _ => by simp only [vV, bitAt, show ¬(j < W₂) by omega, ↓reduceDIte])
          dIn).mono (polyCost_add_self _ _)).mono
          (polyCost_mono (by
            have hN : N - k ≤ W₁ + W₂ := by
              have : N ≤ W₁ + W₂ := Nat.max_le.mpr ⟨by omega, by omega⟩
              omega
            have hLin : ∀ X : Nat, X ≤ W₁ + W₂ →
                (X * 8 + 1400) + ((X + 1) * (2 * 9000 + 3100) + 2 * 9000 + 3100) ≤
                  (W₁ + W₂ + 1) * 22500 + 22500 := by
              intro X _; omega
            exact hLin (N - k) hN) ΓT (goal :: Δ))
      let ΓF := QForm.neg (.fvar (b + rLe.wire)) :: Γ
      let dFalse : GStarBounded 0 ΓF (goal :: Δ) (polyCost 1400 ΓF (goal :: Δ)) :=
        g0StarBRuleR (k := 2) ![.fvar (b + rLe.wire), bitAt uV k]
          (fun r => by fin_cases r; rfl; exact isQFree_bitAt hU k)
          [.neg (.var 0)]
          (BoolForm.iff .bot (qIteBF (.var 0) (.var 1) .bot))
          ΓF Δ (by decide)
          (fun g hg => by rcases List.mem_singleton.mp hg with rfl; exact List.mem_cons_self)
          1 (Nat.le_refl 1)
          (fun r => by fin_cases r; rfl; exact Nat.le_of_eq (qSize_bitAt hU k))
          (by decide) (by decide)
          ⟨(fun g hg => by rcases List.mem_singleton.mp hg with rfl; decide), by decide⟩
      exact (((g0StarB_caseSplit (.fvar (b + rLe.wire)) 1 rfl (Nat.le_refl 1) dTrue dFalse).dropRPoly
        (Rsz := 25) hGoalSz).mono (polyCost_mono (addBvMin_bit_arith W₁ W₂) Γ Δ)).castR
        (by simp only [goal, uV, bitAt, hk, hvk, ↓reduceDIte]; rfl)
    else
      exact ((g0StarBRule (k := 1) ![.fvar (b + rLe.wire)] (fun r => by fin_cases r; rfl)
        [] (BoolForm.iff .bot (qIteBF (.var 0) .bot .bot)) Γ Δ (by decide) (fun _ h => nomatch h)
        1 (Nat.le_refl 1) (fun r => by fin_cases r; rfl) (by decide) (by decide)
        ⟨(fun _ h => nomatch h), by decide⟩).castR (by
          simp only [BoolForm.inst, inst_qIteBF, bitAt, hk, hk1, hvk, ↓reduceDIte]; rfl)).mono
        (polyCost_mono (by omega) Γ Δ)

/-- `true`-branch evaluation of `addBvMin`: from `u ≤ v` (`addBvLeFlex` wire in `Γ`) and `W₂ ≤ W`,
expose `bvEqList (addBvMin c W u v).wires u ++ Γ` across `max W W₁` (continuation style). -/
def g0StarB_addBvMin_true {W W₁ W₂ : Nat} {c cTot : QCircuit}
    {u : Fin W₁ → Nat} {v : Fin W₂ → Nat} {hu : ∀ j, u j < c.size} {hv : ∀ j, v j < c.size}
    (hW₂ : W₂ ≤ W) (hExt : (addBvMin c W u v hu hv).circuit.Extends cTot)
    {b : Nat} {Γ Δ : List QForm} (BCont : Nat)
    (hDef : ∀ φ ∈ circuitDefList cTot b, φ ∈ Γ)
    (hLe : .fvar (b + (addBvLeFlex c u v hu hv).wire) ∈ Γ)
    (dCont : GStarBounded 0
      (bvEqList (circuitBitVec b (addBvMin c W u v hu hv).wires) (circuitBitVec b u) ++ Γ)
      Δ BCont) :
    GStarBounded 0 Γ Δ
      (BCont + polyCost ((Nat.max W W₁ + 1) * ((W₁ + W₂ + 1) * 24500 + 26500) +
        (W₁ + W₂ + 1) * 24500 + 26500) Γ Δ) := by
  let outV := circuitBitVec b (addBvMin c W u v hu hv).wires
  let uV := circuitBitVec b u; let vV := circuitBitVec b v
  have hOut := bitVecAtom_circuitBitVec b (addBvMin c W u v hu hv).wires
  have hU := bitVecAtom_circuitBitVec b u; have hV := bitVecAtom_circuitBitVec b v
  let Pstep := (W₁ + W₂ + 1) * 24500 + 26100
  exact (g0StarBAccumCuts (bvBitEq outV uV) (isQFree_bvBitEq hOut hU) Pstep 7 BCont (Nat.max W W₁)
    (fun k _ => Nat.le_of_eq (qSize_bvBitEq hOut hU k))
    (fun k _ => by
      let Γk := accumList (bvBitEq outV uV) k ++ Γ
      let condF := QForm.fvar (b + (addBvLeFlex c u v hu hv).wire)
      let qS := qIff (bitAt outV k) (qIte condF (bitAt uV k) (bitAt vV k))
      have dM := g0StarB_addBvMin_bit hW₂ hExt (Γ := Γk) (Δ := bvBitEq outV uV k :: Δ)
        (fun φ hφ => List.mem_append_right _ (hDef φ hφ)) k
      have dStep := g0StarBRuleR (k := 4)
        ![bitAt outV k, condF, bitAt uV k, bitAt vV k]
        (fun r => by fin_cases r; exact isQFree_bitAt hOut k; rfl; exact isQFree_bitAt hU k; exact isQFree_bitAt hV k)
        [BoolForm.iff (.var 0) (qIteBF (.var 1) (.var 2) (.var 3)), .var 1]
        (BoolForm.iff (.var 0) (.var 2)) (qS :: Γk) Δ (by decide)
        (fun g hg => by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
          rcases hg with rfl | rfl
          · exact List.mem_cons_self
          · exact List.mem_cons_of_mem _ (List.mem_append_right _ hLe))
        1 (Nat.le_refl 1)
        (fun r => by
          fin_cases r
          · exact Nat.le_of_eq (qSize_bitAt hOut k)
          · rfl
          · exact Nat.le_of_eq (qSize_bitAt hU k)
          · exact Nat.le_of_eq (qSize_bitAt hV k))
        (by decide) (by decide)
        ⟨(fun g hg => by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
          rcases hg with rfl | rfl <;> decide), by decide⟩
      exact ((g0StarBCut qS 25
        (isQFree_qIff (isQFree_bitAt hOut k) (isQFree_qIte rfl (isQFree_bitAt hU k) (isQFree_bitAt hV k)))
        (by
          dsimp only [qS, condF, outV, uV, vV]
          simp only [qIff, qIte, qSize, qSize_bitAt hOut k, qSize_bitAt hU k, qSize_bitAt hV k]
          omega)
        dM dStep).dropRPoly (Rsz := 7) (Nat.le_of_eq (qSize_bvBitEq hOut hU k))).mono
        (polyCost_mono (P₂ := Pstep) (by dsimp only [Pstep]; omega) Γk Δ))
    dCont).mono (by
      apply Nat.add_le_add_left
      exact polyCost_mono (by
        have h1 : Nat.max W W₁ * (Pstep + 7 + 2) ≤
            (Nat.max W W₁ + 1) * ((W₁ + W₂ + 1) * 24500 + 26500) := by
          exact Nat.mul_le_mul (by omega) (by dsimp only [Pstep]; omega)
        have hLin : ∀ X Y : Nat, X ≤ Y → X + Pstep + 1 ≤ Y + (W₁ + W₂ + 1) * 24500 + 26500 := by
          intro X Y _; dsimp only [Pstep]; omega
        exact hLin _ _ h1) Γ Δ)

/-- `false`-branch evaluation of `addBvMin`: from `¬(u ≤ v)` and `W₂ ≤ W`, expose
`bvEqList (addBvMin c W u v).wires v ++ Γ` in `G_0^*` (continuation style). -/
def g0StarB_addBvMin_false {W W₁ W₂ : Nat} {c cTot : QCircuit}
    {u : Fin W₁ → Nat} {v : Fin W₂ → Nat} {hu : ∀ j, u j < c.size} {hv : ∀ j, v j < c.size}
    (hW₂ : W₂ ≤ W) (hExt : (addBvMin c W u v hu hv).circuit.Extends cTot)
    {b : Nat} {Γ Δ : List QForm} (BCont : Nat)
    (hDef : ∀ φ ∈ circuitDefList cTot b, φ ∈ Γ)
    (hNotLe : .neg (.fvar (b + (addBvLeFlex c u v hu hv).wire)) ∈ Γ)
    (dCont : GStarBounded 0
      (bvEqList (circuitBitVec b (addBvMin c W u v hu hv).wires) (circuitBitVec b v) ++ Γ)
      Δ BCont) :
    GStarBounded 0 Γ Δ (BCont + polyCost ((W + 1) * 10500 + 10500) Γ Δ) := by
  dsimp only [addBvMin] at hExt dCont
  exact g0StarB_addBvIte_false hW₂ hExt BCont hDef hNotLe dCont

/-- Pure arithmetic helper for `g0StarB_addBvMin_congr` (zero `let` bindings). -/
theorem addBvMin_congr_budget_arith (Wa W₁a W₂a Wb W₁b W₂b : Nat) :
    1 + 0 ≤ (Wa + W₁a + W₂a + Wb + W₁b + W₂b + 1) *
      (Wa + W₁a + W₂a + Wb + W₁b + W₂b + 1) * 300000 ∧
    (W₁a + W₂a + W₁b + W₂b + 1) * 32000 + 32000 + 0 ≤
      (Wa + W₁a + W₂a + Wb + W₁b + W₂b + 1) *
        (Wa + W₁a + W₂a + Wb + W₁b + W₂b + 1) * 300000 ∧
    (32 + 1 + 7) + ((Wa + W₁a + W₂a + Wb + W₁b + W₂b + 1) + 1) ≤
      (Wa + W₁a + W₂a + Wb + W₁b + W₂b + 1) *
        (Wa + W₁a + W₂a + Wb + W₁b + W₂b + 1) * 300000 ∧
    (32 + 1 + 7) + ((Wa + W₁a + W₂a + Wb + W₁b + W₂b + 1) * 7 + 7) ≤
      (Wa + W₁a + W₂a + Wb + W₁b + W₂b + 1) *
        (Wa + W₁a + W₂a + Wb + W₁b + W₂b + 1) * 300000 ∧
    (Nat.max Wa Wb * (((W₁a + W₂a + 1) * 24500 + (W₁b + W₂b + 1) * 24500 + 59000) + 7 + 2) +
      ((W₁a + W₂a + 1) * 24500 + (W₁b + W₂b + 1) * 24500 + 59000) + 1) + 7 ≤
      (Wa + W₁a + W₂a + Wb + W₁b + W₂b + 1) *
        (Wa + W₁a + W₂a + Wb + W₁b + W₂b + 1) * 300000 ∧
    1 + ((W₁a + W₂a + W₁b + W₂b + 1) * 32000 + 32000) + (32 + 1 + 7) +
      (Nat.max Wa Wb * (((W₁a + W₂a + 1) * 24500 + (W₁b + W₂b + 1) * 24500 + 59000) + 7 + 2) +
        ((W₁a + W₂a + 1) * 24500 + (W₁b + W₂b + 1) * 24500 + 59000) + 1) ≤
      (Wa + W₁a + W₂a + Wb + W₁b + W₂b + 1) *
        (Wa + W₁a + W₂a + Wb + W₁b + W₂b + 1) * 300000 := by
  have h1 : ((W₁a + W₂a + 1) * 24500 + (W₁b + W₂b + 1) * 24500 + 59000) + 7 + 2 ≤
      (Wa + W₁a + W₂a + Wb + W₁b + W₂b + 1) * 108009 := by omega
  have h2 : Nat.max Wa Wb ≤ Wa + W₁a + W₂a + Wb + W₁b + W₂b + 1 :=
    Nat.max_le.mpr ⟨by omega, by omega⟩
  have h3 := Nat.mul_le_mul h2 h1
  have h3' : Nat.max Wa Wb * (((W₁a + W₂a + 1) * 24500 + (W₁b + W₂b + 1) * 24500 + 59000) + 7 + 2) ≤
      (Wa + W₁a + W₂a + Wb + W₁b + W₂b + 1) *
        (Wa + W₁a + W₂a + Wb + W₁b + W₂b + 1) * 108009 := by
    simpa only [Nat.mul_assoc] using h3
  have hSq : Wa + W₁a + W₂a + Wb + W₁b + W₂b + 1 ≤
      (Wa + W₁a + W₂a + Wb + W₁b + W₂b + 1) * (Wa + W₁a + W₂a + Wb + W₁b + W₂b + 1) :=
    Nat.le_mul_of_pos_left _ (by omega)
  have hLin : ∀ (X Z : Nat),
      Wa + W₁a + W₂a + Wb + W₁b + W₂b + 1 ≤ Z →
      X ≤ Z * 108009 →
      1 + 0 ≤ Z * 300000 ∧
      (W₁a + W₂a + W₁b + W₂b + 1) * 32000 + 32000 + 0 ≤ Z * 300000 ∧
      (32 + 1 + 7) + ((Wa + W₁a + W₂a + Wb + W₁b + W₂b + 1) + 1) ≤ Z * 300000 ∧
      (32 + 1 + 7) + ((Wa + W₁a + W₂a + Wb + W₁b + W₂b + 1) * 7 + 7) ≤ Z * 300000 ∧
      (X + ((W₁a + W₂a + 1) * 24500 + (W₁b + W₂b + 1) * 24500 + 59000) + 1) + 7 ≤ Z * 300000 ∧
      1 + ((W₁a + W₂a + W₁b + W₂b + 1) * 32000 + 32000) + (32 + 1 + 7) +
        (X + ((W₁a + W₂a + 1) * 24500 + (W₁b + W₂b + 1) * 24500 + 59000) + 1) ≤ Z * 300000 := by
    intro X Z _ _; clear h1 h2 h3 h3' hSq
    refine ⟨by omega, by omega, by omega, by omega, by omega, by omega⟩
  exact hLin _ _ hSq h3'

/-- Mixed-width congruence for `addBvMin` whenever each bound fits in its output width
(`W₂a ≤ Wa` and `W₂b ≤ Wb`): from `u₁ = u₂` and `v₁ = v₂`, expose `bvEqList min₁ min₂ ++ Γ`. -/
def g0StarB_addBvMin_congr {Wa W₁a W₂a Wb W₁b W₂b : Nat} {ca cb cTa cTb : QCircuit}
    {ua : Fin W₁a → Nat} {va : Fin W₂a → Nat} {ub : Fin W₁b → Nat} {vb : Fin W₂b → Nat}
    {hua : ∀ j, ua j < ca.size} {hva : ∀ j, va j < ca.size}
    {hub : ∀ j, ub j < cb.size} {hvb : ∀ j, vb j < cb.size}
    (hW₂a : W₂a ≤ Wa) (hW₂b : W₂b ≤ Wb)
    (hEa : (addBvMin ca Wa ua va hua hva).circuit.Extends cTa)
    (hEb : (addBvMin cb Wb ub vb hub hvb).circuit.Extends cTb)
    {ba bb : Nat} {Γ Δ : List QForm} (BCont : Nat)
    (hDa : ∀ φ ∈ circuitDefList cTa ba, φ ∈ Γ) (hDb : ∀ φ ∈ circuitDefList cTb bb, φ ∈ Γ)
    (hU : ∀ k < Nat.max W₁a W₁b, bvBitEq (circuitBitVec ba ua) (circuitBitVec bb ub) k ∈ Γ)
    (hV : ∀ k < Nat.max W₂a W₂b, bvBitEq (circuitBitVec ba va) (circuitBitVec bb vb) k ∈ Γ)
    (dCont : GStarBounded 0
      (bvEqList (circuitBitVec ba (addBvMin ca Wa ua va hua hva).wires)
        (circuitBitVec bb (addBvMin cb Wb ub vb hub hvb).wires) ++ Γ) Δ BCont) :
    GStarBounded 0 Γ Δ
      (BCont + polyCost ((Wa + W₁a + W₂a + Wb + W₁b + W₂b + 1) *
        (Wa + W₁a + W₂a + Wb + W₁b + W₂b + 1) * 300000) Γ Δ) := by
  let rLeA := addBvLeFlex ca ua va hua hva
  let rLeB := addBvLeFlex cb ub vb hub hvb
  have eLeA : rLeA.circuit.Extends cTa := by
    dsimp only [addBvMin] at hEa
    let h1 := ca.size_le_of_extends (ca.extends_of_logicExtends rLeA.ext)
    let rI := addBvIte rLeA.circuit Wa rLeA.wire ua va rLeA.lt
      (fun j => Nat.lt_of_lt_of_le (hua j) h1) (fun j => Nat.lt_of_lt_of_le (hva j) h1)
    exact rLeA.circuit.extends_trans (rLeA.circuit.extends_of_logicExtends rI.ext) hEa
  have eLeB : rLeB.circuit.Extends cTb := by
    dsimp only [addBvMin] at hEb
    let h1 := cb.size_le_of_extends (cb.extends_of_logicExtends rLeB.ext)
    let rI := addBvIte rLeB.circuit Wb rLeB.wire ub vb rLeB.lt
      (fun j => Nat.lt_of_lt_of_le (hub j) h1) (fun j => Nat.lt_of_lt_of_le (hvb j) h1)
    exact rLeB.circuit.extends_trans (rLeB.circuit.extends_of_logicExtends rI.ext) hEb
  let qCond := qIff (.fvar (ba + rLeA.wire)) (.fvar (bb + rLeB.wire))
  let outA := circuitBitVec ba (addBvMin ca Wa ua va hua hva).wires
  let outB := circuitBitVec bb (addBvMin cb Wb ub vb hub hvb).wires
  let uA := circuitBitVec ba ua; let vA := circuitBitVec ba va
  let uB := circuitBitVec bb ub; let vB := circuitBitVec bb vb
  have hOutA := bitVecAtom_circuitBitVec ba (addBvMin ca Wa ua va hua hva).wires
  have hOutB := bitVecAtom_circuitBitVec bb (addBvMin cb Wb ub vb hub hvb).wires
  have hUA := bitVecAtom_circuitBitVec ba ua; have hVA := bitVecAtom_circuitBitVec ba va
  have hUB := bitVecAtom_circuitBitVec bb ub; have hVB := bitVecAtom_circuitBitVec bb vb
  let ΓC := qCond :: Γ
  let Pstep := (W₁a + W₂a + 1) * 24500 + (W₁b + W₂b + 1) * 24500 + 59000
  let dLoop := g0StarBAccumCuts (bvBitEq outA outB) (isQFree_bvBitEq hOutA hOutB) Pstep 7
    (BCont + polyCost (32 + 1 + 7) (bvEqList outA outB ++ ΓC) Δ) (Nat.max Wa Wb)
    (fun k _ => Nat.le_of_eq (qSize_bvBitEq hOutA hOutB k))
    (fun k _ => by
      let Γk := accumList (bvBitEq outA outB) k ++ ΓC
      let goal := bvBitEq outA outB k
      let iteA := qIte (.fvar (ba + rLeA.wire)) (bitAt uA k) (bitAt vA k)
      let iteB := qIte (.fvar (bb + rLeB.wire)) (bitAt uB k) (bitAt vB k)
      let qSA := qIff (bitAt outA k) iteA
      let qSB := qIff (bitAt outB k) iteB
      let qU := bvBitEq uA uB k; let qV := bvBitEq vA vB k
      let qMid := qIff iteA iteB
      have dSA := g0StarB_addBvMin_bit hW₂a hEa (Γ := Γk) (Δ := goal :: Δ)
        (fun φ hφ => List.mem_append_right _ (List.mem_cons_of_mem _ (hDa φ hφ))) k
      have dSB := g0StarB_addBvMin_bit hW₂b hEb (Γ := qSA :: Γk) (Δ := goal :: Δ)
        (fun φ hφ => List.mem_cons_of_mem _ (List.mem_append_right _ (List.mem_cons_of_mem _ (hDb φ hφ)))) k
      have dU := g0StarB_bvBitEq_any hUA hUB (qSB :: qSA :: Γk) (goal :: Δ)
        (fun j hj => List.mem_cons_of_mem _ (List.mem_cons_of_mem _
          (List.mem_append_right _ (List.mem_cons_of_mem _ (hU j hj))))) k
      have dV := g0StarB_bvBitEq_any hVA hVB (qU :: qSB :: qSA :: Γk) (goal :: Δ)
        (fun j hj => List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
          (List.mem_append_right _ (List.mem_cons_of_mem _ (hV j hj)))))) k
      have dMid := g0StarBRuleR (k := 6)
        ![.fvar (ba + rLeA.wire), .fvar (bb + rLeB.wire), bitAt uA k, bitAt uB k, bitAt vA k, bitAt vB k]
        (fun r => by
          fin_cases r <;> (first
            | rfl | exact isQFree_bitAt hUA k | exact isQFree_bitAt hUB k
            | exact isQFree_bitAt hVA k | exact isQFree_bitAt hVB k))
        [BoolForm.iff (.var 0) (.var 1), BoolForm.iff (.var 2) (.var 3), BoolForm.iff (.var 4) (.var 5)]
        (BoolForm.iff (qIteBF (.var 0) (.var 2) (.var 4)) (qIteBF (.var 1) (.var 3) (.var 5)))
        (qV :: qU :: qSB :: qSA :: Γk) (goal :: Δ) (by decide)
        (fun g hg => by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
          rcases hg with rfl | rfl | rfl
          · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
              (List.mem_cons_of_mem _ (List.mem_append_right _ List.mem_cons_self))))
          · exact List.mem_cons_of_mem _ List.mem_cons_self
          · exact List.mem_cons_self)
        1 (Nat.le_refl 1)
        (fun r => by
          fin_cases r <;> (first
            | rfl | exact Nat.le_of_eq (qSize_bitAt hUA k) | exact Nat.le_of_eq (qSize_bitAt hUB k)
            | exact Nat.le_of_eq (qSize_bitAt hVA k) | exact Nat.le_of_eq (qSize_bitAt hVB k)))
        (by decide) (by decide)
        ⟨(fun g hg => by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
          rcases hg with rfl | rfl | rfl <;> decide), by decide⟩
      have hIAQF : IsQFree iteA = true := isQFree_qIte rfl (isQFree_bitAt hUA k) (isQFree_bitAt hVA k)
      have hIBQF : IsQFree iteB = true := isQFree_qIte rfl (isQFree_bitAt hUB k) (isQFree_bitAt hVB k)
      have hIASz : qSize iteA ≤ 8 := by
        dsimp only [iteA, uA, vA]; simp only [qIte, qSize, qSize_bitAt hUA k, qSize_bitAt hVA k]; omega
      have hIBSz : qSize iteB ≤ 8 := by
        dsimp only [iteB, uB, vB]; simp only [qIte, qSize, qSize_bitAt hUB k, qSize_bitAt hVB k]; omega
      have dFin := g0StarBRuleR (k := 4)
        ![bitAt outA k, bitAt outB k, iteA, iteB]
        (fun r => by fin_cases r; exact isQFree_bitAt hOutA k; exact isQFree_bitAt hOutB k; exact hIAQF; exact hIBQF)
        [BoolForm.iff (.var 0) (.var 2), BoolForm.iff (.var 1) (.var 3), BoolForm.iff (.var 2) (.var 3)]
        (BoolForm.iff (.var 0) (.var 1))
        (qMid :: qV :: qU :: qSB :: qSA :: Γk) Δ (by decide)
        (fun g hg => by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
          rcases hg with rfl | rfl | rfl
          · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _
              (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))
          · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
          · exact List.mem_cons_self)
        8 (by omega)
        (fun r => by
          fin_cases r
          · exact Nat.le_trans (Nat.le_of_eq (qSize_bitAt hOutA k)) (by omega)
          · exact Nat.le_trans (Nat.le_of_eq (qSize_bitAt hOutB k)) (by omega)
          · exact hIASz
          · exact hIBSz)
        (by decide) (by decide)
        ⟨(fun g hg => by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
          rcases hg with rfl | rfl | rfl <;> decide), by decide⟩
      have hMidSz : qSize qMid ≤ 38 := by dsimp only [qMid]; simp only [qIff, qSize]; omega
      have dAll := g0StarBCut qSA 25 (isQFree_qIff (isQFree_bitAt hOutA k) hIAQF)
        (by dsimp only [qSA, outA]; simp only [qIff, qSize, qSize_bitAt hOutA k]; omega) dSA
        (g0StarBCut qSB 25 (isQFree_qIff (isQFree_bitAt hOutB k) hIBQF)
          (by dsimp only [qSB, outB]; simp only [qIff, qSize, qSize_bitAt hOutB k]; omega) dSB
          (g0StarBCut qU 7 (isQFree_bvBitEq hUA hUB k) (Nat.le_of_eq (qSize_bvBitEq hUA hUB k)) dU
            (g0StarBCut qV 7 (isQFree_bvBitEq hVA hVB k) (Nat.le_of_eq (qSize_bvBitEq hVA hVB k)) dV
              (g0StarBCut qMid 38 (isQFree_qIff hIAQF hIBQF) hMidSz
                (dMid.dropRPoly (Rsz := 38) hMidSz) dFin))))
      exact (dAll.dropRPoly (Rsz := 7) (Nat.le_of_eq (qSize_bvBitEq hOutA hOutB k))).mono
        (polyCost_mono (P₂ := Pstep) (by dsimp only [Pstep]; omega) Γk Δ))
    (dCont.subsetPoly (K := 1) (Q := 7)
      (fun a ha => by
        rcases List.mem_append.mp ha with h1 | h2
        · exact List.mem_append_left _ h1
        · exact List.mem_append_right _ (List.mem_cons_of_mem _ h2))
      (fun _ h => h)
      (by
        dsimp only [bvEqList, bvEqListN, outA, outB, ΓC]
        simp only [List.length_append, List.length_cons, accumList_length]; omega)
      (by
        dsimp only [bvEqList, bvEqListN, outA, outB, ΓC, qCond]
        simp only [seqSize, qListSize_append, qListSize, qIff, qSize]; omega))
  let dLe := g0StarB_addBvLeFlex_congr eLeA eLeB (Γ := Γ) (Δ := Δ) hDa hDb hU hV
  let dCut := GStarBounded.cutQFree qCond rfl dLe dLoop
  refine dCut.mono ?_
  clear dCut dLe dLoop dCont
  let S := Wa + W₁a + W₂a + Wb + W₁b + W₂b + 1
  let P := S * S * 300000
  let A := (Γ.length + Δ.length + P + 20) ^ 2
  let M := seqSize Γ Δ + P + 20
  let C1 := (W₁a + W₂a + W₁b + W₂b + 1) * 32000 + 32000
  let C2 := 32 + 1 + 7
  let C3 := Nat.max Wa Wb * (Pstep + 7 + 2) + Pstep + 1
  have ⟨hA0, hA1, hA2K, hA2Q, hA3Q, hASum⟩ := addBvMin_congr_budget_arith Wa W₁a W₂a Wb W₁b W₂b
  have hS1 : seqSize Γ Δ ≤ 1 * A * M := by
    have hs := seqSize_le_polyCost Γ Δ
    have he := polyCost_ext (P₁ := 1) (P₂ := P) (K := 0) (Q := 0) Γ Δ [] []
      (by simp) (by simp [qListSize]) hA0 hA0
    simp only [List.nil_append] at he
    exact Nat.le_trans hs he
  have hP1 : polyCost C1 Γ Δ ≤ C1 * A * M := by
    simpa only [List.nil_append] using
      polyCost_ext (P₁ := C1) (P₂ := P) (K := 0) (Q := 0) Γ Δ [] []
        (by simp) (by simp [qListSize]) hA1 hA1
  have hP2 : polyCost C2 (bvEqList outA outB ++ ΓC) Δ ≤ C2 * A * M := by
    have hN : Nat.max Wa Wb ≤ S := by dsimp only [S]; exact Nat.max_le.mpr ⟨by omega, by omega⟩
    have hL : (bvEqList outA outB ++ [qCond]).length + ([] : List QForm).length ≤ S + 1 := by
      simp only [bvEqList, bvEqListN, List.length_append, accumList_length, List.length_singleton, List.length_nil]
      exact Nat.add_le_add_right hN 1
    have hQ : qListSize (bvEqList outA outB ++ [qCond]) + qListSize [] ≤ S * 7 + 7 := by
      have hq := qListSize_accumList_le (bvBitEq outA outB) 7 (Nat.max Wa Wb)
        (fun k _ => Nat.le_of_eq (qSize_bvBitEq hOutA hOutB k))
      have hm : Nat.max Wa Wb * 7 ≤ S * 7 := Nat.mul_le_mul_right 7 hN
      simp only [bvEqList, bvEqListN, qListSize_append, qListSize, qCond, qIff, qSize]
      exact Nat.add_le_add_right (Nat.le_trans hq hm) 7
    have hAssoc : bvEqList outA outB ++ ΓC = (bvEqList outA outB ++ [qCond]) ++ Γ := by
      simp only [ΓC, List.append_assoc, List.singleton_append]
    rw [hAssoc]
    simpa only [List.nil_append] using
      polyCost_ext (P₁ := C2) (P₂ := P) Γ Δ (bvEqList outA outB ++ [qCond]) [] hL hQ hA2K hA2Q
  have hP3 : polyCost C3 ΓC Δ ≤ C3 * A * M := by
    have hA3K : C3 + 1 ≤ P := Nat.le_trans (Nat.add_le_add_left (by decide : 1 ≤ 7) C3) hA3Q
    simpa only [List.nil_append, List.cons_append] using
      polyCost_ext (P₁ := C3) (P₂ := P) (K := 1) (Q := 7) Γ Δ [qCond] []
        (by simp) (by dsimp only [qCond]; simp only [qListSize, qIff, qSize]; decide) hA3K hA3Q
  have hSum : 1 * A * M + C1 * A * M + C2 * A * M + C3 * A * M ≤ P * A * M := by
    rw [← Nat.add_mul, ← Nat.add_mul, ← Nat.add_mul, ← Nat.add_mul, ← Nat.add_mul, ← Nat.add_mul]
    exact Nat.mul_le_mul_right M (Nat.mul_le_mul_right A hASum)
  dsimp only [polyCost]
  change seqSize Γ Δ + polyCost C1 Γ Δ + (BCont + polyCost C2 (bvEqList outA outB ++ ΓC) Δ + polyCost C3 ΓC Δ) ≤
    BCont + P * A * M
  have hRe : ∀ s c1 b c2 c3 : Nat, s + c1 + (b + c2 + c3) = b + (((s + c1) + c2) + c3) := by
    intro s c1 b c2 c3; clear hA0 hA1 hA2K hA2Q hA3Q hASum hS1 hP1 hP2 hP3 hSum; omega
  rw [hRe]
  exact Nat.add_le_add_left
    (Nat.le_trans (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add hS1 hP1) hP2) hP3) hSum) BCont

/-- Uniform 1-gate suffix-OR recurrence for `addSuffixOr c ws hlt` at EVERY bit index `j : Nat`
(including `j ≥ W`, where all three terms reduce to `.bot`). -/
def g0StarB_addSuffixOr_recurrence : ∀ {W : Nat} {c cTot : QCircuit}
    (ws : Fin W → Nat) (hlt : ∀ k, ws k < c.size),
    (addSuffixOr c ws hlt).circuit.Extends cTot →
    ∀ {b : Nat} {Γ Δ : List QForm},
      (∀ φ ∈ circuitDefList cTot b, φ ∈ Γ) → (j : Nat) →
      GStarBounded 0 Γ
        (qIff (bitAt (circuitBitVec b (addSuffixOr c ws hlt).wires) j)
          (.or (bitAt (circuitBitVec b ws) j)
            (bitAt (circuitBitVec b (addSuffixOr c ws hlt).wires) (j + 1))) :: Δ)
        (polyCost 1500 Γ Δ)
  | 0, _, _, _, _, _, _, Γ, Δ, _, j =>
      ((g0StarBRule (k := 1) ![.bot] (fun r => by fin_cases r; rfl)
        [] (BoolForm.iff .bot (.or .bot .bot)) Γ Δ (by decide) (fun _ h => nomatch h)
        1 (Nat.le_refl 1) (fun r => by fin_cases r; rfl) (by decide) (by decide)
        ⟨(fun _ h => nomatch h), by decide⟩).castR (by
          simp only [BoolForm.inst, bitAt, Nat.not_lt_zero, ↓reduceDIte]; rfl)).mono
        (polyCost_mono (by omega) Γ Δ)
  | 1, _, _, ws, _, _, b, Γ, Δ, _, 0 =>
      ((g0StarBRule (k := 1) ![.fvar (b + ws 0)] (fun r => by fin_cases r; rfl)
        [] (BoolForm.iff (.var 0) (.or (.var 0) .bot)) Γ Δ (by decide) (fun _ h => nomatch h)
        1 (Nat.le_refl 1) (fun r => by fin_cases r; rfl) (by decide) (by decide)
        ⟨(fun _ h => nomatch h), by decide⟩).castR (by
          simp only [BoolForm.inst, addSuffixOr, bitAt, circuitBitVec,
            Nat.zero_lt_one, Nat.lt_irrefl, ↓reduceDIte]; rfl)).mono
        (polyCost_mono (by omega) Γ Δ)
  | 1, _, _, _, _, _, _, Γ, Δ, _, m + 1 =>
      ((g0StarBRule (k := 1) ![.bot] (fun r => by fin_cases r; rfl)
        [] (BoolForm.iff .bot (.or .bot .bot)) Γ Δ (by decide) (fun _ h => nomatch h)
        1 (Nat.le_refl 1) (fun r => by fin_cases r; rfl) (by decide) (by decide)
        ⟨(fun _ h => nomatch h), by decide⟩).castR (by
          simp only [BoolForm.inst, bitAt, show ¬(m + 1 < 1) by omega,
            show ¬(m + 1 + 1 < 1) by omega, ↓reduceDIte]; rfl)).mono
        (polyCost_mono (by omega) Γ Δ)
  | k + 2, c, cTot, ws, hlt, hExt, b, Γ, Δ, hDef, 0 => by
      dsimp only [addSuffixOr] at hExt ⊢
      let rHi := addSuffixOr c (fun i : Fin (k + 1) => ws i.succ) (fun i => hlt i.succ)
      let h1 := c.size_le_of_extends (c.extends_of_logicExtends rHi.ext)
      let r0 := addOr rHi.circuit (ws 0) (rHi.wires 0) (Nat.lt_of_lt_of_le (hlt 0) h1) (rHi.lt 0)
      have mOr := mem_addOr hExt hDef
      have hGoal : qIff (bitAt (circuitBitVec b (Fin.cases r0.wire rHi.wires)) 0)
            (.or (bitAt (circuitBitVec b ws) 0)
              (bitAt (circuitBitVec b (Fin.cases r0.wire rHi.wires)) 1)) =
          qIff (.fvar (b + r0.wire)) (.or (.fvar (b + ws 0)) (.fvar (b + rHi.wires 0))) := by
        have h0lt : 0 < k + 2 := by omega
        have h1lt : 1 < k + 2 := by omega
        have hSucc : (⟨1, h1lt⟩ : Fin (k + 2)) = (0 : Fin (k + 1)).succ := rfl
        simp only [bitAt, circuitBitVec, h0lt, h1lt, ↓reduceDIte, hSucc, Fin.cases_zero, Fin.cases_succ]
        rfl
      exact (GStarBounded.ax (Δ := qIff (bitAt (circuitBitVec b (Fin.cases r0.wire rHi.wires)) 0)
        (.or (bitAt (circuitBitVec b ws) 0)
          (bitAt (circuitBitVec b (Fin.cases r0.wire rHi.wires)) 1)) :: Δ)
        (qIff (.fvar (b + r0.wire)) (.or (.fvar (b + ws 0)) (.fvar (b + rHi.wires 0))))
        mOr (by rw [hGoal]; exact List.mem_cons_self)).mono (by
          have hs := seqSize_le_polyCost Γ
            (qIff (bitAt (circuitBitVec b (Fin.cases r0.wire rHi.wires)) 0)
              (.or (bitAt (circuitBitVec b ws) 0)
                (bitAt (circuitBitVec b (Fin.cases r0.wire rHi.wires)) 1)) :: Δ)
          have hE := polyCost_ext (P₁ := 1) (P₂ := 1500) (K := 1) (Q := 15) Γ Δ []
            [qIff (bitAt (circuitBitVec b (Fin.cases r0.wire rHi.wires)) 0)
              (.or (bitAt (circuitBitVec b ws) 0)
                (bitAt (circuitBitVec b (Fin.cases r0.wire rHi.wires)) 1))]
            (by simp) (by rw [hGoal]; simp only [qListSize, qIff, qSize]; omega) (by omega) (by omega)
          simp only [List.nil_append, List.cons_append] at hE
          exact Nat.le_trans hs (Nat.le_trans hE (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by omega)))))
  | k + 2, c, cTot, ws, hlt, hExt, b, Γ, Δ, hDef, m + 1 => by
      dsimp only [addSuffixOr] at hExt ⊢
      let rHi := addSuffixOr c (fun i : Fin (k + 1) => ws i.succ) (fun i => hlt i.succ)
      let h1 := c.size_le_of_extends (c.extends_of_logicExtends rHi.ext)
      let r0 := addOr rHi.circuit (ws 0) (rHi.wires 0) (Nat.lt_of_lt_of_le (hlt 0) h1) (rHi.lt 0)
      have eHi : rHi.circuit.Extends cTot :=
        rHi.circuit.extends_trans (rHi.circuit.extends_of_logicExtends r0.ext) hExt
      have hBitSuf : ∀ t : Nat,
          bitAt (circuitBitVec b (Fin.cases r0.wire rHi.wires)) (t + 1) =
            bitAt (circuitBitVec b rHi.wires) t := fun t => by
        if ht : t < k + 1 then
          have ht1 : t + 1 < k + 2 := by omega
          have hEqF : (⟨t + 1, ht1⟩ : Fin (k + 2)) = (⟨t, ht⟩ : Fin (k + 1)).succ := rfl
          simp only [bitAt, circuitBitVec, ht, ht1, ↓reduceDIte, hEqF, Fin.cases_succ]
        else
          have ht1 : ¬(t + 1 < k + 2) := by omega
          simp only [bitAt, ht, ht1, ↓reduceDIte]
      have hBitWs : bitAt (circuitBitVec b ws) (m + 1) =
          bitAt (circuitBitVec b (fun i : Fin (k + 1) => ws i.succ)) m := by
        if hm : m < k + 1 then
          have hm1 : m + 1 < k + 2 := by omega
          simp only [bitAt, circuitBitVec, hm, hm1, ↓reduceDIte]; rfl
        else
          have hm1 : ¬(m + 1 < k + 2) := by omega
          simp only [bitAt, hm, hm1, ↓reduceDIte]
      exact (g0StarB_addSuffixOr_recurrence (fun i : Fin (k + 1) => ws i.succ) (fun i => hlt i.succ)
        eHi hDef m).castR (by rw [hBitSuf m, hBitSuf (m + 1), hBitWs])

/-- Membership in `accumList F n` implies `∃ k < n, F k = a`. -/
theorem mem_accumList_exists (F : Nat → QForm) :
    ∀ (n : Nat) {a : QForm}, a ∈ accumList F n → ∃ k < n, F k = a
  | 0, _, h => nomatch h
  | m + 1, _, h => by
      rcases List.mem_cons.mp h with rfl | htail
      · exact ⟨m, Nat.lt_succ_self m, rfl⟩
      · rcases mem_accumList_exists F m htail with ⟨k, hk, heq⟩
        exact ⟨k, Nat.lt_succ_of_lt hk, heq⟩

/-- Mixed-width congruence for `addSuffixOr`: from `ws₁ = ws₂`, expose
`bvEqList (addSuffixOr ws₁) (addSuffixOr ws₂) ++ Γ` in `G_0^*` (continuation style). -/
def g0StarB_addSuffixOr_congr {W₁ W₂ : Nat} {c₁ c₂ cTot₁ cTot₂ : QCircuit}
    {ws₁ : Fin W₁ → Nat} {ws₂ : Fin W₂ → Nat}
    {h₁ : ∀ j, ws₁ j < c₁.size} {h₂ : ∀ j, ws₂ j < c₂.size}
    (hExt₁ : (addSuffixOr c₁ ws₁ h₁).circuit.Extends cTot₁)
    (hExt₂ : (addSuffixOr c₂ ws₂ h₂).circuit.Extends cTot₂)
    {b₁ b₂ : Nat} {Γ Δ : List QForm} (BCont : Nat)
    (hDef₁ : ∀ φ ∈ circuitDefList cTot₁ b₁, φ ∈ Γ) (hDef₂ : ∀ φ ∈ circuitDefList cTot₂ b₂, φ ∈ Γ)
    (hEq : ∀ k < Nat.max W₁ W₂, bvBitEq (circuitBitVec b₁ ws₁) (circuitBitVec b₂ ws₂) k ∈ Γ)
    (dCont : GStarBounded 0
      (bvEqList (circuitBitVec b₁ (addSuffixOr c₁ ws₁ h₁).wires)
        (circuitBitVec b₂ (addSuffixOr c₂ ws₂ h₂).wires) ++ Γ) Δ BCont) :
    GStarBounded 0 Γ Δ (BCont + polyCost ((Nat.max W₁ W₂ + 1) * 5500 + 5500) Γ Δ) := by
  let N := Nat.max W₁ W₂
  let suf₁ := circuitBitVec b₁ (addSuffixOr c₁ ws₁ h₁).wires
  let suf₂ := circuitBitVec b₂ (addSuffixOr c₂ ws₂ h₂).wires
  let u₁ := circuitBitVec b₁ ws₁; let u₂ := circuitBitVec b₂ ws₂
  have hS₁ := bitVecAtom_circuitBitVec b₁ (addSuffixOr c₁ ws₁ h₁).wires
  have hS₂ := bitVecAtom_circuitBitVec b₂ (addSuffixOr c₂ ws₂ h₂).wires
  have hU₁ := bitVecAtom_circuitBitVec b₁ ws₁; have hU₂ := bitVecAtom_circuitBitVec b₂ ws₂
  let hiEq : Nat → QForm := fun i => bvBitEq suf₁ suf₂ (N - i)
  have hQF : ∀ i, IsQFree (hiEq i) = true := fun i => isQFree_bvBitEq hS₁ hS₂ (N - i)
  have hSz : ∀ i < N + 1, qSize (hiEq i) ≤ 7 := fun i _ =>
    Nat.le_of_eq (qSize_bvBitEq hS₁ hS₂ (N - i))
  let dAll := g0StarBAccumCuts hiEq hQF 5000 7
    (BCont + polyCost (32 + (N + 1) + (N + 1) * 7) (accumList hiEq (N + 1) ++ Γ) Δ) (N + 1) hSz
    (fun i hi =>
      match i with
      | 0 => by
          have hN1 : ¬(N < W₁) := by dsimp only [N]; exact Nat.not_lt.mpr (Nat.le_max_left W₁ W₂)
          have hN2 : ¬(N < W₂) := by dsimp only [N]; exact Nat.not_lt.mpr (Nat.le_max_right W₁ W₂)
          exact ((g0StarBRule (k := 1) ![.bot] (fun r => by fin_cases r; rfl)
            [] (BoolForm.iff .bot .bot) (accumList hiEq 0 ++ Γ) Δ (by decide) (fun _ h => nomatch h)
            1 (Nat.le_refl 1) (fun r => by fin_cases r; rfl) (by decide) (by decide)
            ⟨(fun _ h => nomatch h), by decide⟩).castR (by
              dsimp only [hiEq]; rw [Nat.sub_zero]
              simp only [BoolForm.inst, bvBitEq, suf₁, suf₂, bitAt, hN1, hN2, ↓reduceDIte]; rfl)).mono
            (polyCost_mono (by omega) _ _)
      | m + 1 => by
          have hjLt : N - (m + 1) < N := by omega
          set j := N - (m + 1)
          have hJm : N - m = j + 1 := by omega
          have hPrev : bvBitEq suf₁ suf₂ (j + 1) ∈ accumList hiEq (m + 1) := by
            have hm := mem_accumList_of_lt hiEq (Nat.lt_succ_self m)
            simpa only [hiEq, hJm] using hm
          let Γm := accumList hiEq (m + 1) ++ Γ
          let goal := hiEq (m + 1)
          let qR₁ := qIff (bitAt suf₁ j) (.or (bitAt u₁ j) (bitAt suf₁ (j + 1)))
          let qR₂ := qIff (bitAt suf₂ j) (.or (bitAt u₂ j) (bitAt suf₂ (j + 1)))
          have dR₁ := g0StarB_addSuffixOr_recurrence ws₁ h₁ hExt₁ (Γ := Γm) (Δ := goal :: Δ)
            (fun φ hφ => List.mem_append_right _ (hDef₁ φ hφ)) j
          have dR₂ := g0StarB_addSuffixOr_recurrence ws₂ h₂ hExt₂ (Γ := qR₁ :: Γm) (Δ := goal :: Δ)
            (fun φ hφ => List.mem_cons_of_mem _ (List.mem_append_right _ (hDef₂ φ hφ))) j
          have dStep := g0StarBRuleR (k := 6)
            ![bitAt suf₁ j, bitAt suf₂ j, bitAt u₁ j, bitAt u₂ j, bitAt suf₁ (j + 1), bitAt suf₂ (j + 1)]
            (fun r => by
              fin_cases r <;> (first
                | exact isQFree_bitAt hS₁ j | exact isQFree_bitAt hS₂ j
                | exact isQFree_bitAt hU₁ j | exact isQFree_bitAt hU₂ j
                | exact isQFree_bitAt hS₁ (j + 1) | exact isQFree_bitAt hS₂ (j + 1)))
            [BoolForm.iff (.var 0) (.or (.var 2) (.var 4)),
             BoolForm.iff (.var 1) (.or (.var 3) (.var 5)),
             BoolForm.iff (.var 2) (.var 3), BoolForm.iff (.var 4) (.var 5)]
            (BoolForm.iff (.var 0) (.var 1)) (qR₂ :: qR₁ :: Γm) Δ (by decide)
            (fun g hg => by
              simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
              rcases hg with rfl | rfl | rfl | rfl
              · exact List.mem_cons_of_mem _ List.mem_cons_self
              · exact List.mem_cons_self
              · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_append_right _ (hEq j hjLt)))
              · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_append_left _ hPrev)))
            1 (Nat.le_refl 1)
            (fun r => by
              fin_cases r <;> (first
                | exact Nat.le_of_eq (qSize_bitAt hS₁ j) | exact Nat.le_of_eq (qSize_bitAt hS₂ j)
                | exact Nat.le_of_eq (qSize_bitAt hU₁ j) | exact Nat.le_of_eq (qSize_bitAt hU₂ j)
                | exact Nat.le_of_eq (qSize_bitAt hS₁ (j + 1)) | exact Nat.le_of_eq (qSize_bitAt hS₂ (j + 1))))
            (by decide) (by decide)
            ⟨(fun g hg => by
              simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
              rcases hg with rfl | rfl | rfl | rfl <;> decide), by decide⟩
          have hR₁QF : IsQFree qR₁ = true := by
            dsimp only [qR₁]; apply isQFree_qIff (isQFree_bitAt hS₁ j)
            simp only [IsQFree, noQuant, lcQ, Bool.and_eq_true]
            exact ⟨⟨(isQFree_bitAt hU₁ j |> fun h => (Bool.and_eq_true _ _).mp h |>.1),
              (isQFree_bitAt hS₁ (j + 1) |> fun h => (Bool.and_eq_true _ _).mp h |>.1)⟩,
              ⟨(isQFree_bitAt hU₁ j |> fun h => (Bool.and_eq_true _ _).mp h |>.2),
              (isQFree_bitAt hS₁ (j + 1) |> fun h => (Bool.and_eq_true _ _).mp h |>.2)⟩⟩
          have hR₂QF : IsQFree qR₂ = true := by
            dsimp only [qR₂]; apply isQFree_qIff (isQFree_bitAt hS₂ j)
            simp only [IsQFree, noQuant, lcQ, Bool.and_eq_true]
            exact ⟨⟨(isQFree_bitAt hU₂ j |> fun h => (Bool.and_eq_true _ _).mp h |>.1),
              (isQFree_bitAt hS₂ (j + 1) |> fun h => (Bool.and_eq_true _ _).mp h |>.1)⟩,
              ⟨(isQFree_bitAt hU₂ j |> fun h => (Bool.and_eq_true _ _).mp h |>.2),
              (isQFree_bitAt hS₂ (j + 1) |> fun h => (Bool.and_eq_true _ _).mp h |>.2)⟩⟩
          exact ((g0StarBCut qR₁ 15 hR₁QF
            (by
              dsimp only [qR₁, suf₁, u₁]
              simp only [qIff, qSize, qSize_bitAt hS₁ j, qSize_bitAt hU₁ j, qSize_bitAt hS₁ (j + 1)]
              omega)
            dR₁
            (g0StarBCut qR₂ 15 hR₂QF
              (by
                dsimp only [qR₂, suf₂, u₂]
                simp only [qIff, qSize, qSize_bitAt hS₂ j, qSize_bitAt hU₂ j, qSize_bitAt hS₂ (j + 1)]
                omega)
              dR₂ (dStep.castRPoly rfl))).dropRPoly (Rsz := 7)
              (by dsimp only [goal, hiEq]; exact Nat.le_of_eq (qSize_bvBitEq hS₁ hS₂ j))).mono
            (polyCost_mono (P₂ := 5000) (by omega) Γm Δ))
    (dCont.subsetPoly (K := N + 1) (Q := (N + 1) * 7)
      (fun a ha => by
        rcases List.mem_append.mp ha with h1 | h2
        · dsimp only [bvEqList, bvEqListN] at h1
          rcases mem_accumList_exists _ N h1 with ⟨k, hk, rfl⟩
          have hiLt : N - k < N + 1 := by omega
          have hSub : N - (N - k) = k := by omega
          have hm := mem_accumList_of_lt hiEq hiLt
          have hEqK : hiEq (N - k) = bvBitEq suf₁ suf₂ k := by dsimp only [hiEq]; rw [hSub]
          rw [← hEqK]; exact List.mem_append_left _ hm
        · exact List.mem_append_right _ h2)
      (fun _ h => h)
      (by
        dsimp only [bvEqList, bvEqListN, suf₁, suf₂, N]
        simp only [List.length_append, accumList_length]; omega)
      (by
        have hq := qListSize_accumList_le (bvBitEq suf₁ suf₂) 7 N
          (fun k _ => Nat.le_of_eq (qSize_bvBitEq hS₁ hS₂ k))
        dsimp only [bvEqList, bvEqListN, suf₁, suf₂, N] at hq ⊢
        simp only [seqSize, qListSize_append] at hq ⊢; omega))
  refine dAll.mono ?_
  clear dAll dCont
  let P := (N + 1) * 5500 + 5500
  let A := (Γ.length + Δ.length + P + 20) ^ 2
  let M := seqSize Γ Δ + P + 20
  let C1 := 32 + (N + 1) + (N + 1) * 7
  let C2 := (N + 1) * (5000 + 7 + 2) + 5000 + 1
  have hP1 : polyCost C1 (accumList hiEq (N + 1) ++ Γ) Δ ≤ C1 * A * M := by
    have hL : (accumList hiEq (N + 1)).length + ([] : List QForm).length ≤ N + 1 := by
      simp only [accumList_length, List.length_nil]; exact Nat.le_refl _
    have hQ : qListSize (accumList hiEq (N + 1)) + qListSize [] ≤ (N + 1) * 7 := by
      have hq := qListSize_accumList_le hiEq 7 (N + 1) hSz
      simpa only [qListSize, Nat.add_zero] using hq
    simpa only [List.nil_append] using
      polyCost_ext (P₁ := C1) (P₂ := P) Γ Δ (accumList hiEq (N + 1)) [] hL hQ
        (by dsimp only [C1, P]; omega) (by dsimp only [C1, P]; omega)
  have hP2 : polyCost C2 Γ Δ ≤ C2 * A * M := by
    simpa only [List.nil_append] using
      polyCost_ext (P₁ := C2) (P₂ := P) (K := 0) (Q := 0) Γ Δ [] []
        (by simp) (by simp [qListSize]) (by dsimp only [C2, P]; omega) (by dsimp only [C2, P]; omega)
  have hSum : C1 * A * M + C2 * A * M ≤ P * A * M := by
    rw [← Nat.add_mul, ← Nat.add_mul]
    exact Nat.mul_le_mul_right M (Nat.mul_le_mul_right A (by dsimp only [C1, C2, P]; omega))
  dsimp only [polyCost]
  change BCont + polyCost C1 _ Δ + polyCost C2 Γ Δ ≤ BCont + P * A * M
  rw [Nat.add_assoc]
  exact Nat.add_le_add_left (Nat.le_trans (Nat.add_le_add hP1 hP2) hSum) BCont

end PNP.S12ToG1Star
