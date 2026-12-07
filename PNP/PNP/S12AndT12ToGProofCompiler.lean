/-
Copyright (c) 2026 Josh Liebow-Feeser. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import PNP.T12ToG1Ind

/-!
# Recursive First-Order Proof Compilers `S¹₂ → G_1^* ≡_p EF` and `T¹₂ → G_1 ≤_p G_2^*`

This module is the public entrypoint uniting the recursive bit-vector formula translation
(`PNP.S12ToG1StarFormulaTrans`), the tree-like `S¹₂ → G_1^* ≡_p EF` proof compiler
(`PNP.S12ToG1StarCompiler`, `PNP.S12ToEFBridge`), and the DAG-like `T¹₂ → G_1 ≤_p G_2^*`
proof compiler via Krajíček–Pudlák (1990) binary-doubling `Σ^b_1-IND` (`PNP.T12ToG1Core`,
`PNP.T12ToG1Ind`).

## Contents

1. **Section 1 — Binary-Doubling Table, Bit-Walk, & `Σ^b_1-IND` Compiler in `G_1`:**
   `IndTable`, `gDagState_indDoubleTable`, `gDagState_indWalkStep`, `gDagState_indWalk`,
   `t12IndPoly`, and `gDag1_sigma1b_ind`.
2. **Section 2 — `T¹₂` Quantifier Rules in `G_1`:**
   Indexed DAG conjunction/disjunction combinators `gDagB_qConjR_range` and
   `gDagB_qDisjL_range`, plus the six `T¹₂` quantifier rule compilers
   `gDagB_t12_{bExL,bExR,sExR,sAllL,sExL,sAllR}`.
3. **Section 3 — `T12Deriv` Reification & Recursive `compileT12ToG1` Compiler:**
   Choice-free reification `t12Proof_to_nonempty_deriv` of `T12Proof`, uniform degree/constant
   envelope `t12Poly`, and structural recursion `compileT12ToG1` covering all 32 `T12Proof` rules.
4. **Section 4 — Main Theorems (`T¹₂ → G_1 ≤_p G_2^*`), Unconditional Lower-Bound Transfers,
   & Grand Translation Atlas:**
   `t12_proof_compiles_to_poly_g1`, `t12_proof_compiles_to_poly_g2Star`,
   `ef_superpoly_lb_implies_s12_unprovable`, `g1Star_superpoly_lb_implies_s12_unprovable`,
   `g1_superpoly_lb_implies_t12_unprovable`, `g2Star_superpoly_lb_implies_t12_unprovable`,
   and `s12_t12_quantified_frege_translation_atlas`.
-/

set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

namespace PNP.S12ToG1Star

open PNP.QuantifiedFregeG
open PNP.PV1BoundedArithmetic
open PNP.BussS12Witnessing
open PNP.S12FreeCutElimination
open PNP.BoundedDepthFregeAndInterpolation hiding Word
open PNP.ExtendedFregeTFNPWitnessing
open PNP.KPTStudentTeacherAndT12PLS hiding evalTermPure bitLenTerm bitLen_le_self

/-! ## Section 1: Binary-Doubling Table, Bit-Walk, and `Σ^b_1-IND` Compiler in `G_1` -/

/-- `termSizePoly u` is bounded by `atomCircuitPoly u u`. -/
private theorem eval_termSizePoly_le_atomCircuitPoly {ctx : Nat} (u : PV1Term false ctx) (M : Nat) :
    (termSizePoly u).eval M ≤ (atomCircuitPoly u u).eval M := by
  dsimp only [atomCircuitPoly]
  have h1 := PolyBound.le_eval_add (termSizePoly u) (termSizePoly u) M
  have h2 := PolyBound.le_eval_add ((termSizePoly u).add (termSizePoly u))
    (((PolyBound.const 6).mul ((termBitPoly u).max (termBitPoly u))).add (PolyBound.const 2)) M
  omega

/-- Persistent table of binary-doubling handles `0 .. n - 1` inside a single `GDAGState`. -/
structure IndTable (ic : IndCtx) (st : GDAGState) (n : Nat) : Type where
  handle : ∀ k < n, GDAGHandle st (ic.Γk k) (ic.Δk k)

/-- Lift an entire `IndTable` monotonically across a `GDAGState.Extends` step. -/
def IndTable.lift {ic : IndCtx} {st₁ st₂ : GDAGState} {n : Nat}
    (ext : st₁.Extends st₂) (tbl : IndTable ic st₁ n) : IndTable ic st₂ n :=
  ⟨fun k hk => (tbl.handle k hk).lift ext⟩

/-- Append-only `GDAGState` step returning a populated `IndTable` within additive budget `B`. -/
structure IndTableStep (ic : IndCtx) (st : GDAGState) (n B : Nat) : Type where
  state : GDAGState
  ext : st.Extends state
  table : IndTable ic state n
  size_le : state.size ≤ st.size + B

/-- Build the full `n`-level binary-doubling table `0 .. n - 1` (`n ≤ ic.W`) inside one
`GDAGState` in strictly additive DAG size `≤ n * (15000 * up5 ic.U)`. -/
def gDagState_indDoubleTable (ic : IndCtx) (st : GDAGState) (PStep : Nat) (hPStep : PStep ≤ ic.U)
    (dStep : GDAGBounded 1
      (translateLePol true (consBounds ic.W ic.m) (consBitVec (bvFVars ic.bQ ic.W) ic.env)
        (succTerm (.var 0)) (ic.t.rename Fin.succ) ::
        indPhi ic.m ic.env ic.φ (bvFVars ic.bQ ic.W) :: ic.Γ')
      (translateBussFormPol true (consBounds ic.W ic.m) (consBitVec (bvFVars ic.bQ ic.W) ic.env)
        (ic.φ.subst (substZeroInPlace (succTerm (.var 0)))) :: ic.Δ')
      (polyCost PStep
        (translateLePol true (consBounds ic.W ic.m) (consBitVec (bvFVars ic.bQ ic.W) ic.env)
          (succTerm (.var 0)) (ic.t.rename Fin.succ) ::
          indPhi ic.m ic.env ic.φ (bvFVars ic.bQ ic.W) :: ic.Γ')
        (translateBussFormPol true (consBounds ic.W ic.m) (consBitVec (bvFVars ic.bQ ic.W) ic.env)
          (ic.φ.subst (substZeroInPlace (succTerm (.var 0)))) :: ic.Δ'))) :
    ∀ (n : Nat), n ≤ ic.W → IndTableStep ic st n (n * (15000 * up5 ic.U))
  | 0, _ =>
      ⟨st, .refl st, ⟨fun _ hk => nomatch hk⟩, by simp only [Nat.zero_mul, Nat.add_zero, Nat.le_refl]⟩
  | 1, _ =>
      let s0 := gDagState_indBase ic st PStep hPStep dStep
      ⟨s0.state, s0.ext,
        ⟨fun k hk => by
          have hk0 : k = 0 := by omega
          subst hk0; exact s0.handle⟩,
        by simpa only [Nat.one_mul] using s0.size_le⟩
  | k + 2, hk2 =>
      let prev := gDagState_indDoubleTable ic st PStep hPStep dStep (k + 1) (by omega)
      let step := gDagState_indDoubleStep ic prev.state k (by omega)
        (prev.table.handle k (Nat.lt_succ_self k))
      ⟨step.state, prev.ext.trans step.ext,
        ⟨fun j hj =>
          if hlt : j < k + 1 then (prev.table.handle j hlt).lift step.ext
          else by
            have hjEq : j = k + 1 := by omega
            subst hjEq; exact step.handle⟩,
        by
          have h1 := prev.size_le
          have h2 := step.size_le
          rw [Nat.succ_mul (k + 1), ← Nat.add_assoc]
          exact Nat.le_trans h2 (Nat.add_le_add_right h1 _)⟩

/-- Single bit-walk step (`k + 1 ↦ k` for `k < ic.W`) inside `GDAGState`:
splits on the `k`-th bit `bk := tV ⟨k, hk⟩`, using bit-vector congruence when `¬bk` and
one `applySubstSimult` on the level-`k` doubling handle `hdK` + `dHiLe` when `bk`. -/
def gDagState_indWalkStep (ic : IndCtx) (st : GDAGState) (tV : BitVecQ ic.W) (htV : BitVecAtom tV)
    (k : Nat) (hk : k < ic.W)
    (hdK : GDAGHandle st (ic.Γk k) (ic.Δk k))
    (hdPrev : GDAGHandle st ic.Γ1 (indPhi ic.m ic.env ic.φ (prefVec tV (k + 1)) :: ic.Δ'))
    (dHiLe : GStarBounded 1
      (indPhi ic.m ic.env ic.φ (prefVec tV (k + 1)) :: tV ⟨k, hk⟩ :: ic.Γ1)
      (indLe ic.m ic.env ic.t (shiftVec k (consBit .top (shiftDown (k + 1) tV))) ::
        indPhi ic.m ic.env ic.φ (shiftVec k (consBit .top (shiftDown (k + 1) tV))) :: ic.Δ')
      (polyCost ((hiPrefLeTPoly ic.t).eval ic.M')
        (indPhi ic.m ic.env ic.φ (prefVec tV (k + 1)) :: tV ⟨k, hk⟩ :: ic.Γ1)
        (indPhi ic.m ic.env ic.φ (shiftVec k (consBit .top (shiftDown (k + 1) tV))) :: ic.Δ'))) :
    GDAGStep st ic.Γ1 (indPhi ic.m ic.env ic.φ (prefVec tV k) :: ic.Δ') (15000 * up5 ic.U) := by
  let bk := tV ⟨k, hk⟩
  have hbkQF : IsQFree bk = true := (htV ⟨k, hk⟩).1
  have hbkSz : qSize bk = 1 := (htV ⟨k, hk⟩).2
  have hbkSig : IsSigmaQ 1 bk = true := isSigmaQ_of_isQFree 1 hbkQF
  have hNegBkQF : IsQFree (.neg bk) = true := hbkQF
  have hNegBkSig : IsSigmaQ 1 (.neg bk) = true := isSigmaQ_of_isQFree 1 hNegBkQF
  let pK := prefVec tV k
  let pK1 := prefVec tV (k + 1)
  have hpK : BitVecAtom pK := bitVecAtom_prefVec htV k
  have hpK1 : BitVecAtom pK1 := bitVecAtom_prefVec htV (k + 1)
  let uLo := consBit .bot (shiftDown (k + 1) tV)
  let uHi := consBit .top (shiftDown (k + 1) tV)
  have huLo : BitVecAtom uLo := bitVecAtom_consBit rfl rfl (bitVecAtom_shiftDown (k + 1) htV)
  have huHi : BitVecAtom uHi := bitVecAtom_consBit rfl rfl (bitVecAtom_shiftDown (k + 1) htV)
  let hiPref := shiftVec k uHi
  have hHiP : BitVecAtom hiPref := bitVecAtom_shiftVec k huHi
  have hShLo : shiftVec k uLo = pK1 := shiftVec_consBit_bot_shiftDown k tV
  let fSuccP := bvSuccBit (truncBitVec uLo (ic.W - k)) (truncBitVec uHi (ic.W - k))
  let succsP := accumList fSuccP (ic.W - k + 1)
  have hQFP : ∀ j < ic.W - k + 1, IsQFree (fSuccP j) = true := fun j hj =>
    (bvSuccBit_accum_spec (bitVecAtom_truncBitVec huLo _) (bitVecAtom_truncBitVec huHi _) _).1 _
      (mem_accumList_of_lt _ hj)
  have hAllSP : allSigOrPi 1 succsP = true :=
    allSigOrPi1_of_forall_isQFree
      (bvSuccBit_accum_spec (bitVecAtom_truncBitVec huLo _) (bitVecAtom_truncBitVec huHi _) _).1
  let PBit := (ic.W + 3) * (3000 * (ic.W + 1) + 12000)
  have hPV := pairVars_spec ic.bQ ic.W
  have hAllΓ1 : allSigOrPi 1 ic.Γ1 = true := ic.hAllΓ1
  have hAllNegΓ1 : allSigOrPi 1 (.neg bk :: ic.Γ1) = true :=
    allSigOrPi1_cons (isSigOrPi_of_sig' hNegBkSig) hAllΓ1
  have hAllPosΓ1 : allSigOrPi 1 (bk :: ic.Γ1) = true :=
    allSigOrPi1_cons (isSigOrPi_of_sig' hbkSig) hAllΓ1
  -- Branch 1: `.neg bk :: ic.Γ1 ⊢ indPhi pK :: ic.Δ'`.
  let sN1 := st.weakenL (.neg bk) (isSigOrPi_of_sig' hNegBkSig) hAllΓ1
    (allSigOrPi1_cons (isSigOrPi_of_sig' (ic.hSigPhi hpK1)) ic.hΔ') hdPrev
  let sN2 := sN1.state.weakenR (indPhi ic.m ic.env ic.φ pK) (isSigOrPi_of_sig' (ic.hSigPhi hpK))
    hAllNegΓ1 (allSigOrPi1_cons (isSigOrPi_of_sig' (ic.hSigPhi hpK1)) ic.hΔ') sN1.handle
  let sN3 := sN2.state.exchangeR (Δ₁ := []) (indPhi ic.m ic.env ic.φ pK)
    (indPhi ic.m ic.env ic.φ pK1) hAllNegΓ1
    (allSigOrPi1_cons (isSigOrPi_of_sig' (ic.hSigPhi hpK1))
      (allSigOrPi1_cons (isSigOrPi_of_sig' (ic.hSigPhi hpK)) ic.hΔ')) sN2.handle
  let dEqNeg := (g1StarB_consBitVec_bvEq_equiv ic.env ic.hA ic.hM' ic.hWLe ic.φ ic.hφ
    pK pK1 hpK hpK1 (Γ := .neg bk :: ic.Γ1) (Δ := ic.Δ') 1400
    (fun j _ {Γ'' Δ''} hSub => by
      dsimp only [bvBitEq]
      rw [bitAt_prefVec_eq tV (k + 1) j, bitAt_prefVec_eq tV k j]
      by_cases hjk : j = k
      · subst hjk
        have h1 : ¬(j + 1 ≤ j) := by omega
        have h2 : j ≤ j := Nat.le_refl j
        have hAt : bitAt tV j = bk := by
          dsimp only [bitAt, bk]; simp only [hk, ↓reduceDIte]
        simp only [h1, h2, ↓reduceIte, hAt]
        exact g0StarB_qIff_bot_of_neg hbkQF hbkSz (hSub _ List.mem_cons_self)
      · by_cases hlt : k ≤ j
        · have h1 : k + 1 ≤ j := by omega
          simp only [h1, hlt, ↓reduceIte]
          exact g0StarB_qIff_refl_atom (isQFree_bitAt htV j) (qSize_bitAt htV j)
        · have h1 : ¬(k + 1 ≤ j) := by omega
          simp only [h1, hlt, ↓reduceIte]
          exact g0StarB_qIff_refl_atom rfl rfl)).1
  let sN4 := sN3.state.appendGStarB
    (allSigOrPi1_cons (isSigOrPi_of_sig' (ic.hSigPhi hpK1)) hAllNegΓ1)
    (allSigOrPi1_cons (isSigOrPi_of_sig' (ic.hSigPhi hpK)) ic.hΔ') dEqNeg
  let sN5 := sN4.state.cutSig1 (indPhi ic.m ic.env ic.φ pK1) hAllNegΓ1
    (allSigOrPi1_cons (isSigOrPi_of_sig' (ic.hSigPhi hpK)) ic.hΔ') (ic.hSigPhi hpK1)
    (sN3.handle.lift sN4.ext) sN4.handle
  have hExtN : st.Extends sN5.state :=
    sN1.ext.trans (sN2.ext.trans (sN3.ext.trans (sN4.ext.trans sN5.ext)))
  -- Branch 2: `bk :: ic.Γ1 ⊢ indPhi pK :: ic.Δ'`.
  let sP1 := sN5.state.applySubstSimult (pairVars ic.bQ ic.W) (pairSubst ic.bQ ic.W uLo uHi)
    (ic.hAllΓk k) (ic.hAllΔk k) hPV.2 (fun v _ => pairSubst_atom huLo huHi v)
    (fun u hu => pairSubst_outside ic.bQ ic.W uLo uHi u hu) (hdK.lift hExtN)
  have hMapΓP : (ic.Γk k).map (substFVar (pairSubst ic.bQ ic.W uLo uHi)) =
      (succsP ++ [indLe ic.m ic.env ic.t hiPref, indPhi ic.m ic.env ic.φ pK1]) ++ ic.Γ1 := by
    dsimp only [IndCtx.Γk]
    rw [List.map_append, List.map_cons, List.map_cons,
      map_substFVar_indSuccs, substFVar_indLe_hi ic.env ic.hA ic.t k uLo uHi huLo huHi ic.hEnvQ,
      substFVar_indPhi_lo ic.env ic.hA ic.φ k uLo uHi huLo huHi ic.hEnvQ,
      map_substFVar_pairSubst_eq_self ic.bQ ic.W uLo uHi ic.hMaxΓ1, hShLo]
    simp only [List.append_assoc, List.cons_append, List.nil_append]; rfl
  have hMapΔP : (ic.Δk k).map (substFVar (pairSubst ic.bQ ic.W uLo uHi)) =
      indPhi ic.m ic.env ic.φ hiPref :: ic.Δ' := by
    dsimp only [IndCtx.Δk]
    rw [List.map_cons, substFVar_indPhi_hi ic.env ic.hA ic.φ k uLo uHi huLo huHi ic.hEnvQ,
      map_substFVar_pairSubst_eq_self ic.bQ ic.W uLo uHi ic.hMaxΔ']
  let hdP1 := (sP1.handle.castL hMapΓP).castR hMapΔP
  let sP2 := sP1.state.weakenAtL
    (succsP ++ [indLe ic.m ic.env ic.t hiPref, indPhi ic.m ic.env ic.φ pK1])
    [bk] ic.Γ1 (indPhi ic.m ic.env ic.φ hiPref :: ic.Δ')
    (allSigOrPi1_append hAllSP
      (allSigOrPi1_cons (isSigOrPi_of_sig' (ic.hSigLe hHiP))
        (allSigOrPi1_cons (isSigOrPi_of_sig' (ic.hSigPhi hpK1)) rfl)))
    (allSigOrPi1_cons (isSigOrPi_of_sig' hbkSig) rfl)
    hAllΓ1 (allSigOrPi1_cons (isSigOrPi_of_sig' (ic.hSigPhi hHiP)) ic.hΔ') hdP1
  have hΓP2 : (succsP ++ [indLe ic.m ic.env ic.t hiPref, indPhi ic.m ic.env ic.φ pK1]) ++
      ([bk] ++ ic.Γ1) =
      succsP ++ (indLe ic.m ic.env ic.t hiPref :: indPhi ic.m ic.env ic.φ pK1 :: bk :: ic.Γ1) := by
    simp only [List.append_assoc, List.cons_append, List.nil_append]
  let hdP2 := sP2.handle.castL hΓP2
  let sP3 := sP2.state.cutQFreeAccumL fSuccP PBit
    (allSigOrPi1_cons (isSigOrPi_of_sig' (ic.hSigLe hHiP))
      (allSigOrPi1_cons (isSigOrPi_of_sig' (ic.hSigPhi hpK1)) hAllPosΓ1))
    (allSigOrPi1_cons (isSigOrPi_of_sig' (ic.hSigPhi hHiP)) ic.hΔ') (ic.W - k + 1) hQFP
    (fun j hj pre =>
      (g0StarB_bvSuccBit_botTop (L := ic.W - k) (by omega) (by omega)
        (bitVecAtom_shiftDown (k + 1) htV) j
        (Γ := pre ++ (indLe ic.m ic.env ic.t hiPref :: indPhi ic.m ic.env ic.φ pK1 :: bk :: ic.Γ1))
        (Δ := indPhi ic.m ic.env ic.φ hiPref :: ic.Δ')).mono
        (polyCost_mono (Nat.mul_le_mul (by omega) (by omega)) _ _))
    hdP2
  let sP4 := sP3.state.appendGStarB
    (allSigOrPi1_cons (isSigOrPi_of_sig' (ic.hSigPhi hpK1)) hAllPosΓ1)
    (allSigOrPi1_cons (isSigOrPi_of_sig' (ic.hSigLe hHiP))
      (allSigOrPi1_cons (isSigOrPi_of_sig' (ic.hSigPhi hHiP)) ic.hΔ')) dHiLe
  let sP5 := sP4.state.cutSig1 (indLe ic.m ic.env ic.t hiPref)
    (allSigOrPi1_cons (isSigOrPi_of_sig' (ic.hSigPhi hpK1)) hAllPosΓ1)
    (allSigOrPi1_cons (isSigOrPi_of_sig' (ic.hSigPhi hHiP)) ic.hΔ') (ic.hSigLe hHiP)
    sP4.handle (sP3.handle.lift sP4.ext)
  have hExtP5 : st.Extends sP5.state :=
    hExtN.trans (sP1.ext.trans (sP2.ext.trans (sP3.ext.trans (sP4.ext.trans sP5.ext))))
  let sP6 := sP5.state.weakenL bk (isSigOrPi_of_sig' hbkSig) hAllΓ1
    (allSigOrPi1_cons (isSigOrPi_of_sig' (ic.hSigPhi hpK1)) ic.hΔ') (hdPrev.lift hExtP5)
  let sP7 := sP6.state.weakenR (indPhi ic.m ic.env ic.φ hiPref) (isSigOrPi_of_sig' (ic.hSigPhi hHiP))
    hAllPosΓ1 (allSigOrPi1_cons (isSigOrPi_of_sig' (ic.hSigPhi hpK1)) ic.hΔ') sP6.handle
  let sP8 := sP7.state.exchangeR (Δ₁ := []) (indPhi ic.m ic.env ic.φ hiPref)
    (indPhi ic.m ic.env ic.φ pK1) hAllPosΓ1
    (allSigOrPi1_cons (isSigOrPi_of_sig' (ic.hSigPhi hpK1))
      (allSigOrPi1_cons (isSigOrPi_of_sig' (ic.hSigPhi hHiP)) ic.hΔ')) sP7.handle
  let sP9 := sP8.state.cutSig1 (indPhi ic.m ic.env ic.φ pK1) hAllPosΓ1
    (allSigOrPi1_cons (isSigOrPi_of_sig' (ic.hSigPhi hHiP)) ic.hΔ') (ic.hSigPhi hpK1)
    sP8.handle (sP5.handle.lift (sP6.ext.trans (sP7.ext.trans sP8.ext)))
  let sP10 := sP9.state.weakenR (indPhi ic.m ic.env ic.φ pK) (isSigOrPi_of_sig' (ic.hSigPhi hpK))
    hAllPosΓ1 (allSigOrPi1_cons (isSigOrPi_of_sig' (ic.hSigPhi hHiP)) ic.hΔ') sP9.handle
  let sP11 := sP10.state.exchangeR (Δ₁ := []) (indPhi ic.m ic.env ic.φ pK)
    (indPhi ic.m ic.env ic.φ hiPref) hAllPosΓ1
    (allSigOrPi1_cons (isSigOrPi_of_sig' (ic.hSigPhi hHiP))
      (allSigOrPi1_cons (isSigOrPi_of_sig' (ic.hSigPhi hpK)) ic.hΔ')) sP10.handle
  let dEqPos := (g1StarB_consBitVec_bvEq_equiv ic.env ic.hA ic.hM' ic.hWLe ic.φ ic.hφ
    pK hiPref hpK hHiP (Γ := bk :: ic.Γ1) (Δ := ic.Δ') 1400
    (fun j _ {Γ'' Δ''} hSub => by
      dsimp only [bvBitEq, hiPref, uHi]
      rw [bitAt_hiPref_eq hk tV j, bitAt_prefVec_eq tV k j]
      by_cases hlt : j < k
      · have hno : ¬(k ≤ j) := by omega
        simp only [hlt, hno, ↓reduceIte]
        exact g0StarB_qIff_refl_atom rfl rfl
      · by_cases heq : j = k
        · subst heq
          have hle : j ≤ j := Nat.le_refl j
          have hAt : bitAt tV j = bk := by
            dsimp only [bitAt, bk]; simp only [hk, ↓reduceDIte]
          simp only [Nat.lt_irrefl, hle, ↓reduceIte, hAt]
          exact g0StarB_qIff_top_of_pos hbkQF hbkSz (hSub _ List.mem_cons_self)
        · have hle : k ≤ j := by omega
          simp only [hlt, heq, hle, ↓reduceIte]
          exact g0StarB_qIff_refl_atom (isQFree_bitAt htV j) (qSize_bitAt htV j))).1
  let sP12 := sP11.state.appendGStarB
    (allSigOrPi1_cons (isSigOrPi_of_sig' (ic.hSigPhi hHiP)) hAllPosΓ1)
    (allSigOrPi1_cons (isSigOrPi_of_sig' (ic.hSigPhi hpK)) ic.hΔ') dEqPos
  let sP13 := sP12.state.cutSig1 (indPhi ic.m ic.env ic.φ hiPref) hAllPosΓ1
    (allSigOrPi1_cons (isSigOrPi_of_sig' (ic.hSigPhi hpK)) ic.hΔ') (ic.hSigPhi hHiP)
    (sP11.handle.lift sP12.ext) sP12.handle
  have hExtNtoP : sN5.state.Extends sP13.state :=
    sP1.ext.trans (sP2.ext.trans (sP3.ext.trans (sP4.ext.trans (sP5.ext.trans
      (sP6.ext.trans (sP7.ext.trans (sP8.ext.trans (sP9.ext.trans
        (sP10.ext.trans (sP11.ext.trans (sP12.ext.trans sP13.ext)))))))))))
  -- Combine Branch 1 & Branch 2 via `bk ∨ ¬bk`.
  let sC1 := sP13.state.weakenR bk (isSigOrPi_of_sig' hbkSig) hAllNegΓ1
    (allSigOrPi1_cons (isSigOrPi_of_sig' (ic.hSigPhi hpK)) ic.hΔ') (sN5.handle.lift hExtNtoP)
  let dLem : GStarBounded 1 ic.Γ1 (.neg bk :: bk :: indPhi ic.m ic.env ic.φ pK :: ic.Δ')
      (polyCost 10 ic.Γ1 (.neg bk :: bk :: indPhi ic.m ic.env ic.φ pK :: ic.Δ')) :=
    (gStarB_negR_poly bk (gStarB_ax_poly bk List.mem_cons_self List.mem_cons_self)).mono
      (polyCost_mono (by decide) _ _)
  let sC2 := sC1.state.appendGStarB hAllΓ1
    (allSigOrPi1_cons (isSigOrPi_of_sig' hNegBkSig)
      (allSigOrPi1_cons (isSigOrPi_of_sig' hbkSig)
        (allSigOrPi1_cons (isSigOrPi_of_sig' (ic.hSigPhi hpK)) ic.hΔ'))) dLem
  let sC3 := sC2.state.cutSig1 (.neg bk) hAllΓ1
    (allSigOrPi1_cons (isSigOrPi_of_sig' hbkSig)
      (allSigOrPi1_cons (isSigOrPi_of_sig' (ic.hSigPhi hpK)) ic.hΔ')) hNegBkSig
    sC2.handle (sC1.handle.lift sC2.ext)
  let sC4 := sC3.state.cutSig1 bk hAllΓ1
    (allSigOrPi1_cons (isSigOrPi_of_sig' (ic.hSigPhi hpK)) ic.hΔ') hbkSig
    sC3.handle (sP13.handle.lift (sC1.ext.trans (sC2.ext.trans sC3.ext)))
  -- Uniform `U^5` budget aggregation via `chain_sz`.
  have hSzSP := ic.hSuccSz huLo huHi k
  have hPK := ic.qSize_indPhi hpK
  have hPK1 := ic.qSize_indPhi hpK1
  have hPHi := ic.qSize_indPhi hHiP
  have hLeHi := ic.qSize_indLe hHiP
  have hNegSz : qSize (.neg bk) = 2 := by simp only [qSize, hbkSz]
  have hU := ic.hSeqU
  have h4W := ic.h4WU
  have hWLeU : ic.W ≤ ic.U := by have := ic.hWU; omega
  have hbN1 : seqSize (.neg bk :: ic.Γ1) (indPhi ic.m ic.env ic.φ pK1 :: ic.Δ') ≤ up5 ic.U :=
    le_up5 ic.hU20 (by simp only [seqSize, qListSize] at hU ⊢; omega)
  have hbN2 : seqSize (.neg bk :: ic.Γ1)
      (indPhi ic.m ic.env ic.φ pK :: indPhi ic.m ic.env ic.φ pK1 :: ic.Δ') ≤ up5 ic.U :=
    le_up5 ic.hU20 (by simp only [seqSize, qListSize] at hU ⊢; omega)
  have hbN3 : seqSize (.neg bk :: ic.Γ1)
      ([] ++ indPhi ic.m ic.env ic.φ pK1 :: indPhi ic.m ic.env ic.φ pK :: ic.Δ') ≤ up5 ic.U :=
    le_up5 ic.hU20 (by simp only [List.nil_append, seqSize, qListSize] at hU ⊢; omega)
  have hbN4 : polyCost ((consBitVecEquivPoly ic.φ 1400).eval ic.M')
      (indPhi ic.m ic.env ic.φ pK1 :: .neg bk :: ic.Γ1)
      (indPhi ic.m ic.env ic.φ pK :: ic.Δ') ≤ 27 * up5 ic.U :=
    polyCost_le_27_up5 ic.hU20 ic.hConsEqU (by simp only [seqSize, qListSize] at hU ⊢; omega)
  have hbN5 : seqSize (.neg bk :: ic.Γ1) (indPhi ic.m ic.env ic.φ pK :: ic.Δ') ≤ up5 ic.U :=
    le_up5 ic.hU20 (by simp only [seqSize, qListSize] at hU ⊢; omega)
  have hbP1 : 2 * (pairVars ic.bQ ic.W).length *
      (60 * (seqSize (ic.Γk k) (ic.Δk k) + 30) * (seqSize (ic.Γk k) (ic.Δk k) + 30) *
        (seqSize (ic.Γk k) (ic.Δk k) + 30)) ≤ 6480 * up5 ic.U := by
    rw [hPV.1]; exact applySubstSimult_le_6480_up5 ic.hU20 hWLeU (ic.hSeqΓk k)
  have hbP2 : [bk].length *
      (((succsP ++ [indLe ic.m ic.env ic.t hiPref, indPhi ic.m ic.env ic.φ pK1]).length + 1) *
        (qListSize [bk] +
          seqSize ((succsP ++ [indLe ic.m ic.env ic.t hiPref, indPhi ic.m ic.env ic.φ pK1]) ++ ic.Γ1)
            (indPhi ic.m ic.env ic.φ hiPref :: ic.Δ'))) ≤ up5 ic.U :=
    weakenAtL_le_up5 ic.hU20
      (by simp only [List.length_singleton]; have := ic.hU20; omega)
      (by
        simp only [succsP, List.length_append, List.length_cons, List.length_nil, accumList_length]
        omega)
      (by simp only [succsP, fSuccP, seqSize, qListSize_append, qListSize] at hU ⊢; omega)
  have hbP3 : (ic.W - k + 1) *
      (polyCost PBit (succsP ++ (indLe ic.m ic.env ic.t hiPref :: indPhi ic.m ic.env ic.φ pK1 :: bk :: ic.Γ1))
          (indPhi ic.m ic.env ic.φ hiPref :: ic.Δ') +
        qListSize succsP +
        seqSize (indLe ic.m ic.env ic.t hiPref :: indPhi ic.m ic.env ic.φ pK1 :: bk :: ic.Γ1)
          (indPhi ic.m ic.env ic.φ hiPref :: ic.Δ') + 10) ≤ 29 * up5 ic.U := by
    have hRe : polyCost PBit (succsP ++
            (indLe ic.m ic.env ic.t hiPref :: indPhi ic.m ic.env ic.φ pK1 :: bk :: ic.Γ1))
          (indPhi ic.m ic.env ic.φ hiPref :: ic.Δ') +
        qListSize succsP +
        seqSize (indLe ic.m ic.env ic.t hiPref :: indPhi ic.m ic.env ic.φ pK1 :: bk :: ic.Γ1)
          (indPhi ic.m ic.env ic.φ hiPref :: ic.Δ') + 10 =
        polyCost PBit (succsP ++
            (indLe ic.m ic.env ic.t hiPref :: indPhi ic.m ic.env ic.φ pK1 :: bk :: ic.Γ1))
          (indPhi ic.m ic.env ic.φ hiPref :: ic.Δ') +
        (qListSize succsP +
        seqSize (indLe ic.m ic.env ic.t hiPref :: indPhi ic.m ic.env ic.φ pK1 :: bk :: ic.Γ1)
          (indPhi ic.m ic.env ic.φ hiPref :: ic.Δ') + 10) := by omega
    rw [hRe]
    exact cutQFreeListL_le_29_up5 ic.hU20 (by have := ic.hWU; omega) ic.hSuccStepU
      (by simp only [succsP, fSuccP, seqSize, qListSize_append, qListSize] at hU ⊢; omega)
      (by simp only [succsP, fSuccP, seqSize, qListSize_append, qListSize] at hU ⊢; omega)
  have hbP4 : polyCost ((hiPrefLeTPoly ic.t).eval ic.M')
      (indPhi ic.m ic.env ic.φ pK1 :: bk :: ic.Γ1)
      (indPhi ic.m ic.env ic.φ hiPref :: ic.Δ') ≤ 27 * up5 ic.U :=
    polyCost_le_27_up5 ic.hU20 ic.hHiPrefU (by simp only [seqSize, qListSize] at hU ⊢; omega)
  have hbP5 : seqSize (indPhi ic.m ic.env ic.φ pK1 :: bk :: ic.Γ1)
      (indPhi ic.m ic.env ic.φ hiPref :: ic.Δ') ≤ up5 ic.U :=
    le_up5 ic.hU20 (by simp only [seqSize, qListSize] at hU ⊢; omega)
  have hbP6 : seqSize (bk :: ic.Γ1) (indPhi ic.m ic.env ic.φ pK1 :: ic.Δ') ≤ up5 ic.U :=
    le_up5 ic.hU20 (by simp only [seqSize, qListSize] at hU ⊢; omega)
  have hbP7 : seqSize (bk :: ic.Γ1)
      (indPhi ic.m ic.env ic.φ hiPref :: indPhi ic.m ic.env ic.φ pK1 :: ic.Δ') ≤ up5 ic.U :=
    le_up5 ic.hU20 (by simp only [seqSize, qListSize] at hU ⊢; omega)
  have hbP8 : seqSize (bk :: ic.Γ1)
      ([] ++ indPhi ic.m ic.env ic.φ pK1 :: indPhi ic.m ic.env ic.φ hiPref :: ic.Δ') ≤ up5 ic.U :=
    le_up5 ic.hU20 (by simp only [List.nil_append, seqSize, qListSize] at hU ⊢; omega)
  have hbP9 : seqSize (bk :: ic.Γ1) (indPhi ic.m ic.env ic.φ hiPref :: ic.Δ') ≤ up5 ic.U :=
    le_up5 ic.hU20 (by simp only [seqSize, qListSize] at hU ⊢; omega)
  have hbP10 : seqSize (bk :: ic.Γ1)
      (indPhi ic.m ic.env ic.φ pK :: indPhi ic.m ic.env ic.φ hiPref :: ic.Δ') ≤ up5 ic.U :=
    le_up5 ic.hU20 (by simp only [seqSize, qListSize] at hU ⊢; omega)
  have hbP11 : seqSize (bk :: ic.Γ1)
      ([] ++ indPhi ic.m ic.env ic.φ hiPref :: indPhi ic.m ic.env ic.φ pK :: ic.Δ') ≤ up5 ic.U :=
    le_up5 ic.hU20 (by simp only [List.nil_append, seqSize, qListSize] at hU ⊢; omega)
  have hbP12 : polyCost ((consBitVecEquivPoly ic.φ 1400).eval ic.M')
      (indPhi ic.m ic.env ic.φ hiPref :: bk :: ic.Γ1)
      (indPhi ic.m ic.env ic.φ pK :: ic.Δ') ≤ 27 * up5 ic.U :=
    polyCost_le_27_up5 ic.hU20 ic.hConsEqU (by simp only [seqSize, qListSize] at hU ⊢; omega)
  have hbP13 : seqSize (bk :: ic.Γ1) (indPhi ic.m ic.env ic.φ pK :: ic.Δ') ≤ up5 ic.U :=
    le_up5 ic.hU20 (by simp only [seqSize, qListSize] at hU ⊢; omega)
  have hbC1 : seqSize (.neg bk :: ic.Γ1) (bk :: indPhi ic.m ic.env ic.φ pK :: ic.Δ') ≤ up5 ic.U :=
    le_up5 ic.hU20 (by simp only [seqSize, qListSize] at hU ⊢; omega)
  have hbC2 : polyCost 10 ic.Γ1 (.neg bk :: bk :: indPhi ic.m ic.env ic.φ pK :: ic.Δ') ≤
      27 * up5 ic.U :=
    polyCost_le_27_up5 ic.hU20 (by have := ic.hU20; omega)
      (by simp only [seqSize, qListSize] at hU ⊢; omega)
  have hbC3 : seqSize ic.Γ1 (bk :: indPhi ic.m ic.env ic.φ pK :: ic.Δ') ≤ up5 ic.U :=
    le_up5 ic.hU20 (by simp only [seqSize, qListSize] at hU ⊢; omega)
  have hbC4 : seqSize ic.Γ1 (indPhi ic.m ic.env ic.φ pK :: ic.Δ') ≤ up5 ic.U :=
    le_up5 ic.hU20 (by simp only [seqSize, qListSize] at hU ⊢; omega)
  refine ⟨sC4.state, hExtN.trans (hExtNtoP.trans (sC1.ext.trans (sC2.ext.trans (sC3.ext.trans sC4.ext)))),
    sC4.handle, ?_⟩
  have hn1 : sN1.state.size ≤ st.size + 1 * up5 ic.U :=
    Nat.le_trans sN1.size_le (Nat.add_le_add_left (by simpa only [Nat.one_mul] using hbN1) st.size)
  have hn2 := chain_sz hn1 sN2.size_le (by simpa only [Nat.one_mul] using hbN2 : _ ≤ 1 * up5 ic.U)
  have hn3 := chain_sz hn2 sN3.size_le (by simpa only [Nat.one_mul] using hbN3 : _ ≤ 1 * up5 ic.U)
  have hn4 := chain_sz hn3 sN4.size_le hbN4
  have hn5 := chain_sz hn4 sN5.size_le (by simpa only [Nat.one_mul] using hbN5 : _ ≤ 1 * up5 ic.U)
  have hp1 := chain_sz hn5 sP1.size_le hbP1
  have hp2 := chain_sz hp1 sP2.size_le (by simpa only [Nat.one_mul] using hbP2 : _ ≤ 1 * up5 ic.U)
  have hp3 := chain_sz hp2 sP3.size_le hbP3
  have hp4 := chain_sz hp3 sP4.size_le hbP4
  have hp5 := chain_sz hp4 sP5.size_le (by simpa only [Nat.one_mul] using hbP5 : _ ≤ 1 * up5 ic.U)
  have hp6 := chain_sz hp5 sP6.size_le (by simpa only [Nat.one_mul] using hbP6 : _ ≤ 1 * up5 ic.U)
  have hp7 := chain_sz hp6 sP7.size_le (by simpa only [Nat.one_mul] using hbP7 : _ ≤ 1 * up5 ic.U)
  have hp8 := chain_sz hp7 sP8.size_le (by simpa only [Nat.one_mul] using hbP8 : _ ≤ 1 * up5 ic.U)
  have hp9 := chain_sz hp8 sP9.size_le (by simpa only [Nat.one_mul] using hbP9 : _ ≤ 1 * up5 ic.U)
  have hp10 := chain_sz hp9 sP10.size_le (by simpa only [Nat.one_mul] using hbP10 : _ ≤ 1 * up5 ic.U)
  have hp11 := chain_sz hp10 sP11.size_le (by simpa only [Nat.one_mul] using hbP11 : _ ≤ 1 * up5 ic.U)
  have hp12 := chain_sz hp11 sP12.size_le hbP12
  have hp13 := chain_sz hp12 sP13.size_le (by simpa only [Nat.one_mul] using hbP13 : _ ≤ 1 * up5 ic.U)
  have hc1 := chain_sz hp13 sC1.size_le (by simpa only [Nat.one_mul] using hbC1 : _ ≤ 1 * up5 ic.U)
  have hc2 := chain_sz hc1 sC2.size_le hbC2
  have hc3 := chain_sz hc2 sC3.size_le (by simpa only [Nat.one_mul] using hbC3 : _ ≤ 1 * up5 ic.U)
  have hc4 := chain_sz hc3 sC4.size_le (by simpa only [Nat.one_mul] using hbC4 : _ ≤ 1 * up5 ic.U)
  exact Nat.le_trans hc4 (Nat.add_le_add_left (Nat.mul_le_mul_right (up5 ic.U) (by decide)) st.size)

/-- Walk down `rem` bit positions from `prefVec tV ic.W` (`= 0`) to `prefVec tV (ic.W - rem)`
inside a single `GDAGState` in strictly additive DAG size `≤ rem * (15000 * up5 ic.U)`. -/
def gDagState_indWalk (ic : IndCtx) (st : GDAGState) (tV : BitVecQ ic.W) (htV : BitVecAtom tV)
    (tbl : IndTable ic st ic.W)
    (hdW : GDAGHandle st ic.Γ1 (indPhi ic.m ic.env ic.φ (prefVec tV ic.W) :: ic.Δ'))
    (hHiLe : ∀ (k : Nat) (hk : k < ic.W),
      GStarBounded 1
        (indPhi ic.m ic.env ic.φ (prefVec tV (k + 1)) :: tV ⟨k, hk⟩ :: ic.Γ1)
        (indLe ic.m ic.env ic.t (shiftVec k (consBit .top (shiftDown (k + 1) tV))) ::
          indPhi ic.m ic.env ic.φ (shiftVec k (consBit .top (shiftDown (k + 1) tV))) :: ic.Δ')
        (polyCost ((hiPrefLeTPoly ic.t).eval ic.M')
          (indPhi ic.m ic.env ic.φ (prefVec tV (k + 1)) :: tV ⟨k, hk⟩ :: ic.Γ1)
          (indPhi ic.m ic.env ic.φ (shiftVec k (consBit .top (shiftDown (k + 1) tV))) :: ic.Δ'))) :
    ∀ (rem : Nat), rem ≤ ic.W →
      GDAGStep st ic.Γ1 (indPhi ic.m ic.env ic.φ (prefVec tV (ic.W - rem)) :: ic.Δ')
        (rem * (15000 * up5 ic.U))
  | 0, _ =>
      ⟨st, .refl st, hdW.castR (by rw [Nat.sub_zero]),
        by simp only [Nat.zero_mul, Nat.add_zero, Nat.le_refl]⟩
  | r + 1, hr =>
      let prev := gDagState_indWalk ic st tV htV tbl hdW hHiLe r (by omega)
      let k := ic.W - (r + 1)
      have hk : k < ic.W := by dsimp only [k]; omega
      have hK1 : k + 1 = ic.W - r := by dsimp only [k]; omega
      let step := gDagState_indWalkStep ic prev.state tV htV k hk
        ((tbl.handle k hk).lift prev.ext) (prev.handle.castR (by rw [hK1])) (hHiLe k hk)
      ⟨step.state, prev.ext.trans step.ext, step.handle,
        by
          have h1 := prev.size_le
          have h2 := step.size_le
          rw [Nat.succ_mul r, ← Nat.add_assoc]
          exact Nat.le_trans h2 (Nat.add_le_add_right h1 _)⟩

/-- Uniform `U`-envelope polynomial (in `M'`) dominating every intermediate sequent size and
subproof budget in `gDag1_sigma1b_ind`. -/
def t12IndUPoly {ctx : Nat} (φ : BussForm (ctx + 1)) (t : PV1Term false ctx)
    (Γ Δ : List (BussForm ctx)) (pBase pStep : PolyBound) : PolyBound :=
  let pO0 := ((((PolyBound.const 35).mul PolyBound.id).add (PolyBound.const 40)).add
    ((PolyBound.const 16).mul PolyBound.id)).add (PolyBound.const 64)
  let pOT := ((termCongrPoly t).add ((PolyBound.const 16).mul PolyBound.id)).add (PolyBound.const 64)
  let pSeq := (((bussListSizePoly Γ).add (bussListSizePoly Δ)).add
    ((PolyBound.const 40).mul (atomDualPoly t t))).add
    (((PolyBound.mk 100 2).add ((PolyBound.const 4).mul (formSizePoly φ))).add
      (((PolyBound.const 3).mul (formSizePoly (.le (.var 0) (t.rename Fin.succ)))).add
        (((PolyBound.const 2).mul (formSizePoly (φ.subst (substZeroInPlace (succTerm (.var 0)))))).add
          (((PolyBound.const 2).mul (formSizePoly (.le (succTerm (.var 0)) (t.rename Fin.succ)))).add
            (((formSizePoly (φ.subst (substOne zeroTerm))).add
              (formSizePoly (φ.subst (substOne t)))).add (PolyBound.const 120))))))
  let pBud := (pBase.add pStep).add
    (((PolyBound.mk 45000 2).add (((PolyBound.const 2).mul (midLeTOfHiPoly t)).add (PolyBound.const 60))).add
      ((hiPrefLeTPoly t).add
        ((consBitVecEquivPoly φ 1400).add
          ((((PolyBound.const 2).mul
              (leSubstEquivPoly (substZeroInPlace (succTerm (.var 0))) succBitOraclePoly
                (.var 0) (t.rename Fin.succ))).add (PolyBound.const 60)).add
            ((substEquivPoly (substZeroInPlace (succTerm (.var 0))) succBitOraclePoly φ).add
              ((substEquivPoly (substOne zeroTerm) pO0 φ).add
                (substEquivPoly (substOne t) pOT φ)))))))
  (pSeq.add pBud).add (PolyBound.const 200)

/-- Polynomial envelope for the `T¹₂` `Σ^b_1-IND` DAG compiler `gDag1_sigma1b_ind`. -/
def t12IndPoly {ctx : Nat} (φ : BussForm (ctx + 1)) (t : PV1Term false ctx)
    (Γ Δ : List (BussForm ctx)) (pBase pStep : PolyBound) : PolyBound :=
  let pU := t12IndUPoly φ t Γ Δ pBase pStep
  let pU2 := pU.mul pU
  let pU3 := pU2.mul pU
  let pU6 := pU3.mul pU3
  ((PolyBound.const 30200).mul pU6).comp (PolyBound.id.add (termBitPoly t))

/-- Pure `Nat` helper: `30115 * (U * up5 U) ≤ ((PolyBound.const 30200).mul pU6).eval M'`
whenever `U ≤ pU.eval M'`. -/
private theorem t12Ind_final_arith (pU : PolyBound) (U M' : Nat) (hU : U ≤ pU.eval M') :
    30115 * (U * up5 U) ≤
      ((PolyBound.const 30200).mul (((pU.mul pU).mul pU).mul ((pU.mul pU).mul pU))).eval M' := by
  let V := pU.eval M'
  have hUV : U ≤ V := hU
  have h2 : U * U ≤ V * V := Nat.mul_le_mul hUV hUV
  have h3 : U * U * U ≤ V * V * V := Nat.mul_le_mul h2 hUV
  have h6 : U * up5 U ≤ (V * V * V) * (V * V * V) := by
    have hL : U * up5 U = (U * U * U) * (U * U * U) := by dsimp only [up5]; simp only [Nat.mul_assoc]
    rw [hL]; exact Nat.mul_le_mul h3 h3
  have hE : ((PolyBound.const 30200).mul (((pU.mul pU).mul pU).mul ((pU.mul pU).mul pU))).eval M' =
      (30200 + 1) * ((V * V * V) * (V * V * V)) := by
    simp only [PolyBound.eval_mul, PolyBound.eval_const, V]
  rw [hE]
  exact Nat.mul_le_mul (by decide) h6

/-- **`T¹₂` `Σ^b_1-IND` Binary-Doubling Compiler in DAG `G_1` (`gDag1_sigma1b_ind`):**
compiles the induction term `t` into a `W`-bit wire vector `tV`, builds all `W` doubling
handles `0 .. W - 1` inside a single `GDAGState` using Krajíček–Pudlák Lemma 2.1
(`applySubstSimult`, zero proof-DAG duplication), walks the `W` bits of `tV` from `0` to `tV`,
bridges `0 ↔ prefVec tV W` and `tV ↔ t`, and eliminates `circuitDefList` via `elimCircuitDef`. -/
def gDag1_sigma1b_ind {ctx : Nat} {m : Fin ctx → Nat}
    (env : ∀ i : Fin ctx, BitVecQ (m i)) (hA : ∀ i, BitVecAtom (env i))
    {M : Nat} (hM : maxBitBound m ≤ M)
    (φ : BussForm (ctx + 1)) (hφ : IsSigma1b φ = true)
    (t : PV1Term false ctx) (Γ Δ : List (BussForm ctx))
    (hΓ : AllSigma1b Γ) (hΔ : AllSigma1b Δ)
    (pBase pStep : PolyBound)
    (dBase : GDAGBounded 1 (translateSeqPol true m env Γ)
      (translateBussFormPol true m env (φ.subst (substOne zeroTerm)) :: translateSeqPol true m env Δ)
      (polyCost (pBase.eval M) (translateSeqPol true m env Γ)
        (translateBussFormPol true m env (φ.subst (substOne zeroTerm)) :: translateSeqPol true m env Δ)))
    (dStep : ∀ (q : BitVecQ (termWidth m t)), BitVecAtom q →
      ∀ {M₁ : Nat}, maxBitBound (consBounds (termWidth m t) m) ≤ M₁ →
        GDAGBounded 1
          (translateLePol true (consBounds (termWidth m t) m) (consBitVec q env)
            (succTerm (.var 0)) (t.rename Fin.succ) ::
            indPhi m env φ q :: translateSeqPol true m env Γ)
          (translateBussFormPol true (consBounds (termWidth m t) m) (consBitVec q env)
            (φ.subst (substZeroInPlace (succTerm (.var 0)))) :: translateSeqPol true m env Δ)
          (polyCost (pStep.eval M₁)
            (translateLePol true (consBounds (termWidth m t) m) (consBitVec q env)
              (succTerm (.var 0)) (t.rename Fin.succ) ::
              indPhi m env φ q :: translateSeqPol true m env Γ)
            (translateBussFormPol true (consBounds (termWidth m t) m) (consBitVec q env)
              (φ.subst (substZeroInPlace (succTerm (.var 0)))) :: translateSeqPol true m env Δ))) :
    GDAGBounded 1 (translateSeqPol true m env Γ)
      (translateBussFormPol true m env (φ.subst (substOne t)) :: translateSeqPol true m env Δ)
      (polyCost ((t12IndPoly φ t Γ Δ pBase pStep).eval M)
        (translateSeqPol true m env Γ)
        (translateBussFormPol true m env (φ.subst (substOne t)) :: translateSeqPol true m env Δ)) := by
  let rT := compileTerm QCircuit.empty m env t
  have hSpT := compileTerm_spec (fun _ => false) m env (fun i => bitVecQFree_of_atom (hA i))
    t QCircuit.empty
  let W := termWidth m t
  let pM := PolyBound.id.add (termBitPoly t)
  let M' := pM.eval M
  have hMM' : M ≤ M' := by
    have h1 := PolyBound.le_eval_add PolyBound.id (termBitPoly t) M
    rw [PolyBound.eval_id] at h1; dsimp only [M', pM]; omega
  have hWLe : W ≤ M' := by
    have h1 := PolyBound.le_eval_add PolyBound.id (termBitPoly t) M
    have h2 := Nat.le_trans (termWidth_le_poly m t) ((termBitPoly t).eval_mono hM)
    dsimp only [W, M', pM]; omega
  have hM' : maxBitBound m ≤ M' := Nat.le_trans hM hMM'
  have hMW : maxBitBound (consBounds W m) ≤ M' :=
    Nat.le_trans (maxBitBound_consBounds_le W m) (Nat.max_le.mpr ⟨hWLe, hM'⟩)
  let Γ' := translateSeqPol true m env Γ
  let Δ' := translateSeqPol true m env Δ
  let φ0 := translateBussFormPol true m env (φ.subst (substOne zeroTerm))
  let φT := translateBussFormPol true m env (φ.subst (substOne t))
  let ΔR := φT :: Δ'
  let bT := freshBase rT.circuit Γ' ΔR
  let Γ1 := circuitDefList rT.circuit bT ++ Γ'
  let tV : BitVecQ W := circuitBitVec bT rT.wires
  have htV : BitVecAtom tV := bitVecAtom_circuitBitVec bT _
  let bQ := Nat.max (envMaxFVar m env) (Nat.max (listMaxFVar Γ1) (listMaxFVar Δ'))
  have hAllΓ' : allSigOrPi 1 Γ' = true := by
    simp only [allSigOrPi, List.all_eq_true, Γ', translateSeqPol, List.mem_map]
    rintro f ⟨g, hg, rfl⟩
    exact isSigOrPi_of_sig'
      ((rank_translateBussFormPol g m env (fun i => bitVecQFree_of_atom (hA i))).1 (hΓ g hg))
  have hAllΔ' : allSigOrPi 1 Δ' = true := by
    simp only [allSigOrPi, List.all_eq_true, Δ', translateSeqPol, List.mem_map]
    rintro f ⟨d, hd, rfl⟩
    exact isSigOrPi_of_sig'
      ((rank_translateBussFormPol d m env (fun i => bitVecQFree_of_atom (hA i))).1 (hΔ d hd))
  have hSigφ0 : IsSigmaQ 1 φ0 = true :=
    (rank_translateBussFormPol (φ.subst (substOne zeroTerm)) m env
      (fun i => bitVecQFree_of_atom (hA i))).1 ((isSigma1b_subst _ φ).trans hφ)
  have hSigφT : IsSigmaQ 1 φT = true :=
    (rank_translateBussFormPol (φ.subst (substOne t)) m env
      (fun i => bitVecQFree_of_atom (hA i))).1 ((isSigma1b_subst _ φ).trans hφ)
  have hDefQF : rT.circuit.inputsQFree = true := hSpT.2.2.1 rfl
  have hMlT : rT.circuit.maxLeafSize ≤ 1 := by
    have h := hSpT.2.2.2.2
    have h0 : QCircuit.empty.maxLeafSize = 1 := rfl
    rw [h0] at h
    exact Nat.le_trans h (Nat.max_le.mpr ⟨Nat.le_refl 1, envMaxQSize_of_atom m env hA⟩)
  have hPackT : circuitPackBudget rT.circuit + rT.circuit.size ≤ 2 * (atomDualPoly t t).eval M' :=
    Nat.le_trans
      (circuitPack_plus_size_le rT.circuit (atomCircuitPoly t t) M
        (Nat.le_trans (Nat.le_trans hSpT.1 (by change 0 + _ ≤ _; omega))
          (Nat.le_trans (PolyBound.eval_mono _ hM) (eval_termSizePoly_le_atomCircuitPoly t M))) hMlT)
      (Nat.mul_le_mul_left 2 ((atomDualPoly t t).eval_mono hMM'))
  have hDefSz : qListSize (circuitDefList rT.circuit bT) ≤ 11 * rT.circuit.size := by
    have hDef := qListSize_circuitDefListAux_le bT rT.circuit.gatesRev
    have hMl : rT.circuit.gatesRev.length * (2 * rT.circuit.maxLeafSize + 9) ≤
        rT.circuit.gatesRev.length * 11 := Nat.mul_le_mul_left _ (by omega)
    dsimp only [circuitDefList, QCircuit.size] at hDef hMl ⊢
    rw [Nat.mul_comm 11]; exact Nat.le_trans hDef hMl
  have hΓ'Sz : qListSize Γ' ≤ (bussListSizePoly Γ).eval M' :=
    qListSize_translateSeqPol_le_buss env hA hM' Γ
  have hΔ'Sz : qListSize Δ' ≤ (bussListSizePoly Δ).eval M' :=
    qListSize_translateSeqPol_le_buss env hA hM' Δ
  have hΓ1Sz : qListSize Γ1 ≤
      (bussListSizePoly Γ).eval M' + 22 * (atomDualPoly t t).eval M' := by
    simp only [Γ1, qListSize_append]; omega
  have hSeqΓ1 : seqSize Γ1 Δ' ≤
      (bussListSizePoly Γ).eval M' + (bussListSizePoly Δ).eval M' +
        22 * (atomDualPoly t t).eval M' + 1 := by
    simp only [seqSize]; omega
  let pO0 := ((((PolyBound.const 35).mul PolyBound.id).add (PolyBound.const 40)).add
    ((PolyBound.const 16).mul PolyBound.id)).add (PolyBound.const 64)
  let pOT := ((termCongrPoly t).add ((PolyBound.const 16).mul PolyBound.id)).add (PolyBound.const 64)
  let pU := t12IndUPoly φ t Γ Δ pBase pStep
  let U := pU.eval M'
  -- Unpack `t12IndUPoly` monotonicity bounds into `U`.
  have hPSeqU :
      ((bussListSizePoly Γ).eval M' + (bussListSizePoly Δ).eval M' +
        40 * (atomDualPoly t t).eval M' +
        100 * (M' + 1) ^ 2 + 4 * (formSizePoly φ).eval M' +
        3 * (formSizePoly (.le (.var 0) (t.rename Fin.succ))).eval M' +
        2 * (formSizePoly (φ.subst (substZeroInPlace (succTerm (.var 0))))).eval M' +
        2 * (formSizePoly (.le (succTerm (.var 0)) (t.rename Fin.succ))).eval M' +
        (formSizePoly (φ.subst (substOne zeroTerm))).eval M' +
        (formSizePoly (φ.subst (substOne t))).eval M' + 120) +
      (pBase.eval M' + pStep.eval M' + 45000 * (M' + 1) ^ 2 +
        (2 * (midLeTOfHiPoly t).eval M' + 60) + (hiPrefLeTPoly t).eval M' +
        (consBitVecEquivPoly φ 1400).eval M' +
        (2 * (leSubstEquivPoly (substZeroInPlace (succTerm (.var 0))) succBitOraclePoly
          (.var 0) (t.rename Fin.succ)).eval M' + 60) +
        (substEquivPoly (substZeroInPlace (succTerm (.var 0))) succBitOraclePoly φ).eval M' +
        (substEquivPoly (substOne zeroTerm) pO0 φ).eval M' +
        (substEquivPoly (substOne t) pOT φ).eval M') + 200 ≤ U := by
    let pA := (((bussListSizePoly Γ).add (bussListSizePoly Δ)).add
        ((PolyBound.const 40).mul (atomDualPoly t t))).add
        (((PolyBound.mk 100 2).add ((PolyBound.const 4).mul (formSizePoly φ))).add
          (((PolyBound.const 3).mul (formSizePoly (.le (.var 0) (t.rename Fin.succ)))).add
            (((PolyBound.const 2).mul (formSizePoly (φ.subst (substZeroInPlace (succTerm (.var 0)))))).add
              (((PolyBound.const 2).mul (formSizePoly (.le (succTerm (.var 0)) (t.rename Fin.succ)))).add
                (((formSizePoly (φ.subst (substOne zeroTerm))).add
                  (formSizePoly (φ.subst (substOne t)))).add (PolyBound.const 120))))))
    let pB := (pBase.add pStep).add
        (((PolyBound.mk 45000 2).add (((PolyBound.const 2).mul (midLeTOfHiPoly t)).add (PolyBound.const 60))).add
          ((hiPrefLeTPoly t).add
            ((consBitVecEquivPoly φ 1400).add
              ((((PolyBound.const 2).mul
                  (leSubstEquivPoly (substZeroInPlace (succTerm (.var 0))) succBitOraclePoly
                    (.var 0) (t.rename Fin.succ))).add (PolyBound.const 60)).add
                ((substEquivPoly (substZeroInPlace (succTerm (.var 0))) succBitOraclePoly φ).add
                  ((substEquivPoly (substOne zeroTerm) pO0 φ).add
                    (substEquivPoly (substOne t) pOT φ)))))))
    have hA1 := PolyBound.le_eval_add pA pB M'
    have hA2 := PolyBound.le_eval_add (pA.add pB) (PolyBound.const 200) M'
    -- Bound each inner `add`/`mul`/`const` sum via `PolyBound.le_eval_add`.
    have hs1 := PolyBound.le_eval_add (bussListSizePoly Γ) (bussListSizePoly Δ) M'
    have hs2 := PolyBound.le_eval_add ((bussListSizePoly Γ).add (bussListSizePoly Δ))
      ((PolyBound.const 40).mul (atomDualPoly t t)) M'
    have hs3 := PolyBound.le_eval_add
      (((bussListSizePoly Γ).add (bussListSizePoly Δ)).add ((PolyBound.const 40).mul (atomDualPoly t t)))
      (((PolyBound.mk 100 2).add ((PolyBound.const 4).mul (formSizePoly φ))).add
        (((PolyBound.const 3).mul (formSizePoly (.le (.var 0) (t.rename Fin.succ)))).add
          (((PolyBound.const 2).mul (formSizePoly (φ.subst (substZeroInPlace (succTerm (.var 0)))))).add
            (((PolyBound.const 2).mul (formSizePoly (.le (succTerm (.var 0)) (t.rename Fin.succ)))).add
              (((formSizePoly (φ.subst (substOne zeroTerm))).add
                (formSizePoly (φ.subst (substOne t)))).add (PolyBound.const 120)))))) M'
    have hs4 := PolyBound.le_eval_add (PolyBound.mk 100 2) ((PolyBound.const 4).mul (formSizePoly φ)) M'
    have hs5 := PolyBound.le_eval_add ((PolyBound.mk 100 2).add ((PolyBound.const 4).mul (formSizePoly φ)))
      (((PolyBound.const 3).mul (formSizePoly (.le (.var 0) (t.rename Fin.succ)))).add
        (((PolyBound.const 2).mul (formSizePoly (φ.subst (substZeroInPlace (succTerm (.var 0)))))).add
          (((PolyBound.const 2).mul (formSizePoly (.le (succTerm (.var 0)) (t.rename Fin.succ)))).add
            (((formSizePoly (φ.subst (substOne zeroTerm))).add
              (formSizePoly (φ.subst (substOne t)))).add (PolyBound.const 120))))) M'
    have hs6 := PolyBound.le_eval_add ((PolyBound.const 3).mul (formSizePoly (.le (.var 0) (t.rename Fin.succ))))
      (((PolyBound.const 2).mul (formSizePoly (φ.subst (substZeroInPlace (succTerm (.var 0)))))).add
        (((PolyBound.const 2).mul (formSizePoly (.le (succTerm (.var 0)) (t.rename Fin.succ)))).add
          (((formSizePoly (φ.subst (substOne zeroTerm))).add
            (formSizePoly (φ.subst (substOne t)))).add (PolyBound.const 120)))) M'
    have hs7 := PolyBound.le_eval_add
      ((PolyBound.const 2).mul (formSizePoly (φ.subst (substZeroInPlace (succTerm (.var 0))))))
      (((PolyBound.const 2).mul (formSizePoly (.le (succTerm (.var 0)) (t.rename Fin.succ)))).add
        (((formSizePoly (φ.subst (substOne zeroTerm))).add
          (formSizePoly (φ.subst (substOne t)))).add (PolyBound.const 120))) M'
    have hs8 := PolyBound.le_eval_add
      ((PolyBound.const 2).mul (formSizePoly (.le (succTerm (.var 0)) (t.rename Fin.succ))))
      (((formSizePoly (φ.subst (substOne zeroTerm))).add
        (formSizePoly (φ.subst (substOne t)))).add (PolyBound.const 120)) M'
    have hs9 := PolyBound.le_eval_add
      ((formSizePoly (φ.subst (substOne zeroTerm))).add (formSizePoly (φ.subst (substOne t))))
      (PolyBound.const 120) M'
    have hs10 := PolyBound.le_eval_add (formSizePoly (φ.subst (substOne zeroTerm)))
      (formSizePoly (φ.subst (substOne t))) M'
    have hb1 := PolyBound.le_eval_add pBase pStep M'
    have hb2 := PolyBound.le_eval_add (pBase.add pStep)
      (((PolyBound.mk 45000 2).add (((PolyBound.const 2).mul (midLeTOfHiPoly t)).add (PolyBound.const 60))).add
        ((hiPrefLeTPoly t).add
          ((consBitVecEquivPoly φ 1400).add
            ((((PolyBound.const 2).mul
                (leSubstEquivPoly (substZeroInPlace (succTerm (.var 0))) succBitOraclePoly
                  (.var 0) (t.rename Fin.succ))).add (PolyBound.const 60)).add
              ((substEquivPoly (substZeroInPlace (succTerm (.var 0))) succBitOraclePoly φ).add
                ((substEquivPoly (substOne zeroTerm) pO0 φ).add
                  (substEquivPoly (substOne t) pOT φ))))))) M'
    have hb3 := PolyBound.le_eval_add
      ((PolyBound.mk 45000 2).add (((PolyBound.const 2).mul (midLeTOfHiPoly t)).add (PolyBound.const 60)))
      ((hiPrefLeTPoly t).add
        ((consBitVecEquivPoly φ 1400).add
          ((((PolyBound.const 2).mul
              (leSubstEquivPoly (substZeroInPlace (succTerm (.var 0))) succBitOraclePoly
                (.var 0) (t.rename Fin.succ))).add (PolyBound.const 60)).add
            ((substEquivPoly (substZeroInPlace (succTerm (.var 0))) succBitOraclePoly φ).add
              ((substEquivPoly (substOne zeroTerm) pO0 φ).add
                (substEquivPoly (substOne t) pOT φ)))))) M'
    have hb4 := PolyBound.le_eval_add (PolyBound.mk 45000 2)
      (((PolyBound.const 2).mul (midLeTOfHiPoly t)).add (PolyBound.const 60)) M'
    have hb5 := PolyBound.le_eval_add ((PolyBound.const 2).mul (midLeTOfHiPoly t)) (PolyBound.const 60) M'
    have hb6 := PolyBound.le_eval_add (hiPrefLeTPoly t)
      ((consBitVecEquivPoly φ 1400).add
        ((((PolyBound.const 2).mul
            (leSubstEquivPoly (substZeroInPlace (succTerm (.var 0))) succBitOraclePoly
              (.var 0) (t.rename Fin.succ))).add (PolyBound.const 60)).add
          ((substEquivPoly (substZeroInPlace (succTerm (.var 0))) succBitOraclePoly φ).add
            ((substEquivPoly (substOne zeroTerm) pO0 φ).add
              (substEquivPoly (substOne t) pOT φ))))) M'
    have hb7 := PolyBound.le_eval_add (consBitVecEquivPoly φ 1400)
      ((((PolyBound.const 2).mul
          (leSubstEquivPoly (substZeroInPlace (succTerm (.var 0))) succBitOraclePoly
            (.var 0) (t.rename Fin.succ))).add (PolyBound.const 60)).add
        ((substEquivPoly (substZeroInPlace (succTerm (.var 0))) succBitOraclePoly φ).add
          ((substEquivPoly (substOne zeroTerm) pO0 φ).add
            (substEquivPoly (substOne t) pOT φ)))) M'
    have hb8 := PolyBound.le_eval_add
      (((PolyBound.const 2).mul
        (leSubstEquivPoly (substZeroInPlace (succTerm (.var 0))) succBitOraclePoly
          (.var 0) (t.rename Fin.succ))).add (PolyBound.const 60))
      ((substEquivPoly (substZeroInPlace (succTerm (.var 0))) succBitOraclePoly φ).add
        ((substEquivPoly (substOne zeroTerm) pO0 φ).add
          (substEquivPoly (substOne t) pOT φ))) M'
    have hb9 := PolyBound.le_eval_add
      ((PolyBound.const 2).mul
        (leSubstEquivPoly (substZeroInPlace (succTerm (.var 0))) succBitOraclePoly
          (.var 0) (t.rename Fin.succ))) (PolyBound.const 60) M'
    have hb10 := PolyBound.le_eval_add
      (substEquivPoly (substZeroInPlace (succTerm (.var 0))) succBitOraclePoly φ)
      ((substEquivPoly (substOne zeroTerm) pO0 φ).add (substEquivPoly (substOne t) pOT φ)) M'
    have hb11 := PolyBound.le_eval_add (substEquivPoly (substOne zeroTerm) pO0 φ)
      (substEquivPoly (substOne t) pOT φ) M'
    simp only [PolyBound.eval_mul, PolyBound.eval_const] at hs2 hs4 hs6 hs7 hs8 hs9 hb4 hb5 hb9 hA2
    have hE100 : (PolyBound.mk 100 2).eval M' = 100 * (M' + 1) ^ 2 := rfl
    have hE45k : (PolyBound.mk 45000 2).eval M' = 45000 * (M' + 1) ^ 2 := rfl
    rw [hE100] at hs4
    rw [hE45k] at hb4
    have hUeq : U = ((pA.add pB).add (PolyBound.const 200)).eval M' := rfl
    rw [hUeq]
    have hs3' : (((bussListSizePoly Γ).add (bussListSizePoly Δ)).add
        ((PolyBound.const 40).mul (atomDualPoly t t))).eval M' +
        (((PolyBound.mk 100 2).add ((PolyBound.const 4).mul (formSizePoly φ))).add
          (((PolyBound.const 3).mul (formSizePoly (.le (.var 0) (t.rename Fin.succ)))).add
            (((PolyBound.const 2).mul (formSizePoly (φ.subst (substZeroInPlace (succTerm (.var 0)))))).add
              (((PolyBound.const 2).mul (formSizePoly (.le (succTerm (.var 0)) (t.rename Fin.succ)))).add
                (((formSizePoly (φ.subst (substOne zeroTerm))).add
                  (formSizePoly (φ.subst (substOne t)))).add (PolyBound.const 120)))))).eval M' ≤
        pA.eval M' := hs3
    have hb2' : (pBase.add pStep).eval M' +
        (((PolyBound.mk 45000 2).add (((PolyBound.const 2).mul (midLeTOfHiPoly t)).add (PolyBound.const 60))).add
          ((hiPrefLeTPoly t).add
            ((consBitVecEquivPoly φ 1400).add
              ((((PolyBound.const 2).mul
                  (leSubstEquivPoly (substZeroInPlace (succTerm (.var 0))) succBitOraclePoly
                    (.var 0) (t.rename Fin.succ))).add (PolyBound.const 60)).add
                ((substEquivPoly (substZeroInPlace (succTerm (.var 0))) succBitOraclePoly φ).add
                  ((substEquivPoly (substOne zeroTerm) pO0 φ).add
                    (substEquivPoly (substOne t) pOT φ))))))).eval M' ≤
        pB.eval M' := hb2
    omega
  have hSq1 : 2 * ((W + 1) * (16 * (W + 1) + 30)) ≤ 100 * (M' + 1) ^ 2 := by
    have h1 : W + 1 ≤ M' + 1 := by omega
    have h2 : 16 * (W + 1) + 30 ≤ 50 * (M' + 1) := by omega
    have hm := Nat.mul_le_mul h1 h2
    have hre : (M' + 1) * (50 * (M' + 1)) = 50 * (M' + 1) ^ 2 := by
      rw [Nat.pow_two, Nat.mul_left_comm]
    rw [hre] at hm
    have hm2 := Nat.mul_le_mul_left 2 hm
    rwa [← Nat.mul_assoc 2 50] at hm2
  have hSq2 : (W + 3) * (3000 * (W + 1) + 12000) ≤ 45000 * (M' + 1) ^ 2 := by
    have h1 : W + 3 ≤ 3 * (M' + 1) := by omega
    have h2 : 3000 * (W + 1) + 12000 ≤ 15000 * (M' + 1) := by omega
    have hm := Nat.mul_le_mul h1 h2
    have hre : 3 * (M' + 1) * (15000 * (M' + 1)) = 45000 * (M' + 1) ^ 2 := by
      rw [Nat.pow_two, Nat.mul_assoc 3, Nat.mul_left_comm (M' + 1) 15000, ← Nat.mul_assoc 3 15000]
    rwa [hre] at hm
  have hW1Sq : W + 1 ≤ 100 * (M' + 1) ^ 2 := by
    have h1 : W + 1 ≤ M' + 1 := by omega
    have h2 : M' + 1 ≤ (M' + 1) ^ 2 := by
      rw [Nat.pow_two]; exact Nat.le_mul_of_pos_right _ (by omega)
    exact Nat.le_trans h1 (Nat.le_trans h2 (Nat.le_mul_of_pos_left _ (by decide)))
  let ic : IndCtx := {
    ctx := ctx, m := m, env := env, hA := hA, M' := M', hM' := hM',
    φ := φ, hφ := hφ, t := t, W := W, hW := rfl, hWLe := hWLe,
    bT := bT, bQ := bQ, hEnvQ := Nat.le_max_left _ _,
    Γ' := Γ', Δ' := Δ', hΓ' := hAllΓ', hΔ' := hAllΔ', hDefQF := hDefQF,
    Γ1 := Γ1, hΓ1Def := rfl,
    hMaxΓ1 := Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_right _ _),
    hMaxΔ' := Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _),
    U := U, hU20 := by omega, hWU := by omega,
    hSeqU := by omega, hSuccStepU := by omega, hMidLeU := by omega,
    hHiPrefU := by omega, hConsEqU := by omega, hLeSubstU := by omega,
    hPhiSubstU := by omega }
  -- 1. Base (`Γ1 ⊢ indPhi (prefVec tV W) :: Δ'`): bridge `φ[0]` via `o0`.
  have hFullBot : prefVec tV W = fun _ => .bot := prefVec_full tV
  let o0 : SubstOracle (substOne zeroTerm) pO0 (consBounds W m) (consBitVec (prefVec tV W) env)
      m env M' Γ1 :=
    SubstOracle.ofSubstOne hA hM'
      (p₀ := ((PolyBound.const 35).mul PolyBound.id).add (PolyBound.const 40))
      (v₀ := prefVec tV W) (u := zeroTerm)
      (fun {c' cTot b'} _ex' {Γ'' Δ''} B'' _hS _hD' dB => by
        let wZ := circuitBitVec b' (compileTerm c' m env zeroTerm).wires
        have hwZ : BitVecAtom wZ := bitVecAtom_circuitBitVec b' _
        have hW0 : termWidth m (zeroTerm (ctx := ctx)) = 0 := rfl
        let dAcc := g0StarBAccumCuts (Γ := Γ'') (Δ := Δ'')
          (bvBitEq wZ (prefVec tV W)) (isQFree_bvBitEq hwZ (bitVecAtom_prefVec htV W))
          20 7 B'' (Nat.max (termWidth m zeroTerm) W)
          (fun j _ => Nat.le_of_eq (qSize_bvBitEq hwZ (bitVecAtom_prefVec htV W) j))
          (fun j _ => by
            have hEq : bvBitEq wZ (prefVec tV W) j = qIff .bot .bot := by
              rw [hFullBot]
              dsimp only [bvBitEq, bitAt, wZ]
              have h0 : ¬ j < termWidth m (zeroTerm (ctx := ctx)) := by rw [hW0]; omega
              simp only [h0, ↓reduceDIte]
              by_cases hj : j < W <;> simp only [hj, ↓reduceDIte]
            rw [hEq]; exact gStarB_qIff_bot_bot (accumList (bvBitEq wZ (prefVec tV W)) j ++ Γ'') Δ'') dB
        refine dAcc.mono (Nat.add_le_add_left (polyCost_mono ?_ Γ'' Δ'') B'')
        have h1 := PolyBound.le_eval_add ((PolyBound.const 35).mul PolyBound.id) (PolyBound.const 40) M'
        rw [PolyBound.eval_mul, PolyBound.eval_const, PolyBound.eval_id, PolyBound.eval_const] at h1
        have h0W : Nat.max 0 W = W := Nat.zero_max W
        rw [hW0, h0W]; omega)
  let dFrom0 := (g1StarB_translate_subst_equiv (substOne zeroTerm) pO0 φ hφ
    (consBitVec (prefVec tV W) env) env (bitVecAtom_consBitVec (bitVecAtom_prefVec htV W) hA) hA
    hMW hM' (Γ := Γ1) (Δ := Δ') o0).1
  let s0 := GDAGState.empty.appendBounded dBase
  let s1 := s0.state.weakenAtL [] (circuitDefList rT.circuit bT) Γ' (φ0 :: Δ')
    rfl (allSigOrPi1_of_forall_isQFree fun f hf => isQFree_mem_circuitDefListAux bT hDefQF f hf)
    hAllΓ' (allSigOrPi1_cons (isSigOrPi_of_sig' hSigφ0) hAllΔ') s0.handle
  let s2 := s1.state.weakenR (indPhi m env φ (prefVec tV W))
    (isSigOrPi_of_sig' (ic.hSigPhi (bitVecAtom_prefVec htV W))) ic.hAllΓ1
    (allSigOrPi1_cons (isSigOrPi_of_sig' hSigφ0) hAllΔ') s1.handle
  let s3 := s2.state.exchangeR (Δ₁ := []) (indPhi m env φ (prefVec tV W)) φ0 ic.hAllΓ1
    (allSigOrPi1_cons (isSigOrPi_of_sig' hSigφ0)
      (allSigOrPi1_cons (isSigOrPi_of_sig' (ic.hSigPhi (bitVecAtom_prefVec htV W))) hAllΔ')) s2.handle
  let s4 := s3.state.appendGStarB (allSigOrPi1_cons (isSigOrPi_of_sig' hSigφ0) ic.hAllΓ1)
    (allSigOrPi1_cons (isSigOrPi_of_sig' (ic.hSigPhi (bitVecAtom_prefVec htV W))) hAllΔ') dFrom0
  let s5 := s4.state.cutSig1 φ0 ic.hAllΓ1
    (allSigOrPi1_cons (isSigOrPi_of_sig' (ic.hSigPhi (bitVecAtom_prefVec htV W))) hAllΔ') hSigφ0
    (s3.handle.lift s4.ext) s4.handle
  -- 2. Build the `W`-level binary-doubling table inside `s5.state`.
  let dStep0 := dStep (bvFVars bQ W) (bitVecAtom_bvFVars bQ W) hMW
  let sTbl := gDagState_indDoubleTable ic s5.state (pStep.eval M') (by dsimp only [ic]; omega) dStep0 W (Nat.le_refl W)
  -- 3. Walk down all `W` bits from `prefVec tV W` (`= 0`) to `prefVec tV 0` (`= tV`).
  let sWalk := gDagState_indWalk ic sTbl.state tV htV sTbl.table (s5.handle.lift sTbl.ext)
    (fun k hk =>
      g1StarB_hiPref_le_t env hA hM' t bT hk hWLe
        (Γ := indPhi m env φ (prefVec tV (k + 1)) :: tV ⟨k, hk⟩ :: Γ1)
        (Δ := indPhi m env φ (shiftVec k (consBit .top (shiftDown (k + 1) tV))) :: Δ')
        (fun _ hf => List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_append_left _ hf)))
        (List.mem_cons_of_mem _ List.mem_cons_self))
    W (Nat.le_refl W)
  have hPref0 : prefVec tV (W - W) = tV := by rw [Nat.sub_self]; exact prefVec_zero tV
  let hdT : GDAGHandle sWalk.state Γ1 (indPhi m env φ tV :: Δ') :=
    sWalk.handle.castR (by rw [hPref0])
  -- 4. Bridge `indPhi tV → φ[t]` via `oT` and eliminate `circuitDefList rT.circuit bT`.
  let oT : SubstOracle (substOne t) pOT (consBounds W m) (consBitVec tV env) m env M' Γ1 :=
    SubstOracle.ofSubstOne hA hM' (p₀ := termCongrPoly t) (v₀ := tV) (u := t)
      (fun {c' cTot b'} ex' {_ _} B' hS hD' dB =>
        g0StarB_compileTerm_sameEnv_congr t env hA M' hM' ex' ⟨[], rfl⟩ B' hD'
          (fun _ h => hS _ (List.mem_append_left _ h)) dB)
  let dToT := (g1StarB_translate_subst_equiv (substOne t) pOT φ hφ
    (consBitVec tV env) env (bitVecAtom_consBitVec htV hA) hA hMW hM' (Γ := Γ1) (Δ := Δ') oT).2
  let sF1 := sWalk.state.weakenR φT (isSigOrPi_of_sig' hSigφT) ic.hAllΓ1
    (allSigOrPi1_cons (isSigOrPi_of_sig' (ic.hSigPhi htV)) hAllΔ') hdT
  let sF2 := sF1.state.exchangeR (Δ₁ := []) φT (indPhi m env φ tV) ic.hAllΓ1
    (allSigOrPi1_cons (isSigOrPi_of_sig' (ic.hSigPhi htV))
      (allSigOrPi1_cons (isSigOrPi_of_sig' hSigφT) hAllΔ')) sF1.handle
  let sF3 := sF2.state.appendGStarB
    (allSigOrPi1_cons (isSigOrPi_of_sig' (ic.hSigPhi htV)) ic.hAllΓ1)
    (allSigOrPi1_cons (isSigOrPi_of_sig' hSigφT) hAllΔ') dToT
  let sF4 := sF3.state.cutSig1 (indPhi m env φ tV) ic.hAllΓ1
    (allSigOrPi1_cons (isSigOrPi_of_sig' hSigφT) hAllΔ') (ic.hSigPhi htV)
    (sF2.handle.lift sF3.ext) sF3.handle
  let sElim := sF4.state.elimCircuitDef rT.circuit bT Γ' ΔR hAllΓ'
    (allSigOrPi1_cons (isSigOrPi_of_sig' hSigφT) hAllΔ') hDefQF (Nat.le_max_left _ _)
    (usesVarQ_false_of_listMaxFVar_le (Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_right _ _)))
    (usesVarQ_false_of_listMaxFVar_le (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _)))
    sF4.handle
  -- 5. Extract `GDAGProof 1 Γ' ΔR` and bound its size by `30115 * U^6 ≤ polyCost (t12IndPoly ...)`.
  refine (GDAGState.extract sElim.handle).mono ?_
  have hSzφ0 : qSize φ0 ≤ (formSizePoly (φ.subst (substOne zeroTerm))).eval M' :=
    qSize_translateBussFormPol_atom_le true env hA hM' (φ.subst (substOne zeroTerm))
  have hSzφT : qSize φT ≤ (formSizePoly (φ.subst (substOne t))).eval M' :=
    qSize_translateBussFormPol_atom_le true env hA hM' (φ.subst (substOne t))
  have hSzPW : qSize (indPhi m env φ (prefVec tV W)) ≤ (formSizePoly φ).eval M' :=
    ic.qSize_indPhi (bitVecAtom_prefVec htV W)
  have hSzPT : qSize (indPhi m env φ tV) ≤ (formSizePoly φ).eval M' :=
    ic.qSize_indPhi htV
  have hU20 : 20 ≤ U := ic.hU20
  have hDefLen : (circuitDefList rT.circuit bT).length ≤ U := by
    have hL := length_le_qListSize (circuitDefList rT.circuit bT); omega
  have hBaseLeU : pBase.eval M ≤ U :=
    Nat.le_trans (pBase.eval_mono hMM') (by omega)
  have hb0 : polyCost (pBase.eval M) Γ' (φ0 :: Δ') ≤ 27 * up5 U :=
    polyCost_le_27_up5 hU20 hBaseLeU (by simp only [seqSize, qListSize]; omega)
  have hb1 : (circuitDefList rT.circuit bT).length *
      ((([] : List QForm).length + 1) *
        (qListSize (circuitDefList rT.circuit bT) + seqSize ([] ++ Γ') (φ0 :: Δ'))) ≤ up5 U :=
    weakenAtL_le_up5 hU20 hDefLen (by simp only [List.length_nil]; omega)
      (by simp only [List.nil_append, seqSize, qListSize]; omega)
  have hb2 : seqSize Γ1 (indPhi m env φ (prefVec tV W) :: φ0 :: Δ') ≤ up5 U :=
    le_up5 hU20 (by simp only [seqSize, qListSize]; omega)
  have hb3 : seqSize Γ1 ([] ++ φ0 :: indPhi m env φ (prefVec tV W) :: Δ') ≤ up5 U :=
    le_up5 hU20 (by simp only [List.nil_append, seqSize, qListSize]; omega)
  have hb4 : polyCost ((substEquivPoly (substOne zeroTerm) pO0 φ).eval M')
      (φ0 :: Γ1) (indPhi m env φ (prefVec tV W) :: Δ') ≤ 27 * up5 U :=
    polyCost_le_27_up5 hU20 (by omega) (by simp only [seqSize, qListSize]; omega)
  have hb5 : seqSize Γ1 (indPhi m env φ (prefVec tV W) :: Δ') ≤ up5 U :=
    le_up5 hU20 (by simp only [seqSize, qListSize]; omega)
  have hbF1 : seqSize Γ1 (φT :: indPhi m env φ tV :: Δ') ≤ up5 U :=
    le_up5 hU20 (by simp only [seqSize, qListSize]; omega)
  have hbF2 : seqSize Γ1 ([] ++ indPhi m env φ tV :: φT :: Δ') ≤ up5 U :=
    le_up5 hU20 (by simp only [List.nil_append, seqSize, qListSize]; omega)
  have hbF3 : polyCost ((substEquivPoly (substOne t) pOT φ).eval M')
      (indPhi m env φ tV :: Γ1) (φT :: Δ') ≤ 27 * up5 U :=
    polyCost_le_27_up5 hU20 (by omega) (by simp only [seqSize, qListSize]; omega)
  have hbF4 : seqSize Γ1 (φT :: Δ') ≤ up5 U :=
    le_up5 hU20 (by simp only [seqSize, qListSize]; omega)
  have hbElim : polyCost (2 * circuitPackBudget rT.circuit) Γ' ΔR ≤ 27 * up5 U :=
    polyCost_le_27_up5 hU20 (by omega) (by dsimp only [ΔR]; simp only [seqSize, qListSize]; omega)
  have hEmpty : GDAGState.empty.size = 0 := rfl
  have hz0 : s0.state.size ≤ 0 + 27 * up5 U := by
    rw [← hEmpty]; exact Nat.le_trans s0.size_le (Nat.add_le_add_left hb0 _)
  have hz1 := chain_sz hz0 s1.size_le (by simpa only [Nat.one_mul] using hb1 : _ ≤ 1 * up5 U)
  have hz2 := chain_sz hz1 s2.size_le (by simpa only [Nat.one_mul] using hb2 : _ ≤ 1 * up5 U)
  have hz3 := chain_sz hz2 s3.size_le (by simpa only [Nat.one_mul] using hb3 : _ ≤ 1 * up5 U)
  have hz4 := chain_sz hz3 s4.size_le hb4
  have hz5 := chain_sz hz4 s5.size_le (by simpa only [Nat.one_mul] using hb5 : _ ≤ 1 * up5 U)
  have hTblB : W * (15000 * up5 U) ≤ (W * 15000) * up5 U := by
    rw [Nat.mul_assoc]
  have hzTbl := chain_sz hz5 sTbl.size_le hTblB
  have hzWalk := chain_sz hzTbl sWalk.size_le hTblB
  have hzF1 := chain_sz hzWalk sF1.size_le (by simpa only [Nat.one_mul] using hbF1 : _ ≤ 1 * up5 U)
  have hzF2 := chain_sz hzF1 sF2.size_le (by simpa only [Nat.one_mul] using hbF2 : _ ≤ 1 * up5 U)
  have hzF3 := chain_sz hzF2 sF3.size_le hbF3
  have hzF4 := chain_sz hzF3 sF4.size_le (by simpa only [Nat.one_mul] using hbF4 : _ ≤ 1 * up5 U)
  have hzElim := chain_sz hzF4 sElim.size_le hbElim
  have hCoef : 27 + 1 + 1 + 1 + 27 + 1 + W * 15000 + W * 15000 + 1 + 1 + 27 + 1 + 27 ≤
      30115 * U := by
    have hWU : W ≤ U := by have := ic.hWU; omega
    have hU20 := ic.hU20
    omega
  have hTot1 : sElim.state.size ≤ 30115 * (U * up5 U) := by
    simp only [Nat.zero_add] at hzElim
    have hMul := Nat.mul_le_mul_right (up5 U) hCoef
    rw [Nat.mul_assoc 30115 U (up5 U)] at hMul
    exact Nat.le_trans hzElim hMul
  have hTot2 := t12Ind_final_arith pU U M' (Nat.le_refl U)
  have hComp := PolyBound.le_eval_comp
    ((PolyBound.const 30200).mul (((pU.mul pU).mul pU).mul ((pU.mul pU).mul pU))) pM M
  exact Nat.le_trans (Nat.le_trans hTot1 (Nat.le_trans hTot2 hComp))
    (le_polyCost ((t12IndPoly φ t Γ Δ pBase pStep).eval M) Γ' ΔR)

/-! ## Section 2: `T¹₂` Quantifier Rules in `G_1` -/

/-- Indexed DAG right-introduction of a finite conjunction `qConj (ys.map f)` from proofs of each
member `y ∈ ys`, avoiding `Prop`-to-`Type` elimination on `List.mem_map`. -/
def gDagB_qConjR_map {α : Type} {Γ Δ : List QForm} (f : α → QForm) (P : Nat)
    (hΓ : allSigOrPi 1 Γ = true) (hΔ : allSigOrPi 1 Δ = true) :
    ∀ (ys : List α),
      (∀ y ∈ ys, IsSigmaQ 1 (f y) = true) →
      (∀ y ∈ ys, GDAGBounded 1 Γ (f y :: Δ) (polyCost P Γ (f y :: Δ))) →
      GDAGBounded 1 Γ (qConj (ys.map f) :: Δ)
        (polyCost (ys.length * (P + 3) + 2) Γ (qConj (ys.map f) :: Δ))
  | [], _, _ =>
      (gStarBToGDagB hΓ (allSigOrPi1_cons rfl hΔ) (gStarB_topR_poly List.mem_cons_self)).mono
        (polyCost_mono (by simp only [List.length_nil]; omega) _ _)
  | y :: rest, hSig, hMem => by
      have hfS := hSig y List.mem_cons_self
      have hRestS : ∀ z ∈ rest, IsSigmaQ 1 (f z) = true := fun z hz => hSig z (List.mem_cons_of_mem _ hz)
      have hConjSig : ∀ xs : List α, (∀ z ∈ xs, IsSigmaQ 1 (f z) = true) →
          IsSigmaQ 1 (qConj (xs.map f)) = true := by
        intro xs; induction xs with
        | nil => intro _; rfl
        | cons a bs ih =>
            intro h
            exact isSigmaQ_and_succ (h a List.mem_cons_self)
              (ih fun z hz => h z (List.mem_cons_of_mem _ hz))
      have hAndS : IsSigmaQ 1 (.and (f y) (qConj (rest.map f))) = true :=
        isSigmaQ_and_succ hfS (hConjSig rest hRestS)
      let d1 := hMem y List.mem_cons_self
      let d2 := gDagB_qConjR_map f P hΓ hΔ rest hRestS (fun z hz => hMem z (List.mem_cons_of_mem _ hz))
      refine (gDagB_andR_poly (f y) (qConj (rest.map f)) (isSigOrPi_of_sig' hAndS) hΓ hΔ d1 d2).mono
        (polyCost_mono ?_ _ _)
      simp only [List.length_cons, Nat.add_mul, Nat.one_mul]; omega

/-- Indexed DAG left-elimination of a finite disjunction `qDisj (ys.map f)` from proofs of each
member `y ∈ ys`, avoiding `Prop`-to-`Type` elimination on `List.mem_map`. -/
def gDagB_qDisjL_map {α : Type} {Γ Δ : List QForm} (f : α → QForm) (P : Nat)
    (hΓ : allSigOrPi 1 Γ = true) (hΔ : allSigOrPi 1 Δ = true) :
    ∀ (ys : List α),
      (∀ y ∈ ys, IsSigmaQ 1 (f y) = true) →
      (∀ y ∈ ys, GDAGBounded 1 (f y :: Γ) Δ (polyCost P (f y :: Γ) Δ)) →
      GDAGBounded 1 (qDisj (ys.map f) :: Γ) Δ
        (polyCost (ys.length * (P + 3) + 2) (qDisj (ys.map f) :: Γ) Δ)
  | [], _, _ =>
      (gStarBToGDagB (allSigOrPi1_cons rfl hΓ) hΔ (gStarB_botL_poly List.mem_cons_self)).mono
        (polyCost_mono (by simp only [List.length_nil]; omega) _ _)
  | y :: rest, hSig, hMem => by
      have hfS := hSig y List.mem_cons_self
      have hRestS : ∀ z ∈ rest, IsSigmaQ 1 (f z) = true := fun z hz => hSig z (List.mem_cons_of_mem _ hz)
      have hDisjSig : ∀ xs : List α, (∀ z ∈ xs, IsSigmaQ 1 (f z) = true) →
          IsSigmaQ 1 (qDisj (xs.map f)) = true := by
        intro xs; induction xs with
        | nil => intro _; rfl
        | cons a bs ih =>
            intro h
            exact isSigmaQ_or_succ (h a List.mem_cons_self)
              (ih fun z hz => h z (List.mem_cons_of_mem _ hz))
      have hOrS : IsSigmaQ 1 (.or (f y) (qDisj (rest.map f))) = true :=
        isSigmaQ_or_succ hfS (hDisjSig rest hRestS)
      let d1 := hMem y List.mem_cons_self
      let d2 := gDagB_qDisjL_map f P hΓ hΔ rest hRestS (fun z hz => hMem z (List.mem_cons_of_mem _ hz))
      refine (gDagB_orL_poly (f y) (qDisj (rest.map f)) (isSigOrPi_of_sig' hOrS) hΓ hΔ d1 d2).mono
        (polyCost_mono ?_ _ _)
      simp only [List.length_cons, Nat.add_mul, Nat.one_mul]; omega

/-- Helper: shifting the witness block `bvFVars b₁ W ↦ bvFVars b₂ W` inside `consBitVec`. -/
private theorem renameFVar_shiftBlock_consBitVec' {ctx W : Nat} (m : Fin ctx → Nat)
    (env : ∀ i : Fin ctx, BitVecQ (m i)) (b₁ b₂ : Nat) (hb : envMaxFVar m env ≤ b₁) :
    (fun i j => renameFVar (shiftBlock b₁ b₂ W) (consBitVec (bvFVars b₁ W) env i j)) =
      consBitVec (bvFVars b₂ W) env := by
  funext i
  cases i using Fin.cases with
  | zero =>
      funext j
      have hj : j.val < W := j.isLt
      change renameFVar (shiftBlock b₁ b₂ W) (.fvar (b₁ + j.val)) = .fvar (b₂ + j.val)
      dsimp only [renameFVar, substFVar, shiftBlock]
      have h1 : b₁ ≤ b₁ + j.val ∧ b₁ + j.val < b₁ + W := by omega
      simp only [h1, and_self, ↓reduceIte]
      congr 1; omega
  | succ r =>
      funext j
      change renameFVar (shiftBlock b₁ b₂ W) (env r j) = env r j
      conv_rhs => rw [← renameFVar_id (env r j)]
      apply renameFVar_congr
      intro u hu
      have huLt : u < b₁ := Nat.lt_of_lt_of_le (lt_envMaxFVar m env r j hu) hb
      dsimp only [shiftBlock]
      have h1 : ¬(b₁ ≤ u ∧ u < b₁ + W) := by omega
      simp only [h1, ↓reduceIte]; rfl

/-- Alpha-equivalence of `translateBussFormPol true m env (.exB b φ)` under shifting the witness
block from `envMaxFVar m env` to any `bNew ≥ envMaxFVar m env`. -/
private theorem exB_shiftBlock_eq' {ctx : Nat} (m : Fin ctx → Nat)
    (env : ∀ i : Fin ctx, BitVecQ (m i)) (hA : ∀ i, BitVecAtom (env i))
    (b : PV1Term false ctx) (φ : BussForm (ctx + 1))
    (bNew : Nat) (hb : envMaxFVar m env ≤ bNew) :
    let W := termWidth m b
    let mY := consBounds W m
    let envNew := consBitVec (bvFVars bNew W) env
    closeExVars (varRange bNew W) (.and
      (translateLePol true mY envNew (.var 0) (b.rename Fin.succ))
      (translateBussFormPol true mY envNew φ)) =
    translateBussFormPol true m env (.exB b φ) := by
  let W := termWidth m b
  let base := envMaxFVar m env
  let mY := consBounds W m
  let env0 := consBitVec (bvFVars base W) env
  let envNew := consBitVec (bvFVars bNew W) env
  have hQF0 : ∀ i, BitVecQFree (env0 i) := fun i =>
    bitVecQFree_of_atom (bitVecAtom_consBitVec (bitVecAtom_bvFVars base W) hA i)
  have hEnvMax : envMaxFVar mY env0 ≤ base + W := by
    change Nat.max (maxFVarBitVec (bvFVars base W)) (envMaxFVar m env) ≤ base + W
    have hgen : ∀ (k b0 : Nat), maxFVarBitVec (bvFVars b0 k) ≤ b0 + k := by
      intro k; induction k with
      | zero => intro _; exact Nat.zero_le _
      | succ k' ih =>
          intro b0
          change Nat.max (b0 + 0 + 1)
            (maxFVarBitVec (fun j : Fin k' => bvFVars b0 (k' + 1) j.succ)) ≤ b0 + (k' + 1)
          have hSub : (fun j : Fin k' => bvFVars b0 (k' + 1) j.succ) = bvFVars (b0 + 1) k' := by
            funext j; dsimp only [bvFVars]; congr 1; simp only [Fin.val_succ]; omega
          rw [hSub]
          exact Nat.max_le.mpr ⟨by omega, Nat.le_trans (ih (b0 + 1)) (by omega)⟩
    exact Nat.max_le.mpr ⟨hgen W base, Nat.le_add_right base W⟩
  let body0 := QForm.and (translateLePol true mY env0 (.var 0) (b.rename Fin.succ))
    (translateBussFormPol true mY env0 φ)
  have hRenBody : renameFVar (shiftBlock base bNew W) body0 =
      .and (translateLePol true mY envNew (.var 0) (b.rename Fin.succ))
        (translateBussFormPol true mY envNew φ) := by
    have hL := renameFVar_translateBussFormPol (shiftBlock base bNew W)
      (.le (.var 0) (b.rename Fin.succ)) true mY env0 hQF0
    have hR := renameFVar_translateBussFormPol (shiftBlock base bNew W) φ true mY env0 hQF0
    have hEnvEq := renameFVar_shiftBlock_consBitVec' (W := W) m env base bNew (Nat.le_refl base)
    dsimp only [body0]
    change QForm.and
      (renameFVar (shiftBlock base bNew W) (translateLePol true mY env0 (.var 0) (b.rename Fin.succ)))
      (renameFVar (shiftBlock base bNew W) (translateBussFormPol true mY env0 φ)) = _
    dsimp only [translateBussFormPol] at hL hR
    rw [hL, hR, hEnvEq]
  dsimp only
  rw [← hRenBody]
  refine closeExVars_shiftBlock_eq base bNew W body0 ?_ ?_
  · intro u hu
    have hlt : u < base + W := by
      dsimp only [body0, usesVarQ] at hu
      rcases Bool.or_eq_true_iff.mp hu with h1 | h2
      · exact Nat.lt_of_lt_of_le
          (usesVarQ_translateBussFormPol_lt (.le (.var 0) (b.rename Fin.succ)) true mY env0 hQF0
            (show usesVarQ u (translateBussFormPol true mY env0
              (.le (.var 0) (b.rename Fin.succ))) = true from h1))
          hEnvMax
      · exact Nat.lt_of_lt_of_le (usesVarQ_translateBussFormPol_lt φ true mY env0 hQF0 h2) hEnvMax
    by_cases hltB : u < base
    · exact Or.inl hltB
    · exact Or.inr ⟨Nat.le_of_not_lt hltB, hlt⟩
  · intro u _ hlt; exact Nat.lt_of_lt_of_le hlt hb

/-- Polynomial envelope for the `T¹₂` `bExL` rule (`∃ x ≤ b, φ` on LHS) in `G_1`. -/
def t12BExLPoly {ctx : Nat} (b : PV1Term false ctx) (pPrem : PolyBound) : PolyBound :=
  let pM := PolyBound.id.add (termBitPoly b)
  ((pPrem.add ((PolyBound.const 4).mul PolyBound.id)).add (PolyBound.const 20)).comp pM

/-- `T¹₂` `bExL` rule compiler in `G_1`: unpacks `∃ x ≤ b, φ` via `GDAGState.andL` and
`GDAGState.multiExL` on the fresh witness vector `bvFVars bNew W`. -/
def gDagB_t12_bExL {ctx : Nat} {m : Fin ctx → Nat}
    (env : ∀ i : Fin ctx, BitVecQ (m i)) (hA : ∀ i, BitVecAtom (env i))
    {M : Nat} (hM : maxBitBound m ≤ M)
    (b : PV1Term false ctx) (φ : BussForm (ctx + 1)) (hφ : IsSigma1b φ = true)
    (Γ Δ : List (BussForm ctx)) (hΓ : AllSigma1b Γ) (hΔ : AllSigma1b Δ)
    (pPrem : PolyBound)
    (dPrem : ∀ {W : Nat} (u : BitVecQ W), BitVecAtom u →
      ∀ {M' : Nat}, maxBitBound (consBounds W m) ≤ M' →
        GDAGBounded 1
          (translateSeqPol true (consBounds W m) (consBitVec u env)
            (.le (.var 0) (b.rename Fin.succ) :: φ :: Γ.map (·.rename Fin.succ)))
          (translateSeqPol true (consBounds W m) (consBitVec u env) (Δ.map (·.rename Fin.succ)))
          (polyCost (pPrem.eval M')
            (translateSeqPol true (consBounds W m) (consBitVec u env)
              (.le (.var 0) (b.rename Fin.succ) :: φ :: Γ.map (·.rename Fin.succ)))
            (translateSeqPol true (consBounds W m) (consBitVec u env) (Δ.map (·.rename Fin.succ))))) :
    GDAGBounded 1 (translateSeqPol true m env (.exB b φ :: Γ)) (translateSeqPol true m env Δ)
      (polyCost ((t12BExLPoly b pPrem).eval M)
        (translateSeqPol true m env (.exB b φ :: Γ)) (translateSeqPol true m env Δ)) := by
  let pM := PolyBound.id.add (termBitPoly b)
  let M' := pM.eval M
  let W := termWidth m b
  have hMM' : M ≤ M' := by
    have h1 := PolyBound.le_eval_add PolyBound.id (termBitPoly b) M
    rw [PolyBound.eval_id] at h1; dsimp only [M', pM]; omega
  have hW' : W ≤ M' := by
    have h1 := PolyBound.le_eval_add PolyBound.id (termBitPoly b) M
    have h2 := Nat.le_trans (termWidth_le_poly m b) ((termBitPoly b).eval_mono hM)
    dsimp only [W, M', pM]; omega
  have hMC : maxBitBound (consBounds W m) ≤ M' :=
    Nat.le_trans (maxBitBound_consBounds_le W m) (Nat.max_le.mpr ⟨hW', Nat.le_trans hM hMM'⟩)
  let Γ' := translateSeqPol true m env Γ
  let Δ' := translateSeqPol true m env Δ
  let bNew := Nat.max (envMaxFVar m env) (Nat.max (listMaxFVar Γ') (listMaxFVar Δ'))
  let u := bvFVars bNew W
  have hu : BitVecAtom u := bitVecAtom_bvFVars bNew W
  let envNew := consBitVec u env
  have hQFNew : ∀ i, BitVecQFree (envNew i) := fun i =>
    bitVecQFree_of_atom (bitVecAtom_consBitVec hu hA i)
  have hEqΓ : translateSeqPol true (consBounds W m) envNew (Γ.map (·.rename Fin.succ)) = Γ' :=
    translateSeqPol_map_rename Fin.succ true (consBounds W m) envNew hQFNew Γ
  have hEqΔ : translateSeqPol true (consBounds W m) envNew (Δ.map (·.rename Fin.succ)) = Δ' :=
    translateSeqPol_map_rename Fin.succ true (consBounds W m) envNew hQFNew Δ
  have hAllΓ' : allSigOrPi 1 Γ' = true := by
    simp only [allSigOrPi, List.all_eq_true, Γ', translateSeqPol, List.mem_map]
    rintro f ⟨g, hg, rfl⟩
    exact isSigOrPi_of_sig'
      ((rank_translateBussFormPol g m env (fun i => bitVecQFree_of_atom (hA i))).1 (hΓ g hg))
  have hAllΔ' : allSigOrPi 1 Δ' = true := by
    simp only [allSigOrPi, List.all_eq_true, Δ', translateSeqPol, List.mem_map]
    rintro f ⟨d, hd, rfl⟩
    exact isSigOrPi_of_sig'
      ((rank_translateBussFormPol d m env (fun i => bitVecQFree_of_atom (hA i))).1 (hΔ d hd))
  let guard := translateLePol true (consBounds W m) envNew (.var 0) (b.rename Fin.succ)
  let body := translateBussFormPol true (consBounds W m) envNew φ
  have hSigG : IsSigmaQ 1 guard = true := by
    simpa only [guard, translateBussFormPol] using
      (rank_translateBussFormPol (.le (.var 0) (b.rename Fin.succ)) (consBounds W m) envNew hQFNew).1 rfl
  have hSigB : IsSigmaQ 1 body = true :=
    (rank_translateBussFormPol φ (consBounds W m) envNew hQFNew).1 hφ
  have hSigAnd : IsSigmaQ 1 (.and guard body) = true := isSigmaQ_and_succ hSigG hSigB
  have hL : translateSeqPol true (consBounds W m) envNew
      (.le (.var 0) (b.rename Fin.succ) :: φ :: Γ.map (·.rename Fin.succ)) =
      guard :: body :: Γ' := by
    simp only [translateSeqPol, List.map_cons, translateBussFormPol]
    exact congrArg (guard :: body :: ·) hEqΓ
  let d0 : GDAGBounded 1 (guard :: body :: Γ') Δ' (polyCost (pPrem.eval M') (guard :: body :: Γ') Δ') :=
    ((dPrem u hu hMC).castL hL |>.castR hEqΔ).mono (by rw [hL, hEqΔ])
  let s0 := GDAGState.empty.appendBounded d0
  let s1 := s0.state.andL guard body (isSigOrPi_of_sig' hSigAnd) hAllΓ' hAllΔ' s0.handle
  let s2 := s1.state.multiExL hSigAnd hAllΓ' hAllΔ' (varRange bNew W)
    (fun v hv g hg => usesVarQ_false_of_listMaxFVar_le
      (Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_right _ _)) g hg v (mem_varRange_iff.mp hv).1)
    (fun v hv d hd => usesVarQ_false_of_listMaxFVar_le
      (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _)) d hd v (mem_varRange_iff.mp hv).1)
    s1.handle
  have hAlpha : closeExVars (varRange bNew W) (.and guard body) =
      translateBussFormPol true m env (.exB b φ) :=
    exB_shiftBlock_eq' m env hA b φ bNew (Nat.le_max_left _ _)
  let dEx := (GDAGState.extract s2.handle).castL
    (by simp only [translateSeqPol, List.map_cons, hAlpha]; rfl)
  refine dEx.mono ?_
  let ΓT := translateBussFormPol true m env (.exB b φ) :: Γ'
  have hSzEx : qSize (translateBussFormPol true m env (.exB b φ)) =
      W + qSize (.and guard body) := by
    rw [← hAlpha, qSize_closeExVars, varRange_length]; omega
  have hSeqAnd : seqSize (.and guard body :: Γ') Δ' ≤ seqSize ΓT Δ' := by
    simp only [ΓT, seqSize, qListSize, hSzEx]; omega
  have hSeqGB : seqSize (guard :: body :: Γ') Δ' ≤ seqSize ΓT Δ' := by
    simp only [ΓT, seqSize, qListSize, hSzEx, qSize]; omega
  have hLenGB : (guard :: body :: Γ').length + Δ'.length ≤ ΓT.length + Δ'.length + 1 := by
    simp only [ΓT, List.length_cons]; omega
  have hVR : (varRange bNew W).length = W := varRange_length bNew W
  have hEmpty : GDAGState.empty.size = 0 := rfl
  have h0 := s0.size_le
  have h1 := s1.size_le
  have h2 : s2.state.size ≤ s1.state.size + W * (seqSize (.and guard body :: Γ') Δ' + W) := by
    have h := s2.size_le
    generalize s2.state.size = sz at h ⊢
    rwa [hVR] at h
  rw [hEmpty, Nat.zero_add] at h0
  have hStep2 : W * (seqSize (.and guard body :: Γ') Δ' + W) ≤
      polyCost (2 * W + 2) ΓT Δ' := by
    have hL1 : seqSize (.and guard body :: Γ') Δ' + W ≤
        seqSize ΓT Δ' + (2 * W + 2) + 20 := by omega
    have hA1 : W ≤ (ΓT.length + Δ'.length + (2 * W + 2) + 20) ^ 2 := by
      have ha : W ≤ ΓT.length + Δ'.length + (2 * W + 2) + 20 := by omega
      have hb : 1 ≤ ΓT.length + Δ'.length + (2 * W + 2) + 20 := by omega
      rw [Nat.pow_two]; exact Nat.le_trans ha (Nat.le_mul_of_pos_right _ hb)
    have hProd : W * (seqSize (.and guard body :: Γ') Δ' + W) ≤
        (ΓT.length + Δ'.length + (2 * W + 2) + 20) ^ 2 *
          (seqSize ΓT Δ' + (2 * W + 2) + 20) := Nat.mul_le_mul hA1 hL1
    have hPos : 1 ≤ 2 * W + 2 := by omega
    dsimp only [polyCost]
    exact Nat.le_trans hProd (Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_left _ hPos))
  have hPC0 : polyCost (pPrem.eval M') (guard :: body :: Γ') Δ' ≤
      polyCost (pPrem.eval M' + 2) ΓT Δ' := by
    dsimp only [polyCost]
    exact Nat.mul_le_mul
      (Nat.mul_le_mul (by omega) (Nat.pow_le_pow_left (by omega) 2)) (by omega)
  have hS1 : seqSize (.and guard body :: Γ') Δ' ≤ polyCost 1 ΓT Δ' :=
    Nat.le_trans hSeqAnd (seqSize_le_polyCost ΓT Δ')
  have hSum1 : polyCost (pPrem.eval M' + 2) ΓT Δ' + polyCost 1 ΓT Δ' ≤
      polyCost (pPrem.eval M' + 3) ΓT Δ' := polyCost_add_self ΓT Δ'
  have hSum2 : polyCost (pPrem.eval M' + 3) ΓT Δ' + polyCost (2 * W + 2) ΓT Δ' ≤
      polyCost (pPrem.eval M' + 3 + (2 * W + 2)) ΓT Δ' := polyCost_add_self ΓT Δ'
  have hLeTot : s2.state.size ≤ polyCost (pPrem.eval M' + 3 + (2 * W + 2)) ΓT Δ' := by omega
  change s2.state.size ≤ polyCost ((t12BExLPoly b pPrem).eval M) ΓT Δ'
  refine Nat.le_trans hLeTot (polyCost_mono ?_ ΓT Δ')
  have ha1 := PolyBound.le_eval_add pPrem ((PolyBound.const 4).mul PolyBound.id) M'
  have ha2 := PolyBound.le_eval_add (pPrem.add ((PolyBound.const 4).mul PolyBound.id))
    (PolyBound.const 20) M'
  rw [PolyBound.eval_mul, PolyBound.eval_const, PolyBound.eval_id] at ha1
  rw [PolyBound.eval_const] at ha2
  have hComp : ((pPrem.add ((PolyBound.const 4).mul PolyBound.id)).add (PolyBound.const 20)).eval M' ≤
      (t12BExLPoly b pPrem).eval M :=
    PolyBound.le_eval_comp
      ((pPrem.add ((PolyBound.const 4).mul PolyBound.id)).add (PolyBound.const 20)) pM M
  omega

/-- Polynomial envelope for the `T¹₂` `bExR` rule (`Γ ⊢ ∃ x ≤ b, φ :: Δ`) in `G_1`. -/
def t12BExRPoly {ctx : Nat} (b t : PV1Term false ctx) (φ : BussForm (ctx + 1))
    (pBound pBody : PolyBound) : PolyBound :=
  let pAxiom := s12ExBRPoly b t φ (PolyBound.const 8) (PolyBound.const 8)
  ((((pAxiom.add pBound).add pBody).add
    ((formSizePoly (.le t b)).add (formSizePoly (φ.subst (substOne t))))).add
    (PolyBound.const 40))

/-- `T¹₂` `bExR` rule compiler in `G_1`: lifts `g1StarB_s12_exBR` instantiated on tautological
hypotheses `[leF, bodyF]` into `G_1` and cuts both DAG premises `dBound` and `dBody`. -/
def gDagB_t12_bExR {ctx : Nat} {m : Fin ctx → Nat}
    (env : ∀ i : Fin ctx, BitVecQ (m i)) (hA : ∀ i, BitVecAtom (env i))
    {M : Nat} (hM : maxBitBound m ≤ M)
    (b t : PV1Term false ctx) (φ : BussForm (ctx + 1)) (hφ : IsSigma1b φ = true)
    {Γ Δ : List QForm} (hΓ : allSigOrPi 1 Γ = true) (hΔ : allSigOrPi 1 Δ = true)
    {pBound pBody : PolyBound}
    (dBound : GDAGBounded 1 Γ (translateBussFormPol true m env (.le t b) :: Δ)
      (polyCost (pBound.eval M) Γ (translateBussFormPol true m env (.le t b) :: Δ)))
    (dBody : GDAGBounded 1 Γ (translateBussFormPol true m env (φ.subst (substOne t)) :: Δ)
      (polyCost (pBody.eval M) Γ (translateBussFormPol true m env (φ.subst (substOne t)) :: Δ))) :
    GDAGBounded 1 Γ (translateBussFormPol true m env (.exB b φ) :: Δ)
      (polyCost ((t12BExRPoly b t φ pBound pBody).eval M)
        Γ (translateBussFormPol true m env (.exB b φ) :: Δ)) := by
  let leF := translateBussFormPol true m env (.le t b)
  let bodyF := translateBussFormPol true m env (φ.subst (substOne t))
  let exF := translateBussFormPol true m env (.exB b φ)
  have hSigLe : IsSigmaQ 1 leF = true :=
    (rank_translateBussFormPol (.le t b) m env (fun i => bitVecQFree_of_atom (hA i))).1 rfl
  have hSigBody : IsSigmaQ 1 bodyF = true :=
    (rank_translateBussFormPol (φ.subst (substOne t)) m env
      (fun i => bitVecQFree_of_atom (hA i))).1 ((isSigma1b_subst _ φ).trans hφ)
  have hSigEx : IsSigmaQ 1 exF = true :=
    (rank_translateBussFormPol (.exB b φ) m env (fun i => bitVecQFree_of_atom (hA i))).1 hφ
  have hSzLe : qSize leF ≤ (formSizePoly (.le t b)).eval M :=
    qSize_translateBussFormPol_atom_le true env hA hM (.le t b)
  have hSzBody : qSize bodyF ≤ (formSizePoly (φ.subst (substOne t))).eval M :=
    qSize_translateBussFormPol_atom_le true env hA hM (φ.subst (substOne t))
  let dSchema := gStarBToGDagB
    (allSigOrPi1_cons (isSigOrPi_of_sig' hSigLe)
      (allSigOrPi1_cons (isSigOrPi_of_sig' hSigBody) hΓ))
    (allSigOrPi1_cons (isSigOrPi_of_sig' hSigEx) hΔ)
    (g1StarB_s12_exBR env hA hM b t φ hφ (Γ := leF :: bodyF :: Γ) (Δ := Δ)
      (pBound := PolyBound.const 8) (pBody := PolyBound.const 8)
      (fun hSub => (gStarB_ax_poly leF (hSub _ List.mem_cons_self) List.mem_cons_self).mono
        (polyCost_mono (by rw [PolyBound.eval_const]; omega) _ _))
      (fun hSub => (gStarB_ax_poly bodyF (hSub _ (List.mem_cons_of_mem _ List.mem_cons_self))
        List.mem_cons_self).mono
        (polyCost_mono (by rw [PolyBound.eval_const]; omega) _ _)))
  let dBndW := gDagB_weakenL_poly bodyF (isSigOrPi_of_sig' hSigBody) hΓ
    (allSigOrPi1_cons (isSigOrPi_of_sig' hSigLe) hΔ) dBound
  let dCut1 := gDagB_cutR_poly leF exF ((formSizePoly (.le t b)).eval M)
    (allSigOrPi1_cons (isSigOrPi_of_sig' hSigBody) hΓ) hΔ hSigLe (isSigOrPi_of_sig' hSigEx) hSzLe
    dBndW dSchema
  let dCut2 := gDagB_cutR_poly bodyF exF ((formSizePoly (φ.subst (substOne t))).eval M)
    hΓ hΔ hSigBody (isSigOrPi_of_sig' hSigEx) hSzBody dBody dCut1
  refine dCut2.mono (polyCost_mono ?_ _ _)
  let pAx := s12ExBRPoly b t φ (PolyBound.const 8) (PolyBound.const 8)
  have h1 := PolyBound.le_eval_add pAx pBound M
  have h2 := PolyBound.le_eval_add (pAx.add pBound) pBody M
  have h3 := PolyBound.le_eval_add (formSizePoly (.le t b)) (formSizePoly (φ.subst (substOne t))) M
  have h4 := PolyBound.le_eval_add ((pAx.add pBound).add pBody)
    ((formSizePoly (.le t b)).add (formSizePoly (φ.subst (substOne t)))) M
  have h5 := PolyBound.le_eval_add
    (((pAx.add pBound).add pBody).add
      ((formSizePoly (.le t b)).add (formSizePoly (φ.subst (substOne t)))))
    (PolyBound.const 40) M
  rw [PolyBound.eval_const] at h5
  dsimp only [t12BExRPoly, pAx] at h1 h2 h4 h5 ⊢; omega

/-- Polynomial envelope for the `T¹₂` `sExR` rule (`t ≤ |b| :: Γ ⊢ ∃ x ≤ |b|, q :: Δ`) in `G_1`. -/
def t12SExRPoly {ctx : Nat} (b t : PV1Term false ctx) (q : BussForm (ctx + 1))
    (pBody : PolyBound) : PolyBound :=
  let pAxiom := s12ExSharpRPoly b t q (PolyBound.const 8) (PolyBound.const 8)
  ((pAxiom.add pBody).add (formSizePoly (q.subst (substOne t)))).add (PolyBound.const 30)

/-- `T¹₂` `sExR` rule compiler in `G_1`: lifts `g1StarB_s12_exSharpR` instantiated on tautological
hypotheses and cuts `q[t]` against the DAG premise `dBody`. -/
def gDagB_t12_sExR {ctx : Nat} {m : Fin ctx → Nat}
    (env : ∀ i : Fin ctx, BitVecQ (m i)) (hA : ∀ i, BitVecAtom (env i))
    {M : Nat} (hM : maxBitBound m ≤ M)
    (b t : PV1Term false ctx) (q : BussForm (ctx + 1)) (hq : IsSigma1b q = true)
    {Γ Δ : List QForm} (hΓ : allSigOrPi 1 Γ = true) (hΔ : allSigOrPi 1 Δ = true)
    {pBody : PolyBound}
    (dBody : GDAGBounded 1 Γ (translateBussFormPol true m env (q.subst (substOne t)) :: Δ)
      (polyCost (pBody.eval M) Γ (translateBussFormPol true m env (q.subst (substOne t)) :: Δ))) :
    GDAGBounded 1 (translateBussFormPol true m env (.le t (bitLenTerm b)) :: Γ)
      (translateBussFormPol true m env (.exSharp b q) :: Δ)
      (polyCost ((t12SExRPoly b t q pBody).eval M)
        (translateBussFormPol true m env (.le t (bitLenTerm b)) :: Γ)
        (translateBussFormPol true m env (.exSharp b q) :: Δ)) := by
  let leF := translateBussFormPol true m env (.le t (bitLenTerm b))
  let bodyF := translateBussFormPol true m env (q.subst (substOne t))
  let exF := translateBussFormPol true m env (.exSharp b q)
  have hSigLe : IsSigmaQ 1 leF = true :=
    (rank_translateBussFormPol (.le t (bitLenTerm b)) m env
      (fun i => bitVecQFree_of_atom (hA i))).1 rfl
  have hSigBody : IsSigmaQ 1 bodyF = true :=
    (rank_translateBussFormPol (q.subst (substOne t)) m env
      (fun i => bitVecQFree_of_atom (hA i))).1 ((isSigma1b_subst _ q).trans hq)
  have hSigEx : IsSigmaQ 1 exF = true :=
    (rank_translateBussFormPol (.exSharp b q) m env (fun i => bitVecQFree_of_atom (hA i))).1 hq
  have hSzBody : qSize bodyF ≤ (formSizePoly (q.subst (substOne t))).eval M :=
    qSize_translateBussFormPol_atom_le true env hA hM (q.subst (substOne t))
  let dSchema := gStarBToGDagB
    (allSigOrPi1_cons (isSigOrPi_of_sig' hSigBody)
      (allSigOrPi1_cons (isSigOrPi_of_sig' hSigLe) hΓ))
    (allSigOrPi1_cons (isSigOrPi_of_sig' hSigEx) hΔ)
    (g1StarB_s12_exSharpR env hA hM b t q hq (Γ := bodyF :: leF :: Γ) (Δ := Δ)
      (pBound := PolyBound.const 8) (pBody := PolyBound.const 8)
      ((gStarB_ax_poly leF (List.mem_cons_of_mem _ List.mem_cons_self) List.mem_cons_self).mono
        (polyCost_mono (by rw [PolyBound.eval_const]; omega) _ _))
      (fun hSub => (gStarB_ax_poly bodyF (hSub _ List.mem_cons_self) List.mem_cons_self).mono
        (polyCost_mono (by rw [PolyBound.eval_const]; omega) _ _)))
  let dBodyW := gDagB_weakenL_poly leF (isSigOrPi_of_sig' hSigLe) hΓ
    (allSigOrPi1_cons (isSigOrPi_of_sig' hSigBody) hΔ) dBody
  let dCut := gDagB_cutR_poly bodyF exF ((formSizePoly (q.subst (substOne t))).eval M)
    (allSigOrPi1_cons (isSigOrPi_of_sig' hSigLe) hΓ) hΔ hSigBody (isSigOrPi_of_sig' hSigEx)
    hSzBody dBodyW dSchema
  refine dCut.mono (polyCost_mono ?_ _ _)
  let pAx := s12ExSharpRPoly b t q (PolyBound.const 8) (PolyBound.const 8)
  have h1 := PolyBound.le_eval_add pAx pBody M
  have h2 := PolyBound.le_eval_add (pAx.add pBody) (formSizePoly (q.subst (substOne t))) M
  have h3 := PolyBound.le_eval_add
    ((pAx.add pBody).add (formSizePoly (q.subst (substOne t)))) (PolyBound.const 30) M
  rw [PolyBound.eval_const] at h3
  dsimp only [t12SExRPoly, pAx] at h1 h2 h3 ⊢; omega

/-- Polynomial envelope for the `T¹₂` `sAllL` rule (`t ≤ |b| :: ∀ x ≤ |b|, q :: Γ ⊢ Δ`) in `G_1`. -/
def t12SAllLPoly {ctx : Nat} (b t : PV1Term false ctx) (q : BussForm (ctx + 1))
    (pBody : PolyBound) : PolyBound :=
  let pAxiom := s12AllSharpLPoly b t q (PolyBound.const 8) (PolyBound.const 8)
  ((pAxiom.add pBody).add (formSizePoly (q.subst (substOne t)))).add (PolyBound.const 30)

/-- `T¹₂` `sAllL` rule compiler in `G_1`: lifts `g1StarB_s12_allSharpL` instantiated on tautological
hypotheses and cuts `q[t]` against the DAG premise `dBody`. -/
def gDagB_t12_sAllL {ctx : Nat} {m : Fin ctx → Nat}
    (env : ∀ i : Fin ctx, BitVecQ (m i)) (hA : ∀ i, BitVecAtom (env i))
    {M : Nat} (hM : maxBitBound m ≤ M)
    (b t : PV1Term false ctx) (q : BussForm (ctx + 1)) (hq : IsSigma1b q = true)
    {Γ Δ : List QForm} (hΓ : allSigOrPi 1 Γ = true) (hΔ : allSigOrPi 1 Δ = true)
    {pBody : PolyBound}
    (dBody : GDAGBounded 1 (translateBussFormPol true m env (q.subst (substOne t)) :: Γ) Δ
      (polyCost (pBody.eval M) (translateBussFormPol true m env (q.subst (substOne t)) :: Γ) Δ)) :
    GDAGBounded 1
      (translateBussFormPol true m env (.le t (bitLenTerm b)) ::
        translateBussFormPol true m env (.allSharp b q) :: Γ) Δ
      (polyCost ((t12SAllLPoly b t q pBody).eval M)
        (translateBussFormPol true m env (.le t (bitLenTerm b)) ::
          translateBussFormPol true m env (.allSharp b q) :: Γ) Δ) := by
  let leF := translateBussFormPol true m env (.le t (bitLenTerm b))
  let bodyF := translateBussFormPol true m env (q.subst (substOne t))
  let allF := translateBussFormPol true m env (.allSharp b q)
  have hSigLe : IsSigmaQ 1 leF = true :=
    (rank_translateBussFormPol (.le t (bitLenTerm b)) m env
      (fun i => bitVecQFree_of_atom (hA i))).1 rfl
  have hSigBody : IsSigmaQ 1 bodyF = true :=
    (rank_translateBussFormPol (q.subst (substOne t)) m env
      (fun i => bitVecQFree_of_atom (hA i))).1 ((isSigma1b_subst _ q).trans hq)
  have hSigAll : IsSigmaQ 1 allF = true :=
    (rank_translateBussFormPol (.allSharp b q) m env (fun i => bitVecQFree_of_atom (hA i))).1 hq
  have hSzBody : qSize bodyF ≤ (formSizePoly (q.subst (substOne t))).eval M :=
    qSize_translateBussFormPol_atom_le true env hA hM (q.subst (substOne t))
  let dSchemaRaw := gStarBToGDagB
    (allSigOrPi1_cons (isSigOrPi_of_sig' hSigAll)
      (allSigOrPi1_cons (isSigOrPi_of_sig' hSigLe) hΓ))
    (allSigOrPi1_cons (isSigOrPi_of_sig' hSigBody) hΔ)
    (g1StarB_s12_allSharpL env hA hM b t q hq (Γ := leF :: Γ) (Δ := bodyF :: Δ)
      (pBound := PolyBound.const 8) (pBody := PolyBound.const 8)
      ((gStarB_ax_poly leF List.mem_cons_self List.mem_cons_self).mono
        (polyCost_mono (by rw [PolyBound.eval_const]; omega) _ _))
      (fun _ => (gStarB_ax_poly bodyF List.mem_cons_self List.mem_cons_self).mono
        (polyCost_mono (by rw [PolyBound.eval_const]; omega) _ _)))
  let dSchema := gDagB_exchangeL_poly (Γ₁ := []) (Γ₂ := Γ) allF leF
    (allSigOrPi1_cons (isSigOrPi_of_sig' hSigLe)
      (allSigOrPi1_cons (isSigOrPi_of_sig' hSigAll) hΓ))
    (allSigOrPi1_cons (isSigOrPi_of_sig' hSigBody) hΔ) dSchemaRaw
  let dBodyW1 := gDagB_weakenL_poly allF (isSigOrPi_of_sig' hSigAll)
    (allSigOrPi1_cons (isSigOrPi_of_sig' hSigBody) hΓ) hΔ dBody
  let dBodyW2 := gDagB_exchangeL_poly (Γ₁ := []) (Γ₂ := Γ) allF bodyF
    (allSigOrPi1_cons (isSigOrPi_of_sig' hSigBody)
      (allSigOrPi1_cons (isSigOrPi_of_sig' hSigAll) hΓ)) hΔ dBodyW1
  let dBodyW3 := gDagB_weakenL_poly leF (isSigOrPi_of_sig' hSigLe)
    (allSigOrPi1_cons (isSigOrPi_of_sig' hSigBody)
      (allSigOrPi1_cons (isSigOrPi_of_sig' hSigAll) hΓ)) hΔ dBodyW2
  let dBodyW4 := gDagB_exchangeL_poly (Γ₁ := []) (Γ₂ := allF :: Γ) leF bodyF
    (allSigOrPi1_cons (isSigOrPi_of_sig' hSigBody)
      (allSigOrPi1_cons (isSigOrPi_of_sig' hSigLe)
        (allSigOrPi1_cons (isSigOrPi_of_sig' hSigAll) hΓ))) hΔ dBodyW3
  let dCut := gDagB_cut_poly bodyF ((formSizePoly (q.subst (substOne t))).eval M)
    (allSigOrPi1_cons (isSigOrPi_of_sig' hSigLe)
      (allSigOrPi1_cons (isSigOrPi_of_sig' hSigAll) hΓ)) hΔ hSigBody hSzBody dSchema dBodyW4
  refine dCut.mono (polyCost_mono ?_ _ _)
  let pAx := s12AllSharpLPoly b t q (PolyBound.const 8) (PolyBound.const 8)
  have h1 := PolyBound.le_eval_add pAx pBody M
  have h2 := PolyBound.le_eval_add (pAx.add pBody) (formSizePoly (q.subst (substOne t))) M
  have h3 := PolyBound.le_eval_add
    ((pAx.add pBody).add (formSizePoly (q.subst (substOne t)))) (PolyBound.const 30) M
  rw [PolyBound.eval_const] at h3
  dsimp only [t12SAllLPoly, pAx] at h1 h2 h3 ⊢; omega

/-- `T¹₂` `sExL` rule compiler in `G_1`: eliminates `∃ x ≤ |b|, q` on LHS via `gDagB_qDisjL_map`. -/
def gDagB_t12_sExL {ctx : Nat} {m : Fin ctx → Nat}
    (env : ∀ i : Fin ctx, BitVecQ (m i)) (hA : ∀ i, BitVecAtom (env i))
    {M : Nat} (hM : maxBitBound m ≤ M)
    (b : PV1Term false ctx) (q : BussForm (ctx + 1)) (hq : IsSigma1b q = true)
    (Γ Δ : List (BussForm ctx)) (hΓ : AllSigma1b Γ) (hΔ : AllSigma1b Δ)
    (pPrem : PolyBound)
    (dPrem : ∀ {W : Nat} (u : BitVecQ W), BitVecAtom u →
      ∀ {M' : Nat}, maxBitBound (consBounds W m) ≤ M' →
        GDAGBounded 1
          (translateSeqPol true (consBounds W m) (consBitVec u env)
            (.le (.var 0) (bitLenTerm (b.rename Fin.succ)) :: q :: Γ.map (·.rename Fin.succ)))
          (translateSeqPol true (consBounds W m) (consBitVec u env) (Δ.map (·.rename Fin.succ)))
          (polyCost (pPrem.eval M')
            (translateSeqPol true (consBounds W m) (consBitVec u env)
              (.le (.var 0) (bitLenTerm (b.rename Fin.succ)) :: q :: Γ.map (·.rename Fin.succ)))
            (translateSeqPol true (consBounds W m) (consBitVec u env) (Δ.map (·.rename Fin.succ))))) :
    GDAGBounded 1 (translateSeqPol true m env (.exSharp b q :: Γ)) (translateSeqPol true m env Δ)
      (polyCost ((s12ExSharpLPoly b pPrem).eval M)
        (translateSeqPol true m env (.exSharp b q :: Γ)) (translateSeqPol true m env Δ)) := by
  let pM := PolyBound.id.add (termBitPoly b)
  let M' := pM.eval M
  let W := termWidth m b
  let Wy := bitLen W
  have hMM' : M ≤ M' := by
    have h1 := PolyBound.le_eval_add PolyBound.id (termBitPoly b) M
    rw [PolyBound.eval_id] at h1; dsimp only [M', pM]; omega
  have hW : W ≤ M' := by
    have h1 := PolyBound.le_eval_add PolyBound.id (termBitPoly b) M
    have h2 := Nat.le_trans (termWidth_le_poly m b) ((termBitPoly b).eval_mono hM)
    dsimp only [W, M', pM]; omega
  have hMY : maxBitBound (consBounds Wy m) ≤ M' :=
    Nat.le_trans (maxBitBound_consBounds_le Wy m)
      (Nat.max_le.mpr ⟨Nat.le_trans (bitLen_le_self W) hW, Nat.le_trans hM hMM'⟩)
  let Γ' := translateSeqPol true m env Γ
  let Δ' := translateSeqPol true m env Δ
  have hAllΓ' : allSigOrPi 1 Γ' = true := by
    simp only [allSigOrPi, List.all_eq_true, Γ', translateSeqPol, List.mem_map]
    rintro f ⟨g, hg, rfl⟩
    exact isSigOrPi_of_sig'
      ((rank_translateBussFormPol g m env (fun i => bitVecQFree_of_atom (hA i))).1 (hΓ g hg))
  have hAllΔ' : allSigOrPi 1 Δ' = true := by
    simp only [allSigOrPi, List.all_eq_true, Δ', translateSeqPol, List.mem_map]
    rintro f ⟨d, hd, rfl⟩
    exact isSigOrPi_of_sig'
      ((rank_translateBussFormPol d m env (fun i => bitVecQFree_of_atom (hA i))).1 (hΔ d hd))
  let f : Nat → QForm := fun y =>
    QForm.and
      (translateLePol true (consBounds Wy m) (consBitVec (bvConst Wy y) env)
        (.var 0) (bitLenTerm (b.rename Fin.succ)))
      (translateBussFormPol true (consBounds Wy m) (consBitVec (bvConst Wy y) env) q)
  let dElim := gDagB_qDisjL_map f (pPrem.eval M' + 4) hAllΓ' hAllΔ' (List.range (W + 1))
    (fun y _ => by
      have hQFY : ∀ i, BitVecQFree (consBitVec (bvConst Wy y) env i) := fun i =>
        bitVecQFree_of_atom (bitVecAtom_consBitVec (bitVecAtom_bvConst Wy y) hA i)
      have hLeS : IsSigmaQ 1 (translateLePol true (consBounds Wy m)
          (consBitVec (bvConst Wy y) env) (.var 0) (bitLenTerm (b.rename Fin.succ))) = true := by
        simpa only [translateBussFormPol] using
          (rank_translateBussFormPol (.le (.var 0) (bitLenTerm (b.rename Fin.succ)))
            (consBounds Wy m) _ hQFY).1 rfl
      exact isSigmaQ_and_succ hLeS
        ((rank_translateBussFormPol q (consBounds Wy m) _ hQFY).1 hq))
    (fun y _ => by
      let u := bvConst Wy y
      have hu : BitVecAtom u := bitVecAtom_bvConst Wy y
      let envY := consBitVec u env
      have hQFY : ∀ i, BitVecQFree (envY i) := fun i =>
        bitVecQFree_of_atom (bitVecAtom_consBitVec hu hA i)
      have hEqΓ : translateSeqPol true (consBounds Wy m) envY (Γ.map (·.rename Fin.succ)) = Γ' :=
        translateSeqPol_map_rename Fin.succ true (consBounds Wy m) envY hQFY Γ
      have hEqΔ : translateSeqPol true (consBounds Wy m) envY (Δ.map (·.rename Fin.succ)) = Δ' :=
        translateSeqPol_map_rename Fin.succ true (consBounds Wy m) envY hQFY Δ
      have hL : translateSeqPol true (consBounds Wy m) envY
          (.le (.var 0) (bitLenTerm (b.rename Fin.succ)) :: q :: Γ.map (·.rename Fin.succ)) =
          translateLePol true (consBounds Wy m) envY (.var 0) (bitLenTerm (b.rename Fin.succ)) ::
            translateBussFormPol true (consBounds Wy m) envY q :: Γ' := by
        simp only [translateSeqPol, List.map_cons, translateBussFormPol]
        exact congrArg (_ :: _ :: ·) hEqΓ
      have hLeS : IsSigmaQ 1 (translateLePol true (consBounds Wy m) envY
          (.var 0) (bitLenTerm (b.rename Fin.succ))) = true := by
        simpa only [translateBussFormPol] using
          (rank_translateBussFormPol (.le (.var 0) (bitLenTerm (b.rename Fin.succ)))
            (consBounds Wy m) envY hQFY).1 rfl
      have hAndSig : IsSigmaQ 1 (f y) = true :=
        isSigmaQ_and_succ hLeS ((rank_translateBussFormPol q (consBounds Wy m) envY hQFY).1 hq)
      let d0 := ((dPrem u hu hMY).castL hL |>.castR hEqΔ).mono (by rw [hL, hEqΔ])
      exact gDagB_andL_poly2 _ _ (isSigOrPi_of_sig' hAndSig) hAllΓ' hAllΔ' d0)
  have hGoalL : qDisj ((List.range (W + 1)).map f) :: Γ' =
      translateSeqPol true m env (.exSharp b q :: Γ) := by
    simp only [translateSeqPol, List.map_cons, translateBussFormPol, f, W, Wy, Γ']
  refine (dElim.castL hGoalL).mono ?_
  rw [hGoalL]; refine polyCost_mono ?_ _ _
  have hLen : (List.range (W + 1)).length = W + 1 := List.length_range
  let pInner := ((PolyBound.id.add (PolyBound.const 1)).mul (pPrem.add (PolyBound.const 10))).add
    (PolyBound.const 20)
  have h1 := PolyBound.le_eval_add PolyBound.id (PolyBound.const 1) M'
  have h2 := PolyBound.le_eval_add pPrem (PolyBound.const 10) M'
  have h3 := PolyBound.le_eval_add
    ((PolyBound.id.add (PolyBound.const 1)).mul (pPrem.add (PolyBound.const 10)))
    (PolyBound.const 20) M'
  rw [PolyBound.eval_id, PolyBound.eval_const] at h1
  rw [PolyBound.eval_const] at h2
  rw [PolyBound.eval_mul, PolyBound.eval_const] at h3
  have hProd := Nat.mul_le_mul (by omega : W + 1 ≤ (PolyBound.id.add (PolyBound.const 1)).eval M')
    (by omega : pPrem.eval M' + 4 + 3 ≤ (pPrem.add (PolyBound.const 10)).eval M')
  have hComp := PolyBound.le_eval_comp pInner pM M
  rw [hLen]
  dsimp only [s12ExSharpLPoly, pInner, M', pM] at h3 hComp hProd ⊢; omega

/-- `T¹₂` `sAllR` rule compiler in `G_1`: introduces `∀ x ≤ |b|, q` on RHS via `gDagB_qConjR_map`
and polarity bridging `g1StarB_sigma0b_pol_equiv`. -/
def gDagB_t12_sAllR {ctx : Nat} {m : Fin ctx → Nat}
    (env : ∀ i : Fin ctx, BitVecQ (m i)) (hA : ∀ i, BitVecAtom (env i))
    {M : Nat} (hM : maxBitBound m ≤ M)
    (b : PV1Term false ctx) (q : BussForm (ctx + 1)) (hq : IsSigma1b q = true)
    (Γ Δ : List (BussForm ctx)) (hΓ : AllSigma1b Γ) (hΔ : AllSigma1b Δ)
    (pPrem : PolyBound)
    (dPrem : ∀ {W : Nat} (u : BitVecQ W), BitVecAtom u →
      ∀ {M' : Nat}, maxBitBound (consBounds W m) ≤ M' →
        GDAGBounded 1
          (translateSeqPol true (consBounds W m) (consBitVec u env)
            (.le (.var 0) (bitLenTerm (b.rename Fin.succ)) :: Γ.map (·.rename Fin.succ)))
          (translateSeqPol true (consBounds W m) (consBitVec u env)
            (q :: Δ.map (·.rename Fin.succ)))
          (polyCost (pPrem.eval M')
            (translateSeqPol true (consBounds W m) (consBitVec u env)
              (.le (.var 0) (bitLenTerm (b.rename Fin.succ)) :: Γ.map (·.rename Fin.succ)))
            (translateSeqPol true (consBounds W m) (consBitVec u env)
              (q :: Δ.map (·.rename Fin.succ))))) :
    GDAGBounded 1 (translateSeqPol true m env Γ) (translateSeqPol true m env (.allSharp b q :: Δ))
      (polyCost ((s12AllSharpRPoly b pPrem).eval M)
        (translateSeqPol true m env Γ) (translateSeqPol true m env (.allSharp b q :: Δ))) := by
  let pM := PolyBound.id.add (termBitPoly b)
  let M' := pM.eval M
  let W := termWidth m b
  let Wy := bitLen W
  have hMM' : M ≤ M' := by
    have h1 := PolyBound.le_eval_add PolyBound.id (termBitPoly b) M
    rw [PolyBound.eval_id] at h1; dsimp only [M', pM]; omega
  have hW : W ≤ M' := by
    have h1 := PolyBound.le_eval_add PolyBound.id (termBitPoly b) M
    have h2 := Nat.le_trans (termWidth_le_poly m b) ((termBitPoly b).eval_mono hM)
    dsimp only [W, M', pM]; omega
  have hMY : maxBitBound (consBounds Wy m) ≤ M' :=
    Nat.le_trans (maxBitBound_consBounds_le Wy m)
      (Nat.max_le.mpr ⟨Nat.le_trans (bitLen_le_self W) hW, Nat.le_trans hM hMM'⟩)
  let Γ' := translateSeqPol true m env Γ
  let Δ' := translateSeqPol true m env Δ
  have hAllΓ' : allSigOrPi 1 Γ' = true := by
    simp only [allSigOrPi, List.all_eq_true, Γ', translateSeqPol, List.mem_map]
    rintro f ⟨g, hg, rfl⟩
    exact isSigOrPi_of_sig'
      ((rank_translateBussFormPol g m env (fun i => bitVecQFree_of_atom (hA i))).1 (hΓ g hg))
  have hAllΔ' : allSigOrPi 1 Δ' = true := by
    simp only [allSigOrPi, List.all_eq_true, Δ', translateSeqPol, List.mem_map]
    rintro f ⟨d, hd, rfl⟩
    exact isSigOrPi_of_sig'
      ((rank_translateBussFormPol d m env (fun i => bitVecQFree_of_atom (hA i))).1 (hΔ d hd))
  let pStep := ((pPrem.add (polEquivPoly (.le (.var 0) (bitLenTerm (b.rename Fin.succ))))).add
    (formSizePoly (.le (.var 0) (bitLenTerm (b.rename Fin.succ))))).add (PolyBound.const 30)
  let f : Nat → QForm := fun y =>
    QForm.imp
      (translateLePol false (consBounds Wy m) (consBitVec (bvConst Wy y) env)
        (.var 0) (bitLenTerm (b.rename Fin.succ)))
      (translateBussFormPol true (consBounds Wy m) (consBitVec (bvConst Wy y) env) q)
  let dIntro := gDagB_qConjR_map f (pStep.eval M') hAllΓ' hAllΔ' (List.range (W + 1))
    (fun y _ => by
      have hQFY : ∀ i, BitVecQFree (consBitVec (bvConst Wy y) env i) := fun i =>
        bitVecQFree_of_atom (bitVecAtom_consBitVec (bitVecAtom_bvConst Wy y) hA i)
      have hLeP : IsPiQ 1 (translateLePol false (consBounds Wy m)
          (consBitVec (bvConst Wy y) env) (.var 0) (bitLenTerm (b.rename Fin.succ))) = true := by
        simpa only [translateBussFormPol] using
          (rank_translateBussFormPol (.le (.var 0) (bitLenTerm (b.rename Fin.succ)))
            (consBounds Wy m) _ hQFY).2 rfl
      exact isSigmaQ_imp_succ hLeP
        ((rank_translateBussFormPol q (consBounds Wy m) _ hQFY).1 hq))
    (fun y _ => by
      let u := bvConst Wy y
      have hu : BitVecAtom u := bitVecAtom_bvConst Wy y
      let envY := consBitVec u env
      have hAY : ∀ i, BitVecAtom (envY i) := bitVecAtom_consBitVec hu hA
      have hQFY : ∀ i, BitVecQFree (envY i) := fun i => bitVecQFree_of_atom (hAY i)
      have hEqΓ : translateSeqPol true (consBounds Wy m) envY (Γ.map (·.rename Fin.succ)) = Γ' :=
        translateSeqPol_map_rename Fin.succ true (consBounds Wy m) envY hQFY Γ
      have hEqΔ : translateSeqPol true (consBounds Wy m) envY (Δ.map (·.rename Fin.succ)) = Δ' :=
        translateSeqPol_map_rename Fin.succ true (consBounds Wy m) envY hQFY Δ
      let gPos := translateLePol true (consBounds Wy m) envY (.var 0) (bitLenTerm (b.rename Fin.succ))
      let gNeg := translateLePol false (consBounds Wy m) envY (.var 0) (bitLenTerm (b.rename Fin.succ))
      let qPos := translateBussFormPol true (consBounds Wy m) envY q
      have hGP : translateBussFormPol true (consBounds Wy m) envY
          (.le (.var 0) (bitLenTerm (b.rename Fin.succ))) = gPos := by
        simp only [gPos, translateBussFormPol]
      have hGN : translateBussFormPol false (consBounds Wy m) envY
          (.le (.var 0) (bitLenTerm (b.rename Fin.succ))) = gNeg := by
        simp only [gNeg, translateBussFormPol]
      have hSigGP : IsSigmaQ 1 gPos = true := by
        rw [← hGP]
        exact (rank_translateBussFormPol (.le (.var 0) (bitLenTerm (b.rename Fin.succ)))
          (consBounds Wy m) envY hQFY).1 rfl
      have hPiGN : IsPiQ 1 gNeg = true := by
        rw [← hGN]
        exact (rank_translateBussFormPol (.le (.var 0) (bitLenTerm (b.rename Fin.succ)))
          (consBounds Wy m) envY hQFY).2 rfl
      have hSigQ : IsSigmaQ 1 qPos = true :=
        (rank_translateBussFormPol q (consBounds Wy m) envY hQFY).1 hq
      have hSzGP : qSize gPos ≤ (formSizePoly (.le (.var 0) (bitLenTerm (b.rename Fin.succ)))).eval M' := by
        rw [← hGP]
        exact qSize_translateBussFormPol_atom_le true envY hAY hMY (.le (.var 0) (bitLenTerm (b.rename Fin.succ)))
      have hL : translateSeqPol true (consBounds Wy m) envY
          (.le (.var 0) (bitLenTerm (b.rename Fin.succ)) :: Γ.map (·.rename Fin.succ)) = gPos :: Γ' := by
        simp only [translateSeqPol, List.map_cons, translateBussFormPol]
        exact congrArg (gPos :: ·) hEqΓ
      have hR : translateSeqPol true (consBounds Wy m) envY (q :: Δ.map (·.rename Fin.succ)) = qPos :: Δ' := by
        simp only [translateSeqPol, List.map_cons]
        exact congrArg (qPos :: ·) hEqΔ
      let d0 := ((dPrem u hu hMY).castL hL |>.castR hR).mono (by rw [hL, hR])
      let d0W1 := gDagB_weakenL_poly gNeg (isSigOrPi_of_pi' hPiGN)
        (allSigOrPi1_cons (isSigOrPi_of_sig' hSigGP) hAllΓ')
        (allSigOrPi1_cons (isSigOrPi_of_sig' hSigQ) hAllΔ') d0
      let d0W := gDagB_exchangeL_poly (Γ₁ := []) (Γ₂ := Γ') gNeg gPos
        (allSigOrPi1_cons (isSigOrPi_of_sig' hSigGP)
          (allSigOrPi1_cons (isSigOrPi_of_pi' hPiGN) hAllΓ'))
        (allSigOrPi1_cons (isSigOrPi_of_sig' hSigQ) hAllΔ') d0W1
      let dBrRaw := (g1StarB_sigma0b_pol_equiv (.le (.var 0) (bitLenTerm (b.rename Fin.succ))) rfl
        envY hAY hMY (Γ := Γ') (Δ := qPos :: Δ')).2
      let dBr := gStarBToGDagB
        (allSigOrPi1_cons (isSigOrPi_of_pi' hPiGN) hAllΓ')
        (allSigOrPi1_cons (isSigOrPi_of_sig' hSigGP)
          (allSigOrPi1_cons (isSigOrPi_of_sig' hSigQ) hAllΔ'))
        ((dBrRaw.castL (congrArg (· :: Γ') hGN)
          |>.castR (congrArg (· :: qPos :: Δ') hGP)).mono (by rw [hGN, hGP]))
      let dCut := gDagB_cut_poly gPos
        ((formSizePoly (.le (.var 0) (bitLenTerm (b.rename Fin.succ)))).eval M')
        (allSigOrPi1_cons (isSigOrPi_of_pi' hPiGN) hAllΓ')
        (allSigOrPi1_cons (isSigOrPi_of_sig' hSigQ) hAllΔ') hSigGP hSzGP dBr d0W
      let dImp := gDagB_impR_poly2 gNeg qPos (isSigOrPi_of_sig' (isSigmaQ_imp_succ hPiGN hSigQ))
        hAllΓ' hAllΔ' dCut
      refine dImp.mono (polyCost_mono ?_ _ _)
      have ha1 := PolyBound.le_eval_add pPrem
        (polEquivPoly (.le (.var 0) (bitLenTerm (b.rename Fin.succ)))) M'
      have ha2 := PolyBound.le_eval_add
        (pPrem.add (polEquivPoly (.le (.var 0) (bitLenTerm (b.rename Fin.succ)))))
        (formSizePoly (.le (.var 0) (bitLenTerm (b.rename Fin.succ)))) M'
      have ha3 := PolyBound.le_eval_add
        ((pPrem.add (polEquivPoly (.le (.var 0) (bitLenTerm (b.rename Fin.succ))))).add
          (formSizePoly (.le (.var 0) (bitLenTerm (b.rename Fin.succ)))))
        (PolyBound.const 30) M'
      rw [PolyBound.eval_const] at ha3
      dsimp only [pStep] at ha3 ⊢; omega)
  have hGoalR : qConj ((List.range (W + 1)).map f) :: Δ' =
      translateSeqPol true m env (.allSharp b q :: Δ) := by
    simp only [translateSeqPol, List.map_cons, translateBussFormPol, Bool.not_true, f, W, Wy, Δ']
  refine (dIntro.castR hGoalR).mono ?_
  rw [hGoalR]; refine polyCost_mono ?_ _ _
  have hLen : (List.range (W + 1)).length = W + 1 := List.length_range
  let pInner := ((PolyBound.id.add (PolyBound.const 1)).mul (pStep.add (PolyBound.const 10))).add
    (PolyBound.const 20)
  have h1 := PolyBound.le_eval_add PolyBound.id (PolyBound.const 1) M'
  have h2 := PolyBound.le_eval_add pStep (PolyBound.const 10) M'
  have h3 := PolyBound.le_eval_add
    ((PolyBound.id.add (PolyBound.const 1)).mul (pStep.add (PolyBound.const 10)))
    (PolyBound.const 20) M'
  rw [PolyBound.eval_id, PolyBound.eval_const] at h1
  rw [PolyBound.eval_const] at h2
  rw [PolyBound.eval_mul, PolyBound.eval_const] at h3
  have hProd := Nat.mul_le_mul (by omega : W + 1 ≤ (PolyBound.id.add (PolyBound.const 1)).eval M')
    (by omega : pStep.eval M' + 3 ≤ (pStep.add (PolyBound.const 10)).eval M')
  have hComp := PolyBound.le_eval_comp pInner pM M
  rw [hLen]
  dsimp only [s12AllSharpRPoly, pInner, pStep, M', pM] at h3 hComp hProd ⊢; omega

/-! ## Section 3: `T12Deriv` Reification & Recursive `compileT12ToG1` Compiler -/

/-- Constructive `Type`-level reification of `T12Proof` replacing the `Prop`-valued `basicAx`
witness with `T12BasicAxData` for choice-free structural compilation into DAG `G_1`. -/
inductive T12Deriv : {ctx : Nat} → List (Sigma1bFormula ctx) → List (Sigma1bFormula ctx) → Type
  | ax {ctx : Nat} {Γ Δ : List (Sigma1bFormula ctx)} {φ : Sigma1bFormula ctx} :
      T12Deriv (φ :: Γ) (φ :: Δ)
  | basicAx {ctx : Nat} {Γ Δ : List (Sigma1bFormula ctx)} {q : PV1SharpFormula ctx}
      (d : T12BasicAxData ctx q) : T12Deriv Γ (.sharp q :: Δ)
  | botL {ctx : Nat} {Γ Δ : List (Sigma1bFormula ctx)} : T12Deriv (.sharp .bot :: Γ) Δ
  | topR {ctx : Nat} {Γ Δ : List (Sigma1bFormula ctx)} : T12Deriv Γ (.sharp .top :: Δ)
  | eqRefl {ctx : Nat} {Γ Δ : List (Sigma1bFormula ctx)} (t : PV1Term false ctx) :
      T12Deriv Γ (.sharp (.eq t t) :: Δ)
  | eqSubst {ctx : Nat} {Γ Δ : List (Sigma1bFormula ctx)}
      (t₁ t₂ : PV1Term false ctx) (φ : Sigma1bFormula (ctx + 1)) :
      T12Deriv (.sharp (.eq t₁ t₂) :: φ.subst (substOne t₁) :: Γ) (φ.subst (substOne t₂) :: Δ)
  | weakenL {ctx : Nat} {Γ Δ : List (Sigma1bFormula ctx)} {φ : Sigma1bFormula ctx}
      (π : T12Deriv Γ Δ) : T12Deriv (φ :: Γ) Δ
  | weakenR {ctx : Nat} {Γ Δ : List (Sigma1bFormula ctx)} {φ : Sigma1bFormula ctx}
      (π : T12Deriv Γ Δ) : T12Deriv Γ (φ :: Δ)
  | contractL {ctx : Nat} {Γ Δ : List (Sigma1bFormula ctx)} {φ : Sigma1bFormula ctx}
      (π : T12Deriv (φ :: φ :: Γ) Δ) : T12Deriv (φ :: Γ) Δ
  | contractR {ctx : Nat} {Γ Δ : List (Sigma1bFormula ctx)} {φ : Sigma1bFormula ctx}
      (π : T12Deriv Γ (φ :: φ :: Δ)) : T12Deriv Γ (φ :: Δ)
  | exchangeL {ctx : Nat} {Γ₁ Γ₂ Δ : List (Sigma1bFormula ctx)} {φ ψ : Sigma1bFormula ctx}
      (π : T12Deriv (Γ₁ ++ φ :: ψ :: Γ₂) Δ) : T12Deriv (Γ₁ ++ ψ :: φ :: Γ₂) Δ
  | exchangeR {ctx : Nat} {Γ Δ₁ Δ₂ : List (Sigma1bFormula ctx)} {φ ψ : Sigma1bFormula ctx}
      (π : T12Deriv Γ (Δ₁ ++ φ :: ψ :: Δ₂)) : T12Deriv Γ (Δ₁ ++ ψ :: φ :: Δ₂)
  | sharpNegL {ctx : Nat} {Γ Δ : List (Sigma1bFormula ctx)} {q : PV1SharpFormula ctx}
      (π : T12Deriv Γ (.sharp q :: Δ)) : T12Deriv (.sharp (.neg q) :: Γ) Δ
  | sharpNegR {ctx : Nat} {Γ Δ : List (Sigma1bFormula ctx)} {q : PV1SharpFormula ctx}
      (π : T12Deriv (.sharp q :: Γ) Δ) : T12Deriv Γ (.sharp (.neg q) :: Δ)
  | sharpConjL {ctx : Nat} {Γ Δ : List (Sigma1bFormula ctx)} {q₁ q₂ : PV1SharpFormula ctx}
      (π : T12Deriv (.sharp q₁ :: .sharp q₂ :: Γ) Δ) :
      T12Deriv (.sharp (.conj q₁ q₂) :: Γ) Δ
  | sharpConjR {ctx : Nat} {Γ Δ : List (Sigma1bFormula ctx)} {q₁ q₂ : PV1SharpFormula ctx}
      (d₁ : T12Deriv Γ (.sharp q₁ :: Δ)) (d₂ : T12Deriv Γ (.sharp q₂ :: Δ)) :
      T12Deriv Γ (.sharp (.conj q₁ q₂) :: Δ)
  | sharpDisjL {ctx : Nat} {Γ Δ : List (Sigma1bFormula ctx)} {q₁ q₂ : PV1SharpFormula ctx}
      (d₁ : T12Deriv (.sharp q₁ :: Γ) Δ) (d₂ : T12Deriv (.sharp q₂ :: Γ) Δ) :
      T12Deriv (.sharp (.disj q₁ q₂) :: Γ) Δ
  | sharpDisjR {ctx : Nat} {Γ Δ : List (Sigma1bFormula ctx)} {q₁ q₂ : PV1SharpFormula ctx}
      (π : T12Deriv Γ (.sharp q₁ :: .sharp q₂ :: Δ)) :
      T12Deriv Γ (.sharp (.disj q₁ q₂) :: Δ)
  | sharpImplL {ctx : Nat} {Γ Δ : List (Sigma1bFormula ctx)} {q₁ q₂ : PV1SharpFormula ctx}
      (d₁ : T12Deriv Γ (.sharp q₁ :: Δ)) (d₂ : T12Deriv (.sharp q₂ :: Γ) Δ) :
      T12Deriv (.sharp (.impl q₁ q₂) :: Γ) Δ
  | sharpImplR {ctx : Nat} {Γ Δ : List (Sigma1bFormula ctx)} {q₁ q₂ : PV1SharpFormula ctx}
      (π : T12Deriv (.sharp q₁ :: Γ) (.sharp q₂ :: Δ)) :
      T12Deriv Γ (.sharp (.impl q₁ q₂) :: Δ)
  | sAllL {ctx : Nat} {Γ Δ : List (Sigma1bFormula ctx)}
      {b : PV1Term false ctx} {q : PV1SharpFormula (ctx + 1)} (t : PV1Term false ctx)
      (π : T12Deriv (.sharp (q.subst (substOne t)) :: Γ) Δ) :
      T12Deriv (.sharp (.le t (bitLenTerm b)) :: .sharp (.sAll b q) :: Γ) Δ
  | sAllR {ctx : Nat} {Γ Δ : List (Sigma1bFormula ctx)}
      {b : PV1Term false ctx} {q : PV1SharpFormula (ctx + 1)}
      (π : T12Deriv
        (.sharp (.le (.var 0) (bitLenTerm (b.rename Fin.succ))) ::
          Γ.map (Sigma1bFormula.rename Fin.succ))
        (.sharp q :: Δ.map (Sigma1bFormula.rename Fin.succ))) :
      T12Deriv Γ (.sharp (.sAll b q) :: Δ)
  | sExL {ctx : Nat} {Γ Δ : List (Sigma1bFormula ctx)}
      {b : PV1Term false ctx} {q : PV1SharpFormula (ctx + 1)}
      (π : T12Deriv
        (.sharp (.le (.var 0) (bitLenTerm (b.rename Fin.succ))) :: .sharp q ::
          Γ.map (Sigma1bFormula.rename Fin.succ))
        (Δ.map (Sigma1bFormula.rename Fin.succ))) :
      T12Deriv (.sharp (.sEx b q) :: Γ) Δ
  | sExR {ctx : Nat} {Γ Δ : List (Sigma1bFormula ctx)}
      {b : PV1Term false ctx} {q : PV1SharpFormula (ctx + 1)} (t : PV1Term false ctx)
      (π : T12Deriv Γ (.sharp (q.subst (substOne t)) :: Δ)) :
      T12Deriv (.sharp (.le t (bitLenTerm b)) :: Γ) (.sharp (.sEx b q) :: Δ)
  | conjL {ctx : Nat} {Γ Δ : List (Sigma1bFormula ctx)} {φ ψ : Sigma1bFormula ctx}
      (π : T12Deriv (φ :: ψ :: Γ) Δ) : T12Deriv (.conj φ ψ :: Γ) Δ
  | conjR {ctx : Nat} {Γ Δ : List (Sigma1bFormula ctx)} {φ ψ : Sigma1bFormula ctx}
      (d₁ : T12Deriv Γ (φ :: Δ)) (d₂ : T12Deriv Γ (ψ :: Δ)) :
      T12Deriv Γ (.conj φ ψ :: Δ)
  | disjL {ctx : Nat} {Γ Δ : List (Sigma1bFormula ctx)} {φ ψ : Sigma1bFormula ctx}
      (d₁ : T12Deriv (φ :: Γ) Δ) (d₂ : T12Deriv (ψ :: Γ) Δ) :
      T12Deriv (.disj φ ψ :: Γ) Δ
  | disjR {ctx : Nat} {Γ Δ : List (Sigma1bFormula ctx)} {φ ψ : Sigma1bFormula ctx}
      (π : T12Deriv Γ (φ :: ψ :: Δ)) : T12Deriv Γ (.disj φ ψ :: Δ)
  | bExL {ctx : Nat} {Γ Δ : List (Sigma1bFormula ctx)}
      {b : PV1Term false ctx} {φ : Sigma1bFormula (ctx + 1)}
      (π : T12Deriv
        (.sharp (.le (.var 0) (b.rename Fin.succ)) :: φ :: Γ.map (Sigma1bFormula.rename Fin.succ))
        (Δ.map (Sigma1bFormula.rename Fin.succ))) :
      T12Deriv (.bEx b φ :: Γ) Δ
  | bExR {ctx : Nat} {Γ Δ : List (Sigma1bFormula ctx)}
      {b : PV1Term false ctx} {φ : Sigma1bFormula (ctx + 1)} (t : PV1Term false ctx)
      (d₁ : T12Deriv Γ (.sharp (.le t b) :: Δ))
      (d₂ : T12Deriv Γ (φ.subst (substOne t) :: Δ)) :
      T12Deriv Γ (.bEx b φ :: Δ)
  | cut {ctx : Nat} {Γ Δ : List (Sigma1bFormula ctx)} (A : Sigma1bFormula ctx)
      (d₁ : T12Deriv Γ (A :: Δ)) (d₂ : T12Deriv (A :: Γ) Δ) : T12Deriv Γ Δ
  | ind {ctx : Nat} {Γ Δ : List (Sigma1bFormula ctx)}
      (φ : Sigma1bFormula (ctx + 1)) (t : PV1Term false ctx)
      (πBase : T12Deriv Γ (φ.subst (substOne zeroTerm) :: Δ))
      (πStep : T12Deriv
        (.sharp (.le (succTerm (.var 0)) (t.rename Fin.succ)) :: φ ::
          Γ.map (Sigma1bFormula.rename Fin.succ))
        (φ.subst (substZeroInPlace (succTerm (.var 0))) ::
          Δ.map (Sigma1bFormula.rename Fin.succ))) :
      T12Deriv Γ (φ.subst (substOne t) :: Δ)

/-- Choice-free reification `T12Proof Γ Δ → Nonempty (T12Deriv Γ Δ)`. -/
theorem t12Proof_to_nonempty_deriv {ctx : Nat} {Γ Δ : List (Sigma1bFormula ctx)}
    (π : T12Proof Γ Δ) : Nonempty (T12Deriv Γ Δ) := by
  induction π with
  | ax => exact ⟨.ax⟩
  | basicAx h => rcases t12BasicAx_to_nonempty_data h with ⟨d⟩; exact ⟨.basicAx d⟩
  | botL => exact ⟨.botL⟩
  | topR => exact ⟨.topR⟩
  | eqRefl t => exact ⟨.eqRefl t⟩
  | eqSubst t₁ t₂ φ => exact ⟨.eqSubst t₁ t₂ φ⟩
  | weakenL _ ih => rcases ih with ⟨d⟩; exact ⟨.weakenL d⟩
  | weakenR _ ih => rcases ih with ⟨d⟩; exact ⟨.weakenR d⟩
  | contractL _ ih => rcases ih with ⟨d⟩; exact ⟨.contractL d⟩
  | contractR _ ih => rcases ih with ⟨d⟩; exact ⟨.contractR d⟩
  | exchangeL _ ih => rcases ih with ⟨d⟩; exact ⟨.exchangeL d⟩
  | exchangeR _ ih => rcases ih with ⟨d⟩; exact ⟨.exchangeR d⟩
  | sharpNegL _ ih => rcases ih with ⟨d⟩; exact ⟨.sharpNegL d⟩
  | sharpNegR _ ih => rcases ih with ⟨d⟩; exact ⟨.sharpNegR d⟩
  | sharpConjL _ ih => rcases ih with ⟨d⟩; exact ⟨.sharpConjL d⟩
  | sharpConjR _ _ ih₁ ih₂ => rcases ih₁ with ⟨d₁⟩; rcases ih₂ with ⟨d₂⟩; exact ⟨.sharpConjR d₁ d₂⟩
  | sharpDisjL _ _ ih₁ ih₂ => rcases ih₁ with ⟨d₁⟩; rcases ih₂ with ⟨d₂⟩; exact ⟨.sharpDisjL d₁ d₂⟩
  | sharpDisjR _ ih => rcases ih with ⟨d⟩; exact ⟨.sharpDisjR d⟩
  | sharpImplL _ _ ih₁ ih₂ => rcases ih₁ with ⟨d₁⟩; rcases ih₂ with ⟨d₂⟩; exact ⟨.sharpImplL d₁ d₂⟩
  | sharpImplR _ ih => rcases ih with ⟨d⟩; exact ⟨.sharpImplR d⟩
  | sAllL t _ ih => rcases ih with ⟨d⟩; exact ⟨.sAllL t d⟩
  | sAllR _ ih => rcases ih with ⟨d⟩; exact ⟨.sAllR d⟩
  | sExL _ ih => rcases ih with ⟨d⟩; exact ⟨.sExL d⟩
  | sExR t _ ih => rcases ih with ⟨d⟩; exact ⟨.sExR t d⟩
  | conjL _ ih => rcases ih with ⟨d⟩; exact ⟨.conjL d⟩
  | conjR _ _ ih₁ ih₂ => rcases ih₁ with ⟨d₁⟩; rcases ih₂ with ⟨d₂⟩; exact ⟨.conjR d₁ d₂⟩
  | disjL _ _ ih₁ ih₂ => rcases ih₁ with ⟨d₁⟩; rcases ih₂ with ⟨d₂⟩; exact ⟨.disjL d₁ d₂⟩
  | disjR _ ih => rcases ih with ⟨d⟩; exact ⟨.disjR d⟩
  | bExL _ ih => rcases ih with ⟨d⟩; exact ⟨.bExL d⟩
  | bExR t _ _ ih₁ ih₂ => rcases ih₁ with ⟨d₁⟩; rcases ih₂ with ⟨d₂⟩; exact ⟨.bExR t d₁ d₂⟩
  | cut A _ _ ih₁ ih₂ => rcases ih₁ with ⟨d₁⟩; rcases ih₂ with ⟨d₂⟩; exact ⟨.cut A d₁ d₂⟩
  | ind φ t _ _ ih₁ ih₂ => rcases ih₁ with ⟨d₁⟩; rcases ih₂ with ⟨d₂⟩; exact ⟨.ind φ t d₁ d₂⟩

/-- Uniform recursive `PolyBound` envelope for every `T12Deriv` derivation in DAG `G_1`. -/
def t12Poly {ctx : Nat} {Γ Δ : List (Sigma1bFormula ctx)} : T12Deriv Γ Δ → PolyBound
  | .ax => PolyBound.const 20
  | .basicAx d => t12BasicAxPoly d
  | .botL => PolyBound.const 20
  | .topR => PolyBound.const 20
  | .eqRefl t => proveEqPoly (termCongrPoly t) t t
  | .eqSubst t₁ t₂ φ => s12EqSubstPoly t₁ t₂ (sigma1bToBussForm φ)
  | .weakenL d => (t12Poly d).add (PolyBound.const 8)
  | .weakenR d => (t12Poly d).add (PolyBound.const 8)
  | .contractL d => ((PolyBound.const 2).mul (t12Poly d)).add (PolyBound.const 8)
  | .contractR d => ((PolyBound.const 2).mul (t12Poly d)).add (PolyBound.const 8)
  | .exchangeL d => (t12Poly d).add (PolyBound.const 8)
  | .exchangeR d => (t12Poly d).add (PolyBound.const 8)
  | .sharpNegL (q := q) d =>
      (((t12Poly d).add (polEquivPoly (sharpToBussForm q))).add
        (formSizePoly (sharpToBussForm q))).add (PolyBound.const 30)
  | .sharpNegR (q := q) d =>
      (((t12Poly d).add (polEquivPoly (sharpToBussForm q))).add
        (formSizePoly (sharpToBussForm q))).add (PolyBound.const 30)
  | .sharpConjL d => (t12Poly d).add (PolyBound.const 8)
  | .sharpConjR d₁ d₂ => ((t12Poly d₁).add (t12Poly d₂)).add (PolyBound.const 8)
  | .sharpDisjL d₁ d₂ => ((t12Poly d₁).add (t12Poly d₂)).add (PolyBound.const 8)
  | .sharpDisjR d => (t12Poly d).add (PolyBound.const 8)
  | .sharpImplL (q₁ := q₁) d₁ d₂ =>
      ((((t12Poly d₁).add (polEquivPoly (sharpToBussForm q₁))).add
        (formSizePoly (sharpToBussForm q₁))).add (t12Poly d₂)).add (PolyBound.const 30)
  | .sharpImplR (q₁ := q₁) d =>
      (((t12Poly d).add (polEquivPoly (sharpToBussForm q₁))).add
        (formSizePoly (sharpToBussForm q₁))).add (PolyBound.const 30)
  | .sAllL (b := b) (q := q) t d => t12SAllLPoly b t (sharpToBussForm q) (t12Poly d)
  | .sAllR (b := b) d => s12AllSharpRPoly b (t12Poly d)
  | .sExL (b := b) d => s12ExSharpLPoly b (t12Poly d)
  | .sExR (b := b) (q := q) t d => t12SExRPoly b t (sharpToBussForm q) (t12Poly d)
  | .conjL d => (t12Poly d).add (PolyBound.const 8)
  | .conjR d₁ d₂ => ((t12Poly d₁).add (t12Poly d₂)).add (PolyBound.const 8)
  | .disjL d₁ d₂ => ((t12Poly d₁).add (t12Poly d₂)).add (PolyBound.const 8)
  | .disjR d => (t12Poly d).add (PolyBound.const 8)
  | .bExL (b := b) d => t12BExLPoly b (t12Poly d)
  | .bExR (b := b) (φ := φ) t d₁ d₂ =>
      t12BExRPoly b t (sigma1bToBussForm φ) (t12Poly d₁) (t12Poly d₂)
  | .cut A d₁ d₂ =>
      (((t12Poly d₁).add (t12Poly d₂)).add (formSizePoly (sigma1bToBussForm A))).add
        (PolyBound.const 20)
  | .ind (Γ := Γ) (Δ := Δ) φ t dBase dStep =>
      t12IndPoly (sigma1bToBussForm φ) t (Γ.map sigma1bToBussForm) (Δ.map sigma1bToBussForm)
        (t12Poly dBase) (t12Poly dStep)

/-- Helper: every formula in `translateT12SeqPol true m env fs` lies in `Σ^q_1 ∪ Π^q_1`. -/
private theorem allSigOrPi1_translateT12SeqPol {ctx : Nat} {m : Fin ctx → Nat}
    (env : ∀ i : Fin ctx, BitVecQ (m i)) (hA : ∀ i, BitVecAtom (env i))
    (fs : List (Sigma1bFormula ctx)) :
    allSigOrPi 1 (translateT12SeqPol true m env fs) = true := by
  induction fs with
  | nil => rfl
  | cons φ rest ih =>
      exact allSigOrPi1_cons
        (isSigOrPi_of_sig' ((rank_translateBussFormPol (sigma1bToBussForm φ) m env
          (fun i => bitVecQFree_of_atom (hA i))).1 (isSigma1b_sigma1bToBussForm φ))) ih

/-- Helper: `translateT12SeqPol` distributes over `List.append`. -/
private theorem translateT12SeqPol_append {ctx : Nat} (pol : Bool) {m : Fin ctx → Nat}
    (env : ∀ i : Fin ctx, BitVecQ (m i)) (xs ys : List (Sigma1bFormula ctx)) :
    translateT12SeqPol pol m env (xs ++ ys) =
      translateT12SeqPol pol m env xs ++ translateT12SeqPol pol m env ys := by
  simp only [translateT12SeqPol, translateSeqPol, List.map_append]

/-- Helper: `sigma1bToBussForm` commutes with `List.map (rename r)`. -/
private theorem map_sigma1bToBussForm_rename {ctx₁ ctx₂ : Nat} (r : Fin ctx₁ → Fin ctx₂)
    (fs : List (Sigma1bFormula ctx₁)) :
    (fs.map (Sigma1bFormula.rename r)).map sigma1bToBussForm =
      (fs.map sigma1bToBussForm).map (·.rename r) := by
  induction fs with
  | nil => rfl
  | cons a rest ih =>
      simp only [List.map_cons, sigma1bToBussForm_rename]
      exact congrArg (_ :: ·) ih

/-- **Genuine Structural Proof Compiler `T¹₂ → G_1` (`compileT12ToG1`):**
recursively compiles every `T12Deriv Γ Δ` (all 32 constructors, including binary-doubling
`Σ^b_1-IND`) into a polynomial-bounded DAG `G_1` proof within `(t12Poly d).eval M`. -/
def compileT12ToG1 {ctx : Nat} {Γ Δ : List (Sigma1bFormula ctx)} (d : T12Deriv Γ Δ)
    {m : Fin ctx → Nat} (env : ∀ i : Fin ctx, BitVecQ (m i))
    (hA : ∀ i, BitVecAtom (env i)) {M : Nat} (hM : maxBitBound m ≤ M) :
    GDAGBounded 1 (translateT12SeqPol true m env Γ) (translateT12SeqPol true m env Δ)
      (polyCost ((t12Poly d).eval M)
        (translateT12SeqPol true m env Γ) (translateT12SeqPol true m env Δ)) :=
  match d with
  | .ax (φ := φ) (Γ := Γ) (Δ := Δ) =>
      (gStarBToGDagB (allSigOrPi1_translateT12SeqPol env hA (φ :: Γ))
        (allSigOrPi1_translateT12SeqPol env hA (φ :: Δ))
        (gStarB_ax_poly (translateT12FormPol true m env φ) List.mem_cons_self List.mem_cons_self)).mono
        (polyCost_mono (by rw [t12Poly, PolyBound.eval_const]; omega) _ _)
  | .basicAx (q := q) (Γ := Γ) (Δ := Δ) dAx =>
      let dG := g1StarB_t12BasicAxData env hA hM dAx
        (translateT12SeqPol true m env Γ) (translateT12SeqPol true m env Δ)
      (gStarBToGDagB (allSigOrPi1_translateT12SeqPol env hA Γ)
        (allSigOrPi1_translateT12SeqPol env hA (.sharp q :: Δ)) dG).mono
        (polyCost_mono_consR _ _ _ _)
  | .botL (Γ := Γ) (Δ := Δ) =>
      (gStarBToGDagB (allSigOrPi1_translateT12SeqPol env hA (.sharp .bot :: Γ))
        (allSigOrPi1_translateT12SeqPol env hA Δ)
        (gStarB_botL_poly List.mem_cons_self)).mono
        (polyCost_mono (by rw [t12Poly, PolyBound.eval_const]; omega) _ _)
  | .topR (Γ := Γ) (Δ := Δ) =>
      (gStarBToGDagB (allSigOrPi1_translateT12SeqPol env hA Γ)
        (allSigOrPi1_translateT12SeqPol env hA (.sharp .top :: Δ))
        (gStarB_topR_poly List.mem_cons_self)).mono
        (polyCost_mono (by rw [t12Poly, PolyBound.eval_const]; omega) _ _)
  | .eqRefl (Γ := Γ) (Δ := Δ) t =>
      gStarBToGDagB (allSigOrPi1_translateT12SeqPol env hA Γ)
        (allSigOrPi1_translateT12SeqPol env hA (.sharp (.eq t t) :: Δ))
        (g1StarB_s12_eqRefl env hA hM t
          (translateT12SeqPol true m env Γ) (translateT12SeqPol true m env Δ))
  | .eqSubst (Γ := Γ) (Δ := Δ) t₁ t₂ φ => by
      have hSub1 : sigma1bToBussForm (φ.subst (substOne t₁)) =
          (sigma1bToBussForm φ).subst (substOne t₁) := sigma1bToBussForm_subst _ φ
      have hSub2 : sigma1bToBussForm (φ.subst (substOne t₂)) =
          (sigma1bToBussForm φ).subst (substOne t₂) := sigma1bToBussForm_subst _ φ
      have hL : translateT12SeqPol true m env (.sharp (.eq t₁ t₂) :: φ.subst (substOne t₁) :: Γ) =
          translateBussFormPol true m env (.eq t₁ t₂) ::
            translateBussFormPol true m env ((sigma1bToBussForm φ).subst (substOne t₁)) ::
            translateT12SeqPol true m env Γ := by
        simp only [translateT12SeqPol, translateSeqPol, List.map_cons, sigma1bToBussForm,
          sharpToBussForm, hSub1]
      have hR : translateT12SeqPol true m env (φ.subst (substOne t₂) :: Δ) =
          translateBussFormPol true m env ((sigma1bToBussForm φ).subst (substOne t₂)) ::
            translateT12SeqPol true m env Δ := by
        simp only [translateT12SeqPol, translateSeqPol, List.map_cons, hSub2]
      let dG := gStarBToGDagB
        (hL ▸ allSigOrPi1_translateT12SeqPol env hA (.sharp (.eq t₁ t₂) :: φ.subst (substOne t₁) :: Γ))
        (hR ▸ allSigOrPi1_translateT12SeqPol env hA (φ.subst (substOne t₂) :: Δ))
        (g1StarB_s12_eqSubst env hA hM t₁ t₂ (sigma1bToBussForm φ)
          (isSigma1b_sigma1bToBussForm φ)
          (translateT12SeqPol true m env Γ) (translateT12SeqPol true m env Δ))
      exact (dG.castL hL.symm |>.castR hR.symm).mono (by rw [hL, hR]; exact Nat.le_refl _)
  | .weakenL (φ := φ) (Γ := Γ) (Δ := Δ) d => by
      have hAφ : isSigOrPi 1 (translateT12FormPol true m env φ) = true :=
        isSigOrPi_of_sig' ((rank_translateBussFormPol (sigma1bToBussForm φ) m env
          (fun i => bitVecQFree_of_atom (hA i))).1 (isSigma1b_sigma1bToBussForm φ))
      let d1 := gDagB_weakenL_poly (translateT12FormPol true m env φ) hAφ
        (allSigOrPi1_translateT12SeqPol env hA Γ) (allSigOrPi1_translateT12SeqPol env hA Δ)
        (compileT12ToG1 d env hA hM)
      refine d1.mono (polyCost_mono ?_ _ _)
      have ha := PolyBound.le_eval_add (t12Poly d) (PolyBound.const 8) M
      rw [PolyBound.eval_const] at ha; dsimp only [t12Poly]; omega
  | .weakenR (φ := φ) (Γ := Γ) (Δ := Δ) d => by
      have hAφ : isSigOrPi 1 (translateT12FormPol true m env φ) = true :=
        isSigOrPi_of_sig' ((rank_translateBussFormPol (sigma1bToBussForm φ) m env
          (fun i => bitVecQFree_of_atom (hA i))).1 (isSigma1b_sigma1bToBussForm φ))
      let d1 := gDagB_weakenR_poly (translateT12FormPol true m env φ) hAφ
        (allSigOrPi1_translateT12SeqPol env hA Γ) (allSigOrPi1_translateT12SeqPol env hA Δ)
        (compileT12ToG1 d env hA hM)
      refine d1.mono (polyCost_mono ?_ _ _)
      have ha := PolyBound.le_eval_add (t12Poly d) (PolyBound.const 8) M
      rw [PolyBound.eval_const] at ha; dsimp only [t12Poly]; omega
  | .contractL (φ := φ) (Γ := Γ) (Δ := Δ) d => by
      let d1 := gDagB_contractL_poly (translateT12FormPol true m env φ)
        (allSigOrPi1_translateT12SeqPol env hA (φ :: Γ)) (allSigOrPi1_translateT12SeqPol env hA Δ)
        (compileT12ToG1 d env hA hM)
      refine d1.mono (polyCost_mono ?_ _ _)
      have ha := PolyBound.le_eval_add ((PolyBound.const 2).mul (t12Poly d)) (PolyBound.const 8) M
      rw [PolyBound.eval_mul, PolyBound.eval_const, PolyBound.eval_const] at ha
      dsimp only [t12Poly]; omega
  | .contractR (φ := φ) (Γ := Γ) (Δ := Δ) d => by
      let d1 := gDagB_contractR_poly (translateT12FormPol true m env φ)
        (allSigOrPi1_translateT12SeqPol env hA Γ) (allSigOrPi1_translateT12SeqPol env hA (φ :: Δ))
        (compileT12ToG1 d env hA hM)
      refine d1.mono (polyCost_mono ?_ _ _)
      have ha := PolyBound.le_eval_add ((PolyBound.const 2).mul (t12Poly d)) (PolyBound.const 8) M
      rw [PolyBound.eval_mul, PolyBound.eval_const, PolyBound.eval_const] at ha
      dsimp only [t12Poly]; omega
  | .exchangeL (Γ₁ := Γ₁) (Γ₂ := Γ₂) (Δ := Δ) (φ := φ) (ψ := ψ) d => by
      have h1 : translateT12SeqPol true m env (Γ₁ ++ φ :: ψ :: Γ₂) =
          translateT12SeqPol true m env Γ₁ ++
            translateT12FormPol true m env φ :: translateT12FormPol true m env ψ ::
            translateT12SeqPol true m env Γ₂ := by
        rw [translateT12SeqPol_append]; rfl
      have h2 : translateT12SeqPol true m env (Γ₁ ++ ψ :: φ :: Γ₂) =
          translateT12SeqPol true m env Γ₁ ++
            translateT12FormPol true m env ψ :: translateT12FormPol true m env φ ::
            translateT12SeqPol true m env Γ₂ := by
        rw [translateT12SeqPol_append]; rfl
      let d0 := ((compileT12ToG1 d env hA hM).castL h1).mono (by rw [h1])
      let dEx := gDagB_exchangeL_poly (translateT12FormPol true m env φ)
        (translateT12FormPol true m env ψ)
        (h2 ▸ allSigOrPi1_translateT12SeqPol env hA (Γ₁ ++ ψ :: φ :: Γ₂))
        (allSigOrPi1_translateT12SeqPol env hA Δ) d0
      refine (dEx.castL h2.symm).mono ?_
      rw [h2]; refine polyCost_mono ?_ _ _
      have ha := PolyBound.le_eval_add (t12Poly d) (PolyBound.const 8) M
      rw [PolyBound.eval_const] at ha; dsimp only [t12Poly]; omega
  | .exchangeR (Γ := Γ) (Δ₁ := Δ₁) (Δ₂ := Δ₂) (φ := φ) (ψ := ψ) d => by
      have h1 : translateT12SeqPol true m env (Δ₁ ++ φ :: ψ :: Δ₂) =
          translateT12SeqPol true m env Δ₁ ++
            translateT12FormPol true m env φ :: translateT12FormPol true m env ψ ::
            translateT12SeqPol true m env Δ₂ := by
        rw [translateT12SeqPol_append]; rfl
      have h2 : translateT12SeqPol true m env (Δ₁ ++ ψ :: φ :: Δ₂) =
          translateT12SeqPol true m env Δ₁ ++
            translateT12FormPol true m env ψ :: translateT12FormPol true m env φ ::
            translateT12SeqPol true m env Δ₂ := by
        rw [translateT12SeqPol_append]; rfl
      let d0 := ((compileT12ToG1 d env hA hM).castR h1).mono (by rw [h1])
      let dEx := gDagB_exchangeR_poly (translateT12FormPol true m env φ)
        (translateT12FormPol true m env ψ)
        (allSigOrPi1_translateT12SeqPol env hA Γ)
        (h2 ▸ allSigOrPi1_translateT12SeqPol env hA (Δ₁ ++ ψ :: φ :: Δ₂)) d0
      refine (dEx.castR h2.symm).mono ?_
      rw [h2]; refine polyCost_mono ?_ _ _
      have ha := PolyBound.le_eval_add (t12Poly d) (PolyBound.const 8) M
      rw [PolyBound.eval_const] at ha; dsimp only [t12Poly]; omega
  | .sharpNegL (Γ := Γ) (Δ := Δ) (q := q) d => by
      let Γ' := translateT12SeqPol true m env Γ
      let Δ' := translateT12SeqPol true m env Δ
      let qPos := translateBussFormPol true m env (sharpToBussForm q)
      let qNeg := translateBussFormPol false m env (sharpToBussForm q)
      have hSigP : IsSigmaQ 1 qPos = true :=
        (rank_translateBussFormPol (sharpToBussForm q) m env
          (fun i => bitVecQFree_of_atom (hA i))).1 (isSigma1b_of_isSigma0b (isSigma0b_sharpToBussForm q))
      have hPiN : IsPiQ 1 qNeg = true :=
        (rank_translateBussFormPol (sharpToBussForm q) m env
          (fun i => bitVecQFree_of_atom (hA i))).2 (isSigma0b_sharpToBussForm q)
      have hSzP : qSize qPos ≤ (formSizePoly (sharpToBussForm q)).eval M :=
        qSize_translateBussFormPol_atom_le true env hA hM (sharpToBussForm q)
      let dBr := gStarBToGDagB
        (allSigOrPi1_cons (isSigOrPi_of_sig' hSigP) (allSigOrPi1_translateT12SeqPol env hA Γ))
        (allSigOrPi1_cons (isSigOrPi_of_pi' hPiN) (allSigOrPi1_translateT12SeqPol env hA Δ))
        (g1StarB_sigma0b_pol_equiv (sharpToBussForm q) (isSigma0b_sharpToBussForm q)
          env hA hM (Γ := Γ') (Δ := Δ')).1
      let dCut := gDagB_cutR_poly qPos qNeg ((formSizePoly (sharpToBussForm q)).eval M)
        (allSigOrPi1_translateT12SeqPol env hA Γ) (allSigOrPi1_translateT12SeqPol env hA Δ)
        hSigP (isSigOrPi_of_pi' hPiN) hSzP (compileT12ToG1 d env hA hM) dBr
      let dNeg := gDagB_negL_poly qNeg (isSigOrPi_of_pi' hPiN)
        (allSigOrPi1_translateT12SeqPol env hA Γ) (allSigOrPi1_translateT12SeqPol env hA Δ) dCut
      refine dNeg.mono (polyCost_mono ?_ _ _)
      have h1 := PolyBound.le_eval_add (t12Poly d) (polEquivPoly (sharpToBussForm q)) M
      have h2 := PolyBound.le_eval_add ((t12Poly d).add (polEquivPoly (sharpToBussForm q)))
        (formSizePoly (sharpToBussForm q)) M
      have h3 := PolyBound.le_eval_add
        (((t12Poly d).add (polEquivPoly (sharpToBussForm q))).add (formSizePoly (sharpToBussForm q)))
        (PolyBound.const 30) M
      rw [PolyBound.eval_const] at h3; dsimp only [t12Poly]; omega
  | .sharpNegR (Γ := Γ) (Δ := Δ) (q := q) d => by
      let Γ' := translateT12SeqPol true m env Γ
      let Δ' := translateT12SeqPol true m env Δ
      let qPos := translateBussFormPol true m env (sharpToBussForm q)
      let qNeg := translateBussFormPol false m env (sharpToBussForm q)
      have hSigP : IsSigmaQ 1 qPos = true :=
        (rank_translateBussFormPol (sharpToBussForm q) m env
          (fun i => bitVecQFree_of_atom (hA i))).1 (isSigma1b_of_isSigma0b (isSigma0b_sharpToBussForm q))
      have hPiN : IsPiQ 1 qNeg = true :=
        (rank_translateBussFormPol (sharpToBussForm q) m env
          (fun i => bitVecQFree_of_atom (hA i))).2 (isSigma0b_sharpToBussForm q)
      have hSzP : qSize qPos ≤ (formSizePoly (sharpToBussForm q)).eval M :=
        qSize_translateBussFormPol_atom_le true env hA hM (sharpToBussForm q)
      let dBr := gStarBToGDagB
        (allSigOrPi1_cons (isSigOrPi_of_pi' hPiN) (allSigOrPi1_translateT12SeqPol env hA Γ))
        (allSigOrPi1_cons (isSigOrPi_of_sig' hSigP) (allSigOrPi1_translateT12SeqPol env hA Δ))
        (g1StarB_sigma0b_pol_equiv (sharpToBussForm q) (isSigma0b_sharpToBussForm q)
          env hA hM (Γ := Γ') (Δ := Δ')).2
      let dPremW1 := gDagB_weakenL_poly qNeg (isSigOrPi_of_pi' hPiN)
        (allSigOrPi1_cons (isSigOrPi_of_sig' hSigP) (allSigOrPi1_translateT12SeqPol env hA Γ))
        (allSigOrPi1_translateT12SeqPol env hA Δ) (compileT12ToG1 d env hA hM)
      let dPremW := gDagB_exchangeL_poly (Γ₁ := []) (Γ₂ := Γ') qNeg qPos
        (allSigOrPi1_cons (isSigOrPi_of_sig' hSigP)
          (allSigOrPi1_cons (isSigOrPi_of_pi' hPiN) (allSigOrPi1_translateT12SeqPol env hA Γ)))
        (allSigOrPi1_translateT12SeqPol env hA Δ) dPremW1
      let dCut := gDagB_cut_poly qPos ((formSizePoly (sharpToBussForm q)).eval M)
        (allSigOrPi1_cons (isSigOrPi_of_pi' hPiN) (allSigOrPi1_translateT12SeqPol env hA Γ))
        (allSigOrPi1_translateT12SeqPol env hA Δ) hSigP hSzP dBr dPremW
      let dNeg := gDagB_negR_poly qNeg (isSigOrPi_of_pi' hPiN)
        (allSigOrPi1_translateT12SeqPol env hA Γ) (allSigOrPi1_translateT12SeqPol env hA Δ) dCut
      refine dNeg.mono (polyCost_mono ?_ _ _)
      have h1 := PolyBound.le_eval_add (t12Poly d) (polEquivPoly (sharpToBussForm q)) M
      have h2 := PolyBound.le_eval_add ((t12Poly d).add (polEquivPoly (sharpToBussForm q)))
        (formSizePoly (sharpToBussForm q)) M
      have h3 := PolyBound.le_eval_add
        (((t12Poly d).add (polEquivPoly (sharpToBussForm q))).add (formSizePoly (sharpToBussForm q)))
        (PolyBound.const 30) M
      rw [PolyBound.eval_const] at h3; dsimp only [t12Poly]; omega
  | .sharpConjL (Γ := Γ) (Δ := Δ) (q₁ := q₁) (q₂ := q₂) d => by
      have hAand : isSigOrPi 1 (translateT12FormPol true m env (.sharp (.conj q₁ q₂))) = true :=
        isSigOrPi_of_sig' ((rank_translateBussFormPol _ m env
          (fun i => bitVecQFree_of_atom (hA i))).1 (isSigma1b_sigma1bToBussForm _))
      let d1 := gDagB_andL_poly2 (translateT12FormPol true m env (.sharp q₁))
        (translateT12FormPol true m env (.sharp q₂)) hAand
        (allSigOrPi1_translateT12SeqPol env hA Γ) (allSigOrPi1_translateT12SeqPol env hA Δ)
        (compileT12ToG1 d env hA hM)
      refine d1.mono (polyCost_mono ?_ _ _)
      have ha := PolyBound.le_eval_add (t12Poly d) (PolyBound.const 8) M
      rw [PolyBound.eval_const] at ha; dsimp only [t12Poly]; omega
  | .sharpConjR (Γ := Γ) (Δ := Δ) (q₁ := q₁) (q₂ := q₂) d₁ d₂ => by
      have hAand : isSigOrPi 1 (translateT12FormPol true m env (.sharp (.conj q₁ q₂))) = true :=
        isSigOrPi_of_sig' ((rank_translateBussFormPol _ m env
          (fun i => bitVecQFree_of_atom (hA i))).1 (isSigma1b_sigma1bToBussForm _))
      let dC := gDagB_andR_poly (translateT12FormPol true m env (.sharp q₁))
        (translateT12FormPol true m env (.sharp q₂)) hAand
        (allSigOrPi1_translateT12SeqPol env hA Γ) (allSigOrPi1_translateT12SeqPol env hA Δ)
        (compileT12ToG1 d₁ env hA hM) (compileT12ToG1 d₂ env hA hM)
      refine dC.mono (polyCost_mono ?_ _ _)
      have h1 := PolyBound.le_eval_add (t12Poly d₁) (t12Poly d₂) M
      have h2 := PolyBound.le_eval_add ((t12Poly d₁).add (t12Poly d₂)) (PolyBound.const 8) M
      rw [PolyBound.eval_const] at h2; dsimp only [t12Poly]; omega
  | .sharpDisjL (Γ := Γ) (Δ := Δ) (q₁ := q₁) (q₂ := q₂) d₁ d₂ => by
      have hAor : isSigOrPi 1 (translateT12FormPol true m env (.sharp (.disj q₁ q₂))) = true :=
        isSigOrPi_of_sig' ((rank_translateBussFormPol _ m env
          (fun i => bitVecQFree_of_atom (hA i))).1 (isSigma1b_sigma1bToBussForm _))
      let dD := gDagB_orL_poly (translateT12FormPol true m env (.sharp q₁))
        (translateT12FormPol true m env (.sharp q₂)) hAor
        (allSigOrPi1_translateT12SeqPol env hA Γ) (allSigOrPi1_translateT12SeqPol env hA Δ)
        (compileT12ToG1 d₁ env hA hM) (compileT12ToG1 d₂ env hA hM)
      refine dD.mono (polyCost_mono ?_ _ _)
      have h1 := PolyBound.le_eval_add (t12Poly d₁) (t12Poly d₂) M
      have h2 := PolyBound.le_eval_add ((t12Poly d₁).add (t12Poly d₂)) (PolyBound.const 8) M
      rw [PolyBound.eval_const] at h2; dsimp only [t12Poly]; omega
  | .sharpDisjR (Γ := Γ) (Δ := Δ) (q₁ := q₁) (q₂ := q₂) d => by
      have hAor : isSigOrPi 1 (translateT12FormPol true m env (.sharp (.disj q₁ q₂))) = true :=
        isSigOrPi_of_sig' ((rank_translateBussFormPol _ m env
          (fun i => bitVecQFree_of_atom (hA i))).1 (isSigma1b_sigma1bToBussForm _))
      let dD := gDagB_orR_poly2 (translateT12FormPol true m env (.sharp q₁))
        (translateT12FormPol true m env (.sharp q₂)) hAor
        (allSigOrPi1_translateT12SeqPol env hA Γ) (allSigOrPi1_translateT12SeqPol env hA Δ)
        (compileT12ToG1 d env hA hM)
      refine dD.mono (polyCost_mono ?_ _ _)
      have ha := PolyBound.le_eval_add (t12Poly d) (PolyBound.const 8) M
      rw [PolyBound.eval_const] at ha; dsimp only [t12Poly]; omega
  | .sharpImplL (Γ := Γ) (Δ := Δ) (q₁ := q₁) (q₂ := q₂) d₁ d₂ => by
      let Γ' := translateT12SeqPol true m env Γ
      let Δ' := translateT12SeqPol true m env Δ
      let q1Pos := translateBussFormPol true m env (sharpToBussForm q₁)
      let q1Neg := translateBussFormPol false m env (sharpToBussForm q₁)
      let q2Pos := translateBussFormPol true m env (sharpToBussForm q₂)
      have hSig1P : IsSigmaQ 1 q1Pos = true :=
        (rank_translateBussFormPol (sharpToBussForm q₁) m env
          (fun i => bitVecQFree_of_atom (hA i))).1 (isSigma1b_of_isSigma0b (isSigma0b_sharpToBussForm q₁))
      have hPi1N : IsPiQ 1 q1Neg = true :=
        (rank_translateBussFormPol (sharpToBussForm q₁) m env
          (fun i => bitVecQFree_of_atom (hA i))).2 (isSigma0b_sharpToBussForm q₁)
      have hSig2P : IsSigmaQ 1 q2Pos = true :=
        (rank_translateBussFormPol (sharpToBussForm q₂) m env
          (fun i => bitVecQFree_of_atom (hA i))).1 (isSigma1b_of_isSigma0b (isSigma0b_sharpToBussForm q₂))
      have hSz1P : qSize q1Pos ≤ (formSizePoly (sharpToBussForm q₁)).eval M :=
        qSize_translateBussFormPol_atom_le true env hA hM (sharpToBussForm q₁)
      let dBr := gStarBToGDagB
        (allSigOrPi1_cons (isSigOrPi_of_sig' hSig1P) (allSigOrPi1_translateT12SeqPol env hA Γ))
        (allSigOrPi1_cons (isSigOrPi_of_pi' hPi1N) (allSigOrPi1_translateT12SeqPol env hA Δ))
        (g1StarB_sigma0b_pol_equiv (sharpToBussForm q₁) (isSigma0b_sharpToBussForm q₁)
          env hA hM (Γ := Γ') (Δ := Δ')).1
      let d1N := gDagB_cutR_poly q1Pos q1Neg ((formSizePoly (sharpToBussForm q₁)).eval M)
        (allSigOrPi1_translateT12SeqPol env hA Γ) (allSigOrPi1_translateT12SeqPol env hA Δ)
        hSig1P (isSigOrPi_of_pi' hPi1N) hSz1P (compileT12ToG1 d₁ env hA hM) dBr
      let dImp := gDagB_impL_poly q1Neg q2Pos (isSigOrPi_of_sig' (isSigmaQ_imp_succ hPi1N hSig2P))
        (allSigOrPi1_translateT12SeqPol env hA Γ) (allSigOrPi1_translateT12SeqPol env hA Δ)
        d1N (compileT12ToG1 d₂ env hA hM)
      refine dImp.mono (polyCost_mono ?_ _ _)
      have h1 := PolyBound.le_eval_add (t12Poly d₁) (polEquivPoly (sharpToBussForm q₁)) M
      have h2 := PolyBound.le_eval_add ((t12Poly d₁).add (polEquivPoly (sharpToBussForm q₁)))
        (formSizePoly (sharpToBussForm q₁)) M
      have h3 := PolyBound.le_eval_add
        (((t12Poly d₁).add (polEquivPoly (sharpToBussForm q₁))).add (formSizePoly (sharpToBussForm q₁)))
        (t12Poly d₂) M
      have h4 := PolyBound.le_eval_add
        ((((t12Poly d₁).add (polEquivPoly (sharpToBussForm q₁))).add (formSizePoly (sharpToBussForm q₁))).add
          (t12Poly d₂)) (PolyBound.const 30) M
      rw [PolyBound.eval_const] at h4; dsimp only [t12Poly]; omega
  | .sharpImplR (Γ := Γ) (Δ := Δ) (q₁ := q₁) (q₂ := q₂) d => by
      let Γ' := translateT12SeqPol true m env Γ
      let Δ' := translateT12SeqPol true m env Δ
      let q1Pos := translateBussFormPol true m env (sharpToBussForm q₁)
      let q1Neg := translateBussFormPol false m env (sharpToBussForm q₁)
      let q2Pos := translateBussFormPol true m env (sharpToBussForm q₂)
      have hSig1P : IsSigmaQ 1 q1Pos = true :=
        (rank_translateBussFormPol (sharpToBussForm q₁) m env
          (fun i => bitVecQFree_of_atom (hA i))).1 (isSigma1b_of_isSigma0b (isSigma0b_sharpToBussForm q₁))
      have hPi1N : IsPiQ 1 q1Neg = true :=
        (rank_translateBussFormPol (sharpToBussForm q₁) m env
          (fun i => bitVecQFree_of_atom (hA i))).2 (isSigma0b_sharpToBussForm q₁)
      have hSig2P : IsSigmaQ 1 q2Pos = true :=
        (rank_translateBussFormPol (sharpToBussForm q₂) m env
          (fun i => bitVecQFree_of_atom (hA i))).1 (isSigma1b_of_isSigma0b (isSigma0b_sharpToBussForm q₂))
      have hSz1P : qSize q1Pos ≤ (formSizePoly (sharpToBussForm q₁)).eval M :=
        qSize_translateBussFormPol_atom_le true env hA hM (sharpToBussForm q₁)
      let dBr := gStarBToGDagB
        (allSigOrPi1_cons (isSigOrPi_of_pi' hPi1N) (allSigOrPi1_translateT12SeqPol env hA Γ))
        (allSigOrPi1_cons (isSigOrPi_of_sig' hSig1P)
          (allSigOrPi1_cons (isSigOrPi_of_sig' hSig2P) (allSigOrPi1_translateT12SeqPol env hA Δ)))
        (g1StarB_sigma0b_pol_equiv (sharpToBussForm q₁) (isSigma0b_sharpToBussForm q₁)
          env hA hM (Γ := Γ') (Δ := q2Pos :: Δ')).2
      let dPremW1 := gDagB_weakenL_poly q1Neg (isSigOrPi_of_pi' hPi1N)
        (allSigOrPi1_cons (isSigOrPi_of_sig' hSig1P) (allSigOrPi1_translateT12SeqPol env hA Γ))
        (allSigOrPi1_cons (isSigOrPi_of_sig' hSig2P) (allSigOrPi1_translateT12SeqPol env hA Δ))
        (compileT12ToG1 d env hA hM)
      let dPremW := gDagB_exchangeL_poly (Γ₁ := []) (Γ₂ := Γ') q1Neg q1Pos
        (allSigOrPi1_cons (isSigOrPi_of_sig' hSig1P)
          (allSigOrPi1_cons (isSigOrPi_of_pi' hPi1N) (allSigOrPi1_translateT12SeqPol env hA Γ)))
        (allSigOrPi1_cons (isSigOrPi_of_sig' hSig2P) (allSigOrPi1_translateT12SeqPol env hA Δ))
        dPremW1
      let dCut := gDagB_cut_poly q1Pos ((formSizePoly (sharpToBussForm q₁)).eval M)
        (allSigOrPi1_cons (isSigOrPi_of_pi' hPi1N) (allSigOrPi1_translateT12SeqPol env hA Γ))
        (allSigOrPi1_cons (isSigOrPi_of_sig' hSig2P) (allSigOrPi1_translateT12SeqPol env hA Δ))
        hSig1P hSz1P dBr dPremW
      let dImp := gDagB_impR_poly2 q1Neg q2Pos (isSigOrPi_of_sig' (isSigmaQ_imp_succ hPi1N hSig2P))
        (allSigOrPi1_translateT12SeqPol env hA Γ) (allSigOrPi1_translateT12SeqPol env hA Δ) dCut
      refine dImp.mono (polyCost_mono ?_ _ _)
      have h1 := PolyBound.le_eval_add (t12Poly d) (polEquivPoly (sharpToBussForm q₁)) M
      have h2 := PolyBound.le_eval_add ((t12Poly d).add (polEquivPoly (sharpToBussForm q₁)))
        (formSizePoly (sharpToBussForm q₁)) M
      have h3 := PolyBound.le_eval_add
        (((t12Poly d).add (polEquivPoly (sharpToBussForm q₁))).add (formSizePoly (sharpToBussForm q₁)))
        (PolyBound.const 30) M
      rw [PolyBound.eval_const] at h3; dsimp only [t12Poly]; omega
  | .sAllL (Γ := Γ) (Δ := Δ) (b := b) (q := q) t d => by
      have hSub : sharpToBussForm (q.subst (substOne t)) =
          (sharpToBussForm q).subst (substOne t) := sharpToBussForm_subst _ q
      have hL : translateT12SeqPol true m env (.sharp (q.subst (substOne t)) :: Γ) =
          translateBussFormPol true m env ((sharpToBussForm q).subst (substOne t)) ::
            translateT12SeqPol true m env Γ := by
        simp only [translateT12SeqPol, translateSeqPol, List.map_cons, sigma1bToBussForm, hSub]
      let d0 := ((compileT12ToG1 d env hA hM).castL hL).mono (by rw [hL])
      exact gDagB_t12_sAllL env hA hM b t (sharpToBussForm q)
        (isSigma1b_of_isSigma0b (isSigma0b_sharpToBussForm q))
        (allSigOrPi1_translateT12SeqPol env hA Γ) (allSigOrPi1_translateT12SeqPol env hA Δ) d0
  | .sAllR (Γ := Γ) (Δ := Δ) (b := b) (q := q) d => by
      exact gDagB_t12_sAllR env hA hM b (sharpToBussForm q)
        (isSigma1b_of_isSigma0b (isSigma0b_sharpToBussForm q))
        (Γ.map sigma1bToBussForm) (Δ.map sigma1bToBussForm)
        (allSigma1b_map_sigma1bToBussForm Γ) (allSigma1b_map_sigma1bToBussForm Δ) (t12Poly d)
        (fun {W} u hu {M'} hM' => by
          have hMapΓ := map_sigma1bToBussForm_rename Fin.succ Γ
          have hMapΔ := map_sigma1bToBussForm_rename Fin.succ Δ
          have hL : translateT12SeqPol true (consBounds W m) (consBitVec u env)
              (.sharp (.le (.var 0) (bitLenTerm (b.rename Fin.succ))) ::
                Γ.map (Sigma1bFormula.rename Fin.succ)) =
              translateSeqPol true (consBounds W m) (consBitVec u env)
                (.le (.var 0) (bitLenTerm (b.rename Fin.succ)) ::
                  (Γ.map sigma1bToBussForm).map (·.rename Fin.succ)) := by
            dsimp only [translateT12SeqPol]; rw [List.map_cons, hMapΓ]; rfl
          have hR : translateT12SeqPol true (consBounds W m) (consBitVec u env)
              (.sharp q :: Δ.map (Sigma1bFormula.rename Fin.succ)) =
              translateSeqPol true (consBounds W m) (consBitVec u env)
                (sharpToBussForm q :: (Δ.map sigma1bToBussForm).map (·.rename Fin.succ)) := by
            dsimp only [translateT12SeqPol]; rw [List.map_cons, hMapΔ]; rfl
          exact ((compileT12ToG1 d (consBitVec u env) (bitVecAtom_consBitVec hu hA) hM').castL hL
            |>.castR hR).mono (by rw [hL, hR]))
  | .sExL (Γ := Γ) (Δ := Δ) (b := b) (q := q) d => by
      exact gDagB_t12_sExL env hA hM b (sharpToBussForm q)
        (isSigma1b_of_isSigma0b (isSigma0b_sharpToBussForm q))
        (Γ.map sigma1bToBussForm) (Δ.map sigma1bToBussForm)
        (allSigma1b_map_sigma1bToBussForm Γ) (allSigma1b_map_sigma1bToBussForm Δ) (t12Poly d)
        (fun {W} u hu {M'} hM' => by
          have hMapΓ := map_sigma1bToBussForm_rename Fin.succ Γ
          have hMapΔ := map_sigma1bToBussForm_rename Fin.succ Δ
          have hL : translateT12SeqPol true (consBounds W m) (consBitVec u env)
              (.sharp (.le (.var 0) (bitLenTerm (b.rename Fin.succ))) :: .sharp q ::
                Γ.map (Sigma1bFormula.rename Fin.succ)) =
              translateSeqPol true (consBounds W m) (consBitVec u env)
                (.le (.var 0) (bitLenTerm (b.rename Fin.succ)) :: sharpToBussForm q ::
                  (Γ.map sigma1bToBussForm).map (·.rename Fin.succ)) := by
            dsimp only [translateT12SeqPol]; rw [List.map_cons, List.map_cons, hMapΓ]; rfl
          have hR : translateT12SeqPol true (consBounds W m) (consBitVec u env)
              (Δ.map (Sigma1bFormula.rename Fin.succ)) =
              translateSeqPol true (consBounds W m) (consBitVec u env)
                ((Δ.map sigma1bToBussForm).map (·.rename Fin.succ)) := by
            dsimp only [translateT12SeqPol]; rw [hMapΔ]
          exact ((compileT12ToG1 d (consBitVec u env) (bitVecAtom_consBitVec hu hA) hM').castL hL
            |>.castR hR).mono (by rw [hL, hR]))
  | .sExR (Γ := Γ) (Δ := Δ) (b := b) (q := q) t d => by
      have hSub : sharpToBussForm (q.subst (substOne t)) =
          (sharpToBussForm q).subst (substOne t) := sharpToBussForm_subst _ q
      have hR : translateT12SeqPol true m env (.sharp (q.subst (substOne t)) :: Δ) =
          translateBussFormPol true m env ((sharpToBussForm q).subst (substOne t)) ::
            translateT12SeqPol true m env Δ := by
        simp only [translateT12SeqPol, translateSeqPol, List.map_cons, sigma1bToBussForm, hSub]
      let d0 := ((compileT12ToG1 d env hA hM).castR hR).mono (by rw [hR])
      exact gDagB_t12_sExR env hA hM b t (sharpToBussForm q)
        (isSigma1b_of_isSigma0b (isSigma0b_sharpToBussForm q))
        (allSigOrPi1_translateT12SeqPol env hA Γ) (allSigOrPi1_translateT12SeqPol env hA Δ) d0
  | .conjL (Γ := Γ) (Δ := Δ) (φ := φ) (ψ := ψ) d => by
      have hAand : isSigOrPi 1 (translateT12FormPol true m env (.conj φ ψ)) = true :=
        isSigOrPi_of_sig' ((rank_translateBussFormPol _ m env
          (fun i => bitVecQFree_of_atom (hA i))).1 (isSigma1b_sigma1bToBussForm _))
      let d1 := gDagB_andL_poly2 (translateT12FormPol true m env φ)
        (translateT12FormPol true m env ψ) hAand
        (allSigOrPi1_translateT12SeqPol env hA Γ) (allSigOrPi1_translateT12SeqPol env hA Δ)
        (compileT12ToG1 d env hA hM)
      refine d1.mono (polyCost_mono ?_ _ _)
      have ha := PolyBound.le_eval_add (t12Poly d) (PolyBound.const 8) M
      rw [PolyBound.eval_const] at ha; dsimp only [t12Poly]; omega
  | .conjR (Γ := Γ) (Δ := Δ) (φ := φ) (ψ := ψ) d₁ d₂ => by
      have hAand : isSigOrPi 1 (translateT12FormPol true m env (.conj φ ψ)) = true :=
        isSigOrPi_of_sig' ((rank_translateBussFormPol _ m env
          (fun i => bitVecQFree_of_atom (hA i))).1 (isSigma1b_sigma1bToBussForm _))
      let dC := gDagB_andR_poly (translateT12FormPol true m env φ)
        (translateT12FormPol true m env ψ) hAand
        (allSigOrPi1_translateT12SeqPol env hA Γ) (allSigOrPi1_translateT12SeqPol env hA Δ)
        (compileT12ToG1 d₁ env hA hM) (compileT12ToG1 d₂ env hA hM)
      refine dC.mono (polyCost_mono ?_ _ _)
      have h1 := PolyBound.le_eval_add (t12Poly d₁) (t12Poly d₂) M
      have h2 := PolyBound.le_eval_add ((t12Poly d₁).add (t12Poly d₂)) (PolyBound.const 8) M
      rw [PolyBound.eval_const] at h2; dsimp only [t12Poly]; omega
  | .disjL (Γ := Γ) (Δ := Δ) (φ := φ) (ψ := ψ) d₁ d₂ => by
      have hAor : isSigOrPi 1 (translateT12FormPol true m env (.disj φ ψ)) = true :=
        isSigOrPi_of_sig' ((rank_translateBussFormPol _ m env
          (fun i => bitVecQFree_of_atom (hA i))).1 (isSigma1b_sigma1bToBussForm _))
      let dD := gDagB_orL_poly (translateT12FormPol true m env φ)
        (translateT12FormPol true m env ψ) hAor
        (allSigOrPi1_translateT12SeqPol env hA Γ) (allSigOrPi1_translateT12SeqPol env hA Δ)
        (compileT12ToG1 d₁ env hA hM) (compileT12ToG1 d₂ env hA hM)
      refine dD.mono (polyCost_mono ?_ _ _)
      have h1 := PolyBound.le_eval_add (t12Poly d₁) (t12Poly d₂) M
      have h2 := PolyBound.le_eval_add ((t12Poly d₁).add (t12Poly d₂)) (PolyBound.const 8) M
      rw [PolyBound.eval_const] at h2; dsimp only [t12Poly]; omega
  | .disjR (Γ := Γ) (Δ := Δ) (φ := φ) (ψ := ψ) d => by
      have hAor : isSigOrPi 1 (translateT12FormPol true m env (.disj φ ψ)) = true :=
        isSigOrPi_of_sig' ((rank_translateBussFormPol _ m env
          (fun i => bitVecQFree_of_atom (hA i))).1 (isSigma1b_sigma1bToBussForm _))
      let dD := gDagB_orR_poly2 (translateT12FormPol true m env φ)
        (translateT12FormPol true m env ψ) hAor
        (allSigOrPi1_translateT12SeqPol env hA Γ) (allSigOrPi1_translateT12SeqPol env hA Δ)
        (compileT12ToG1 d env hA hM)
      refine dD.mono (polyCost_mono ?_ _ _)
      have ha := PolyBound.le_eval_add (t12Poly d) (PolyBound.const 8) M
      rw [PolyBound.eval_const] at ha; dsimp only [t12Poly]; omega
  | .bExL (Γ := Γ) (Δ := Δ) (b := b) (φ := φ) d => by
      exact gDagB_t12_bExL env hA hM b (sigma1bToBussForm φ) (isSigma1b_sigma1bToBussForm φ)
        (Γ.map sigma1bToBussForm) (Δ.map sigma1bToBussForm)
        (allSigma1b_map_sigma1bToBussForm Γ) (allSigma1b_map_sigma1bToBussForm Δ) (t12Poly d)
        (fun {W} u hu {M'} hM' => by
          have hMapΓ := map_sigma1bToBussForm_rename Fin.succ Γ
          have hMapΔ := map_sigma1bToBussForm_rename Fin.succ Δ
          have hL : translateT12SeqPol true (consBounds W m) (consBitVec u env)
              (.sharp (.le (.var 0) (b.rename Fin.succ)) :: φ ::
                Γ.map (Sigma1bFormula.rename Fin.succ)) =
              translateSeqPol true (consBounds W m) (consBitVec u env)
                (.le (.var 0) (b.rename Fin.succ) :: sigma1bToBussForm φ ::
                  (Γ.map sigma1bToBussForm).map (·.rename Fin.succ)) := by
            dsimp only [translateT12SeqPol]; rw [List.map_cons, List.map_cons, hMapΓ]; rfl
          have hR : translateT12SeqPol true (consBounds W m) (consBitVec u env)
              (Δ.map (Sigma1bFormula.rename Fin.succ)) =
              translateSeqPol true (consBounds W m) (consBitVec u env)
                ((Δ.map sigma1bToBussForm).map (·.rename Fin.succ)) := by
            dsimp only [translateT12SeqPol]; rw [hMapΔ]
          exact ((compileT12ToG1 d (consBitVec u env) (bitVecAtom_consBitVec hu hA) hM').castL hL
            |>.castR hR).mono (by rw [hL, hR]))
  | .bExR (Γ := Γ) (Δ := Δ) (b := b) (φ := φ) t d₁ d₂ => by
      have hSub : sigma1bToBussForm (φ.subst (substOne t)) =
          (sigma1bToBussForm φ).subst (substOne t) := sigma1bToBussForm_subst _ φ
      have hR2 : translateT12SeqPol true m env (φ.subst (substOne t) :: Δ) =
          translateBussFormPol true m env ((sigma1bToBussForm φ).subst (substOne t)) ::
            translateT12SeqPol true m env Δ := by
        simp only [translateT12SeqPol, translateSeqPol, List.map_cons, hSub]
      let d2' := ((compileT12ToG1 d₂ env hA hM).castR hR2).mono (by rw [hR2])
      exact gDagB_t12_bExR env hA hM b t (sigma1bToBussForm φ) (isSigma1b_sigma1bToBussForm φ)
        (allSigOrPi1_translateT12SeqPol env hA Γ) (allSigOrPi1_translateT12SeqPol env hA Δ)
        (compileT12ToG1 d₁ env hA hM) d2'
  | .cut (Γ := Γ) (Δ := Δ) A d₁ d₂ => by
      have hSigA : IsSigmaQ 1 (translateT12FormPol true m env A) = true :=
        (rank_translateBussFormPol (sigma1bToBussForm A) m env
          (fun i => bitVecQFree_of_atom (hA i))).1 (isSigma1b_sigma1bToBussForm A)
      have hSzA : qSize (translateT12FormPol true m env A) ≤
          (formSizePoly (sigma1bToBussForm A)).eval M :=
        qSize_translateBussFormPol_atom_le true env hA hM (sigma1bToBussForm A)
      let dC := gDagB_cut_poly (translateT12FormPol true m env A)
        ((formSizePoly (sigma1bToBussForm A)).eval M)
        (allSigOrPi1_translateT12SeqPol env hA Γ) (allSigOrPi1_translateT12SeqPol env hA Δ)
        hSigA hSzA (compileT12ToG1 d₁ env hA hM) (compileT12ToG1 d₂ env hA hM)
      refine dC.mono (polyCost_mono ?_ _ _)
      have h1 := PolyBound.le_eval_add (t12Poly d₁) (t12Poly d₂) M
      have h2 := PolyBound.le_eval_add ((t12Poly d₁).add (t12Poly d₂))
        (formSizePoly (sigma1bToBussForm A)) M
      have h3 := PolyBound.le_eval_add
        (((t12Poly d₁).add (t12Poly d₂)).add (formSizePoly (sigma1bToBussForm A)))
        (PolyBound.const 20) M
      rw [PolyBound.eval_const] at h3; dsimp only [t12Poly]; omega
  | .ind (Γ := Γ) (Δ := Δ) φ t dBase dStep => by
      have hSub0 : sigma1bToBussForm (φ.subst (substOne zeroTerm)) =
          (sigma1bToBussForm φ).subst (substOne zeroTerm) := sigma1bToBussForm_subst _ φ
      have hSubT : sigma1bToBussForm (φ.subst (substOne t)) =
          (sigma1bToBussForm φ).subst (substOne t) := sigma1bToBussForm_subst _ φ
      have hSubS : sigma1bToBussForm (φ.subst (substZeroInPlace (succTerm (.var 0)))) =
          (sigma1bToBussForm φ).subst (substZeroInPlace (succTerm (.var 0))) :=
        sigma1bToBussForm_subst _ φ
      have hR0 : translateT12SeqPol true m env (φ.subst (substOne zeroTerm) :: Δ) =
          translateBussFormPol true m env ((sigma1bToBussForm φ).subst (substOne zeroTerm)) ::
            translateSeqPol true m env (Δ.map sigma1bToBussForm) := by
        simp only [translateT12SeqPol, translateSeqPol, List.map_cons, hSub0]
      have hRT : translateT12SeqPol true m env (φ.subst (substOne t) :: Δ) =
          translateBussFormPol true m env ((sigma1bToBussForm φ).subst (substOne t)) ::
            translateSeqPol true m env (Δ.map sigma1bToBussForm) := by
        simp only [translateT12SeqPol, translateSeqPol, List.map_cons, hSubT]
      let dB' := ((compileT12ToG1 dBase env hA hM).castR hR0).mono (by rw [hR0])
      let dInd := gDag1_sigma1b_ind env hA hM (sigma1bToBussForm φ) (isSigma1b_sigma1bToBussForm φ)
        t (Γ.map sigma1bToBussForm) (Δ.map sigma1bToBussForm)
        (allSigma1b_map_sigma1bToBussForm Γ) (allSigma1b_map_sigma1bToBussForm Δ)
        (t12Poly dBase) (t12Poly dStep) dB'
        (fun q hq {M₁} hM₁ => by
          let mW := consBounds (termWidth m t) m
          let envQ := consBitVec q env
          have hQFQ : ∀ i, BitVecQFree (envQ i) := fun i =>
            bitVecQFree_of_atom (bitVecAtom_consBitVec hq hA i)
          have hEqΓ : translateT12SeqPol true mW envQ (Γ.map (Sigma1bFormula.rename Fin.succ)) =
              translateSeqPol true m env (Γ.map sigma1bToBussForm) :=
            translateT12SeqPol_map_rename Fin.succ true mW envQ hQFQ Γ
          have hEqΔ : translateT12SeqPol true mW envQ (Δ.map (Sigma1bFormula.rename Fin.succ)) =
              translateSeqPol true m env (Δ.map sigma1bToBussForm) :=
            translateT12SeqPol_map_rename Fin.succ true mW envQ hQFQ Δ
          have hLS : translateT12SeqPol true mW envQ
              (.sharp (.le (succTerm (.var 0)) (t.rename Fin.succ)) :: φ ::
                Γ.map (Sigma1bFormula.rename Fin.succ)) =
              translateLePol true mW envQ (succTerm (.var 0)) (t.rename Fin.succ) ::
                indPhi m env (sigma1bToBussForm φ) q ::
                translateSeqPol true m env (Γ.map sigma1bToBussForm) := by
            simp only [translateT12SeqPol, translateSeqPol, List.map_cons, sigma1bToBussForm,
              sharpToBussForm, translateBussFormPol, indPhi] at hEqΓ ⊢
            exact congrArg (_ :: _ :: ·) hEqΓ
          have hRS : translateT12SeqPol true mW envQ
              (φ.subst (substZeroInPlace (succTerm (.var 0))) ::
                Δ.map (Sigma1bFormula.rename Fin.succ)) =
              translateBussFormPol true mW envQ
                ((sigma1bToBussForm φ).subst (substZeroInPlace (succTerm (.var 0)))) ::
                translateSeqPol true m env (Δ.map sigma1bToBussForm) := by
            simp only [translateT12SeqPol, translateSeqPol, List.map_cons, hSubS] at hEqΔ ⊢
            exact congrArg (_ :: ·) hEqΔ
          exact ((compileT12ToG1 dStep envQ (bitVecAtom_consBitVec hq hA) hM₁).castL hLS
            |>.castR hRS).mono (by rw [hLS, hRS]))
      exact (dInd.castR hRT.symm).mono (by rw [hRT]; exact Nat.le_refl _)

/-! ## Section 4: Main Theorem 2 (`T¹₂ → G_1 ≤_p G_2^*`), Lower-Bound Transfers, & Grand Atlas -/

/-- Casting the sequent lists of a `GDAGProof` preserves `gDagSize`. -/
private theorem gDagSize_cast {r : Nat} {Γ₁ Γ₂ Δ₁ Δ₂ : List QForm}
    (hL : Γ₁ = Γ₂) (hR : Δ₁ = Δ₂) (p : GDAGProof r Γ₁ Δ₁) :
    gDagSize (hL ▸ hR ▸ p) = gDagSize p := by
  subst hL; subst hR; rfl

/-- **Theorem 2 (`T¹₂ → G_1` Structural Proof Compiler, Krajíček & Pudlák 1990):**
Every classical `T¹₂` sequent proof (`T12Proof Γ Δ`) compiles to a uniform polynomial-size
family of DAG-like `G_1` proofs of `translateT12Seq m Γ ⊢ translateT12Seq m Δ` of size
`≤ c · (maxBitBound m + 2) ^ k`. -/
theorem t12_proof_compiles_to_poly_g1 {ctx : Nat} {Γ Δ : List (Sigma1bFormula ctx)}
    (π : T12Proof Γ Δ) :
    ∃ c k : Nat, ∀ (m : Fin ctx → Nat),
      ∃ p : GDAGProof 1 (translateT12Seq m Γ) (translateT12Seq m Δ),
        gDagSize p ≤ c * (maxBitBound m + 2) ^ k := by
  refine Nonempty.elim (t12Proof_to_nonempty_deriv π) fun d => ?_
  let pTot := polyCostPoly (t12Poly d) (Γ.map sigma1bToBussForm) (Δ.map sigma1bToBussForm)
  refine ⟨pTot.coeff, pTot.deg, fun m => ?_⟩
  let dG := compileT12ToG1 d (stdVarEnv m) (bitVecAtom_stdVarEnv m) (Nat.le_refl (maxBitBound m))
  have hL : translateT12SeqPol true m (stdVarEnv m) Γ = translateT12Seq m Γ :=
    (translateT12Seq_eq_pol m Γ).symm
  have hR : translateT12SeqPol true m (stdVarEnv m) Δ = translateT12Seq m Δ :=
    (translateT12Seq_eq_pol m Δ).symm
  refine ⟨hL ▸ hR ▸ dG.proof, ?_⟩
  rw [gDagSize_cast hL hR dG.proof]
  exact Nat.le_trans dG.size_le
    (Nat.le_trans (polyCost_translateSeqPol_le (t12Poly d)
      (Γ.map sigma1bToBussForm) (Δ.map sigma1bToBussForm) (stdVarEnv m)
      (bitVecAtom_stdVarEnv m) (Nat.le_refl (maxBitBound m)))
      (polyBound_eval_le_pow_add2 pTot (maxBitBound m)))

/-- Single-formula corollary of `t12_proof_compiles_to_poly_g1` for `T12Proof [] [φ]`. -/
theorem t12_formula_compiles_to_poly_g1 {ctx : Nat} {φ : Sigma1bFormula ctx}
    (π : T12Proof [] [φ]) :
    ∃ c k : Nat, ∀ (m : Fin ctx → Nat),
      ∃ p : GDAGProof 1 [] [translateSigma1b m φ],
        gDagSize p ≤ c * (maxBitBound m + 2) ^ k :=
  t12_proof_compiles_to_poly_g1 π

/-- **Theorem 2b (`T¹₂ → G_2^*` Tree-Like Compilation via `G_1 ≤_p G_2^*`):**
Every classical `T¹₂` sequent proof (`T12Proof Γ Δ`) compiles via `gDagToNextGStar` to a uniform
polynomial-size family of tree-like `G_2^*` proofs of size `≤ c · (maxBitBound m + 2) ^ k`. -/
theorem t12_proof_compiles_to_poly_g2Star {ctx : Nat} {Γ Δ : List (Sigma1bFormula ctx)}
    (π : T12Proof Γ Δ) :
    ∃ c k : Nat, ∀ (m : Fin ctx → Nat),
      ∃ p : GStarProof 2 (translateT12Seq m Γ) (translateT12Seq m Δ),
        gStarSize p ≤ c * (maxBitBound m + 2) ^ k := by
  obtain ⟨c0, k0, hG1⟩ := t12_proof_compiles_to_poly_g1 π
  refine ⟨17300 * (c0 + 1) ^ 4, 4 * k0, fun m => ?_⟩
  obtain ⟨p1, hp1⟩ := hG1 m
  refine ⟨gDagToNextGStar p1, ?_⟩
  have hSim := gDag_to_next_gStar_size p1
  have hB1 : 1 ≤ (maxBitBound m + 2) ^ k0 := Nat.one_le_pow k0 _ (by omega)
  have hAdd : gDagSize p1 + 1 ≤ (c0 + 1) * (maxBitBound m + 2) ^ k0 := by
    rw [Nat.succ_mul]
    exact Nat.add_le_add hp1 hB1
  have hPow : (gDagSize p1 + 1) ^ 4 ≤ (c0 + 1) ^ 4 * (maxBitBound m + 2) ^ (4 * k0) := by
    have h1 := Nat.pow_le_pow_left hAdd 4
    rw [Nat.mul_pow, ← Nat.pow_mul, Nat.mul_comm k0 4] at h1
    exact h1
  exact Nat.le_trans hSim (by rw [Nat.mul_assoc]; exact Nat.mul_le_mul_left 17300 hPow)

/-- **Theorem 3a (Unconditional `EF` Lower-Bound Transfer for `S¹₂`):**
Any superpolynomial Extended Frege lower bound on the quantifier-free propositional translation
`translateBussFormQFree m φ` of a `Σ₀ᵇ` formula `φ` implies `S¹₂ ⊬ φ` (for `S12Proof`,
`FullS12Proof`, and first-order `FOS12Proof`). -/
theorem ef_superpoly_lb_implies_s12_unprovable {ctx : Nat} {φ : BussForm ctx}
    (hφ : IsSigma0b φ = true)
    (hLB : ∀ c k : Nat, ∃ m : Fin ctx → Nat,
      ∀ d : EFDeriv ([] : List (FregeFormula (qFreeVarCount m φ)))
          (qToFrege (qFreeVarCount m φ) (seqToForm [] [translateBussFormQFree m φ])),
        c * (maxBitBound m + 2) ^ k < d.size) :
    (S12Proof [] [φ] → False) ∧
    (FullS12Proof [] [φ] → False) ∧
    (FOS12Proof BussBasicAx [] [ofBussForm φ] → False) := by
  refine ⟨fun π => ?_, fun π => ?_, fun π => ?_⟩
  · obtain ⟨c, k, hU⟩ := s12_proof_compiles_to_poly_ef hφ π
    obtain ⟨m, hm⟩ := hLB c k
    obtain ⟨d, hd⟩ := hU m
    exact Nat.not_lt_of_ge hd (hm d)
  · obtain ⟨c, k, hU⟩ := fullS12_proof_compiles_to_poly_ef hφ π
    obtain ⟨m, hm⟩ := hLB c k
    obtain ⟨d, hd⟩ := hU m
    exact Nat.not_lt_of_ge hd (hm d)
  · obtain ⟨c, k, hU⟩ := foS12_proof_compiles_to_poly_ef hφ π
    obtain ⟨m, hm⟩ := hLB c k
    obtain ⟨d, hd⟩ := hU m
    exact Nat.not_lt_of_ge hd (hm d)

/-- **Theorem 3b (Unconditional `G_1^*` Lower-Bound Transfer for `S¹₂`):**
Any superpolynomial tree-like `G_1^*` lower bound on `translateSeq m Γ ⊢ translateSeq m Δ`
implies `S¹₂ ⊬ Γ ⊢ Δ` (including unrestricted `FullS12Proof` and `FOS12Proof`). -/
theorem g1Star_superpoly_lb_implies_s12_unprovable {ctx : Nat} {Γ Δ : List (BussForm ctx)}
    (hΓ : AllSigma1b Γ) (hΔ : AllSigma1b Δ)
    (hLB : ∀ c k : Nat, ∃ m : Fin ctx → Nat,
      ∀ p : GStarProof 1 (translateSeq m Γ) (translateSeq m Δ),
        c * (maxBitBound m + 2) ^ k < gStarSize p) :
    (S12Proof Γ Δ → False) ∧
    (FullS12Proof Γ Δ → False) ∧
    (FOS12Proof BussBasicAx (Γ.map ofBussForm) (Δ.map ofBussForm) → False) := by
  refine ⟨fun π => ?_, fun π => ?_, fun π => ?_⟩
  · obtain ⟨c, k, hU⟩ := s12_proof_compiles_to_poly_g1Star hΓ hΔ π
    obtain ⟨m, hm⟩ := hLB c k
    obtain ⟨p, hp⟩ := hU m
    exact Nat.not_lt_of_ge hp (hm p)
  · obtain ⟨c, k, hU⟩ := fullS12_proof_compiles_to_poly_g1Star hΓ hΔ π
    obtain ⟨m, hm⟩ := hLB c k
    obtain ⟨p, hp⟩ := hU m
    exact Nat.not_lt_of_ge hp (hm p)
  · obtain ⟨c, k, hU⟩ := foS12_proof_compiles_to_poly_g1Star hΓ hΔ π
    obtain ⟨m, hm⟩ := hLB c k
    obtain ⟨p, hp⟩ := hU m
    exact Nat.not_lt_of_ge hp (hm p)

/-- **Theorem 3c (Unconditional `G_1` Lower-Bound Transfer for `T¹₂`):**
Any superpolynomial DAG `G_1` lower bound on `translateT12Seq m Γ ⊢ translateT12Seq m Δ`
immediately implies `T¹₂ ⊬ Γ ⊢ Δ`. -/
theorem g1_superpoly_lb_implies_t12_unprovable {ctx : Nat} {Γ Δ : List (Sigma1bFormula ctx)}
    (hLB : ∀ c k : Nat, ∃ m : Fin ctx → Nat,
      ∀ p : GDAGProof 1 (translateT12Seq m Γ) (translateT12Seq m Δ),
        c * (maxBitBound m + 2) ^ k < gDagSize p) :
    T12Proof Γ Δ → False := by
  intro π
  obtain ⟨c, k, hU⟩ := t12_proof_compiles_to_poly_g1 π
  obtain ⟨m, hm⟩ := hLB c k
  obtain ⟨p, hp⟩ := hU m
  exact Nat.not_lt_of_ge hp (hm p)

/-- **Theorem 3d (Unconditional `G_2^*` Lower-Bound Transfer for `T¹₂`):**
Any superpolynomial tree-like `G_2^*` lower bound on `translateT12Seq m Γ ⊢ translateT12Seq m Δ`
immediately implies `T¹₂ ⊬ Γ ⊢ Δ`. -/
theorem g2Star_superpoly_lb_implies_t12_unprovable {ctx : Nat} {Γ Δ : List (Sigma1bFormula ctx)}
    (hLB : ∀ c k : Nat, ∃ m : Fin ctx → Nat,
      ∀ p : GStarProof 2 (translateT12Seq m Γ) (translateT12Seq m Δ),
        c * (maxBitBound m + 2) ^ k < gStarSize p) :
    T12Proof Γ Δ → False := by
  intro π
  obtain ⟨c, k, hU⟩ := t12_proof_compiles_to_poly_g2Star π
  obtain ⟨m, hm⟩ := hLB c k
  obtain ⟨p, hp⟩ := hU m
  exact Nat.not_lt_of_ge hp (hm p)

/-- **Grand Krajíček–Pudlák (1990) Translation Atlas (`s12_t12_quantified_frege_translation_atlas`):**
Unites exact truth-preserving bit-vector formula translation (`eval_translateBussForm_iff`,
`eval_translateSigma1b_iff`), genuine structural proof compilation `S¹₂ → G_1^* ≡_p EF`,
genuine structural proof compilation `T¹₂ → G_1 ≤_p G_2^*`, and all four unconditional
propositional-to-bounded-arithmetic lower-bound transfers. -/
theorem s12_t12_quantified_frege_translation_atlas :
    (∀ {ctx : Nat} (m : Fin ctx → Nat) (φ : BussForm ctx) (ρ : Fin ctx → Nat),
      (∀ i, bitLen (ρ i) ≤ m i) →
        (qEval (encodeEnvBits m ρ) (translateBussForm m φ) = true ↔ Sat ρ φ)) ∧
    (∀ {ctx : Nat} (m : Fin ctx → Nat) (φ : Sigma1bFormula ctx) (ρ : Fin ctx → Nat),
      (∀ i, bitLen (ρ i) ≤ m i) →
        (qEval (encodeEnvBits m ρ) (translateSigma1b m φ) = true ↔ evalSigma1b ρ φ)) ∧
    (∀ {ctx : Nat} {Γ Δ : List (BussForm ctx)},
      AllSigma1b Γ → AllSigma1b Δ → S12Proof Γ Δ →
        ∃ c k : Nat, ∀ m : Fin ctx → Nat,
          ∃ p : GStarProof 1 (translateSeq m Γ) (translateSeq m Δ),
            gStarSize p ≤ c * (maxBitBound m + 2) ^ k) ∧
    (∀ {ctx : Nat} {φ : BussForm ctx},
      IsSigma0b φ = true → S12Proof [] [φ] →
        ∃ c k : Nat, ∀ m : Fin ctx → Nat,
          ∃ d : EFDeriv ([] : List (FregeFormula (qFreeVarCount m φ)))
              (qToFrege (qFreeVarCount m φ) (seqToForm [] [translateBussFormQFree m φ])),
            d.size ≤ c * (maxBitBound m + 2) ^ k) ∧
    (∀ {ctx : Nat} {Γ Δ : List (Sigma1bFormula ctx)},
      T12Proof Γ Δ →
        ∃ c k : Nat, ∀ m : Fin ctx → Nat,
          ∃ p : GDAGProof 1 (translateT12Seq m Γ) (translateT12Seq m Δ),
            gDagSize p ≤ c * (maxBitBound m + 2) ^ k) ∧
    (∀ {ctx : Nat} {Γ Δ : List (Sigma1bFormula ctx)},
      T12Proof Γ Δ →
        ∃ c k : Nat, ∀ m : Fin ctx → Nat,
          ∃ p : GStarProof 2 (translateT12Seq m Γ) (translateT12Seq m Δ),
            gStarSize p ≤ c * (maxBitBound m + 2) ^ k) :=
  ⟨fun m φ ρ hρ => eval_translateBussForm_iff m φ ρ hρ,
   fun m φ ρ hρ => eval_translateSigma1b_iff m φ ρ hρ,
   fun hΓ hΔ π => s12_proof_compiles_to_poly_g1Star hΓ hΔ π,
   fun hφ π => s12_proof_compiles_to_poly_ef hφ π,
   fun π => t12_proof_compiles_to_poly_g1 π,
   fun π => t12_proof_compiles_to_poly_g2Star π⟩

end PNP.S12ToG1Star
