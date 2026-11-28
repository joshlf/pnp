import PNP.EFTFNPCanonicalPairCore

/-!
# Unconditional Polynomial Reflection for `concreteEFTFNPCanonPair R`

This module proves the unconditional polynomial reflection half of canonicality for the concrete
disjoint NP-pair `concreteEFTFNPCanonPair R` constructed in `PNP.EFTFNPCanonicalPairCore`:
for every circuit-verified total search problem `R : CircuitTFNP` and every slice length `n`,
there exists an explicit `⟨EF, R⟩`-refutation `π : EFTFNPProof R ((concreteEFTFNPCanonPair R).splitCNF n).toCNF`
of polynomial size in `n`, using only standard Lean axioms (zero `sorry`, zero custom axioms).

## Main Result

- `Reflection.concreteEFTFNPCanonPair_poly_reflection`: uniform polynomial-size `⟨EF, R⟩`-refutation
  of `((concreteEFTFNPCanonPair R).splitCNF n).toCNF` for all `n`, obtained by evaluating the
  `B`-witness forward-reduction circuit, invoking `R.verifier`, defining one `EFDeriv` extension
  variable per implication-DAG node, proving the `A`-side and `R`-side anchor equivalences, and
  replaying all `T = 256 * s^2` verifier-checked Hilbert proof steps inside `EFBuilder`.
-/

namespace PNP.EFTFNPCanonicalPair

open PNP.FiniteSearch
open PNP.PigeonholeTreeResolution hiding Word
open PNP.DAGResolutionWidthSize
open PNP.BoundedDepthFregeAndInterpolation hiding Word
open PNP.HeytingRefutationLattice hiding Word
open PNP.ParallelKtAndWeakProofBarrier
open PNP.ExtendedFregeTFNPWitnessing
open DagLayout

/-! ## Section 3 (continued): Extension Definitions, Step Replay & Polynomial Reflection -/

namespace Reflection

/-! #### `muxList` Equivalences & `V` Extension Definitions -/

section MuxLemmas
variable {n m : Nat} {hyps : List (FregeFormula n)} {extDefs : List (FregeFormula (n + m))}
private theorem dMuxBotL (b0 : EFBuilder hyps extDefs) (V R : FregeFormula (n + m)) :
    Step b0 260 (fregeIff (fregeOr (fregeAnd .falsum V) R) R) := by
  obtain ⟨b1, e1, l1, h1⟩ := dAndElimLImp b0 .falsum V
  obtain ⟨b2, e2, l2, h2⟩ := dExFalso b1 R
  obtain ⟨b3, e3, l3, h3⟩ := dSyll b2 (h1.mono e2) h2 -- `(⊥ ∧ V) → R`
  obtain ⟨b4, e4, l4, h4⟩ := dId b3 R
  obtain ⟨b5, e5, l5, hF⟩ := dOrElimImp b4 (h3.mono e4) h4
  obtain ⟨b6, e6, l6, hB⟩ := dAxK b5 R (fregeAnd .falsum V).neg
  obtain ⟨b7, e7, l7, hd⟩ := dIffIntro b6 (hF.mono e6) hB
  exact ⟨b7, e1.trans (e2.trans (e3.trans (e4.trans (e5.trans (e6.trans e7))))), by omega, hd⟩
private theorem dMuxTopL (b0 : EFBuilder hyps extDefs) (V R : FregeFormula (n + m)) :
    Step b0 1200 (fregeIff (fregeOr (fregeAnd fregeTop V) R) (fregeOr V R)) := by
  obtain ⟨b1, e1, l1, h1⟩ := dAndElimRImp b0 fregeTop V
  obtain ⟨b2, e2, l2, hT⟩ := dTop b1
  obtain ⟨b3, e3, l3, hAI⟩ := dAndIntroImp b2 fregeTop V
  obtain ⟨b4, e4, l4, h2⟩ := dMP b3 (hT.mono e3) hAI
  obtain ⟨b5, e5, l5, hEq⟩ := dIffIntro b4 (h1.mono (e2.trans (e3.trans e4))) h2
  obtain ⟨b6, e6, l6, hR⟩ := dIffRefl b5 R
  obtain ⟨b7, e7, l7, hd⟩ := dIffCongrOr b6 (hEq.mono e6) hR
  exact ⟨b7, e1.trans (e2.trans (e3.trans (e4.trans (e5.trans (e6.trans e7))))), by omega, hd⟩
private theorem dOrBotR (b0 : EFBuilder hyps extDefs) (A : FregeFormula (n + m)) :
    Step b0 100 (fregeIff (fregeOr A .falsum) A) := by
  obtain ⟨b1, e1, l1, h1⟩ := dAxDN b0 A
  obtain ⟨b2, e2, l2, h2⟩ := dDNI b1 A
  obtain ⟨b3, e3, l3, hd⟩ := dIffIntro b2 (h1.mono e2) h2
  exact ⟨b3, (e1.trans (e2.trans e3)), by omega, hd⟩
private theorem dMuxListBot (b0 : EFBuilder hyps extDefs) (vs : List (FregeFormula (n + m))) :
    Step b0 (600 * vs.length + 60) (fregeIff (muxList (vs.map fun v => (.falsum, v))) .falsum) := by
  induction vs generalizing b0 with
  | nil => obtain ⟨b1, e1, l1, hd⟩ := dIffRefl b0 .falsum; exact ⟨b1, e1, by omega, hd⟩
  | cons v rest ih =>
      obtain ⟨b1, e1, l1, h1⟩ := dMuxBotL b0 v (muxList (rest.map fun u => (.falsum, u)))
      obtain ⟨b2, e2, l2, h2⟩ := ih b1
      obtain ⟨b3, e3, l3, hd⟩ := dIffTrans b2 (h1.mono e2) h2
      have hlen : b3.lines.length ≤ b0.lines.length + (600 * (v :: rest).length + 60) :=
        Nat.le_trans (add_step_le (add_step_le l1 l2) l3) (Nat.add_le_add_left (by simp only [List.length_cons, Nat.mul_add]; omega) _)
      exact ⟨b3, (e1.trans (e2.trans e3)), hlen, hd⟩
private theorem dMuxListCongr (b0 : EFBuilder hyps extDefs)
    (ps qs : List ((FregeFormula (n + m)) × (FregeFormula (n + m)))) (hlen : ps.length = qs.length)
    (hall : ∀ (i : Nat) (hi : i < ps.length),
      Derives b0 (fregeIff (ps[i]'hi).1 (qs[i]'(hlen ▸ hi)).1) ∧
      Derives b0 (fregeIff (ps[i]'hi).2 (qs[i]'(hlen ▸ hi)).2)) :
    Step b0 (2500 * ps.length + 60) (fregeIff (muxList ps) (muxList qs)) := by
  induction ps generalizing b0 qs with
  | nil =>
      cases qs with
      | nil => obtain ⟨b1, e1, l1, hd⟩ := dIffRefl b0 .falsum; exact ⟨b1, e1, by omega, hd⟩
      | cons _ _ => cases hlen
  | cons p ps ih =>
      cases qs with
      | nil => cases hlen
      | cons q qs =>
          have h0 := hall 0 (Nat.zero_lt_succ _)
          obtain ⟨b1, e1, l1, hA⟩ := dIffCongrAnd b0 h0.1 h0.2
          obtain ⟨b2, e2, l2, hR⟩ := ih b1 qs (by simp at hlen; exact hlen)
            (fun i hi => let h := hall (i + 1) (Nat.succ_lt_succ hi); ⟨h.1.mono e1, h.2.mono e1⟩)
          obtain ⟨b3, e3, l3, hd⟩ := dIffCongrOr b2 (hA.mono e2) hR
          have hstep : b3.lines.length ≤ b0.lines.length + (2500 * (p :: ps).length + 60) :=
            Nat.le_trans (add_step_le (add_step_le l1 l2) l3) (Nat.add_le_add_left (by simp only [List.length_cons, Nat.mul_add]; omega) _)
          exact ⟨b3, (e1.trans (e2.trans e3)), hstep, hd⟩
private theorem dMuxListConst (b0 : EFBuilder hyps extDefs) {G : Nat} (vS : Nat → FregeFormula (n + m))
    (idx : Nat) (ks : List (Fin G)) (hmem : idx ∈ ks.map Fin.val) (hnd : ks.Nodup) :
    Step b0 (3000 * ks.length + 300)
      (fregeIff (muxList (ks.map fun k => (if k.val = idx then fregeTop else .falsum, vS k.val))) (vS idx)) := by
  let _FF := FregeFormula (n + m)
  induction ks generalizing b0 with
  | nil => cases hmem
  | cons k rest ih =>
      have hnd' := List.nodup_cons.mp hnd
      by_cases hki : k.val = idx
      · subst hki
        have hNo : ∀ r ∈ rest, r.val ≠ k.val := fun r hr he => hnd'.1 (by have hEq : r = k := Fin.ext he; rw [hEq] at hr; exact hr)
        have hEqMap : rest.map (fun r => (if r.val = k.val then fregeTop else (.falsum : _FF), vS r.val)) =
            (rest.map fun r => vS r.val).map (fun v => ((.falsum : _FF), v)) := by
          clear ih hmem hnd hnd'; induction rest with
          | nil => rfl
          | cons r rs ihr =>
              simp only [List.map_cons, show r.val ≠ k.val from hNo r List.mem_cons_self, ↓reduceIte]
              congr 1; exact ihr (fun x hx => hNo x (List.mem_cons_of_mem _ hx))
        simp only [List.map_cons, ↓reduceIte, muxList, List.foldr_cons]
        obtain ⟨b1, e1, l1, h1⟩ := dMuxTopL b0 (vS k.val) (muxList (rest.map fun r => (if r.val = k.val then fregeTop else .falsum, vS r.val)))
        obtain ⟨b2, e2, l2, h2⟩ := dMuxListBot b1 (rest.map fun r => vS r.val)
        rw [← hEqMap] at h2; rw [List.length_map] at l2
        obtain ⟨b3, e3, l3, hR⟩ := dIffRefl b2 (vS k.val)
        obtain ⟨b4, e4, l4, h3⟩ := dIffCongrOr b3 hR (h2.mono e3)
        obtain ⟨b5, e5, l5, h4⟩ := dOrBotR b4 (vS k.val)
        obtain ⟨b6, e6, l6, h5⟩ := dIffTrans b5 ((h1.mono (e2.trans (e3.trans e4))).mono e5) (h3.mono e5)
        obtain ⟨b7, e7, l7, hd⟩ := dIffTrans b6 h5 (h4.mono e6)
        have hstep : b7.lines.length ≤ b0.lines.length + (3000 * (k :: rest).length + 300) :=
          Nat.le_trans (add_step_le (add_step_le (add_step_le (add_step_le (add_step_le (add_step_le l1 l2) l3) l4) l5) l6) l7)
            (Nat.add_le_add_left (by simp only [List.length_cons, Nat.mul_add]; omega) _)
        exact ⟨b7, e1.trans (e2.trans (e3.trans (e4.trans (e5.trans (e6.trans e7))))), hstep, hd⟩
      · have hmemR : idx ∈ rest.map Fin.val := by
          simp only [List.map_cons, List.mem_cons] at hmem; exact hmem.resolve_left (Ne.symm hki)
        simp only [List.map_cons, hki, ↓reduceIte, muxList, List.foldr_cons]
        obtain ⟨b1, e1, l1, h1⟩ := dMuxBotL b0 (vS k.val) (muxList (rest.map fun r => (if r.val = idx then fregeTop else .falsum, vS r.val)))
        obtain ⟨b2, e2, l2, h2⟩ := ih b1 hmemR hnd'.2
        obtain ⟨b3, e3, l3, hd⟩ := dIffTrans b2 (h1.mono e2) h2
        have hstep : b3.lines.length ≤ b0.lines.length + (3000 * (k :: rest).length + 300) :=
          Nat.le_trans (add_step_le (add_step_le l1 l2) l3) (Nat.add_le_add_left (by simp only [List.length_cons, Nat.mul_add]; omega) _)
        exact ⟨b3, (e1.trans (e2.trans e3)), hstep, hd⟩
private theorem dMuxListAppendBot (b0 : EFBuilder hyps extDefs)
    (ps : List ((FregeFormula (n + m)) × (FregeFormula (n + m)))) (vs : List (FregeFormula (n + m))) :
    Step b0 (1100 * ps.length + 700 * vs.length + 200)
      (fregeIff (muxList (ps ++ vs.map fun v => (.falsum, v))) (muxList ps)) := by
  induction ps generalizing b0 with
  | nil =>
      simp only [List.nil_append, List.length_nil, Nat.mul_zero, Nat.zero_add]
      obtain ⟨b1, e1, l1, hd⟩ := dMuxListBot b0 vs
      exact ⟨b1, e1, by clear * - l1; omega, hd⟩
  | cons p rest ih =>
      simp only [List.cons_append, muxList, List.foldr_cons]
      obtain ⟨b1, e1, l1, hR⟩ := ih b0
      obtain ⟨b2, e2, l2, hP⟩ := dIffRefl b1 (fregeAnd p.1 p.2)
      obtain ⟨b3, e3, l3, hd⟩ := dIffCongrOr b2 hP (hR.mono e2)
      exact ⟨b3, (e1.trans (e2.trans e3)), by clear * - l1 l2 l3; simp only [List.length_cons]; omega, hd⟩

/-- Implication-guarded `muxList` congruence: from `∀ i, H → (p_i ↔ q_i)`, derives `H → (muxList p ↔ muxList q)`. -/
private theorem dImpMuxEq (b0 : EFBuilder hyps extDefs) (H : FregeFormula (n + m))
    (ps qs : List ((FregeFormula (n + m)) × (FregeFormula (n + m)))) (hlen : ps.length = qs.length)
    (hall : ∀ (i : Nat) (hi : i < ps.length),
      Derives b0 (.imp H (fregeIff (ps[i]'hi).1 (qs[i]'(hlen ▸ hi)).1)) ∧
      (ps[i]'hi).2 = (qs[i]'(hlen ▸ hi)).2) :
    Step b0 (2600 * ps.length + 100) (.imp H (fregeIff (muxList ps) (muxList qs))) := by
  induction ps generalizing b0 qs with
  | nil =>
      cases qs with
      | nil =>
          obtain ⟨b1, e1, l1, hr⟩ := dIffRefl b0 .falsum
          obtain ⟨b2, e2, l2, hd⟩ := dWeaken b1 hr H
          exact ⟨b2, e1.trans e2, by omega, hd⟩
      | cons _ _ => cases hlen
  | cons p ps ih =>
      cases qs with
      | nil => cases hlen
      | cons q qs =>
          have h0 := hall 0 (Nat.zero_lt_succ _)
          have hp2 : p.2 = q.2 := h0.2
          obtain ⟨b1, e1, l1, hR⟩ := ih b0 qs (by simp at hlen; exact hlen)
            (fun i hi => hall (i + 1) (Nat.succ_lt_succ hi))
          obtain ⟨b2, e2, l2, hBot⟩ := dIffRefl b1 .falsum
          obtain ⟨b3, e3, l3, hBotW⟩ := dWeaken b2 hBot H
          obtain ⟨b4, e4, l4, hP2⟩ := dIffRefl b3 p.2.neg
          obtain ⟨b5, e5, l5, hP2W⟩ := dWeaken b4 hP2 H
          let e05 := e1.trans (e2.trans (e3.trans (e4.trans e5)))
          obtain ⟨b6, e6, l6, hImp1⟩ := dImpIffCongrImp b5 (h0.1.mono e05) hP2W
          obtain ⟨b7, e7, l7, hAndEq⟩ := dImpIffCongrImp b6 hImp1 ((hBotW.mono (e4.trans e5)).mono e6)
          obtain ⟨b8, e8, l8, hNotAnd⟩ := dImpIffCongrImp b7 hAndEq (((hBotW.mono (e4.trans e5)).mono e6).mono e7)
          obtain ⟨b9, e9, l9, hd⟩ := dImpIffCongrImp b8 hNotAnd (((hR.mono (e2.trans (e3.trans e4))).mono e5).mono (e6.trans (e7.trans e8)))
          have hstep : b9.lines.length ≤ b0.lines.length + (2600 * (p :: ps).length + 100) :=
            Nat.le_trans (add_step_le (add_step_le (add_step_le (add_step_le (add_step_le (add_step_le (add_step_le (add_step_le l1 l2) l3) l4) l5) l6) l7) l8)
              l9) (Nat.add_le_add_left (by simp only [List.length_cons, Nat.mul_add]; omega) _)
          refine ⟨b9, (e05.trans (e6.trans (e7.trans (e8.trans e9)))), hstep, ?_⟩
          change Derives b9 (.imp H (fregeIff (fregeOr (fregeAnd p.1 p.2) (muxList ps)) (fregeOr (fregeAnd q.1 q.2) (muxList qs))))
          rw [← hp2]; exact hd
private theorem dImpOrElim (b0 : EFBuilder hyps extDefs) (H A B C : FregeFormula (n + m))
    (hA : Derives b0 (.imp H (.imp A C))) (hB : Derives b0 (.imp H (.imp B C))) :
    Step b0 120 (.imp H (.imp (fregeOr A B) C)) := by
  obtain ⟨b1, e1, l1, hC1⟩ := dComp3 b0 A C .falsum
  obtain ⟨b2, e2, l2, hSw1⟩ := dSwap b1 hC1
  obtain ⟨b3, e3, l3, hA1⟩ := dSyll b2 ((hA.mono e1).mono e2) hSw1
  obtain ⟨b4, e4, l4, hC2⟩ := dComp3 b3 C.neg A.neg B
  obtain ⟨b5, e5, l5, hSw2⟩ := dSwap b4 hC2
  obtain ⟨b6, e6, l6, hA2⟩ := dSyll b5 ((hA1.mono e4).mono e5) hSw2
  obtain ⟨b7, e7, l7, hC3⟩ := dComp3 b6 C.neg B C
  obtain ⟨b8, e8, l8, hB2⟩ := dSyll b7 (hB.mono (e1.trans (e2.trans (e3.trans (e4.trans (e5.trans (e6.trans e7))))))) hC3
  obtain ⟨b9, e9, l9, hB3⟩ := dImpSyll b8 ((hA2.mono e7).mono e8) hB2
  obtain ⟨b10, e10, l10, hS2⟩ := dAxS b9 C.neg C .falsum
  obtain ⟨b11, e11, l11, hId⟩ := dId b10 C.neg
  obtain ⟨b12, e12, l12, hNN⟩ := dMP b11 hId (hS2.mono e11)
  obtain ⟨b13, e13, l13, hDN⟩ := dAxDN b12 C
  obtain ⟨b14, e14, l14, hCC⟩ := dSyll b13 (hNN.mono e13) hDN
  obtain ⟨b15, e15, l15, hCCW⟩ := dWeaken b14 hCC H
  obtain ⟨b16, e16, l16, hd⟩ := dImpSyll b15 (hB3.mono (e10.trans (e11.trans (e12.trans (e13.trans (e14.trans e15)))))) hCCW
  have lA := add_step_le (add_step_le (add_step_le (add_step_le (add_step_le (add_step_le (add_step_le l1 l2) l3) l4) l5) l6) l7) l8
  have lB := add_step_le (add_step_le (add_step_le (add_step_le (add_step_le (add_step_le (add_step_le l9 l10) l11) l12) l13) l14) l15) l16
  exact ⟨b16, e1.trans (e2.trans (e3.trans (e4.trans (e5.trans (e6.trans (e7.trans (e8.trans
    (e9.trans (e10.trans (e11.trans (e12.trans (e13.trans (e14.trans (e15.trans e16)))))))))))))),
    by clear * - lA lB; omega, hd⟩

/-- Implication-guarded `muxList` semantic collapse: from `H → (⋁ m_i)` and `∀ i, H → m_i → (v_i ↔ Q)`,
derives `H → (muxList (m_i, v_i) ↔ Q)` in `O(|ps|)` steps! -/
private theorem dImpMuxCollapse (b0 : EFBuilder hyps extDefs) (H Q : FregeFormula (n + m))
    (ps : List ((FregeFormula (n + m)) × (FregeFormula (n + m))))
    (hAny : Derives b0 (.imp H (ps.foldr (fun p acc => fregeOr p.1 acc) .falsum)))
    (hEach : ∀ p ∈ ps, Derives b0 (.imp H (.imp p.1 (fregeIff p.2 Q)))) :
    Step b0 (900 * ps.length + 300) (.imp H (fregeIff (muxList ps) Q)) := by
  let _FF := FregeFormula (n + m)
  -- Forward: `H → muxList ps → Q` (`O(|ps|)`).
  have hFwd : ∀ (xs : List (_FF × _FF)) (b : EFBuilder hyps extDefs),
      (∀ p ∈ xs, Derives b (.imp H (.imp p.1 (fregeIff p.2 Q)))) →
      Step b (420 * xs.length + 40) (.imp H (.imp (muxList xs) Q)) := by
    intro xs; induction xs with
    | nil =>
        intro b _
        obtain ⟨b1, e1, l1, hex⟩ := dExFalso b Q
        obtain ⟨b2, e2, l2, hd⟩ := dWeaken b1 hex H
        exact ⟨b2, e1.trans e2, by omega, hd⟩
    | cons p rest ih =>
        intro b he
        obtain ⟨b1, e1, l1, hR⟩ := ih b (fun x hx => he x (List.mem_cons_of_mem _ hx))
        -- From `H → p.1 → (p.2 ↔ Q)`, derive `H → (p.1 ∧ p.2) → Q`.
        obtain ⟨b2, e2, l2, hSwap⟩ := dSwap b1 ((he p List.mem_cons_self).mono e1) -- `p.1 → H → (p.2 ↔ Q)`? Actually keep `H` outermost via `dImpAndElimL/R`!
        obtain ⟨b3, e3, l3, hEL⟩ := dAndElimLImp b2 p.1 p.2
        obtain ⟨b4, e4, l4, hER⟩ := dAndElimRImp b3 p.1 p.2
        obtain ⟨b5, e5, l5, hE1⟩ := dAndElimLImp b4 (.imp p.2 Q) (.imp Q p.2) -- `(p.2 ↔ Q) → (p.2 → Q)`
        obtain ⟨b6, e6, l6, hW1⟩ := dWeaken b5 hE1 H
        obtain ⟨b7, e7, l7, hPQ⟩ := dImpSyll b6 ((he p List.mem_cons_self).mono (e1.trans (e2.trans (e3.trans (e4.trans (e5.trans e6)))))) hW1 -- `H → p.1 → (p.2 → Q)`
        -- `H → (p.1 ∧ p.2) → (p.2 → Q)` and `H → (p.1 ∧ p.2) → p.2`, so `H → (p.1 ∧ p.2) → Q`!
        obtain ⟨b8, e8, l8, hWL⟩ := dWeaken b7 (hEL.mono (e4.trans (e5.trans (e6.trans e7)))) H
        obtain ⟨b9, e9, l9, hAPQ⟩ := dImpSyll b8 hWL (hPQ.mono e8) -- `H → (p.1 ∧ p.2) → (p.2 → Q)`
        obtain ⟨b10, e10, l10, hWR⟩ := dWeaken b9 (hER.mono (e5.trans (e6.trans (e7.trans (e8.trans e9))))) H
        obtain ⟨b11, e11, l11, hS⟩ := dAxS b10 (fregeAnd p.1 p.2) p.2 Q
        obtain ⟨b12, e12, l12, hSW⟩ := dWeaken b11 hS H
        obtain ⟨b13, e13, l13, h1⟩ := dImpMP b12 hSW ((hAPQ.mono e10).mono (e11.trans e12))
        obtain ⟨b14, e14, l14, hP⟩ := dImpMP b13 h1 ((hWR.mono e11).mono (e12.trans e13)) -- `H → (p.1 ∧ p.2) → Q`
        -- Combine `hP : H → (p.1 ∧ p.2) → Q` and `hR : H → muxList rest → Q` into `H → (p.1 ∧ p.2 ∨ muxList rest) → Q`!
        let e114 := e2.trans (e3.trans (e4.trans (e5.trans (e6.trans (e7.trans (e8.trans (e9.trans (e10.trans (e11.trans (e12.trans (e13.trans e14)))))))))))
        -- `((p.1∧p.2)→Q) → ¬Q → ¬(p.1∧p.2)`
        -- `H → ¬Q → ¬(p.1∧p.2)`
        -- `H → ((p.1∧p.2) ∨ muxList rest) → ¬Q → muxList rest`
        -- Swap `H` and `((p.1∧p.2) ∨ muxList rest)`? Simpler: compose with `H → muxList rest → Q` via `dComp3 Q.neg (muxList rest) Q`!
        -- `H → (¬Q → muxList rest) → (¬Q → Q)`
        -- `H → (muxList (p::rest)) → (¬Q → Q)`
        -- `(¬Q → Q) → Q`
        obtain ⟨b15, e15, l15, hd⟩ := dImpOrElim b14 H (fregeAnd p.1 p.2) (muxList rest) Q hP (hR.mono e114)
        exact ⟨b15, (e1.trans (e114.trans e15)),
          by clear * - l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11 l12 l13 l14 l15; simp only [List.length_cons]; omega, hd⟩
  -- Backward: `H → Q → muxList ps` from `H → (⋁ m_i)` (`O(|ps|)`).
  have hBwd : ∀ (xs : List (_FF × _FF)) (b : EFBuilder hyps extDefs),
      (∀ p ∈ xs, Derives b (.imp H (.imp p.1 (fregeIff p.2 Q)))) →
      Step b (420 * xs.length + 40) (.imp H (.imp (xs.foldr (fun p acc => fregeOr p.1 acc) .falsum) (.imp Q (muxList xs)))) := by
    intro xs; induction xs with
    | nil =>
        intro b _
        obtain ⟨b1, e1, l1, hex⟩ := dExFalso b (.imp Q .falsum)
        obtain ⟨b2, e2, l2, hd⟩ := dWeaken b1 hex H
        exact ⟨b2, e1.trans e2, by omega, hd⟩
    | cons p rest ih =>
        intro b he
        obtain ⟨b1, e1, l1, hR⟩ := ih b (fun x hx => he x (List.mem_cons_of_mem _ hx))
        -- Part 1: `H → p.1 → Q → muxList (p :: rest)`
        obtain ⟨b2, e2, l2, hER⟩ := dAndElimRImp b1 (.imp p.2 Q) (.imp Q p.2)
        obtain ⟨b3, e3, l3, hERW⟩ := dWeaken b2 hER H
        obtain ⟨b4, e4, l4, hQP⟩ := dImpSyll b3 (((he p List.mem_cons_self).mono e1).mono (e2.trans e3)) hERW -- `H → p.1 → Q → p.2`
        obtain ⟨b5, e5, l5, hAI⟩ := dAndIntroImp b4 p.1 p.2
        obtain ⟨b6, e6, l6, hDNI⟩ := dDNI b5 (fregeAnd p.1 p.2)
        obtain ⟨b7, e7, l7, hEx⟩ := dExFalso b6 (muxList rest)
        obtain ⟨b7a, e7a, l7a, hExC⟩ := dComp3 b7 (fregeAnd p.1 p.2).neg .falsum (muxList rest)
        obtain ⟨b7b, e7b, l7b, hExM⟩ := dMP b7a (hEx.mono e7a) hExC
        obtain ⟨b8, e8, l8, hOrL⟩ := dSyll b7b ((hDNI.mono e7).mono (e7a.trans e7b)) hExM
        obtain ⟨b9, e9, l9, hC1⟩ := dComp3 b8 p.2 (fregeAnd p.1 p.2) (muxList (p :: rest))
        obtain ⟨b10, e10, l10, hAI2⟩ := dMP b9 (hOrL.mono e9) hC1
        let e510 := e6.trans (e7.trans (e7a.trans (e7b.trans (e8.trans (e9.trans e10)))))
        obtain ⟨b11, e11, l11, hP1⟩ := dSyll b10 (hAI.mono e510) hAI2
        obtain ⟨b12, e12, l12, hC2⟩ := dComp3 b11 Q p.2 (muxList (p :: rest))
        obtain ⟨b13, e13, l13, hP2⟩ := dSyll b12 (hP1.mono e12) hC2
        obtain ⟨b14, e14, l14, hP2W⟩ := dWeaken b13 hP2 H
        obtain ⟨b15, e15, l15, hS1⟩ := dAxS b14 p.1 (.imp Q p.2) (.imp Q (muxList (p :: rest)))
        obtain ⟨b16, e16, l16, hS1W⟩ := dWeaken b15 hS1 H
        obtain ⟨b17, e17, l17, h1⟩ := dImpMP b16 hS1W (hP2W.mono (e15.trans e16))
        let e417 := e5.trans (e510.trans (e11.trans (e12.trans (e13.trans (e14.trans (e15.trans (e16.trans e17)))))))
        obtain ⟨b18, e18, l18, hBranch1⟩ := dImpMP b17 h1 (hQP.mono e417)
        -- Part 2: `H → restAny → Q → muxList (p::rest)`
        obtain ⟨b19, e19, l19, hOrR⟩ := dAxK b18 (muxList rest) (fregeAnd p.1 p.2).neg -- `muxList rest → muxList (p::rest)`
        obtain ⟨b20, e20, l20, hC3⟩ := dComp3 b19 Q (muxList rest) (muxList (p :: rest))
        obtain ⟨b21, e21, l21, hL2⟩ := dMP b20 (hOrR.mono e20) hC3 -- `(Q → muxList rest) → (Q → muxList (p::rest))`
        obtain ⟨b22, e22, l22, hL2W⟩ := dWeaken b21 hL2 H
        let e122 := e2.trans (e3.trans (e4.trans (e417.trans (e18.trans (e19.trans (e20.trans (e21.trans e22)))))))
        obtain ⟨b23, e23, l23, hBranch2⟩ := dImpSyll b22 (hR.mono e122) hL2W -- `H → restAny → Q → muxList (p::rest)`
        -- Combine `hBranch1` and `hBranch2` across `fregeOr p.1 restAny`!
        obtain ⟨b24, e24, l24, hd⟩ := dImpOrElim b23 H p.1 _ (.imp Q (muxList (p :: rest)))
          (hBranch1.mono (e19.trans (e20.trans (e21.trans (e22.trans e23))))) hBranch2
        exact ⟨b24, (e1.trans (e122.trans (e23.trans e24))),
          by clear * - l1 l2 l3 l4 l5 l6 l7 l7a l7b l8 l9 l10 l11 l12 l13 l14 l15 l16 l17 l18
               l19 l20 l21 l22 l23 l24
             simp only [List.length_cons]; omega, hd⟩
  obtain ⟨b1, e1, l1, h1⟩ := hFwd ps b0 hEach
  obtain ⟨b2, e2, l2, h2⟩ := hBwd ps b1 (fun p hp => (hEach p hp).mono e1)
  obtain ⟨b3, e3, l3, h3⟩ := dImpMP b2 h2 ((hAny.mono e1).mono e2)
  obtain ⟨b4, e4, l4, hd⟩ := dImpAndIntro b3 ((h1.mono e2).mono e3) h3
  exact ⟨b4, e1.trans (e2.trans (e3.trans e4)), by clear * - l1 l2 l3 l4; omega, hd⟩
end MuxLemmas

/-! ### 3.3b Extension Definitions `vExtDefs` and Anchor Derivations (`vAOut`, `vRNode`, `vImpNode`) -/

/-- Helper deriving `fregeIff (.var (Ntot + k)) extDefs[k]` in `50` steps via `extFwd` and `extBwd`. -/
private theorem dExtIff {Ntot E : Nat} {hyps : List (FregeFormula Ntot)}
    {extDefs : List (FregeFormula (Ntot + E))} (hE : extDefs.length = E)
    (b0 : EFBuilder hyps extDefs) (k : Nat) (hk : k < E) :
    Step b0 50 (fregeIff (.var ⟨Ntot + k, by omega⟩) (extDefs[k]'(by omega))) := by
  have hkl : k < extDefs.length := by omega
  let r1 := bExtFwd b0 k hk hkl
  let r2 := bExtBwd r1.b k hk hkl
  have hget : extDefs.getD k .falsum = extDefs[k]'hkl := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hkl, Option.getD_some]
  have h1 : Derives r2.b (.imp (.var ⟨Ntot + k, by omega⟩) (extDefs[k]'hkl)) := by
    rw [← hget]; exact ⟨r1.idx, r2.mono _ _ r1.has⟩
  have h2 : Derives r2.b (.imp (extDefs[k]'hkl) (.var ⟨Ntot + k, by omega⟩)) := by
    rw [← hget]; exact ⟨r2.idx, r2.has⟩
  obtain ⟨b3, e3, l3, hd⟩ := dIffIntro r2.b h1 h2
  have hlen : b3.lines.length ≤ b0.lines.length + 50 := by
    have hr1 := r1.len_le; have hr2 := r2.len_le; omega
  exact ⟨b3, Extends.trans r1.mono (Extends.trans r2.mono e3), hlen, hd⟩

/-- Helper proving `fregeIff (fregeTop.imp A) A` in `80` steps. -/
private theorem dTopImpIff {n m : Nat} {hyps : List (FregeFormula n)}
    {extDefs : List (FregeFormula (n + m))} (b0 : EFBuilder hyps extDefs) (A : FregeFormula (n + m)) :
    Step b0 80 (fregeIff (.imp fregeTop A) A) := by
  obtain ⟨b1, e1, l1, hT⟩ := dTop b0
  obtain ⟨b2, e2, l2, hId⟩ := dId b1 (.imp fregeTop A)
  obtain ⟨b3, e3, l3, hSw⟩ := dSwap b2 hId
  obtain ⟨b4, e4, l4, hF⟩ := dMP b3 ((hT.mono e2).mono e3) hSw
  obtain ⟨b5, e5, l5, hB⟩ := dAxK b4 A fregeTop
  obtain ⟨b6, e6, l6, hd⟩ := dIffIntro b5 (hF.mono e5) hB
  exact ⟨b6, e1.trans (e2.trans (e3.trans (e4.trans (e5.trans e6)))),
    Nat.le_trans (add_step_le (add_step_le (add_step_le (add_step_le (add_step_le l1 l2) l3) l4) l5) l6) (Nat.add_le_add_left (by omega) _), hd⟩

/-- Helper inverting `DagLayout.cbSideA` into `muxList` inside `EFBuilder`. -/
private theorem cbInv_sideA {s n k Ntot E : Nat} (hs : 0 < s) (h8s : 8 * (s * s) ≤ n)
    (hk : k < 2 + 2 * s) (i : Nat) (hi : i < s) (isR : Bool)
    {hyps : List (FregeFormula Ntot)} {extDefs : List (FregeFormula (Ntot + E))}
    {gs : List (InterpGate (s + n))} {wF : InterpWire (s + n) → FregeFormula (Ntot + E)}
    (wires : List (InterpWire (s + n))) (hwlen : wires.length = k)
    (vS : Fin k → FregeFormula (Ntot + E)) :
    ∀ (js : List (Fin k)) (cb : CB (s + n)) (hwf : ∀ w ∈ wires, w.valid cb.gates.length = true)
      (b0 : EFBuilder hyps extDefs),
      CBInv gs wF b0 →
      CBPrefix (cbSideA hs h8s hk i hi isR wires hwlen js cb hwf).cb gs →
      (∀ j : Fin k, Derives b0 (fregeIff (wF (wires[j.val]'(by omega))) (vS j))) →
      Step b0 (3000 * js.length + 60)
        (fregeIff (wF (cbSideA hs h8s hk i hi isR wires hwlen js cb hwf).wire)
          (muxList (js.map fun j =>
            (wF (.lit ⟨s + zChildBit s i j.val isR,
              by have := zChildBit_lt hs h8s hi (Nat.lt_trans j.isLt hk) isR; omega⟩ true),
             vS j)))) := by
  intro js; induction js with
  | nil =>
      intro _ _ b0 hInv _ _
      exact ⟨b0, Extends.refl b0, Nat.le_add_right _ _, hInv.constFalse⟩
  | cons j rest ih =>
      intro cb hwf b0 hInv hP hWS
      let wZ : InterpWire (s + n) := .lit ⟨s + zChildBit s i j.val isR,
        by have := zChildBit_lt hs h8s hi (Nat.lt_trans j.isLt hk) isR; omega⟩ true
      let wJ := wires[j.val]'(by omega)
      let r1 := cbAnd cb wZ wJ rfl (hwf wJ (List.getElem_mem _))
      let r2 := cbSideA hs h8s hk i hi isR wires hwlen rest r1.cb (fun w hw => r1.valid_old (hwf w hw))
      let r3 := cbOr r2.cb r1.wire r2.wire (r2.valid_old r1.wire_valid) r2.wire_valid
      have hP2 : CBPrefix r2.cb gs := CBPrefix.of_res r3 hP
      have hP1 : CBPrefix r1.cb gs := CBPrefix.of_res r2 hP2
      have hA := cbInv_and hInv cb wZ wJ rfl (hwf wJ (List.getElem_mem _)) hP1
      have hO := cbInv_or hInv r2.cb r1.wire r2.wire (r2.valid_old r1.wire_valid) r2.wire_valid hP
      obtain ⟨b1, e1, l1, hR⟩ := ih r1.cb (fun w hw => r1.valid_old (hwf w hw)) b0 hInv hP2 hWS
      obtain ⟨b2, e2, l2, hmRefl⟩ := dIffRefl b1 (wF wZ)
      obtain ⟨b3, e3, l3, hAC⟩ := dIffCongrAnd b2 hmRefl (((hWS j).mono e1).mono e2)
      obtain ⟨b4, e4, l4, hA1⟩ := dIffTrans b3 (hA.mono (e1.trans (e2.trans e3))) hAC
      obtain ⟨b5, e5, l5, hOC⟩ := dIffCongrOr b4 hA1 (hR.mono (e2.trans (e3.trans e4)))
      obtain ⟨b6, e6, l6, hd⟩ := dIffTrans b5 (((hO.mono (e1.trans (e2.trans e3))).mono e4).mono e5) hOC
      have hlen : b6.lines.length ≤ b0.lines.length + (3000 * (j :: rest).length + 60) :=
        Nat.le_trans (add_step_le (add_step_le (add_step_le (add_step_le (add_step_le l1 l2) l3) l4) l5) l6)
          (Nat.add_le_add_left (by simp only [List.length_cons, Nat.mul_add]; omega) _)
      refine ⟨b6, e1.trans (e2.trans (e3.trans (e4.trans (e5.trans e6)))), hlen, ?_⟩
      exact hd

/-- `formulaUsesVarsLt` helper: `muxList` respects a variable bound when all mask/value formulas do. -/
private theorem muxList_varBound {N B : Nat} (ps : List (FregeFormula N × FregeFormula N))
    (hp : ∀ p ∈ ps, formulaUsesVarsLt B p.1 = true ∧ formulaUsesVarsLt B p.2 = true) :
    formulaUsesVarsLt B (muxList ps) = true := by
  induction ps with
  | nil => rfl
  | cons p rest ih =>
      have h0 := hp p List.mem_cons_self
      have hr := ih (fun q hq => hp q (List.mem_cons_of_mem _ hq))
      dsimp only [muxList] at hr ⊢
      simp only [List.foldr_cons, fregeOr, fregeAnd, FregeFormula.neg, formulaUsesVarsLt,
        Bool.and_eq_true, h0.1, h0.2, and_self]
      exact ⟨trivial, hr⟩

/-- Wire-to-formula translation of `wireToTermA` into `FregeFormula (Ntot + E)`. -/
private def wFA {nA nB nZ mA mB w M E : Nat} (wIn : InterpWire (nA + nZ)) :
    FregeFormula ((((nA + mA) + (nB + mB) + nZ + w) + M) + E) :=
  termToForm (by omega) (wireToTermA
    (nA := nA) (nB := nB) (nZ := nZ) (mA := mA) (mB := mB) wIn false)

/-- Wire-to-formula translation of `wireToTermB` into `FregeFormula (Ntot + E)`. -/
private def wFB {nA nB nZ mA mB w M E : Nat} (wIn : InterpWire (nB + nZ)) :
    FregeFormula ((((nA + mA) + (nB + mB) + nZ + w) + M) + E) :=
  termToForm (by omega) (wireToTermB
    (nA := nA) (nB := nB) (nZ := nZ) (mA := mA) (mB := mB) wIn false)

/-- Wire-to-formula translation of combined-circuit wires into `FregeFormula (Ntot + E)`. -/
private def wFC {N0 w M E : Nat} (u : InterpWire (N0 + w)) :
    FregeFormula (((N0 + w) + M) + E) :=
  liftFormula E (wireToFrege M u)

/-- Every `wFB` image of a valid-`0` wire uses only variables `< N0 ≤ Ntot`. -/
private theorem wFB_valid0_varBound {nA nB nZ mA mB w M E : Nat}
    (u : InterpWire (nB + nZ)) (hu : u.valid 0 = true) (B : Nat)
    (hB : ((nA + mA) + (nB + mB) + nZ + w) + M ≤ B) :
    formulaUsesVarsLt B (wFB (nA := nA) (nB := nB) (nZ := nZ) (mA := mA) (mB := mB) (w := w) (M := M) (E := E) u) = true := by
  rcases u with b | ⟨v, sg⟩ | gi
  · cases b <;> rfl
  · dsimp only [wFB, wireToTermB, termToForm]
    by_cases hv : v.val < nB
    · simp only [hv, ↓reduceDIte, Bool.false_eq_true, ↓reduceIte]
      cases sg <;> simp [formulaUsesVarsLt, FregeFormula.neg, splitVarY] <;> omega
    · simp only [hv, ↓reduceDIte, Bool.false_eq_true, ↓reduceIte]
      cases sg <;> simp [formulaUsesVarsLt, FregeFormula.neg, splitVarZ] <;> omega
  · simp [InterpWire.valid] at hu

section NegHelpers
variable {n m : Nat} {hyps : List (FregeFormula n)} {extDefs : List (FregeFormula (n + m))}
private theorem dTermNegRefl (b : EFBuilder hyps extDefs) (A : FregeFormula (n + m)) :
    Step b 100 (fregeIff A A) := by
  obtain ⟨b1, e1, l1, h⟩ := dIffRefl b A; exact ⟨b1, e1, by omega, h⟩
private theorem dTermNegDN (b : EFBuilder hyps extDefs) (A : FregeFormula (n + m)) :
    Step b 100 (fregeIff A A.neg.neg) := by
  obtain ⟨b1, e1, l1, h1⟩ := dDNI b A
  obtain ⟨b2, e2, l2, h2⟩ := dAxDN b1 A
  obtain ⟨b3, e3, l3, hd⟩ := dIffIntro b2 (h1.mono e2) h2
  exact ⟨b3, (e1.trans (e2.trans e3)), by omega, hd⟩
private theorem dTermNegFNotT (b : EFBuilder hyps extDefs) :
    Step b 100 (fregeIff (.falsum : FregeFormula (n + m)) fregeTop.neg) := by
  obtain ⟨b1, e1, l1, h1⟩ := dExFalso b fregeTop.neg
  obtain ⟨b2, e2, l2, hT⟩ := dTop b1
  obtain ⟨b3, e3, l3, hId⟩ := dId b2 fregeTop.neg
  obtain ⟨b4, e4, l4, hSw⟩ := dSwap b3 hId
  obtain ⟨b5, e5, l5, h2⟩ := dMP b4 ((hT.mono e3).mono e4) hSw
  obtain ⟨b6, e6, l6, hd⟩ := dIffIntro b5 (h1.mono (e2.trans (e3.trans (e4.trans e5)))) h2
  exact ⟨b6, e1.trans (e2.trans (e3.trans (e4.trans (e5.trans e6)))), by omega, hd⟩
end NegHelpers

/-- `wireToTermA` negation satisfies the `hNeg` requirement of `derives_circuitCBInv`. -/
private theorem wireToTermA_neg {nA nB nZ mA mB w M E : Nat}
    {hyps : List (FregeFormula (((nA + mA) + (nB + mB) + nZ + w) + M))}
    {extDefs : List (FregeFormula ((((nA + mA) + (nB + mB) + nZ + w) + M) + E))}
    (u : InterpWire (nA + nZ)) (b : EFBuilder hyps extDefs) :
    Step b 100 (fregeIff
      (termToForm (Ntot := ((nA + mA) + (nB + mB) + nZ + w) + M) (E := E) (by omega)
        (wireToTermA (nA := nA) (nB := nB) (nZ := nZ) (mA := mA) (mB := mB) u true))
      (termToForm (Ntot := ((nA + mA) + (nB + mB) + nZ + w) + M) (E := E) (by omega)
        (wireToTermA (nA := nA) (nB := nB) (nZ := nZ) (mA := mA) (mB := mB) u false)).neg) := by
  rcases u with (_ | _) | ⟨v, (_ | _)⟩ | idx
  · exact dTermNegRefl b _
  · exact dTermNegFNotT b
  · dsimp only [wireToTermA]
    by_cases hv : v.val < nA <;>
      simp only [hv, ↓reduceDIte, termToForm, Bool.not_false, Bool.false_eq_true, ↓reduceIte] <;>
      exact dTermNegDN b _
  · dsimp only [wireToTermA]
    by_cases hv : v.val < nA <;>
      simp only [hv, ↓reduceDIte, termToForm, Bool.not_true, Bool.false_eq_true, ↓reduceIte] <;>
      exact dTermNegRefl b _
  · dsimp only [wireToTermA]
    by_cases hi : idx < mA <;> simp only [hi, ↓reduceDIte, termToForm, Bool.not_false, Bool.not_true, Bool.false_eq_true, ↓reduceIte] <;>
      exact dTermNegRefl b _

/-- `wireToTermB` negation satisfies the `hNeg` requirement of `derives_circuitCBInv`. -/
private theorem wireToTermB_neg {nA nB nZ mA mB w M E : Nat}
    {hyps : List (FregeFormula (((nA + mA) + (nB + mB) + nZ + w) + M))}
    {extDefs : List (FregeFormula ((((nA + mA) + (nB + mB) + nZ + w) + M) + E))}
    (u : InterpWire (nB + nZ)) (b : EFBuilder hyps extDefs) :
    Step b 100 (fregeIff
      (termToForm (Ntot := ((nA + mA) + (nB + mB) + nZ + w) + M) (E := E) (by omega)
        (wireToTermB (nA := nA) (nB := nB) (nZ := nZ) (mA := mA) (mB := mB) u true))
      (termToForm (Ntot := ((nA + mA) + (nB + mB) + nZ + w) + M) (E := E) (by omega)
        (wireToTermB (nA := nA) (nB := nB) (nZ := nZ) (mA := mA) (mB := mB) u false)).neg) := by
  rcases u with (_ | _) | ⟨v, (_ | _)⟩ | idx
  · exact dTermNegRefl b _
  · exact dTermNegFNotT b
  · dsimp only [wireToTermB]
    by_cases hv : v.val < nB <;>
      simp only [hv, ↓reduceDIte, termToForm, Bool.not_false, Bool.false_eq_true, ↓reduceIte] <;>
      exact dTermNegDN b _
  · dsimp only [wireToTermB]
    by_cases hv : v.val < nB <;>
      simp only [hv, ↓reduceDIte, termToForm, Bool.not_true, Bool.false_eq_true, ↓reduceIte] <;>
      exact dTermNegRefl b _
  · dsimp only [wireToTermB]
    by_cases hi : idx < mB <;> simp only [hi, ↓reduceDIte, termToForm, Bool.not_false, Bool.not_true, Bool.false_eq_true, ↓reduceIte] <;>
      exact dTermNegRefl b _

/-- Extension variable `vF k` representing DAG node `k < G` in `FregeFormula (Ntot + G)`. -/
private def vF (Ntot G k : Nat) : FregeFormula (Ntot + G) :=
  if h : k < G then .var ⟨Ntot + k, by omega⟩ else .falsum

/-- Full `G`-way mux formula `⋁_{j < G} (wFB (m j) ∧ vF j)` for a mask wire array `m`. -/
private def muxAll {nA nB nZ mA mB w M G : Nat}
    (m : Fin G → InterpWire (nB + nZ)) :
    FregeFormula ((((nA + mA) + (nB + mB) + nZ + w) + M) + G) :=
  muxList ((List.finRange G).map fun j =>
    (wFB (nA := nA) (nB := nB) (nZ := nZ) (mA := mA) (mB := mB) (w := w) (M := M) (E := G) (m j),
     vF (((nA + mA) + (nB + mB) + nZ + w) + M) G j.val))

/-- Prefix `g`-way child mux `⋁_{j < g} (wFB (childMaskWire isR g j) ∧ vF j)` used in `vExtDefs`. -/
private def childMux (R : CircuitTFNP) (instSize s n mA mB M : Nat)
    (hs : 0 < s) (h8s : 8 * (s * s) ≤ n) (isR : Bool) (g : Nat)
    (hg : g < totalNodes R instSize s) :
    FregeFormula ((((s + mA) + (witLenB R instSize s + mB) + n + R.outLen instSize) + M) +
      totalNodes R instSize s) :=
  muxList ((List.finRange g).map fun j =>
    (wFB (nA := s) (nB := witLenB R instSize s) (nZ := n) (mA := mA) (mB := mB)
       (w := R.outLen instSize) (M := M) (E := totalNodes R instSize s)
       (childMaskWire R instSize s n hs h8s isR g hg ⟨j.val, Nat.lt_trans j.isLt hg⟩),
     vF (((s + mA) + (witLenB R instSize s + mB) + n + R.outLen instSize) + M)
       (totalNodes R instSize s) j.val))

/-- Defining formula for DAG node `g < totalNodes R instSize s`, referencing only nodes `< g`. -/
private def vDef (R : CircuitTFNP) (instSize s n mA mB M : Nat)
    (hs : 0 < s) (h8s : 8 * (s * s) ≤ n) (g : Nat) (hg : g < totalNodes R instSize s) :
    FregeFormula ((((s + mA) + (witLenB R instSize s + mB) + n + R.outLen instSize) + M) +
      totalNodes R instSize s) :=
  let N0 := (s + mA) + (witLenB R instSize s + mB) + n
  let Ntot := (N0 + R.outLen instSize) + M
  let G := totalNodes R instSize s
  match nodeKind R instSize s g with
  | .leaf =>
      if h0 : g = 0 then .falsum
      else if h2 : g < aGateBase s then .var ⟨g - 2, by dsimp only [aGateBase] at h2; omega⟩
      else if hY : yBase instSize s ≤ g ∧ g < uNegBase R instSize s then
        .var ⟨N0 + (g - yBase instSize s), by
          dsimp only [uNegBase] at hY; omega⟩
      else .falsum
  | .fixed l r => .imp (vF Ntot G l) (vF Ntot G r)
  | .aGate _ => .imp (childMux R instSize s n mA mB M hs h8s false g hg)
                     (childMux R instSize s n mA mB M hs h8s true g hg)
  | .wit _ => .imp (childMux R instSize s n mA mB M hs h8s false g hg)
                   (childMux R instSize s n mA mB M hs h8s true g hg)

/-- List of `G = totalNodes R instSize s` acyclic extension definitions for the reflection proof. -/
private def vExtDefs (R : CircuitTFNP) (instSize s n mA mB M : Nat)
    (hs : 0 < s) (h8s : 8 * (s * s) ≤ n) :
    List (FregeFormula ((((s + mA) + (witLenB R instSize s + mB) + n + R.outLen instSize) + M) +
      totalNodes R instSize s)) :=
  (List.finRange (totalNodes R instSize s)).map fun g =>
    vDef R instSize s n mA mB M hs h8s g.val g.isLt
private theorem vExtDefs_len (R : CircuitTFNP) (instSize s n mA mB M : Nat)
    (hs : 0 < s) (h8s : 8 * (s * s) ≤ n) :
    (vExtDefs R instSize s n mA mB M hs h8s).length = totalNodes R instSize s := by
  simp [vExtDefs]
private theorem vExtDefs_valid (R : CircuitTFNP) (instSize s n mA mB M : Nat)
    (hs : 0 < s) (h8s : 8 * (s * s) ≤ n) :
    extDefsValid (((s + mA) + (witLenB R instSize s + mB) + n + R.outLen instSize) + M)
      (totalNodes R instSize s) 0 (vExtDefs R instSize s n mA mB M hs h8s) = true := by
  let N0 := (s + mA) + (witLenB R instSize s + mB) + n
  let Ntot := (N0 + R.outLen instSize) + M
  let G := totalNodes R instSize s
  have hVBound : ∀ (k g : Nat), k < g → formulaUsesVarsLt (Ntot + g) (vF Ntot G k) = true := fun k g hkg => by
    dsimp only [vF]; split_ifs
    · simp only [formulaUsesVarsLt, decide_eq_true_eq]; omega
    · rfl
  have hChildBound : ∀ (isR : Bool) (g : Nat) (hg : g < G),
      formulaUsesVarsLt (Ntot + g) (childMux R instSize s n mA mB M hs h8s isR g hg) = true := fun isR g hg => by
    refine muxList_varBound _ fun p hp => ?_
    obtain ⟨j, _, rfl⟩ := List.mem_map.mp hp
    exact ⟨wFB_valid0_varBound _ (childMaskWire_valid R instSize s n hs h8s isR g hg _) _ (Nat.le_add_right _ _),
      hVBound j.val g j.isLt⟩
  have hGo : ∀ (gs : List (Fin G)) (idx : Nat),
      (∀ (j : Nat) (hj : j < gs.length), (gs[j]'hj).val = idx + j) →
      extDefsValid Ntot G idx (gs.map fun g => vDef R instSize s n mA mB M hs h8s g.val g.isLt) = true := by
    intro gs; induction gs with
    | nil => intro _ _; rfl
    | cons g rest ih =>
        intro idx hIdx
        have hgEq : g.val = idx := by simpa using hIdx 0 (Nat.zero_lt_succ _)
        simp only [List.map_cons, extDefsValid]
        rw [Bool.and_eq_true]; refine ⟨?_, ih (idx + 1) (fun j hj => by
          have := hIdx (j + 1) (Nat.succ_lt_succ hj); simp only [List.getElem_cons_succ] at this; omega)⟩
        rw [← hgEq]
        have hInv := nodeKind_inv R instSize s g.val g.isLt
        dsimp only [vDef]
        cases hnk : nodeKind R instSize s g.val with
        | leaf =>
            dsimp only; split_ifs with h0 h2 hY
            · rfl
            · simp only [formulaUsesVarsLt, decide_eq_true_eq]; dsimp only [aGateBase] at h2; omega
            · simp only [formulaUsesVarsLt, decide_eq_true_eq]; dsimp only [uNegBase] at hY; omega
            · rfl
        | fixed l r =>
            obtain ⟨hl, hr⟩ := hInv.1 l r hnk
            simp only [formulaUsesVarsLt, Bool.and_eq_true]
            exact ⟨hVBound l g.val hl, hVBound r g.val hr⟩
        | aGate _ =>
            simp only [formulaUsesVarsLt, Bool.and_eq_true]
            exact ⟨hChildBound false g.val g.isLt, hChildBound true g.val g.isLt⟩
        | wit _ =>
            simp only [formulaUsesVarsLt, Bool.and_eq_true]
            exact ⟨hChildBound false g.val g.isLt, hChildBound true g.val g.isLt⟩
  exact hGo (List.finRange G) 0 (fun j hj => by simp)
private theorem vExtDefs_getElem (R : CircuitTFNP) (instSize s n mA mB M : Nat)
    (hs : 0 < s) (h8s : 8 * (s * s) ≤ n) (g : Nat) (hg : g < totalNodes R instSize s) :
    GetElem.getElem (vExtDefs R instSize s n mA mB M hs h8s) g (by rw [vExtDefs_len]; exact hg) =
      vDef R instSize s n mA mB M hs h8s g hg := by
  simp [vExtDefs]
private abbrev vN0 (R : CircuitTFNP) (instSize s n mA mB : Nat) : Nat :=
  (s + mA) + (witLenB R instSize s + mB) + n
private abbrev vNtot (R : CircuitTFNP) (instSize s n mA mB M : Nat) : Nat :=
  (vN0 R instSize s n mA mB + R.outLen instSize) + M
private abbrev vWFC0 (R : CircuitTFNP) (instSize s n mA mB M : Nat)
    (u : InterpWire (vN0 R instSize s n mA mB)) :=
  wFC (N0 := vN0 R instSize s n mA mB) (w := R.outLen instSize) (M := M)
    (E := totalNodes R instSize s) (castAddWire (R.outLen instSize) u)
private abbrev vWFB (R : CircuitTFNP) (instSize s n mA mB M : Nat) :=
  wFB (nA := s) (nB := witLenB R instSize s) (nZ := n) (mA := mA) (mB := mB)
    (w := R.outLen instSize) (M := M) (E := totalNodes R instSize s)
private abbrev vMuxAll (R : CircuitTFNP) (instSize s n mA mB M : Nat) :=
  muxAll (nA := s) (nB := witLenB R instSize s) (nZ := n) (mA := mA) (mB := mB)
    (w := R.outLen instSize) (M := M) (G := totalNodes R instSize s)
private abbrev vImpHyp (R : CircuitTFNP) (instSize s n mA mB M : Nat)
    (hs : 0 < s) (h8s : 8 * (s * s) ≤ n)
    {hyps : List (FregeFormula (vN0 R instSize s n mA mB + R.outLen instSize + M))}
    (b : EFBuilder hyps (vExtDefs R instSize s n mA mB M hs h8s)) : Prop :=
  ∀ (g : Nat) (hg : g < totalNodes R instSize s),
    (nodeKind R instSize s g).isImp = true →
    Derives b (fregeIff (vF (vNtot R instSize s n mA mB M) (totalNodes R instSize s) g)
      (.imp (vMuxAll R instSize s n mA mB M (childMaskWire R instSize s n hs h8s false g hg))
            (vMuxAll R instSize s n mA mB M (childMaskWire R instSize s n hs h8s true g hg))))

section DagNodeHelpers
private theorem vF_eq_var {Ntot G k : Nat} (hk : k < G) :
    vF Ntot G k = .var ⟨Ntot + k, by omega⟩ := by
  dsimp only [vF]; rw [dite_eq_left_of_eq_true (eq_true hk)]
private theorem dExtIff_vDef (R : CircuitTFNP) (instSize s n mA mB M : Nat)
    (hs : 0 < s) (h8s : 8 * (s * s) ≤ n)
    {hyps : List (FregeFormula (vNtot R instSize s n mA mB M))}
    (b0 : EFBuilder hyps (vExtDefs R instSize s n mA mB M hs h8s))
    (g : Nat) (hg : g < totalNodes R instSize s)
    {F : FregeFormula (vNtot R instSize s n mA mB M + totalNodes R instSize s)}
    (hD : vDef R instSize s n mA mB M hs h8s g hg = F) :
    Step b0 50 (fregeIff (vF (vNtot R instSize s n mA mB M) (totalNodes R instSize s) g) F) := by
  obtain ⟨b1, e1, l1, hExt⟩ := dExtIff (vExtDefs_len R instSize s n mA mB M hs h8s) b0 g hg
  rw [vExtDefs_getElem R instSize s n mA mB M hs h8s g hg, hD, ← vF_eq_var hg] at hExt
  exact ⟨b1, e1, l1, hExt⟩
private theorem nodeKind_aGate_at (R : CircuitTFNP) (instSize s k : Nat)
    (h0 : k ≠ 0) (h1 : k ≠ 1) (h2 : ¬ k < 2 + s) (h3 : k < 2 + 2 * s) :
    nodeKind R instSize s k = .aGate (k - (2 + s)) := by
  dsimp only [nodeKind, aGateBase, fwdBase]; simp only [h0, h1, h2, h3, ↓reduceIte]
private theorem nodeKind_wit_at (R : CircuitTFNP) (instSize s k : Nat)
    (h0 : k ≠ 0) (h1 : k ≠ 1) (h2 : ¬ k < 2 + s) (h3 : ¬ k < 2 + 2 * s) (hy : k < yBase instSize s) :
    nodeKind R instSize s k = .wit (k - fwdBase s) := by
  dsimp only [nodeKind, aGateBase, fwdBase]; simp only [h0, h1, h2, h3, hy, ↓reduceIte]
variable (R : CircuitTFNP) (instSize s n mA mB M : Nat) (hs : 0 < s) (h8s : 8 * (s * s) ≤ n)
  {hyps : List (FregeFormula (vNtot R instSize s n mA mB M))}
private theorem derives_vImp_childBranch
    (b0 : EFBuilder hyps (vExtDefs R instSize s n mA mB M hs h8s)) (g : Nat) (hg : g < totalNodes R instSize s)
    (hKind : (∃ i, nodeKind R instSize s g = .aGate i) ∨ (∃ wIdx, nodeKind R instSize s g = .wit wIdx))
    (hDef : vDef R instSize s n mA mB M hs h8s g hg = .imp (childMux R instSize s n mA mB M hs h8s false g hg) (childMux R instSize s n mA mB M hs h8s true g hg)) :
    Step b0 (7000 * totalNodes R instSize s + 1500) (fregeIff (vF (vNtot R instSize s n mA mB M) (totalNodes R instSize s) g) (.imp (vMuxAll R instSize s
        n mA mB M (childMaskWire R instSize s n hs h8s false g hg)) (vMuxAll R instSize s n mA mB M (childMaskWire R instSize s n hs h8s true g hg)))) := by
  let _wB := vWFB R instSize s n mA mB M; let _cmw := childMaskWire R instSize s n hs h8s
  let Ntot := vNtot R instSize s n mA mB M; let G := totalNodes R instSize s
  obtain ⟨b1, e1, l1, hExt⟩ := dExtIff_vDef R instSize s n mA mB M hs h8s b0 g hg hDef
  have hSideMux : ∀ (isR : Bool) (b : EFBuilder hyps (vExtDefs R instSize s n mA mB M hs h8s)),
      Step b (1900 * G + 300) (fregeIff (vMuxAll R instSize s n mA mB M (_cmw isR g hg)) (childMux R instSize s n mA mB M hs h8s isR g hg)) := fun isR b => by
    have hSplit : List.finRange G =
        (List.finRange g).map (fun j => ⟨j.val, Nat.lt_trans j.isLt hg⟩) ++
        (List.finRange (G - g)).map (fun j => ⟨g + j.val, by omega⟩) := by
      refine List.ext_getElem (by simp; omega) fun idx hi1 hi2 => ?_
      simp only [List.getElem_finRange]
      by_cases hlt : idx < g
      · rw [List.getElem_append_left (by simp [hlt]), List.getElem_map, List.getElem_finRange]; rfl
      · rw [List.getElem_append_right (by simp; omega), List.getElem_map, List.getElem_finRange]
        simp only [List.length_map, List.length_finRange]; apply Fin.ext; dsimp; omega
    have hTailFalse : ∀ (j : Fin (G - g)), _wB (_cmw isR g hg ⟨g + j.val, by omega⟩) = .falsum := fun j => by
      dsimp only [_cmw, childMaskWire]
      rcases hKind with ⟨i, hnk⟩ | ⟨wIdx, hnk⟩
      · rw [hnk]; dsimp only
        have hno : ¬ (i < s ∧ g + j.val < g ∧ g + j.val < 2 + 2 * s) := by omega
        rw [dite_eq_right_of_eq_false (eq_false hno)]; rfl
      · rw [hnk]; dsimp only
        have hno : ¬ (wIdx < (4 * s + 2 * instSize) + dagBudgetConst * (s * s) ∧ g + j.val < g) := by omega
        rw [dite_eq_right_of_eq_false (eq_false hno)]; rfl
    have hMapEq : ((List.finRange G).map fun j => (_wB (_cmw isR g hg j), vF Ntot G j.val)) =
        ((List.finRange g).map fun j => (_wB (_cmw isR g hg ⟨j.val, Nat.lt_trans j.isLt hg⟩), vF Ntot G j.val)) ++
        ((List.finRange (G - g)).map fun j => vF Ntot G (g + j.val)).map (fun v => ((.falsum : FregeFormula (Ntot + G)), v)) := by
      rw [hSplit, List.map_append, List.map_map, List.map_map, List.map_map]
      congr 1; refine List.map_congr_left fun j _ => ?_
      dsimp only [Function.comp]; rw [hTailFalse j]
    dsimp only [vMuxAll, vWFB, muxAll, childMux]; rw [hMapEq]
    obtain ⟨b2, e2, l2, hd⟩ := dMuxListAppendBot b
      ((List.finRange g).map fun j => (_wB (_cmw isR g hg ⟨j.val, Nat.lt_trans j.isLt hg⟩), vF Ntot G j.val))
      ((List.finRange (G - g)).map fun j => vF Ntot G (g + j.val))
    simp only [List.length_map, List.length_finRange] at l2
    exact ⟨b2, e2, by clear * - l2 hg; omega, hd⟩
  obtain ⟨b2, e2, l2, hML⟩ := hSideMux false b1
  obtain ⟨b3, e3, l3, hMR⟩ := hSideMux true b2
  obtain ⟨b4, e4, l4, hMLs⟩ := dIffSymm b3 (hML.mono e3)
  obtain ⟨b5, e5, l5, hMRs⟩ := dIffSymm b4 (hMR.mono e4)
  obtain ⟨b6, e6, l6, hImpIff⟩ := dIffCongrImp b5 (hMLs.mono e5) hMRs
  obtain ⟨b7, e7, l7, hd⟩ := dIffTrans b6 (((hExt.mono (e2.trans (e3.trans e4))).mono e5).mono e6) hImpIff
  exact ⟨b7, e1.trans (e2.trans (e3.trans (e4.trans (e5.trans (e6.trans e7))))),
    Nat.le_trans (add_step_le (add_step_le (add_step_le (add_step_le (add_step_le (add_step_le l1 l2) l3) l4) l5) l6) l7) (Nat.add_le_add_left (by omega) _), hd⟩

/-- For every node `g < totalNodes` with `(nodeKind g).isImp = true`, derives
`vF g ↔ (muxAll (childMaskWire false g) → muxAll (childMaskWire true g))` in `O(G)` steps. -/
private theorem derives_vImpNode
    (b0 : EFBuilder hyps (vExtDefs R instSize s n mA mB M hs h8s)) (g : Nat) (hg : g < totalNodes R instSize s) (hImp : (nodeKind R instSize s g).isImp = true) :
    Step b0 (7000 * totalNodes R instSize s + 1500) (fregeIff (vF (vNtot R instSize s n mA mB M) (totalNodes R instSize s) g) (.imp (vMuxAll R instSize s
        n mA mB M (childMaskWire R instSize s n hs h8s false g hg)) (vMuxAll R instSize s n mA mB M (childMaskWire R instSize s n hs h8s true g hg)))) := by
  let Ntot := vNtot R instSize s n mA mB M; let G := totalNodes R instSize s
  have hInv := nodeKind_inv R instSize s g hg
  cases hnk : nodeKind R instSize s g with
  | leaf => rw [hnk] at hImp; cases hImp
  | fixed l r =>
      obtain ⟨hl, hr⟩ := hInv.1 l r hnk
      obtain ⟨b1, e1, l1, hExt⟩ := dExtIff_vDef R instSize s n mA mB M hs h8s b0 g hg
        (F := (vF Ntot G l).imp (vF Ntot G r)) (by dsimp only [vDef]; rw [hnk])
      have hLMap : ∀ (isR : Bool) (idx : Nat), idx = cond isR r l →
          ((List.finRange G).map fun j => (vWFB R instSize s n mA mB M (childMaskWire R instSize s n hs h8s isR g hg j), vF Ntot G j.val)) =
          (List.finRange G).map (fun k => (if k.val = idx then fregeTop else (.falsum : FregeFormula (Ntot + G)), vF Ntot G k.val)) := by
        intro isR idx hidx; refine List.map_congr_left fun k _ => ?_
        dsimp only [childMaskWire]; rw [hnk]; dsimp only; rw [← hidx]
        dsimp only [constMaskWire, vWFB, wFB, wireToTermB, termToForm]
        by_cases hk : k.val = idx <;> simp [hk]
      have hMemL : l ∈ (List.finRange G).map Fin.val := List.mem_map.mpr ⟨⟨l, Nat.lt_trans hl hg⟩, List.mem_finRange _, rfl⟩
      have hMemR : r ∈ (List.finRange G).map Fin.val := List.mem_map.mpr ⟨⟨r, Nat.lt_trans hr hg⟩, List.mem_finRange _, rfl⟩
      obtain ⟨b2, e2, l2, hML⟩ := dMuxListConst b1 (vF Ntot G) l (List.finRange G) hMemL (List.nodup_finRange G)
      obtain ⟨b3, e3, l3, hMR⟩ := dMuxListConst b2 (vF Ntot G) r (List.finRange G) hMemR (List.nodup_finRange G)
      rw [← hLMap false l rfl] at hML; rw [← hLMap true r rfl] at hMR
      obtain ⟨b4, e4, l4, hMLs⟩ := dIffSymm b3 (hML.mono e3)
      obtain ⟨b5, e5, l5, hMRs⟩ := dIffSymm b4 (hMR.mono e4)
      obtain ⟨b6, e6, l6, hImpIff⟩ := dIffCongrImp b5 (hMLs.mono e5) hMRs
      obtain ⟨b7, e7, l7, hd⟩ := dIffTrans b6 (((hExt.mono (e2.trans (e3.trans e4))).mono e5).mono e6) hImpIff
      simp only [List.length_finRange] at l2 l3
      exact ⟨b7, e1.trans (e2.trans (e3.trans (e4.trans (e5.trans (e6.trans e7))))),
        Nat.le_trans (add_step_le (add_step_le (add_step_le (add_step_le (add_step_le (add_step_le l1 l2) l3) l4) l5) l6) l7) (Nat.add_le_add_left (by omega) _), hd⟩
  | aGate i => exact derives_vImp_childBranch R instSize s n mA mB M hs h8s b0 g hg (Or.inl ⟨i, hnk⟩) (by dsimp only [vDef]; rw [hnk])
  | wit wIdx => exact derives_vImp_childBranch R instSize s n mA mB M hs h8s b0 g hg (Or.inr ⟨wIdx, hnk⟩) (by dsimp only [vDef]; rw [hnk])

/-- Derives `vF 0 ↔ ⊥` and `vF 1 ↔ ⊤` in `600` steps. -/
private theorem derives_vBotTop (b0 : EFBuilder hyps (vExtDefs R instSize s n mA mB M hs h8s)) :
    ∃ b, Extends b0 b ∧ b.lines.length ≤ b0.lines.length + 800 ∧
      Derives b (fregeIff (vF (vNtot R instSize s n mA mB M) (totalNodes R instSize s) 0) .falsum) ∧ Derives b (fregeIff (vF (vNtot R instSize s n mA mB
          M) (totalNodes R instSize s) 1) fregeTop) := by
  let Ntot := vNtot R instSize s n mA mB M; let G := totalNodes R instSize s
  have h0 : 0 < G := botNode_lt R instSize s
  have h1 : 1 < G := by
    dsimp only [G, totalNodes, pfBase, rBase, yNegBase,
      uNegBase, yBase, fwdBase]; omega
  obtain ⟨b1, e1, l1, hE0⟩ := dExtIff_vDef R instSize s n mA mB M hs h8s b0 0 h0 (F := .falsum) (by simp [vDef, nodeKind])
  obtain ⟨b2, e2, l2, hE1⟩ := dExtIff_vDef R instSize s n mA mB M hs h8s b1 1 h1 (F := .imp (vF Ntot G 0) (vF Ntot G 0)) (by simp [vDef, nodeKind]; rfl)
  obtain ⟨b3, e3, l3, hImp⟩ := dIffCongrImp b2 (hE0.mono e2) (hE0.mono e2)
  obtain ⟨b4, e4, l4, hT⟩ := dIffTrans b3 (hE1.mono e3) hImp
  exact ⟨b4, e1.trans (e2.trans (e3.trans e4)), Nat.le_trans (add_step_le (add_step_le (add_step_le l1 l2) l3) l4) (Nat.add_le_add_left (by omega) _),
    hE0.mono (e2.trans (e3.trans e4)), hT⟩
end DagNodeHelpers

/-- Anchor `A`: derives `vF (aOutNode s)` from `CBInv` and `wFA C_A.output` in `O(s^2)` steps. -/
private theorem derives_vAOut (R : CircuitTFNP) (instSize s n mB M : Nat)
    (hs : 0 < s) (h8s : 8 * (s * s) ≤ n)
    (C_A : InterpCircuit (s + n)) (hCA : C_A = mkVerifierA s n hs h8s)
    {hyps : List (FregeFormula (vNtot R instSize s n C_A.gates.length mB M))}
    (b0 : EFBuilder hyps (vExtDefs R instSize s n C_A.gates.length mB M hs h8s))
    (hInvA : CBInv C_A.gates
      (wFA (nA := s) (nB := witLenB R instSize s) (nZ := n) (mA := C_A.gates.length)
        (mB := mB) (w := R.outLen instSize) (M := M) (E := totalNodes R instSize s)) b0)
    (hOutA : Derives b0 (wFA (nA := s) (nB := witLenB R instSize s) (nZ := n)
      (mA := C_A.gates.length) (mB := mB) (w := R.outLen instSize) (M := M)
      (E := totalNodes R instSize s) C_A.output)) :
    let Ntot := vNtot R instSize s n C_A.gates.length mB M; let G := totalNodes R instSize s
    Step b0 (12000 * (2 + 2 * s) * (2 + 2 * s) + 2000) (vF Ntot G (aOutNode s)) := by
  subst hCA
  let mA := (mkVerifierA s n hs h8s).gates.length
  let mkVA := mkVerifierA s n hs h8s
  let biA := buildImpCircA hs h8s; let _cm := childMux R instSize s n mA mB M hs h8s
  let Ntot := vNtot R instSize s n mA mB M; let G := totalNodes R instSize s
  let _vf := vF Ntot G
  let wA := wFA (nA := s) (nB := witLenB R instSize s) (nZ := n) (mA := mA) (mB := mB) (w := R.outLen instSize) (M := M) (E := G)
  obtain ⟨b1, e1, l1, hV0, hV1⟩ := derives_vBotTop R instSize s n mA mB M hs h8s b0
  have hLoop : ∀ (k : Nat) (hk : k ≤ 2 + 2 * s) (b : EFBuilder hyps (vExtDefs R instSize s n mA mB M hs h8s)),
      Extends b1 b → CBPrefix (biA k).cb mkVA.gates →
      ∃ b', Extends b b' ∧ b'.lines.length ≤ b.lines.length + (7000 * k * k + 4000 * k) ∧
        ∀ (j : Nat) (hj : j < k), Derives b' (fregeIff (wA ((biA k).wires[j]'(by rw [(biA k).wires_len]; exact hj))) (_vf j)) := by
    intro k; induction k with
    | zero => intro _ b _ _; exact ⟨b, Extends.refl b, Nat.le_refl _, fun _ h => by cases h⟩
    | succ k ih =>
        intro hk b hb1 hPref
        have hkp : k < 2 + 2 * s := Nat.lt_of_succ_le hk
        have hkg : k < G := by dsimp only [G, totalNodes, pfBase, rBase, yNegBase, uNegBase, yBase, fwdBase]; omega
        set st := biA k
        have hPreSt : CBPrefix st.cb mkVA.gates := by
          dsimp only [biA, buildImpCircA] at hPref
          split_ifs at hPref
          all_goals first | exact hPref | exact CBPrefix.of_res _ (CBPrefix.of_res _ (CBPrefix.of_res _ hPref))
        obtain ⟨b2, e2, l2, hPrev⟩ := ih (Nat.le_of_lt hk) b hb1 hPreSt
        have hInv2 : CBInv mkVA.gates wA b2 := hInvA.mono (e1.trans (hb1.trans e2))
        have hStepK : Step b2 (7000 * k + 4000)
            (fregeIff (wA ((biA (k + 1)).wires[k]'(by rw [(biA (k + 1)).wires_len]; exact Nat.lt_succ_self k))) (_vf k)) := by
          have hStepDef : ∀ (wNew : InterpWire (s + n)),
              (biA (k + 1)).wires[k]'(by rw [(biA (k + 1)).wires_len]; exact Nat.lt_succ_self k) = wNew →
              Step b2 (7000 * k + 4000) (fregeIff (wA wNew) (_vf k)) →
              Step b2 (7000 * k + 4000)
                (fregeIff (wA ((biA (k + 1)).wires[k]'(by rw [(biA (k + 1)).wires_len]; exact Nat.lt_succ_self k))) (_vf k)) :=
            fun wNew heq hs' => by rw [heq]; exact hs'
          by_cases h0 : k = 0
          · subst h0
            refine hStepDef (.const false) (by simp [biA, buildImpCircA]) ?_
            obtain ⟨b3, e3, l3, hs'⟩ := dIffSymm b2 (hV0.mono (hb1.trans e2))
            exact ⟨b3, e3, by clear * - l3; omega, hs'⟩
          · by_cases h1 : k = 1
            · subst h1
              refine hStepDef (.const true) (by simp [biA, buildImpCircA]) ?_
              obtain ⟨b3, e3, l3, hs'⟩ := dIffSymm b2 (hV1.mono (hb1.trans e2))
              exact ⟨b3, e3, by clear * - l3; omega, hs'⟩
            · by_cases h2 : k < 2 + s
              · refine hStepDef (.lit ⟨k - 2, by omega⟩ true) (by
                  simp only [biA, buildImpCircA, h0, h1, h2, ↓reduceDIte]
                  rw [List.getElem_append_right (by rw [st.wires_len])]; simp) ?_
                obtain ⟨b3, e3, l3, hE⟩ := dExtIff_vDef R instSize s n mA mB M hs h8s b2 k hkg
                  (F := wA (.lit ⟨k - 2, by omega⟩ true)) (by
                  simp only [vDef, nodeKind, aGateBase, h0, h1, h2, ↓reduceIte, ↓reduceDIte]
                  dsimp only [wA, wFA, wireToTermA, termToForm]
                  simp only [show k - 2 < s by omega, ↓reduceDIte, Bool.false_eq_true, splitVarX]; simp)
                obtain ⟨b4, e4, l4, hd⟩ := dIffSymm b3 hE
                exact ⟨b4, e3.trans e4, Nat.le_trans (add_step_le l3 l4) (Nat.add_le_add_left (by omega) _), hd⟩
              · have h3 : k < 2 + 2 * s := hkp
                let i := k - (2 + s); have hi : i < s := by omega
                let rL := cbSideA hs h8s h3 i hi false st.wires st.wires_len (List.finRange k) st.cb st.wires_valid
                let rR := cbSideA hs h8s h3 i hi true st.wires st.wires_len (List.finRange k) rL.cb (fun w hw => rL.valid_old (st.wires_valid w hw))
                let rImp := cbImp rR.cb rL.wire rR.wire (rR.valid_old rL.wire_valid) rR.wire_valid
                refine hStepDef rImp.wire (by
                  have hw : (biA (k + 1)).wires = st.wires ++ [rImp.wire] := by
                    dsimp only [biA, buildImpCircA]
                    rw [dite_eq_right_of_eq_false (eq_false h0), dite_eq_right_of_eq_false (eq_false h1),
                      dite_eq_right_of_eq_false (eq_false h2), dite_eq_left_of_eq_true (eq_true h3)]
                  simp only [hw, List.getElem_append_right (by rw [st.wires_len]), st.wires_len, Nat.sub_self, List.getElem_cons_zero]) ?_
                have hPImp : CBPrefix rImp.cb mkVA.gates := by
                  simpa only [biA, buildImpCircA, h0, h1, h2, h3, ↓reduceDIte, st, rL, rR, rImp] using hPref
                have hPR : CBPrefix rR.cb mkVA.gates := CBPrefix.of_res rImp hPImp
                have hPL : CBPrefix rL.cb mkVA.gates := CBPrefix.of_res rR hPR
                obtain ⟨b3, e3, l3, hL⟩ := cbInv_sideA hs h8s h3 i hi false st.wires st.wires_len
                  (fun j => _vf j.val) (List.finRange k) st.cb st.wires_valid b2 hInv2 hPL (fun j => hPrev j.val j.isLt)
                obtain ⟨b4, e4, l4, hR⟩ := cbInv_sideA hs h8s h3 i hi true st.wires st.wires_len
                  (fun j => _vf j.val) (List.finRange k) rL.cb (fun w hw => rL.valid_old (st.wires_valid w hw)) b3
                  (hInv2.mono e3) hPR (fun j => (hPrev j.val j.isLt).mono e3)
                obtain ⟨b4a, e4a, l4a, hI⟩ := cbInv_imp (hInv2.mono (e3.trans e4)) rR.cb rL.wire rR.wire (rR.valid_old rL.wire_valid) rR.wire_valid hPImp
                obtain ⟨b5, e5, l5, hIC⟩ := dIffCongrImp b4a ((hL.mono e4).mono e4a) (hR.mono e4a)
                obtain ⟨b6, e6, l6, hWT⟩ := dIffTrans b5 (hI.mono e5) hIC
                have hnk := nodeKind_aGate_at R instSize s k h0 h1 h2 h3
                obtain ⟨b7, e7, l7, hExt⟩ := dExtIff_vDef R instSize s n mA mB M hs h8s b6 k hkg
                  (F := (_cm false k hkg).imp (_cm true k hkg))
                  (by dsimp only [vDef]; rw [hnk])
                have hSideEq : ∀ (isR : Bool),
                    muxList ((List.finRange k).map fun j =>
                      (wA (.lit ⟨s + zChildBit s i j.val isR,
                        by have := zChildBit_lt hs h8s hi (Nat.lt_trans j.isLt h3) isR; omega⟩ true),
                       _vf j.val)) =
                    _cm isR k hkg := fun isR => by
                  dsimp only [_cm, childMux]; congr 1; refine List.map_congr_left fun j _ => ?_
                  refine Prod.ext ?_ rfl
                  dsimp only [childMaskWire]; rw [hnk]; dsimp only
                  rw [dite_eq_left_of_eq_true (eq_true ⟨hi, j.isLt, Nat.lt_trans j.isLt h3⟩)]
                  dsimp only [vWFB, wA, wFA, wFB, wireToTermA,
                    wireToTermB, termToForm]
                  have h1' : ¬ (s + zChildBit s i j.val isR < s) := by omega
                  have h2' : ¬ (witLenB R instSize s + zChildBit s (k - (2 + s)) j.val isR < witLenB R instSize s) := by omega
                  simp [i, h1', h2']
                obtain ⟨b8, e8, l8, hExtS⟩ := dIffSymm b7 hExt
                rw [hSideEq false, hSideEq true] at hWT
                obtain ⟨b9, e9, l9, hd⟩ := dIffTrans b8 ((hWT.mono e7).mono e8) hExtS
                simp only [List.length_finRange] at l3 l4
                exact ⟨b9, (e3.trans (e4.trans (e4a.trans (e5.trans (e6.trans (e7.trans (e8.trans e9))))))),
                  Nat.le_trans (add_step_le (add_step_le (add_step_le (add_step_le (add_step_le (add_step_le (add_step_le l3 l4) l4a) l5) l6) l7) l8) l9)
                    (Nat.add_le_add_left (by omega) _), hd⟩
        obtain ⟨b3, e3, l3, hK⟩ := hStepK
        have hSq : 7000 * (k + 1) * (k + 1) + 4000 * (k + 1) = (7000 * k * k + 4000 * k) + 14000 * k + 11000 := by
          simp only [Nat.mul_add, Nat.add_mul]; omega
        refine ⟨b3, e2.trans e3, Nat.le_trans (add_step_le l2 l3) (Nat.add_le_add_left (by omega) _), fun j hj => ?_⟩
        by_cases hjk : j < k
        · have hGet : (biA (k + 1)).wires[j]'(by rw [(biA (k + 1)).wires_len]; exact hj) = st.wires[j]'(by rw [st.wires_len]; exact hjk) := by
            dsimp only [biA, buildImpCircA]; split_ifs <;> exact List.getElem_append_left (by rw [st.wires_len]; exact hjk)
          rw [hGet]; exact (hPrev j hjk).mono e3
        · have hjeq : j = k := by omega
          subst hjeq; exact hK
  obtain ⟨b2, e2, l2, hAll⟩ := hLoop (2 + 2 * s) (Nat.le_refl _) b1 (Extends.refl b1) ⟨Nat.le_refl _, fun _ hi => List.getElem?_eq_getElem hi⟩
  have haLt : aOutNode s < 2 + 2 * s := by dsimp only [aOutNode]; omega
  have hOutEq : mkVA.output = (biA (2 + 2 * s)).wires[aOutNode s]'(by rw [(biA (2 + 2 * s)).wires_len]; exact haLt) := by
    dsimp only [mkVA, mkVerifierA]
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by rw [(biA (2 + 2 * s)).wires_len]; exact haLt), Option.getD_some]
  have hIffA := hAll (aOutNode s) haLt
  rw [← hOutEq] at hIffA
  obtain ⟨b3, e3, l3, hImpA⟩ := dIffMP b2 hIffA
  obtain ⟨b4, e4, l4, hd⟩ := dMP b3 (hOutA.mono (e1.trans (e2.trans e3))) hImpA
  have hBound : 800 + (7000 * (2 + 2 * s) * (2 + 2 * s) + 4000 * (2 + 2 * s)) + 75 + 1 ≤
      12000 * (2 + 2 * s) * (2 + 2 * s) + 2000 := by
    have hge : 1 ≤ 2 + 2 * s := by omega
    have hmul : 4000 * (2 + 2 * s) ≤ 5000 * (2 + 2 * s) * (2 + 2 * s) :=
      Nat.le_trans (Nat.le_mul_of_pos_right _ (by omega : 0 < 2 + 2 * s))
        (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by omega)))
    have hsplit : 12000 * (2 + 2 * s) * (2 + 2 * s) =
        7000 * (2 + 2 * s) * (2 + 2 * s) + 5000 * (2 + 2 * s) * (2 + 2 * s) := by
      rw [← Nat.add_mul, ← Nat.add_mul]
    omega
  exact ⟨b4, e1.trans (e2.trans (e3.trans e4)),
    Nat.le_trans (add_step_le (add_step_le (add_step_le l1 l2) l3) l4) (Nat.add_le_add_left hBound _), hd⟩

section RNodeHelpers
private theorem nodeKind_yNode_at (R : CircuitTFNP) (instSize s j : Nat)
    (hj : j < R.outLen instSize) :
    nodeKind R instSize s (yNode instSize s j) = .leaf := by
  dsimp only [nodeKind, yNode]
  have h1 : ¬ (yBase instSize s + j = 0) := by dsimp only [yBase, fwdBase]; omega
  have h2 : ¬ (yBase instSize s + j = 1) := by dsimp only [yBase, fwdBase]; omega
  have h3 : ¬ (yBase instSize s + j < aGateBase s) := by dsimp only [yBase, fwdBase, aGateBase]; omega
  have h4 : ¬ (yBase instSize s + j < fwdBase s) := by dsimp only [yBase, fwdBase]; omega
  have h5 : ¬ (yBase instSize s + j < yBase instSize s) := by omega
  have h6 : yBase instSize s + j < uNegBase R instSize s := by dsimp only [uNegBase]; omega
  simp only [h1, h2, h3, h4, h5, h6, ↓reduceIte]
private theorem nodeKind_uNegNode_at (R : CircuitTFNP) (instSize s k : Nat)
    (hk : k < instSize) :
    nodeKind R instSize s (uNegNode R instSize s k) =
      .fixed (uNode instSize s k) 0 := by
  dsimp only [nodeKind, uNegNode]
  have h1 : ¬ (uNegBase R instSize s + k = 0) := by dsimp only [uNegBase, yBase, fwdBase]; omega
  have h2 : ¬ (uNegBase R instSize s + k = 1) := by dsimp only [uNegBase, yBase, fwdBase]; omega
  have h3 : ¬ (uNegBase R instSize s + k < aGateBase s) := by dsimp only [uNegBase, yBase, fwdBase, aGateBase]; omega
  have h4 : ¬ (uNegBase R instSize s + k < fwdBase s) := by dsimp only [uNegBase, yBase, fwdBase]; omega
  have h5 : ¬ (uNegBase R instSize s + k < yBase instSize s) := by dsimp only [uNegBase]; omega
  have h6 : ¬ (uNegBase R instSize s + k < uNegBase R instSize s) := by omega
  have h7 : uNegBase R instSize s + k < yNegBase R instSize s := by dsimp only [yNegBase]; omega
  simp only [h1, h2, h3, h4, h5, h6, h7, ↓reduceIte, Nat.add_sub_cancel_left]
private theorem nodeKind_yNegNode_at (R : CircuitTFNP) (instSize s j : Nat)
    (hj : j < R.outLen instSize) :
    nodeKind R instSize s (yNegNode R instSize s j) =
      .fixed (yNode instSize s j) 0 := by
  dsimp only [nodeKind, yNegNode]
  have h1 : ¬ (yNegBase R instSize s + j = 0) := by dsimp only [yNegBase, uNegBase, yBase, fwdBase]; omega
  have h2 : ¬ (yNegBase R instSize s + j = 1) := by dsimp only [yNegBase, uNegBase, yBase, fwdBase]; omega
  have h3 : ¬ (yNegBase R instSize s + j < aGateBase s) := by
    dsimp only [yNegBase, uNegBase, yBase, fwdBase, aGateBase]; omega
  have h4 : ¬ (yNegBase R instSize s + j < fwdBase s) := by dsimp only [yNegBase, uNegBase, yBase, fwdBase]; omega
  have h5 : ¬ (yNegBase R instSize s + j < yBase instSize s) := by dsimp only [yNegBase, uNegBase]; omega
  have h6 : ¬ (yNegBase R instSize s + j < uNegBase R instSize s) := by dsimp only [yNegBase]; omega
  have h7 : ¬ (yNegBase R instSize s + j < yNegBase R instSize s) := by omega
  have h8 : yNegBase R instSize s + j < rBase R instSize s := by dsimp only [rBase]; omega
  simp only [h1, h2, h3, h4, h5, h6, h7, h8, ↓reduceIte, Nat.add_sub_cancel_left]
private theorem nodeKind_rBase_at (R : CircuitTFNP) (instSize s q sub : Nat)
    (hqLt : q < (R.verifier instSize).gates.length) (hsub : sub < 3) :
    let bIdx := rBase R instSize s + 3 * q
    nodeKind R instSize s (bIdx + sub) =
      match (R.verifier instSize).gates[q]'hqLt with
      | .not w => if sub = 0 then .fixed (rWireNode R instSize s w) 0 else if sub = 1 then .fixed 1 bIdx else .fixed 1 (bIdx + 1)
      | .and l r => if sub = 0 then .fixed (rWireNode R instSize s r) 0 else if sub = 1 then .fixed (rWireNode R instSize s l) bIdx else .fixed (bIdx + 1) 0
      | .or l r => if sub = 0 then .fixed (rWireNode R instSize s l) 0 else if sub = 1 then .fixed bIdx (rWireNode R instSize s r) else .fixed 1 (bIdx + 1) := by
  dsimp only [nodeKind]
  have h1 : ¬ (rBase R instSize s + 3 * q + sub = 0) := by dsimp only [rBase, yNegBase, uNegBase, yBase, fwdBase]; omega
  have h2 : ¬ (rBase R instSize s + 3 * q + sub = 1) := by dsimp only [rBase, yNegBase, uNegBase, yBase, fwdBase]; omega
  have h3 : ¬ (rBase R instSize s + 3 * q + sub < aGateBase s) := by
    dsimp only [rBase, yNegBase, uNegBase, yBase, fwdBase, aGateBase]; omega
  have h4 : ¬ (rBase R instSize s + 3 * q + sub < fwdBase s) := by
    dsimp only [rBase, yNegBase, uNegBase, yBase, fwdBase]; omega
  have h5 : ¬ (rBase R instSize s + 3 * q + sub < yBase instSize s) := by dsimp only [rBase, yNegBase, uNegBase]; omega
  have h6 : ¬ (rBase R instSize s + 3 * q + sub < uNegBase R instSize s) := by dsimp only [rBase, yNegBase]; omega
  have h7 : ¬ (rBase R instSize s + 3 * q + sub < yNegBase R instSize s) := by dsimp only [rBase]; omega
  have h8 : ¬ (rBase R instSize s + 3 * q + sub < rBase R instSize s) := by omega
  have h9 : rBase R instSize s + 3 * q + sub < pfBase R instSize s := by dsimp only [pfBase]; omega
  simp only [h1, h2, h3, h4, h5, h6, h7, h8, h9, ↓reduceIte]
  have hSub : rBase R instSize s + 3 * q + sub - rBase R instSize s = 3 * q + sub := by omega
  have hDiv : (3 * q + sub) / 3 = q := by omega
  have hMod : (3 * q + sub) % 3 = sub := by omega
  have hGetD : (R.verifier instSize).gates.getD q (.not (.const false)) = (R.verifier instSize).gates[q]'hqLt := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hqLt, Option.getD_some]
  simp only [hSub, hDiv, hMod, hGetD]; rfl
private theorem dImpFixed0 {n m : Nat} {hyps : List (FregeFormula n)}
    {extDefs : List (FregeFormula (n + m))} (b0 : EFBuilder hyps extDefs)
    {nodeF A v0 : FregeFormula (n + m)}
    (hE : Derives b0 (fregeIff nodeF (.imp A v0)))
    (hV0 : Derives b0 (fregeIff v0 .falsum)) :
    Step b0 800 (fregeIff nodeF A.neg) := by
  obtain ⟨b1, e1, l1, hAR⟩ := dIffRefl b0 A
  obtain ⟨b2, e2, l2, hIC⟩ := dIffCongrImp b1 hAR (hV0.mono e1)
  obtain ⟨b3, e3, l3, hd⟩ := dIffTrans b2 ((hE.mono e1).mono e2) hIC
  exact ⟨b3, (e1.trans (e2.trans e3)), by clear * - l1 l2 l3; omega, hd⟩
private theorem dImpTopStep {n m : Nat} {hyps : List (FregeFormula n)}
    {extDefs : List (FregeFormula (n + m))} (b0 : EFBuilder hyps extDefs)
    {nodeF v1 B : FregeFormula (n + m)}
    (hE : Derives b0 (fregeIff nodeF (.imp v1 B)))
    (hV1 : Derives b0 (fregeIff v1 fregeTop)) :
    Step b0 1200 (fregeIff nodeF B) := by
  obtain ⟨b1, e1, l1, hBR⟩ := dIffRefl b0 B
  obtain ⟨b2, e2, l2, hIC⟩ := dIffCongrImp b1 (hV1.mono e1) hBR
  obtain ⟨b3, e3, l3, hT⟩ := dTopImpIff b2 B
  obtain ⟨b4, e4, l4, h1⟩ := dIffTrans b3 ((hE.mono e1).mono (e2.trans e3)) (hIC.mono e3)
  obtain ⟨b5, e5, l5, hd⟩ := dIffTrans b4 h1 (hT.mono e4)
  exact ⟨b5, e1.trans (e2.trans (e3.trans (e4.trans e5))), by clear * - l1 l2 l3 l4 l5; omega, hd⟩

variable {R : CircuitTFNP} {instSize s n mA mB M : Nat} {hs : 0 < s} {h8s : 8 * (s * s) ≤ n}
  {hyps : List (FregeFormula (vNtot R instSize s n mA mB M))}
private theorem derives_vRNode_fwdMuxStep
    (fwd : MultiCircuit (vN0 R instSize s n mA mB) instSize) (k : Nat) (hkg : k < totalNodes R instSize s) (st : FwdState (vN0 R instSize s n mA mB) k)
    (mL mR : Fin k → InterpWire (vN0 R instSize s n mA mB)) (hmL : ∀ j, (mL j).valid 0 = true) (hmR : ∀ j, (mR j).valid 0 = true)
    (b2 : EFBuilder hyps (vExtDefs R instSize s n mA mB M hs h8s)) (hInv2 : CBInv fwd.gates (vWFC0 R instSize s n mA mB M) b2)
    (hPrev : ∀ (j : Nat) (hj : j < k), Derives b2 (fregeIff (vWFC0 R instSize s n mA mB M (st.ws[j]'(by rw [st.ws_len]; exact hj))) (vF (vNtot R instSize
        s n mA mB M) (totalNodes R instSize s) j)))
    (hPI : CBPrefix
      (let rL := cbMuxFold mL hmL st.ws st.ws_len (List.finRange k) st.cb st.ws_valid
       let rR := cbMuxFold mR hmR st.ws st.ws_len (List.finRange k) rL.cb
         (fun w hw => InterpWire.valid_mono rL.len_ge (st.ws_valid w hw))
       cbImp rR.cb rL.wire rR.wire (InterpWire.valid_mono rR.len_ge rL.wire_valid) rR.wire_valid).cb fwd.gates)
    (hD : vDef R instSize s n mA mB M hs h8s k hkg = .imp (childMux R instSize s n mA mB M hs h8s false k hkg) (childMux R instSize s n mA mB M hs h8s true k hkg))
    (hEqL : muxList ((List.finRange k).map fun j => (vWFC0 R instSize s n mA mB M (mL j), vF (vNtot R instSize s n mA mB M) (totalNodes R instSize s)
        j.val)) = (childMux R instSize s n mA mB M hs h8s) false k hkg)
    (hEqR : muxList ((List.finRange k).map fun j => (vWFC0 R instSize s n mA mB M (mR j), vF (vNtot R instSize s n mA mB M) (totalNodes R instSize s)
        j.val)) = (childMux R instSize s n mA mB M hs h8s) true k hkg) :
    Step b2 (7000 * k + 4000)
      (fregeIff (vWFC0 R instSize s n mA mB M
        (let rL := cbMuxFold mL hmL st.ws st.ws_len (List.finRange k) st.cb st.ws_valid
         let rR := cbMuxFold mR hmR st.ws st.ws_len (List.finRange k) rL.cb
           (fun w hw => InterpWire.valid_mono rL.len_ge (st.ws_valid w hw))
         cbImp rR.cb rL.wire rR.wire (InterpWire.valid_mono rR.len_ge rL.wire_valid) rR.wire_valid).wire)
        (vF (vNtot R instSize s n mA mB M) (totalNodes R instSize s) k)) := by
  let _G := totalNodes R instSize s; let _Ntot := vNtot R instSize s n mA mB M
  let rL := cbMuxFold mL hmL st.ws st.ws_len (List.finRange k) st.cb st.ws_valid
  let rR := cbMuxFold mR hmR st.ws st.ws_len (List.finRange k) rL.cb
    (fun w hw => InterpWire.valid_mono rL.len_ge (st.ws_valid w hw))
  let rI := cbImp rR.cb rL.wire rR.wire (InterpWire.valid_mono rR.len_ge rL.wire_valid) rR.wire_valid
  have hPR : CBPrefix rR.cb fwd.gates := CBPrefix.of_res rI hPI
  have hPL : CBPrefix rL.cb fwd.gates := CBPrefix.of_out rR hPR
  obtain ⟨b3, e3, l3, hL⟩ := cbInv_muxFold mL hmL st.ws st.ws_len
    (fun j => vF _Ntot _G j.val) (List.finRange k) st.cb st.ws_valid b2 hInv2 hPL (fun j => hPrev j.val j.isLt)
  obtain ⟨b4, e4, l4, hR⟩ := cbInv_muxFold mR hmR st.ws st.ws_len
    (fun j => vF _Ntot _G j.val) (List.finRange k) rL.cb
    (fun w hw => InterpWire.valid_mono rL.len_ge (st.ws_valid w hw)) b3
    (hInv2.mono e3) hPR (fun j => (hPrev j.val j.isLt).mono e3)
  obtain ⟨b4a, e4a, l4a, hI⟩ := cbInv_imp (hInv2.mono (e3.trans e4)) rR.cb rL.wire rR.wire
    (InterpWire.valid_mono rR.len_ge rL.wire_valid) rR.wire_valid hPI
  obtain ⟨b5, e5, l5, hIC⟩ := dIffCongrImp b4a ((hL.mono e4).mono e4a) (hR.mono e4a)
  obtain ⟨b6, e6, l6, hWT⟩ := dIffTrans b5 (hI.mono e5) hIC
  obtain ⟨b7, e7, l7, hExt⟩ := dExtIff_vDef R instSize s n mA mB M hs h8s b6 k hkg hD
  obtain ⟨b8, e8, l8, hExtS⟩ := dIffSymm b7 hExt
  rw [hEqL, hEqR] at hWT
  obtain ⟨b9, e9, l9, hd⟩ := dIffTrans b8 ((hWT.mono e7).mono e8) hExtS
  simp only [List.length_finRange] at l3 l4
  exact ⟨b9, (e3.trans (e4.trans (e4a.trans (e5.trans (e6.trans (e7.trans (e8.trans e9))))))),
    Nat.le_trans (add_step_le (add_step_le (add_step_le (add_step_le (add_step_le (add_step_le (add_step_le l3 l4) l4a) l5) l6) l7) l8) l9)
        (Nat.add_le_add_left (by omega) _), hd⟩
private theorem derives_vRNode_fwdLoop
    (b1 : EFBuilder hyps (vExtDefs R instSize s n mA mB M hs h8s))
    (hInvFwd : CBInv (fwdRefl R instSize s n mA mB hs h8s).gates (vWFC0 R instSize s n mA mB M) b1)
    (hV0 : Derives b1 (fregeIff (vF (vNtot R instSize s n mA mB M) (totalNodes R instSize s) 0) .falsum))
    (hV1 : Derives b1 (fregeIff (vF (vNtot R instSize s n mA mB M) (totalNodes R instSize s) 1) fregeTop)) :
    let fwd := fwdRefl R instSize s n mA mB hs h8s
    ∀ (k : Nat) (hk : k ≤ yBase instSize s) (b : EFBuilder hyps (vExtDefs R instSize s n mA mB M hs h8s)),
      Extends b1 b → CBPrefix ((buildFwdNodes R instSize s n mA mB hs h8s) k hk).cb fwd.gates →
      ∃ b', Extends b b' ∧ b'.lines.length ≤ b.lines.length + (7000 * k * k + 4000 * k) ∧
        ∀ (j : Nat) (hj : j < k),
          Derives b' (fregeIff (vWFC0 R instSize s n mA mB M (((buildFwdNodes R instSize s n mA mB hs h8s) k hk).ws[j]'
            (by rw [((buildFwdNodes R instSize s n mA mB hs h8s) k hk).ws_len]; exact hj)))
            (vF (vNtot R instSize s n mA mB M) (totalNodes R instSize s) j)) := by
  let _G := totalNodes R instSize s; let _W := witLenB R instSize s; let _N0 := vN0 R instSize s n mA mB
  let _Ntot := vNtot R instSize s n mA mB M; let _wF0 := vWFC0 R instSize s n mA mB M
  let _vf := vF _Ntot _G
  intro fwd k
  induction k with
  | zero => intro _ b _ _; exact ⟨b, Extends.refl b, Nat.le_refl _, fun _ h => by cases h⟩
  | succ k ih =>
      intro hk b hb1 hPref
      have hkg : k < _G := by
        dsimp only [_G, totalNodes, pfBase, rBase, yNegBase, uNegBase]; omega
      set st := buildFwdNodes R instSize s n mA mB hs h8s k (Nat.le_of_lt hk)
      have hPreSt : CBPrefix st.cb fwd.gates := by
        dsimp only [buildFwdNodes] at hPref
        split_ifs at hPref
        all_goals first | exact hPref | exact CBPrefix.of_res _ hPref |
          exact CBPrefix.of_out _ (CBPrefix.of_out _ (CBPrefix.of_res _ hPref))
      obtain ⟨b2, e2, l2, hPrev⟩ := ih (Nat.le_of_lt hk) b hb1 hPreSt
      have hInv2 : CBInv fwd.gates _wF0 b2 := hInvFwd.mono (hb1.trans e2)
      have hStepK : Step b2 (7000 * k + 4000)
          (fregeIff (_wF0 ((buildFwdNodes R instSize s n mA mB hs h8s (k + 1) hk).ws[k]'
            (by rw [(buildFwdNodes R instSize s n mA mB hs h8s (k + 1) hk).ws_len]; exact Nat.lt_succ_self k)))
            (_vf k)) := by
        have hStepDef : ∀ (wNew : InterpWire _N0),
            (buildFwdNodes R instSize s n mA mB hs h8s (k + 1) hk).ws[k]'
              (by rw [(buildFwdNodes R instSize s n mA mB hs h8s (k + 1) hk).ws_len]; exact Nat.lt_succ_self k) = wNew →
            Step b2 (7000 * k + 4000) (fregeIff (_wF0 wNew) (_vf k)) →
            Step b2 (7000 * k + 4000)
              (fregeIff (_wF0 ((buildFwdNodes R instSize s n mA mB hs h8s (k + 1) hk).ws[k]'
                (by rw [(buildFwdNodes R instSize s n mA mB hs h8s (k + 1) hk).ws_len]; exact Nat.lt_succ_self k)))
                (_vf k)) := fun wNew heq hs' => by rw [heq]; exact hs'
        by_cases h0 : k = 0
        · subst h0; refine hStepDef (.const false) (by simp [buildFwdNodes]) ?_
          obtain ⟨b3, e3, l3, hs'⟩ := dIffSymm b2 (hV0.mono (hb1.trans e2))
          exact ⟨b3, e3, by clear * - l3; omega, hs'⟩
        · by_cases h1 : k = 1
          · subst h1
            let w0 := st.ws[0]'(by rw [st.ws_len]; omega)
            let r := cbImp st.cb w0 w0 (st.ws_valid _ (List.getElem_mem _)) (st.ws_valid _ (List.getElem_mem _))
            refine hStepDef r.wire (by
              have hws : (buildFwdNodes R instSize s n mA mB hs h8s (1 + 1) hk).ws = st.ws ++ [r.wire] := by
                dsimp only [buildFwdNodes]; simp only [h0, ↓reduceDIte]; rfl
              simp only [hws, List.getElem_append_right (by rw [st.ws_len]), st.ws_len, Nat.sub_self, List.getElem_cons_zero]) ?_
            have hPr : CBPrefix r.cb fwd.gates := by simpa only [buildFwdNodes, h0, ↓reduceDIte, st, w0, r] using hPref
            obtain ⟨b3, e3, l3, hI⟩ := cbInv_imp hInv2 st.cb w0 w0 (st.ws_valid _ (List.getElem_mem _)) (st.ws_valid _ (List.getElem_mem _)) hPr
            obtain ⟨b4, e4, l4, h0F⟩ := dIffTrans b3 ((hPrev 0 (by omega)).mono e3) ((hV0.mono (hb1.trans e2)).mono e3)
            obtain ⟨b5, e5, l5, hIC⟩ := dIffCongrImp b4 h0F h0F
            obtain ⟨b6, e6, l6, hWT⟩ := dIffTrans b5 ((hI.mono e4).mono e5) hIC
            obtain ⟨b7, e7, l7, hV1s⟩ := dIffSymm b6 ((((hV1.mono (hb1.trans e2)).mono e3).mono e4).mono (e5.trans e6))
            obtain ⟨b8, e8, l8, hd⟩ := dIffTrans b7 (hWT.mono e7) hV1s
            exact ⟨b8, (e3.trans (e4.trans (e5.trans (e6.trans (e7.trans e8))))),
              Nat.le_trans (add_step_le (add_step_le (add_step_le (add_step_le (add_step_le l3 l4) l5) l6) l7) l8) (Nat.add_le_add_left (by omega) _), hd⟩
          · by_cases h2 : k < 2 + s
            · let xw : InterpWire _N0 :=
                .lit (splitVarX (s + mA) (_W + mB) n ⟨k - 2, by omega⟩) true
              refine hStepDef xw (by
                have hws : (buildFwdNodes R instSize s n mA mB hs h8s (k + 1) hk).ws = st.ws ++ [xw] := by
                  dsimp only [buildFwdNodes]
                  rw [dite_eq_right_of_eq_false (eq_false h0), dite_eq_right_of_eq_false (eq_false h1),
                    dite_eq_left_of_eq_true (eq_true h2)]
                simp only [hws, List.getElem_append_right (by rw [st.ws_len]), st.ws_len, Nat.sub_self, List.getElem_cons_zero]) ?_
              obtain ⟨b3, e3, l3, hE⟩ := dExtIff_vDef R instSize s n mA mB M hs h8s b2 k hkg (by
                simp only [vDef, nodeKind, aGateBase, h0, h1, h2, ↓reduceIte, ↓reduceDIte]; rfl)
              obtain ⟨b4, e4, l4, hd⟩ := dIffSymm b3 hE
              exact ⟨b4, e3.trans e4, Nat.le_trans (add_step_le l3 l4) (Nat.add_le_add_left (by omega) _), hd⟩
            · by_cases h3 : k < 2 + 2 * s
              · let i := k - (2 + s); have hi : i < s := by omega
                let mZ (isR : Bool) : Fin k → InterpWire _N0 := fun j =>
                  .lit (splitVarZ (s + mA) (_W + mB) n
                    ⟨zChildBit s i j.val isR, zChildBit_lt hs h8s hi (Nat.lt_trans j.isLt h3) isR⟩) true
                let rL := cbMuxFold (mZ false) (fun _ => rfl) st.ws st.ws_len (List.finRange k) st.cb st.ws_valid
                let rR := cbMuxFold (mZ true) (fun _ => rfl) st.ws st.ws_len (List.finRange k) rL.cb
                  (fun w hw => InterpWire.valid_mono rL.len_ge (st.ws_valid w hw))
                let rI := cbImp rR.cb rL.wire rR.wire (InterpWire.valid_mono rR.len_ge rL.wire_valid) rR.wire_valid
                refine hStepDef rI.wire (by
                  have hws : (buildFwdNodes R instSize s n mA mB hs h8s (k + 1) hk).ws = st.ws ++ [rI.wire] := by
                    dsimp only [buildFwdNodes]
                    rw [dite_eq_right_of_eq_false (eq_false h0), dite_eq_right_of_eq_false (eq_false h1),
                      dite_eq_right_of_eq_false (eq_false h2), dite_eq_left_of_eq_true (eq_true h3)]
                  simp only [hws, List.getElem_append_right (by rw [st.ws_len]), st.ws_len, Nat.sub_self, List.getElem_cons_zero]) ?_
                have hPI : CBPrefix rI.cb fwd.gates := by
                  simpa only [buildFwdNodes, h0, h1, h2, h3, ↓reduceDIte, st, i, mZ, rL, rR, rI] using hPref
                have hnk := nodeKind_aGate_at R instSize s k h0 h1 h2 h3
                have hSideEq : ∀ (isR : Bool),
                    muxList ((List.finRange k).map fun j => (_wF0 (mZ isR j), _vf j.val)) = childMux R instSize s n mA mB M hs h8s isR k hkg := fun isR => by
                  dsimp only [childMux]; congr 1; refine List.map_congr_left fun j _ => ?_
                  congr 1; dsimp only [childMaskWire]; rw [hnk]; dsimp only
                  rw [dite_eq_left_of_eq_true (eq_true ⟨hi, j.isLt, Nat.lt_trans j.isLt h3⟩)]
                  dsimp only [vWFC0, wFC, castAddWire, mZ, wFB, wireToTermB, termToForm, i]
                  have h2' : ¬ (_W + zChildBit s (k - (2 + s)) j.val isR < _W) := by omega
                  rw [dite_eq_right_of_eq_false (eq_false h2')]; simp only [Nat.add_sub_cancel_left]; rfl
                exact derives_vRNode_fwdMuxStep fwd k hkg st (mZ false) (mZ true)
                  (fun _ => rfl) (fun _ => rfl) b2 hInv2 hPrev hPI (by dsimp only [vDef]; rw [hnk])
                  (hSideEq false) (hSideEq true)
              · let wIdx := k - fwdBase s
                have hwIdx : wIdx < (4 * s + 2 * instSize) + dagBudgetConst * (s * s) := by
                  dsimp only [wIdx, yBase, fwdBase] at hk ⊢; omega
                let mW (isR : Bool) : Fin k → InterpWire _N0 := fun j =>
                  .lit (splitVarY (s + mA) (_W + mB) n
                    ⟨witChildBit _G wIdx j.val isR,
                     Nat.lt_of_lt_of_le (witChildBit_lt R instSize s wIdx j.val isR hwIdx (by omega)) (Nat.le_add_right _ mB)⟩) true
                let rL := cbMuxFold (mW false) (fun _ => rfl) st.ws st.ws_len (List.finRange k) st.cb st.ws_valid
                let rR := cbMuxFold (mW true) (fun _ => rfl) st.ws st.ws_len (List.finRange k) rL.cb
                  (fun w hw => InterpWire.valid_mono rL.len_ge (st.ws_valid w hw))
                let rI := cbImp rR.cb rL.wire rR.wire (InterpWire.valid_mono rR.len_ge rL.wire_valid) rR.wire_valid
                refine hStepDef rI.wire (by
                  have hws : (buildFwdNodes R instSize s n mA mB hs h8s (k + 1) hk).ws = st.ws ++ [rI.wire] := by
                    dsimp only [buildFwdNodes]
                    rw [dite_eq_right_of_eq_false (eq_false h0), dite_eq_right_of_eq_false (eq_false h1),
                      dite_eq_right_of_eq_false (eq_false h2), dite_eq_right_of_eq_false (eq_false h3)]
                  simp only [hws, List.getElem_append_right (by rw [st.ws_len]), st.ws_len, Nat.sub_self, List.getElem_cons_zero]) ?_
                have hPI : CBPrefix rI.cb fwd.gates := by
                  simpa only [buildFwdNodes, h0, h1, h2, h3, ↓reduceDIte, st, wIdx, mW, rL, rR, rI] using hPref
                have hnk := nodeKind_wit_at R instSize s k h0 h1 h2 h3 (Nat.lt_of_succ_le hk)
                have hSideEq : ∀ (isR : Bool),
                    muxList ((List.finRange k).map fun j => (_wF0 (mW isR j), _vf j.val)) = childMux R instSize s n mA mB M hs h8s isR k hkg := fun isR => by
                  dsimp only [childMux]; congr 1; refine List.map_congr_left fun j _ => ?_
                  congr 1; dsimp only [childMaskWire]; rw [hnk]; dsimp only
                  rw [dite_eq_left_of_eq_true (eq_true ⟨hwIdx, j.isLt⟩)]
                  dsimp only [vWFC0, wFC, castAddWire, mW, wFB, wireToTermB, termToForm]
                  rw [dite_eq_left_of_eq_true (eq_true (witChildBit_lt R instSize s wIdx j.val isR hwIdx (by omega)))]; rfl
                exact derives_vRNode_fwdMuxStep fwd k hkg st (mW false) (mW true)
                  (fun _ => rfl) (fun _ => rfl) b2 hInv2 hPrev hPI (by dsimp only [vDef]; rw [hnk])
                  (hSideEq false) (hSideEq true)
      obtain ⟨b3, e3, l3, hK⟩ := hStepK
      have hSq : 7000 * (k + 1) * (k + 1) + 4000 * (k + 1) = (7000 * k * k + 4000 * k) + 14000 * k + 11000 := by
        simp only [Nat.mul_add, Nat.add_mul]; omega
      refine ⟨b3, e2.trans e3, Nat.le_trans (add_step_le l2 l3) (Nat.add_le_add_left (by omega) _), fun j hj => ?_⟩
      by_cases hjk : j < k
      · have hGet : (buildFwdNodes R instSize s n mA mB hs h8s (k + 1) hk).ws[j]'(by rw [(buildFwdNodes R instSize s n mA mB hs h8s (k + 1) hk).ws_len]; exact hj) =
            st.ws[j]'(by rw [st.ws_len]; exact hjk) := by
          dsimp only [buildFwdNodes]; split_ifs <;> exact List.getElem_append_left (by rw [st.ws_len]; exact hjk)
        rw [hGet]; exact (hPrev j hjk).mono e3
      · have hjeq : j = k := by omega
        subst hjeq; exact hK
end RNodeHelpers

/-- Anchor `R`: derives `vF (rNodeIdx R instSize s)` from `CBInv C.gates` and the `R`-verifier output
hypothesis `verOut` in `O(G^2)` steps. -/
private theorem derives_vRNode (R : CircuitTFNP) (instSize s n mA mB outLen : Nat)
    (hs : 0 < s) (h8s : 8 * (s * s) ≤ n)
    (fwd : MultiCircuit (vN0 R instSize s n mA mB) instSize)
    (hfwdEq : fwd = fwdRefl R instSize s n mA mB hs h8s)
    (bwd : MultiCircuit (vN0 R instSize s n mA mB + R.outLen instSize) outLen)
    (hbwdEq : bwd = constTrueMultiCircuit (vN0 R instSize s n mA mB + R.outLen instSize) outLen)
    {hyps : List (FregeFormula (vN0 R instSize s n mA mB + R.outLen instSize +
      (efTFNPCombined R instSize fwd bwd).gates.length))}
    (b0 : EFBuilder hyps (vExtDefs R instSize s n mA mB (efTFNPCombined R instSize fwd bwd).gates.length hs h8s))
    (hInvC : CBInv (efTFNPCombined R instSize fwd bwd).gates
      (wFC (N0 := vN0 R instSize s n mA mB) (w := R.outLen instSize)
        (M := (efTFNPCombined R instSize fwd bwd).gates.length) (E := totalNodes R instSize s)) b0)
    (hVerOut : Derives b0 (wFC (N0 := vN0 R instSize s n mA mB)
      (w := R.outLen instSize) (M := (efTFNPCombined R instSize fwd bwd).gates.length)
      (E := totalNodes R instSize s) ((efTFNPCombined R instSize fwd bwd).outputs.getD 0 (.const false)))) :
    let Ntot := vNtot R instSize s n mA mB (efTFNPCombined R instSize fwd bwd).gates.length
    let G := totalNodes R instSize s
    Step b0 (15000 * G * G + 20000 * G + 5000) (vF Ntot G (rNodeIdx R instSize s)) := by
  subst hfwdEq; subst hbwdEq
  let N0 := vN0 R instSize s n mA mB; let W_R := R.outLen instSize
  let fwd := fwdRefl R instSize s n mA mB hs h8s; let bwd := constTrueMultiCircuit (N0 + W_R) outLen
  let C := efTFNPCombined R instSize fwd bwd; let M := C.gates.length; let Ntot := vNtot R instSize s n mA mB M
  let G := totalNodes R instSize s
  let _vf := vF Ntot G
  let rwN := rWireNode R instSize s
  let wC : InterpWire (N0 + W_R) → FregeFormula (Ntot + G) := wFC (N0 := N0) (w := W_R) (M := M) (E := G)
  let wF0 : InterpWire N0 → FregeFormula (Ntot + G) := vWFC0 R instSize s n mA mB M
  let inWires : Fin (instSize + W_R) → InterpWire (N0 + W_R) := fun v =>
    if h : v.val < instSize then
      (castAddMulti W_R fwd).outputs.get ⟨v.val, by rw [(castAddMulti W_R fwd).outputs_len]; exact h⟩
    else .lit ⟨N0 + (v.val - instSize), by omega⟩ true
  have hCGatesEq : C.gates =
      (castAddMulti W_R fwd).gates ++
      ((List.finRange (instSize + W_R)).map (fun i => InterpGate.not (inWires i))) ++
      ((R.verifier instSize).gates.map (substGate (castAddMulti W_R fwd).gates.length inWires)) := by
    dsimp only [C, efTFNPCombined, pairMultiCircuit, interpToMulti, composeSplitCircuit,
      substMultiCircuit, bwd, constTrueMultiCircuit]
    simp only [List.map_nil, List.append_nil]; rfl
  have hFwdLenEq : (castAddMulti W_R fwd).gates.length = fwd.gates.length := by simp [castAddMulti]
  have hInvFwd : CBInv fwd.gates wF0 b0 := by
    refine ⟨hInvC.constTrue, hInvC.constFalse, fun k hk => ?_⟩
    have hCkLt : k < C.gates.length := by rw [hCGatesEq]; simp [hFwdLenEq]; omega
    have hCG : C.gates[k]'hCkLt = castAddGate W_R (fwd.gates[k]'hk) := by
      have h1 : k < ((castAddMulti W_R fwd).gates ++
          (List.finRange (instSize + W_R)).map (fun i => InterpGate.not (inWires i))).length := by
        rw [List.length_append, hFwdLenEq]; omega
      have h2 : k < (castAddMulti W_R fwd).gates.length := by rw [hFwdLenEq]; exact hk
      have hEq : C.gates[k]? = some (castAddGate W_R (fwd.gates[k]'hk)) := by
        rw [hCGatesEq, List.getElem?_append_left h1, List.getElem?_append_left h2]
        dsimp only [castAddMulti]
        rw [List.getElem?_map, List.getElem?_eq_getElem hk]; rfl
      rw [List.getElem?_eq_getElem hCkLt] at hEq
      exact Option.some.inj hEq
    have hg := hInvC.gate_eq k hCkLt
    rw [hCG] at hg
    cases hgk : fwd.gates[k]'hk with
    | not u => rw [hgk] at hg; exact hg
    | and l r => rw [hgk] at hg; exact hg
    | or l r => rw [hgk] at hg; exact hg
  obtain ⟨b1, e1, l1, hV0, hV1⟩ := derives_vBotTop R instSize s n mA mB M hs h8s b0
  -- Step 1: Invert `buildFwdNodes` up to `yBase instSize s`.
  obtain ⟨b2, e2, l2, hFwdAll⟩ := derives_vRNode_fwdLoop b1
    (hInvFwd.mono e1) hV0 hV1 (yBase instSize s) (Nat.le_refl _) b1 (Extends.refl b1)
    ⟨Nat.le_refl _, fun _ hi => List.getElem?_eq_getElem hi⟩
  -- Step 2: `inWires` and `negGates` equivalences for all `i < instSize + W_R`.
  have hInLoop : ∀ (k : Nat) (hk : k ≤ instSize + W_R)
      (b : EFBuilder hyps (vExtDefs R instSize s n mA mB M hs h8s)),
      Extends b2 b →
      ∃ b', Extends b b' ∧ b'.lines.length ≤ b.lines.length + 2500 * k ∧
        ∀ (i : Nat) (hi : i < k),
          let v : Fin (instSize + W_R) := ⟨i, Nat.lt_of_lt_of_le hi hk⟩
          Derives b' (fregeIff (wC (inWires v)) (_vf (rwN (.lit v true)))) ∧
          Derives b' (fregeIff (wC (.gate (fwd.gates.length + i))) (_vf (rwN (.lit v false)))) := by
    intro k; induction k with
    | zero => intro _ b _; exact ⟨b, Extends.refl b, Nat.le_refl _, fun _ h => by cases h⟩
    | succ k ih =>
        intro hk b hb2
        obtain ⟨b3, e3, l3, hPrev⟩ := ih (Nat.le_of_lt hk) b hb2
        let v : Fin (instSize + W_R) := ⟨k, hk⟩
        have hPos : Step b3 300
            (fregeIff (wC (inWires v)) (_vf (rwN (.lit v true)))) := by
          by_cases hvi : k < instSize
          · have hInEq : inWires v = castAddWire W_R (fwd.outputs[k]'(by rw [fwd.outputs_len]; exact hvi)) := by
              dsimp only [inWires, v]; rw [dite_eq_left_of_eq_true (eq_true hvi)]; simp [castAddMulti]
            let stF := buildFwdNodes R instSize s n mA mB hs h8s (yBase instSize s) (Nat.le_refl _)
            have hOutEq : fwd.outputs[k]'(by rw [fwd.outputs_len]; exact hvi) =
                stF.ws[uNode instSize s k]'(by
                  rw [stF.ws_len]; dsimp only [uNode, yBase]; omega) := by
              have hEq : fwd.outputs[k]? = some (stF.ws[uNode instSize s k]'(by
                  rw [stF.ws_len]; dsimp only [uNode, yBase]; omega)) := by
                dsimp only [fwd, fwdRefl, stF]
                rw [List.getElem?_map, List.getElem?_eq_getElem (by simp; exact hvi), Option.map_some,
                  List.getElem_finRange, List.getD_eq_getElem?_getD,
                  List.getElem?_eq_getElem (by
                    rw [(buildFwdNodes R instSize s n mA mB hs h8s (yBase instSize s) (Nat.le_refl _)).ws_len]
                    dsimp only [uNode, yBase]; omega), Option.getD_some]
                rfl
              rw [List.getElem?_eq_getElem (by rw [fwd.outputs_len]; exact hvi)] at hEq
              exact Option.some.inj hEq
            have hrw : rwN (.lit v true) = uNode instSize s k := by
              dsimp only [rwN, rWireNode, v]; simp [hvi]
            rw [hInEq, hOutEq, hrw]
            exact ⟨b3, Extends.refl b3, Nat.le_add_right _ _,
              (hFwdAll (uNode instSize s k) (by dsimp only [uNode, yBase]; omega)).mono (hb2.trans e3)⟩
          · have hrw : rwN (.lit v true) = yNode instSize s (k - instSize) := by
              dsimp only [rwN, rWireNode, v]; simp [hvi]
            have hInEq : inWires v = .lit ⟨N0 + (k - instSize), by omega⟩ true := by
              dsimp only [inWires, v]; rw [dite_eq_right_of_eq_false (eq_false hvi)]
            let yn := yNode instSize s (k - instSize)
            have hynG : yn < G := by
              dsimp only [yn, G, yNode, totalNodes, pfBase, rBase,
                yNegBase, uNegBase]; omega
            have hD : vDef R instSize s n mA mB M hs h8s yn hynG = wC (.lit ⟨N0 + (k - instSize), by omega⟩ true) := by
              have hnk := nodeKind_yNode_at R instSize s (k - instSize) (by dsimp only [W_R] at hk; omega)
              dsimp only [vDef]; rw [hnk]; dsimp only
              have h1 : ¬ (yn = 0) := by dsimp only [yn, yNode, yBase, fwdBase]; omega
              have h2 : ¬ (yn < aGateBase s) := by dsimp only [yn, yNode, yBase, fwdBase, aGateBase]; omega
              have h3 : yBase instSize s ≤ yn ∧ yn < uNegBase R instSize s := by
                dsimp only [yn, yNode, uNegBase]; omega
              simp only [h1, h2, h3, ↓reduceDIte]
              have hsub : yn - yBase instSize s = k - instSize := by dsimp only [yn, yNode]; omega
              simp only [hsub]; rfl
            obtain ⟨b4, e4, l4, hE⟩ := dExtIff_vDef R instSize s n mA mB M hs h8s b3 yn hynG hD
            obtain ⟨b5, e5, l5, hd⟩ := dIffSymm b4 hE
            rw [hInEq, hrw]
            exact ⟨b5, e4.trans e5, Nat.le_trans (add_step_le l4 l5) (Nat.add_le_add_left (by omega) _), hd⟩
        obtain ⟨b4, e4, l4, hPosD⟩ := hPos
        -- Negation gate `C.gates[fwd.gates.length + k] = .not (inWires v)`.
        let negL := (List.finRange (instSize + W_R)).map (fun i => InterpGate.not (inWires i))
        have hNegLt : fwd.gates.length + k < C.gates.length := by rw [hCGatesEq]; simp [hFwdLenEq]; omega
        have hNegG : C.gates[fwd.gates.length + k]'hNegLt = .not (inWires v) := by
          have h1 : fwd.gates.length + k < ((castAddMulti W_R fwd).gates ++ negL).length := by
            rw [List.length_append, hFwdLenEq]; simp [negL]; omega
          have hEq : C.gates[fwd.gates.length + k]? = negL[k]? := by
            rw [hCGatesEq, List.getElem?_append_left h1, List.getElem?_append_right (by rw [hFwdLenEq]; omega)]; simp [hFwdLenEq]
          rw [List.getElem?_eq_getElem hNegLt, List.getElem?_eq_getElem (by simp [negL]; exact hk)] at hEq
          have hget : negL[k]'(by simp [negL]; exact hk) = .not (inWires v) := by dsimp only [negL]; simp [v]
          rw [hget] at hEq; exact Option.some.inj hEq
        have hCGate := (hInvC.gate_eq (fwd.gates.length + k) hNegLt).mono (e1.trans (e2.trans (hb2.trans (e3.trans e4))))
        rw [hNegG] at hCGate
        let negNode := rwN (.lit v false)
        have hNegNodeG : negNode < G := by
          dsimp only [W_R] at hk; dsimp only [negNode, rwN, rWireNode, v]
          simp only [Bool.false_eq_true, ↓reduceIte]
          split_ifs <;> (dsimp only [G, uNegNode, yNegNode, totalNodes, pfBase, rBase, yNegBase, uNegBase]; omega)
        have hDN : vDef R instSize s n mA mB M hs h8s negNode hNegNodeG =
            .imp (_vf (rwN (.lit v true))) (_vf 0) := by
          dsimp only [W_R] at hk; dsimp only [vDef, negNode, rwN, rWireNode, v]
          by_cases hvi : k < instSize
          · simp only [hvi, ↓reduceIte, Bool.false_eq_true, nodeKind_uNegNode_at R instSize s k hvi]; rfl
          · simp only [hvi, ↓reduceIte, Bool.false_eq_true, nodeKind_yNegNode_at R instSize s (k - instSize) (by omega)]; rfl
        obtain ⟨b5, e5, l5, hExtN⟩ := dExtIff_vDef R instSize s n mA mB M hs h8s b4 negNode hNegNodeG hDN
        obtain ⟨b6, e6, l6, hNotC⟩ := dIffCongrNot b5 (hPosD.mono e5)
        obtain ⟨b7, e7, l7, hGNot⟩ := dIffTrans b6 ((hCGate.mono e5).mono e6) hNotC
        obtain ⟨b8, e8, l8, hV0s⟩ := dIffSymm b7 ((hV0.mono (e2.trans (hb2.trans e3))).mono (e4.trans (e5.trans (e6.trans e7))))
        obtain ⟨b9, e9, l9, hRRefl⟩ := dIffRefl b8 (_vf (rwN (.lit v true)))
        obtain ⟨b10, e10, l10, hImp0⟩ := dIffCongrImp b9 hRRefl (hV0s.mono e9)
        obtain ⟨b11, e11, l11, hExtNs⟩ := dIffSymm b10 (hExtN.mono (e6.trans (e7.trans (e8.trans (e9.trans e10)))))
        obtain ⟨b12, e12, l12, hG2⟩ := dIffTrans b11 (hGNot.mono (e8.trans (e9.trans (e10.trans e11)))) (hImp0.mono e11)
        obtain ⟨b13, e13, l13, hNegD⟩ := dIffTrans b12 hG2 (hExtNs.mono e12)
        let e413 := e4.trans (e5.trans (e6.trans (e7.trans (e8.trans (e9.trans (e10.trans (e11.trans (e12.trans e13))))))))
        have hlen : b13.lines.length ≤ b.lines.length + 2500 * (k + 1) :=
          Nat.le_trans (add_step_le (add_step_le (add_step_le (add_step_le (add_step_le (add_step_le (add_step_le (add_step_le (add_step_le (add_step_le l3 l4)
            l5) l6) l7) l8) l9) l10) l11) l12) l13) (Nat.add_le_add_left (by simp only [Nat.mul_add]; omega) _)
        refine ⟨b13, e3.trans e413, hlen, fun i hi => ?_⟩
        by_cases hik : i < k
        · have hp := hPrev i hik; exact ⟨hp.1.mono e413, hp.2.mono e413⟩
        · have hieq : i = k := by omega
          subst hieq; exact ⟨hPosD.mono (e5.trans (e6.trans (e7.trans (e8.trans (e9.trans (e10.trans (e11.trans (e12.trans e13)))))))), hNegD⟩
  obtain ⟨b3, e3, l3, hInAll⟩ := hInLoop (instSize + W_R) (Nat.le_refl _) b2 (Extends.refl b2)
  -- Helper: from gate equivalences `< q`, deduce wire equivalence for any wire valid at `q`.
  have hWireStep : ∀ (q : Nat) (b : EFBuilder hyps (vExtDefs R instSize s n mA mB M hs h8s)),
      Extends b3 b →
      (∀ r (hr : r < q), Derives b (fregeIff (wC (.gate (fwd.gates.length + (instSize + W_R) + r)))
        (_vf (rGateOut R instSize s r)))) →
      ∀ (u : InterpWire (instSize + W_R)), u.valid q = true →
      Step b 200 (fregeIff (wC (substWire fwd.gates.length inWires u)) (_vf (rwN u))) := fun q b hb3 hGates u hu => by
    rcases u with (_ | _) | ⟨v, (_ | _)⟩ | r
    · obtain ⟨b', e', l', hs'⟩ := dIffSymm b ((hV0.mono (e2.trans e3)).mono hb3)
      exact ⟨b', e', by clear * - l'; omega, hs'⟩
    · obtain ⟨b', e', l', hs'⟩ := dIffSymm b ((hV1.mono (e2.trans e3)).mono hb3)
      exact ⟨b', e', by clear * - l'; omega, hs'⟩
    · exact ⟨b, Extends.refl b, Nat.le_add_right _ _, (hInAll v.val v.isLt).2.mono hb3⟩
    · exact ⟨b, Extends.refl b, Nat.le_add_right _ _, (hInAll v.val v.isLt).1.mono hb3⟩
    · exact ⟨b, Extends.refl b, Nat.le_add_right _ _, hGates r (of_decide_eq_true hu)⟩
  -- Step 3: Invert `(R.verifier instSize).gates` one 3-node gadget at a time.
  have hRWF := R.verifier_wf instSize; let RV := (R.verifier instSize).gates.length; let n0 := fwd.gates.length + (instSize + W_R)
  have hRGateLoop : ∀ (q : Nat) (hq : q ≤ RV)
      (b : EFBuilder hyps (vExtDefs R instSize s n mA mB M hs h8s)),
      Extends b3 b →
      ∃ b', Extends b b' ∧ b'.lines.length ≤ b.lines.length + 12000 * q ∧
        ∀ r (hr : r < q), Derives b' (fregeIff (wC (.gate (n0 + r)))
          (_vf (rGateOut R instSize s r))) := by
    intro q; induction q with
    | zero => intro _ b _; exact ⟨b, Extends.refl b, Nat.le_refl _, fun _ h => by cases h⟩
    | succ q ih =>
        intro hq b hb3
        obtain ⟨b4, e4, l4, hPrev⟩ := ih (Nat.le_of_lt hq) b hb3
        have hqLt : q < RV := hq
        have hCGIdxLt : n0 + q < C.gates.length := by
          rw [hCGatesEq]; dsimp only [n0]; simp [hFwdLenEq]; omega
        have hCG : C.gates[n0 + q]'hCGIdxLt =
            substGate fwd.gates.length inWires ((R.verifier instSize).gates[q]'hqLt) := by
          let cL := (R.verifier instSize).gates.map (substGate (castAddMulti W_R fwd).gates.length inWires)
          have hPrefLen : ((castAddMulti W_R fwd).gates ++
              (List.finRange (instSize + W_R)).map (fun i => InterpGate.not (inWires i))).length =
              n0 := by
            rw [List.length_append, hFwdLenEq, List.length_map, List.length_finRange]
          have hEq : C.gates[n0 + q]? = cL[q]? := by
            dsimp only [n0]; rw [hCGatesEq, List.getElem?_append_right (by rw [hPrefLen]; omega), hPrefLen, Nat.add_sub_cancel_left]
          rw [List.getElem?_eq_getElem hCGIdxLt, List.getElem?_eq_getElem (by simp [cL]; exact hqLt)] at hEq
          have hget : cL[q]'(by simp [cL]; exact hqLt) =
              substGate fwd.gates.length inWires ((R.verifier instSize).gates[q]'hqLt) := by
            dsimp only [cL]; simp only [List.getElem_map, hFwdLenEq]
          rw [hget] at hEq
          exact Option.some.inj hEq
        have hGateC := (hInvC.gate_eq (n0 + q) hCGIdxLt).mono
          (e1.trans (e2.trans (e3.trans (hb3.trans e4))))
        rw [hCG] at hGateC
        let bIdx := rBase R instSize s + 3 * q
        have hb0G : bIdx < G := by dsimp only [bIdx, G, totalNodes, pfBase]; omega
        have hb1G : bIdx + 1 < G := by dsimp only [bIdx, G, totalNodes, pfBase]; omega
        have hb2G : bIdx + 2 < G := by dsimp only [bIdx, G, totalNodes, pfBase]; omega
        have hExtFixed : ∀ (sub l r : Nat) (hsub : sub < 3) (hbg : bIdx + sub < G)
            (bx : EFBuilder hyps (vExtDefs R instSize s n mA mB M hs h8s)),
            (∀ hq' : q < RV,
              nodeKind R instSize s (bIdx + sub) = .fixed l r) →
            Step bx 50 (fregeIff (_vf (bIdx + sub)) (.imp (_vf l) (_vf r))) :=
          fun sub l r _ hbg bx hnk => dExtIff_vDef R instSize s n mA mB M hs h8s bx (bIdx + sub) hbg
            (by dsimp only [vDef]; rw [hnk hqLt])
        have hV0_4 : Derives b4 (fregeIff (_vf 0) .falsum) := hV0.mono (e2.trans (e3.trans (hb3.trans e4)))
        have hV1_4 : Derives b4 (fregeIff (_vf 1) fregeTop) := hV1.mono (e2.trans (e3.trans (hb3.trans e4)))
        have hStepQ : Step b4 12000 (fregeIff (wC (.gate (n0 + q)))
            (_vf (rGateOut R instSize s q))) := by
          have hgWF := hRWF.2 q hqLt
          cases hgq : (R.verifier instSize).gates[q]'hqLt with
          | not u =>
              rw [hgq] at hgWF hGateC
              have hNK := fun sub hsb h => by have := nodeKind_rBase_at R instSize s q sub h hsb; rw [hgq] at this; exact this
              obtain ⟨b5, e5, l5, hu⟩ := hWireStep q b4 (hb3.trans e4) hPrev u hgWF
              obtain ⟨b6, e6, l6, hNotU⟩ := dIffCongrNot b5 hu
              obtain ⟨b7, e7, l7, hG1⟩ := dIffTrans b6 (hGateC.mono (e5.trans e6)) hNotU
              obtain ⟨b8, e8, l8, hE0⟩ := hExtFixed 0 _ _ (by decide) hb0G b7 (hNK 0 (by decide))
              obtain ⟨b9, e9, l9, hE1⟩ := hExtFixed 1 _ _ (by decide) hb1G b8 (hNK 1 (by decide))
              obtain ⟨b10, e10, l10, hE2⟩ := hExtFixed 2 _ _ (by decide) hb2G b9 (hNK 2 (by decide))
              let e410 := e5.trans (e6.trans (e7.trans (e8.trans (e9.trans e10))))
              obtain ⟨b11, e11, l11, hB0⟩ := dImpFixed0 b10 (hE0.mono (e9.trans e10)) (hV0_4.mono e410)
              -- `vF (bIdx + 1) ↔ vF bIdx` and `vF (bIdx + 2) ↔ vF (bIdx + 1)` via `dTopImpIff`.
              obtain ⟨b12, e12, l12, hB1⟩ := dImpTopStep b11 (hE1.mono (e10.trans e11)) (hV1_4.mono (e410.trans e11))
              obtain ⟨b13, e13, l13, hB2⟩ := dImpTopStep b12 (hE2.mono (e11.trans e12)) (hV1_4.mono (e410.trans (e11.trans e12)))
              obtain ⟨b14, e14, l14, h20⟩ := dIffTrans b13 hB2 (hB1.mono e13)
              obtain ⟨b15, e15, l15, h2N⟩ := dIffTrans b14 h20 (hB0.mono (e12.trans (e13.trans e14)))
              obtain ⟨b16, e16, l16, h2Ns⟩ := dIffSymm b15 h2N
              let e816 := e8.trans (e9.trans (e10.trans (e11.trans (e12.trans (e13.trans (e14.trans (e15.trans e16)))))))
              obtain ⟨b17, e17, l17, hd⟩ := dIffTrans b16 (hG1.mono e816) h2Ns
              exact ⟨b17, (e5.trans (e6.trans (e7.trans (e816.trans e17)))), Nat.le_trans (add_step_le (add_step_le (add_step_le (add_step_le (add_step_le
                (add_step_le l5 l6) l7) l8) l9) l10) (add_step_le (add_step_le (add_step_le (add_step_le (add_step_le (add_step_le l11 l12) l13) l14) l15) l16)
                l17)) (Nat.add_le_add_left (by omega) _), hd⟩
          | and l r =>
              rw [hgq] at hgWF hGateC; simp only [InterpGate.valid, Bool.and_eq_true] at hgWF
              have hNK := fun sub hsb h => by have := nodeKind_rBase_at R instSize s q sub h hsb; rw [hgq] at this; exact this
              obtain ⟨b5, e5, l5, hl⟩ := hWireStep q b4 (hb3.trans e4) hPrev l hgWF.1
              obtain ⟨b6, e6, l6, hr⟩ := hWireStep q b5 (hb3.trans (e4.trans e5)) (fun r' hr' => (hPrev r' hr').mono e5) r hgWF.2
              obtain ⟨b7, e7, l7, hAnd⟩ := dIffCongrAnd b6 (hl.mono e6) hr
              obtain ⟨b8, e8, l8, hG1⟩ := dIffTrans b7 (hGateC.mono (e5.trans (e6.trans e7))) hAnd
              obtain ⟨b9, e9, l9, hE0⟩ := hExtFixed 0 _ _ (by decide) hb0G b8 (hNK 0 (by decide))
              obtain ⟨b10, e10, l10, hE1⟩ := hExtFixed 1 _ _ (by decide) hb1G b9 (hNK 1 (by decide))
              obtain ⟨b11, e11, l11, hE2⟩ := hExtFixed 2 _ _ (by decide) hb2G b10 (hNK 2 (by decide))
              let e411 := e5.trans (e6.trans (e7.trans (e8.trans (e9.trans (e10.trans e11)))))
              obtain ⟨b12, e12, l12, hB0⟩ := dImpFixed0 b11 (hE0.mono (e10.trans e11)) (hV0_4.mono e411)
              obtain ⟨b13, e13, l13, hLR⟩ := dIffRefl b12 (_vf (rwN l))
              obtain ⟨b14, e14, l14, h1C⟩ := dIffCongrImp b13 hLR (hB0.mono e13)
              let e124 := e12.trans (e13.trans e14)
              obtain ⟨b15, e15, l15, hB1⟩ := dIffTrans b14 (hE1.mono (e11.trans e124)) h1C
              let e125 := e124.trans e15
              obtain ⟨b16, e16, l16, h2C⟩ := dIffCongrImp b15 hB1 (hV0_4.mono (e411.trans e125))
              obtain ⟨b17, e17, l17, hB2⟩ := dIffTrans b16 (hE2.mono (e125.trans e16)) h2C
              obtain ⟨b18, e18, l18, hB2s⟩ := dIffSymm b17 hB2
              let e918 := e9.trans (e10.trans (e11.trans (e125.trans (e16.trans (e17.trans e18)))))
              obtain ⟨b19, e19, l19, hd⟩ := dIffTrans b18 (hG1.mono e918) hB2s
              have lA := add_step_le (add_step_le (add_step_le (add_step_le (add_step_le (add_step_le l5 l6) l7) l8) l9) l10) l11
              have lB := add_step_le (add_step_le (add_step_le (add_step_le (add_step_le (add_step_le (add_step_le l12 l13) l14) l15) l16) l17) l18) l19
              exact ⟨b19, e5.trans (e6.trans (e7.trans (e8.trans (e918.trans e19)))), Nat.le_trans (add_step_le lA lB) (Nat.add_le_add_left (by omega) _), hd⟩
          | or l r =>
              rw [hgq] at hgWF hGateC; simp only [InterpGate.valid, Bool.and_eq_true] at hgWF
              have hNK := fun sub hsb h => by have := nodeKind_rBase_at R instSize s q sub h hsb; rw [hgq] at this; exact this
              obtain ⟨b5, e5, l5, hl⟩ := hWireStep q b4 (hb3.trans e4) hPrev l hgWF.1
              obtain ⟨b6, e6, l6, hr⟩ := hWireStep q b5 (hb3.trans (e4.trans e5)) (fun r' hr' => (hPrev r' hr').mono e5) r hgWF.2
              obtain ⟨b7, e7, l7, hOr⟩ := dIffCongrOr b6 (hl.mono e6) hr
              obtain ⟨b8, e8, l8, hG1⟩ := dIffTrans b7 (hGateC.mono (e5.trans (e6.trans e7))) hOr
              obtain ⟨b9, e9, l9, hE0⟩ := hExtFixed 0 _ _ (by decide) hb0G b8 (hNK 0 (by decide))
              obtain ⟨b10, e10, l10, hE1⟩ := hExtFixed 1 _ _ (by decide) hb1G b9 (hNK 1 (by decide))
              obtain ⟨b11, e11, l11, hE2⟩ := hExtFixed 2 _ _ (by decide) hb2G b10 (hNK 2 (by decide))
              let e411 := e5.trans (e6.trans (e7.trans (e8.trans (e9.trans (e10.trans e11)))))
              obtain ⟨b12, e12, l12, hB0⟩ := dImpFixed0 b11 (hE0.mono (e10.trans e11)) (hV0_4.mono e411)
              obtain ⟨b13, e13, l13, hRR⟩ := dIffRefl b12 (_vf (rwN r))
              obtain ⟨b14, e14, l14, h1C⟩ := dIffCongrImp b13 (hB0.mono e13) hRR
              let e124 := e12.trans (e13.trans e14)
              obtain ⟨b15, e15, l15, hB1⟩ := dIffTrans b14 (hE1.mono (e11.trans e124)) h1C
              let e125 := e124.trans e15
              obtain ⟨b16, e16, l16, hB2⟩ := dImpTopStep b15 (hE2.mono e125) (hV1_4.mono (e411.trans e125))
              obtain ⟨b17, e17, l17, h21⟩ := dIffTrans b16 hB2 (hB1.mono e16)
              obtain ⟨b18, e18, l18, hB2s⟩ := dIffSymm b17 h21
              let e918 := e9.trans (e10.trans (e11.trans (e125.trans (e16.trans (e17.trans e18)))))
              obtain ⟨b19, e19, l19, hd⟩ := dIffTrans b18 (hG1.mono e918) hB2s
              have lA := add_step_le (add_step_le (add_step_le (add_step_le (add_step_le (add_step_le l5 l6) l7) l8) l9) l10) l11
              have lB := add_step_le (add_step_le (add_step_le (add_step_le (add_step_le (add_step_le (add_step_le l12 l13) l14) l15) l16) l17) l18) l19
              exact ⟨b19, e5.trans (e6.trans (e7.trans (e8.trans (e918.trans e19)))), Nat.le_trans (add_step_le lA lB) (Nat.add_le_add_left (by omega) _), hd⟩
        obtain ⟨b5, e5, l5, hQ⟩ := hStepQ
        refine ⟨b5, e4.trans e5, Nat.le_trans (add_step_le l4 l5) (Nat.add_le_add_left (by simp only [Nat.mul_add]; omega) _), fun r hr => ?_⟩
        by_cases hrq : r < q
        · exact (hPrev r hrq).mono e5
        · have hreq : r = q := by omega
          subst hreq; exact hQ
  obtain ⟨b4, e4, l4, hRGates⟩ := hRGateLoop RV (Nat.le_refl _) b3 (Extends.refl b3)
  -- Step 4: Match `C.outputs.getD 0` with `rNodeIdx R instSize s` and detach via `hVerOut`.
  have hOutEq : C.outputs.getD 0 (.const false) =
      substWire fwd.gates.length inWires (R.verifier instSize).output := by
    dsimp only [C, efTFNPCombined, pairMultiCircuit, interpToMulti, composeSplitCircuit, substMultiCircuit]
    simp only [List.cons_append, List.getD_eq_getElem?_getD, List.getElem?_cons_zero, Option.getD_some,
      List.map_cons, List.get_eq_getElem, List.getElem_cons_zero]
    dsimp only [W_R] at hFwdLenEq
    rw [hFwdLenEq]; rfl
  obtain ⟨b5, e5, l5, hOutIff⟩ := hWireStep RV b4 e4 hRGates
    (R.verifier instSize).output hRWF.1
  rw [← hOutEq] at hOutIff
  obtain ⟨b6, e6, l6, hImp⟩ := dIffMP b5 hOutIff
  obtain ⟨b7, e7, l7, hd⟩ := dMP b6 ((((hVerOut.mono (e1.trans (e2.trans e3))).mono e4).mono e5).mono e6) hImp
  have hyLeG : yBase instSize s ≤ G := by
    dsimp only [G, totalNodes, pfBase, rBase, yNegBase, uNegBase]; omega
  have hInLeG : instSize + W_R ≤ G := by
    dsimp only [G, W_R, totalNodes, pfBase, rBase, yNegBase, uNegBase]; omega
  have hRLeG : 3 * RV ≤ G := by
    dsimp only [RV, G, totalNodes, pfBase]; omega
  have hBound : 800 + (7000 * yBase instSize s * yBase instSize s + 4000 * yBase instSize s) +
      2500 * (instSize + W_R) + 12000 * RV + 200 + 75 + 1 ≤
      15000 * G * G + 20000 * G + 5000 := by
    have hSq : yBase instSize s * yBase instSize s ≤ G * G := Nat.mul_le_mul hyLeG hyLeG
    have h7 : 7000 * yBase instSize s * yBase instSize s ≤ 15000 * G * G := by
      rw [Nat.mul_assoc, Nat.mul_assoc]; exact Nat.mul_le_mul (by omega) hSq
    omega
  exact ⟨b7, e1.trans (e2.trans (e3.trans (e4.trans (e5.trans (e6.trans e7))))),
    Nat.le_trans (add_step_le (add_step_le (add_step_le (add_step_le (add_step_le (add_step_le l1 l2) l3) l4) l5) l6) l7) (Nat.add_le_add_left hBound _), hd⟩

/-! ### 3.4 `cbIsImp` Reflection, Step-Replay Loop, & `concreteEFTFNPCanonPair_poly_reflection` -/

/-- Widens the step budget of a `Step` derivation. -/
private theorem Step.weaken {n m : Nat} {hyps : List (FregeFormula n)}
    {extDefs : List (FregeFormula (n + m))} {b0 : EFBuilder hyps extDefs}
    {B1 B2 : Nat} {φ : FregeFormula (n + m)} (hB : B1 ≤ B2) (h : Step b0 B1 φ) :
    Step b0 B2 φ := by
  obtain ⟨b1, e1, l1, hd⟩ := h
  exact ⟨b1, e1, Nat.le_trans l1 (Nat.add_le_add_left hB _), hd⟩

/-- Inverts `cbFoldAny` over `cbBaseWire` masks into a syntactic `fregeOr`-fold. -/
private theorem cbInv_any0_iff {N G Ntot E : Nat} {hyps : List (FregeFormula Ntot)}
    {extDefs : List (FregeFormula (Ntot + E))} {gs : List (InterpGate N)}
    {wF : InterpWire N → FregeFormula (Ntot + E)}
    (m : Fin G → InterpWire N) (hm : ∀ k, (m k).valid 0 = true) :
    ∀ (xs : List (Fin G)) (cb : CB N) (b0 : EFBuilder hyps extDefs),
      CBInv gs wF b0 →
      CBPrefix (cbFoldAny (fun k a => (m k).eval a []) (fun k => cbBaseWire (m k) (hm k)) xs cb).cb gs →
      Step b0 (1300 * xs.length + 60)
        (fregeIff (wF (cbFoldAny (fun k a => (m k).eval a []) (fun k => cbBaseWire (m k) (hm k)) xs cb).wire)
          (xs.foldr (fun k acc => fregeOr (wF (m k)) acc) .falsum)) := by
  intro xs; induction xs with
  | nil => intro _ b0 hInv _; exact ⟨b0, Extends.refl b0, Nat.le_add_right _ _, hInv.constFalse⟩
  | cons k rest ih =>
      intro cb b0 hInv hP
      let rK := cbBaseWire (m k) (hm k) cb
      let rR := cbFoldAny (fun j a => (m j).eval a []) (fun j => cbBaseWire (m j) (hm j)) rest rK.cb
      let rO := cbOr rR.cb rK.wire rR.wire (rR.valid_old rK.wire_valid) rR.wire_valid
      have hPR : CBPrefix rR.cb gs := CBPrefix.of_res rO hP
      have hO := cbInv_or hInv rR.cb rK.wire rR.wire (rR.valid_old rK.wire_valid) rR.wire_valid hP
      obtain ⟨b1, e1, l1, hR⟩ := ih rK.cb b0 hInv hPR
      obtain ⟨b2, e2, l2, hK⟩ := dIffRefl b1 (wF (m k))
      obtain ⟨b3, e3, l3, hOC⟩ := dIffCongrOr b2 hK (hR.mono e2)
      obtain ⟨b4, e4, l4, hd⟩ := dIffTrans b3 (hO.mono (e1.trans (e2.trans e3))) hOC
      have hlen : b4.lines.length ≤ b0.lines.length + (1300 * (k :: rest).length + 60) :=
        Nat.le_trans (add_step_le (add_step_le (add_step_le l1 l2) l3) l4) (Nat.add_le_add_left (by simp only [List.length_cons, Nat.mul_add]; omega) _)
      exact ⟨b4, e1.trans (e2.trans (e3.trans e4)), hlen, hd⟩

/-- Uncurries `H → A → B` into `(H ∧ A) → B` in `140` steps. -/
private theorem dUncurry {n m : Nat} {hyps : List (FregeFormula n)}
    {extDefs : List (FregeFormula (n + m))} (b0 : EFBuilder hyps extDefs)
    {H A B : FregeFormula (n + m)} (h : Derives b0 (.imp H (.imp A B))) :
    Step b0 140 (.imp (fregeAnd H A) B) := by
  obtain ⟨b1, e1, l1, hEL⟩ := dAndElimLImp b0 H A
  obtain ⟨b2, e2, l2, hER⟩ := dAndElimRImp b1 H A
  obtain ⟨b3, e3, l3, h1⟩ := dSyll b2 (hEL.mono e2) ((h.mono e1).mono e2)
  obtain ⟨b4, e4, l4, hd⟩ := dImpMP b3 h1 (hER.mono e3)
  exact ⟨b4, e1.trans (e2.trans (e3.trans e4)),
    Nat.le_trans (add_step_le (add_step_le (add_step_le l1 l2) l3) l4) (Nat.add_le_add_left (by omega) _), hd⟩

/-- Curries `(H ∧ A) → B` into `H → A → B` in `140` steps. -/
private theorem dCurry {n m : Nat} {hyps : List (FregeFormula n)}
    {extDefs : List (FregeFormula (n + m))} (b0 : EFBuilder hyps extDefs)
    {H A B : FregeFormula (n + m)} (h : Derives b0 (.imp (fregeAnd H A) B)) :
    Step b0 140 (.imp H (.imp A B)) := by
  obtain ⟨b1, e1, l1, hAI⟩ := dAndIntroImp b0 H A
  obtain ⟨b2, e2, l2, hC⟩ := dComp3 b1 A (fregeAnd H A) B
  obtain ⟨b3, e3, l3, hM⟩ := dMP b2 ((h.mono e1).mono e2) hC
  obtain ⟨b4, e4, l4, hd⟩ := dSyll b3 ((hAI.mono e2).mono e3) hM
  exact ⟨b4, e1.trans (e2.trans (e3.trans e4)),
    Nat.le_trans (add_step_le (add_step_le (add_step_le l1 l2) l3) l4) (Nat.add_le_add_left (by omega) _), hd⟩

/-- From `H → (L ↔ A)` and `A`, derives `H → L` in `60` steps. -/
private theorem dImpIffDetach {n m : Nat} {hyps : List (FregeFormula n)}
    {extDefs : List (FregeFormula (n + m))} (b0 : EFBuilder hyps extDefs)
    {H L A : FregeFormula (n + m)} (hEq : Derives b0 (.imp H (fregeIff L A))) (hA : Derives b0 A) :
    Step b0 60 (.imp H L) := by
  obtain ⟨b1, e1, l1, hBA⟩ := dImpAndElimR b0 hEq
  obtain ⟨b2, e2, l2, hAW⟩ := dWeaken b1 (hA.mono e1) H
  obtain ⟨b3, e3, l3, hd⟩ := dImpMP b2 (hBA.mono e2) hAW
  exact ⟨b3, (e1.trans (e2.trans e3)),
    Nat.le_trans (add_step_le (add_step_le l1 l2) l3) (Nat.add_le_add_left (by omega) _), hd⟩

/-- From `H → wFB (cbEqMask0 p q cb).wire`, derives `H → (muxAll p ↔ muxAll q)` in `O(G)` steps. -/
private theorem derives_eqMask_mux {nA nB nZ mA mB w M G : Nat}
    {hyps : List (FregeFormula (((nA + mA) + (nB + mB) + nZ + w) + M))}
    {extDefs : List (FregeFormula ((((nA + mA) + (nB + mB) + nZ + w) + M) + G))}
    {gs : List (InterpGate (nB + nZ))}
    (p q : Fin G → InterpWire (nB + nZ)) (hp : ∀ k, (p k).valid 0 = true) (hq : ∀ k, (q k).valid 0 = true)
    (H : FregeFormula ((((nA + mA) + (nB + mB) + nZ + w) + M) + G)) (cb : CB (nB + nZ))
    (b0 : EFBuilder hyps extDefs)
    (hInv : CBInv gs (wFB (nA := nA) (nB := nB) (nZ := nZ) (mA := mA) (mB := mB) (w := w) (M := M) (E := G)) b0)
    (hP : CBPrefix (cbEqMask0 p q hp hq cb).cb gs)
    (hH : Derives b0 (.imp H (wFB (nA := nA) (nB := nB) (nZ := nZ) (mA := mA) (mB := mB) (w := w) (M := M) (E := G)
      (cbEqMask0 p q hp hq cb).wire))) :
    Step b0 (9000 * G + 200)
      (.imp H (fregeIff
        (muxAll (nA := nA) (nB := nB) (nZ := nZ) (mA := mA) (mB := mB) (w := w) (M := M) p)
        (muxAll (nA := nA) (nB := nB) (nZ := nZ) (mA := mA) (mB := mB) (w := w) (M := M) q))) := by
  obtain ⟨b1, e1, l1, hAll⟩ := cbInv_eqMask0_imp p q hp hq H cb b0 hInv hP hH
  let Ntot := ((nA + mA) + (nB + mB) + nZ + w) + M
  let wB := wFB (nA := nA) (nB := nB) (nZ := nZ) (mA := mA) (mB := mB) (w := w) (M := M) (E := G)
  obtain ⟨b2, e2, l2, hd⟩ := dImpMuxEq b1 H
    ((List.finRange G).map fun j => (wB (p j), vF Ntot G j.val))
    ((List.finRange G).map fun j => (wB (q j), vF Ntot G j.val))
    (by simp) (fun i hi => by
      simp only [List.length_map, List.length_finRange] at hi
      simp only [List.getElem_map, List.getElem_finRange]
      exact ⟨hAll ⟨i, hi⟩, trivial⟩)
  simp only [List.length_map, List.length_finRange] at l2
  exact ⟨b2, e1.trans e2, Nat.le_trans (add_step_le l1 l2) (Nat.add_le_add_left (by omega) _), hd⟩

/-- Helper deriving `muxAll (constMaskWire idx) ↔ vF idx` in `3000 * G + 300` steps. -/
private theorem derives_muxAll_const {nA nB nZ mA mB w M G : Nat}
    {hyps : List (FregeFormula (((nA + mA) + (nB + mB) + nZ + w) + M))}
    {extDefs : List (FregeFormula ((((nA + mA) + (nB + mB) + nZ + w) + M) + G))}
    (b0 : EFBuilder hyps extDefs) (idx : Nat) (hidx : idx < G) :
    let Ntot := ((nA + mA) + (nB + mB) + nZ + w) + M
    Step b0 (3000 * G + 300)
      (fregeIff
        (muxAll (nA := nA) (nB := nB) (nZ := nZ) (mA := mA) (mB := mB) (w := w) (M := M)
          (constMaskWire (nB + nZ) G idx))
        (vF Ntot G idx)) := by
  let Ntot := ((nA + mA) + (nB + mB) + nZ + w) + M
  have hMapEq : ((List.finRange G).map fun j =>
        (wFB (nA := nA) (nB := nB) (nZ := nZ) (mA := mA) (mB := mB) (w := w) (M := M) (E := G)
          (constMaskWire (nB + nZ) G idx j), vF Ntot G j.val)) =
      (List.finRange G).map (fun k =>
        (if k.val = idx then fregeTop else (.falsum : FregeFormula (Ntot + G)), vF Ntot G k.val)) := by
    refine List.map_congr_left fun k _ => ?_
    dsimp only [constMaskWire, wFB, wireToTermB, termToForm]
    by_cases hk : k.val = idx <;> simp [hk]
  have hmem : idx ∈ (List.finRange G).map Fin.val := List.mem_map.mpr ⟨⟨idx, hidx⟩, List.mem_finRange _, rfl⟩
  obtain ⟨b1, e1, l1, hd⟩ := dMuxListConst b0 (vF Ntot G) idx (List.finRange G) hmem (List.nodup_finRange G)
  rw [← hMapEq] at hd; rw [List.length_finRange] at l1
  exact ⟨b1, e1, l1, hd⟩

/-- Syntactic `cbIsImp` reflection: from `H → wFB (cbIsImp m p q cb).wire`, derives
`H → (muxAll m ↔ (muxAll p → muxAll q))` in `O(G^2)` steps! -/
private theorem derives_isImp_imp (R : CircuitTFNP) (instSize s n mA mB M : Nat)
    (hs : 0 < s) (h8s : 8 * (s * s) ≤ n)
    {hyps : List (FregeFormula (vNtot R instSize s n mA mB M))}
    {gs : List (InterpGate (witLenB R instSize s + n))}
    (m p q : Fin (totalNodes R instSize s) → InterpWire (witLenB R instSize s + n))
    (hm : ∀ k, (m k).valid 0 = true) (hp : ∀ k, (p k).valid 0 = true) (hq : ∀ k, (q k).valid 0 = true)
    (H : FregeFormula (vNtot R instSize s n mA mB M + totalNodes R instSize s))
    (cb : CB (witLenB R instSize s + n))
    (b0 : EFBuilder hyps (vExtDefs R instSize s n mA mB M hs h8s))
    (hInv : CBInv gs (vWFB R instSize s n mA mB M) b0)
    (hP : CBPrefix (cbIsImp R instSize s n hs h8s m p q hm hp hq cb).cb gs)
    (hVImp : vImpHyp R instSize s n mA mB M hs h8s b0)
    (hH : Derives b0 (.imp H (vWFB R instSize s n mA mB M
      (cbIsImp R instSize s n hs h8s m p q hm hp hq cb).wire))) :
    let G := totalNodes R instSize s
    Step b0 (22000 * (G * G) + 10000 * G + 2000)
      (.imp H (fregeIff
        (muxAll (nA := s) (nB := witLenB R instSize s) (nZ := n) (mA := mA) (mB := mB)
          (w := R.outLen instSize) (M := M) m)
        (.imp
          (muxAll (nA := s) (nB := witLenB R instSize s) (nZ := n) (mA := mA) (mB := mB)
            (w := R.outLen instSize) (M := M) p)
          (muxAll (nA := s) (nB := witLenB R instSize s) (nZ := n) (mA := mA) (mB := mB)
            (w := R.outLen instSize) (M := M) q)))) := by
  let _W := witLenB R instSize s; let N0 := (s + mA) + (_W + mB) + n; let Ntot := (N0 + R.outLen instSize) + M
  let G := totalNodes R instSize s
  let _vf := vF Ntot G
  let wB := wFB (nA := s) (nB := _W) (nZ := n) (mA := mA) (mB := mB) (w := R.outLen instSize) (M := M) (E := G)
  let _mx := muxAll (nA := s) (nB := _W) (nZ := n) (mA := mA) (mB := mB) (w := R.outLen instSize) (M := M) (G := G)
  let Q := FregeFormula.imp (_mx p) (_mx q)
  let ig := cbIsImpGuard R instSize s n hs h8s m p q hm hp hq
  let cmw := childMaskWire R instSize s n hs h8s; let cmwv := childMaskWire_valid R instSize s n hs h8s
  let rAny := cbAny0 m hm cb
  let rAll := cbFoldAll _ ig (List.finRange G) rAny.cb
  let rAnd := cbAnd rAll.cb rAny.wire rAll.wire (rAll.valid_old rAny.wire_valid) rAll.wire_valid
  have hPAll : CBPrefix rAll.cb gs := CBPrefix.of_res rAnd hP
  have hPAny : CBPrefix rAny.cb gs := CBPrefix.of_res rAll hPAll
  have hAndEq := cbInv_and hInv rAll.cb rAny.wire rAll.wire (rAll.valid_old rAny.wire_valid) rAll.wire_valid hP
  obtain ⟨b1, e1, l1, hAndMP⟩ := dIffMP b0 hAndEq
  obtain ⟨b2, e2, l2, hHA⟩ := dSyll b1 (hH.mono e1) hAndMP
  obtain ⟨b3, e3, l3, hHAnyW⟩ := dImpAndElimL b2 hHA
  obtain ⟨b4, e4, l4, hHAllW⟩ := dImpAndElimR b3 (hHA.mono e3)
  let e04 := e1.trans (e2.trans (e3.trans e4))
  obtain ⟨b5, e5, l5, hAnyIff⟩ := cbInv_any0_iff m hm (List.finRange G) cb b4 (hInv.mono e04) hPAny
  obtain ⟨b6, e6, l6, hAnyMP⟩ := dIffMP b5 hAnyIff
  obtain ⟨b7, e7, l7, hAnyD⟩ := dSyll b6 (hHAnyW.mono (e4.trans (e5.trans e6))) hAnyMP
  -- Extract per-node implications via `cbInv_foldAll_imp`.
  have hGuardStep : ∀ (g : Fin G) (cb1 : CB (_W + n))
      (b : EFBuilder hyps (vExtDefs R instSize s n mA mB M hs h8s)),
      Extends b0 b → CBInv gs wB b →
      CBPrefix (ig g cb1).cb gs →
      Derives b (.imp H (wB (ig g cb1).wire)) →
      Step b (19000 * G + 4500) (.imp H (.imp (wB (m g)) (fregeIff (_vf g.val) Q))) := fun g cb1 b hb0 hIb hPg hHg => by
    by_cases hImp : (nodeKind R instSize s g.val).isImp = true
    · let rEqL := cbEqMask0 (cmw false g.val g.isLt) p
        (cmwv false g.val g.isLt) hp cb1
      let rEqR := cbEqMask0 (cmw true g.val g.isLt) q
        (cmwv true g.val g.isLt) hq rEqL.cb
      let rBoth := cbAnd rEqR.cb rEqL.wire rEqR.wire (rEqR.valid_old rEqL.wire_valid) rEqR.wire_valid
      let rImp := cbImp rBoth.cb (m g) rBoth.wire (InterpWire.valid_mono (Nat.zero_le _) (hm g)) rBoth.wire_valid
      have hPImp : CBPrefix rImp.cb gs := by
        simpa only [ig, cbIsImpGuard, hImp, ↓reduceDIte, cbSeqAnd, CBRes.bind2, rEqL, rEqR, rBoth, rImp] using hPg
      have hHImp : Derives b (.imp H (wB rImp.wire)) := by
        simpa only [ig, cbIsImpGuard, hImp, ↓reduceDIte, cbSeqAnd, CBRes.bind2, rEqL, rEqR, rBoth, rImp] using hHg
      have hPBoth : CBPrefix rBoth.cb gs := CBPrefix.of_res rImp hPImp
      have hPR : CBPrefix rEqR.cb gs := CBPrefix.of_res rBoth hPBoth
      have hPL : CBPrefix rEqL.cb gs := CBPrefix.of_res rEqR hPR
      obtain ⟨c1, ec1, lc1, hImpEq⟩ := cbInv_imp hIb rBoth.cb (m g) rBoth.wire (InterpWire.valid_mono (Nat.zero_le _) (hm g)) rBoth.wire_valid hPImp
      obtain ⟨c2, ec2, lc2, hImpMP⟩ := dIffMP c1 hImpEq
      obtain ⟨c3, ec3, lc3, hHMB⟩ := dSyll c2 ((hHImp.mono ec1).mono ec2) hImpMP
      obtain ⟨c4, ec4, lc4, hUnc⟩ := dUncurry c3 hHMB -- `(H ∧ wB (m g)) → wB rBoth.wire`
      let e04 := ec1.trans (ec2.trans (ec3.trans ec4))
      have hBothEq := cbInv_and (hIb.mono e04) rEqR.cb rEqL.wire rEqR.wire (rEqR.valid_old rEqL.wire_valid) rEqR.wire_valid hPBoth
      obtain ⟨c5, ec5, lc5, hBothMP⟩ := dIffMP c4 hBothEq
      obtain ⟨c6, ec6, lc6, hHand⟩ := dSyll c5 (hUnc.mono ec5) hBothMP
      obtain ⟨c7, ec7, lc7, hHL⟩ := dImpAndElimL c6 hHand
      obtain ⟨c8, ec8, lc8, hHR⟩ := dImpAndElimR c7 (hHand.mono ec7)
      let e08 := e04.trans (ec5.trans (ec6.trans (ec7.trans ec8)))
      obtain ⟨c9, ec9, lc9, hMuxL⟩ := derives_eqMask_mux _ p _ hp (fregeAnd H (wB (m g))) cb1 c8 (hIb.mono e08) hPL (hHL.mono ec8)
      obtain ⟨c10, ec10, lc10, hMuxR⟩ := derives_eqMask_mux _ q _ hq (fregeAnd H (wB (m g))) rEqL.cb c9 (hIb.mono (e08.trans ec9)) hPR (hHR.mono ec9)
      obtain ⟨c11, ec11, lc11, hCongr⟩ := dImpIffCongrImp c10 (hMuxL.mono ec10) hMuxR
      obtain ⟨c12, ec12, lc12, hVW⟩ := dWeaken c11 (((hVImp g.val g.isLt hImp).mono hb0).mono (e08.trans (ec9.trans (ec10.trans ec11)))) (fregeAnd H (wB (m g)))
      obtain ⟨c13, ec13, lc13, hTr⟩ := dImpIffTrans c12 hVW (hCongr.mono ec12)
      obtain ⟨c14, ec14, lc14, hd⟩ := dCurry c13 hTr
      have l17 := add_step_le (add_step_le (add_step_le (add_step_le (add_step_le (add_step_le lc1 lc2) lc3) lc4) lc5) lc6) lc7
      have l814 := add_step_le (add_step_le (add_step_le (add_step_le (add_step_le (add_step_le lc8 lc9) lc10) lc11) lc12) lc13) lc14
      exact ⟨c14, (e08.trans (ec9.trans (ec10.trans (ec11.trans (ec12.trans (ec13.trans ec14)))))), Nat.le_trans (add_step_le l17 l814)
          (Nat.add_le_add_left (by omega) _), hd⟩
    · have hNotF : (nodeKind R instSize s g.val).isImp = false := by
        cases hv : (nodeKind R instSize s g.val).isImp <;> [rfl; exact False.elim (hImp hv)]
      let rN := cbNot cb1 (m g) (InterpWire.valid_mono (Nat.zero_le _) (hm g))
      have hPN : CBPrefix rN.cb gs := by simpa only [ig, cbIsImpGuard, hNotF, Bool.false_eq_true, ↓reduceDIte, CBRes.castSem, rN] using hPg
      have hHN : Derives b (.imp H (wB rN.wire)) := by simpa only [ig, cbIsImpGuard, hNotF, Bool.false_eq_true, ↓reduceDIte, CBRes.castSem, rN] using hHg
      have hNEq := cbInv_not hIb cb1 (m g) (InterpWire.valid_mono (Nat.zero_le _) (hm g)) hPN
      obtain ⟨c1, ec1, lc1, hNMP⟩ := dIffMP b hNEq
      obtain ⟨c2, ec2, lc2, hHNeg⟩ := dSyll c1 (hHN.mono ec1) hNMP -- `H → (wB (m g)).neg`
      obtain ⟨c3, ec3, lc3, hEx⟩ := dExFalso c2 (fregeIff (_vf g.val) Q)
      obtain ⟨c4, ec4, lc4, hC⟩ := dComp3 c3 (wB (m g)) .falsum (fregeIff (_vf g.val) Q)
      obtain ⟨c5, ec5, lc5, hM⟩ := dMP c4 (hEx.mono ec4) hC
      obtain ⟨c6, ec6, lc6, hd⟩ := dSyll c5 (hHNeg.mono (ec3.trans (ec4.trans ec5))) hM
      exact ⟨c6, (ec1.trans (ec2.trans (ec3.trans (ec4.trans (ec5.trans ec6))))),
        Nat.le_trans (add_step_le (add_step_le (add_step_le (add_step_le (add_step_le lc1 lc2) lc3) lc4) lc5) lc6) (Nat.add_le_add_left (by omega) _), hd⟩
  let e07 := e04.trans (e5.trans (e6.trans e7))
  have hAllLoop : ∀ (xs : List (Fin G)) (cb1 : CB (_W + n))
      (b : EFBuilder hyps (vExtDefs R instSize s n mA mB M hs h8s)),
      Extends b0 b → CBInv gs wB b →
      CBPrefix (cbFoldAll _ ig xs cb1).cb gs →
      Derives b (.imp H (wB (cbFoldAll _ ig xs cb1).wire)) →
      ∃ b', Extends b b' ∧ b'.lines.length ≤ b.lines.length + (19000 * G + 4700) * xs.length ∧
        ∀ g ∈ xs, Derives b' (.imp H (.imp (wB (m g)) (fregeIff (_vf g.val) Q))) := by
    intro xs; induction xs with
    | nil => intro _ b _ _ _ _; exact ⟨b, Extends.refl b, Nat.le_refl _, fun _ h => by cases h⟩
    | cons y rest ih =>
        intro cb1 b hb0 hIb hPx hHx
        let rY := ig y cb1
        let rR := cbFoldAll _ ig rest rY.cb
        let rA := cbAnd rR.cb rY.wire rR.wire (rR.valid_old rY.wire_valid) rR.wire_valid
        have hPR : CBPrefix rR.cb gs := CBPrefix.of_res rA hPx
        have hPY : CBPrefix rY.cb gs := CBPrefix.of_res rR hPR
        have hEq := cbInv_and hIb rR.cb rY.wire rR.wire (rR.valid_old rY.wire_valid) rR.wire_valid hPx
        obtain ⟨c1, ec1, lc1, hMP⟩ := dIffMP b hEq
        obtain ⟨c2, ec2, lc2, hHA'⟩ := dSyll c1 (hHx.mono ec1) hMP
        obtain ⟨c3, ec3, lc3, hHY⟩ := dImpAndElimL c2 hHA'
        obtain ⟨c4, ec4, lc4, hHR⟩ := dImpAndElimR c3 (hHA'.mono ec3)
        let ec04 := ec1.trans (ec2.trans (ec3.trans ec4))
        obtain ⟨c5, ec5, lc5, hQY⟩ := hGuardStep y cb1 c4 (hb0.trans ec04) (hIb.mono ec04) hPY (hHY.mono ec4)
        obtain ⟨c6, ec6, lc6, hRest⟩ := ih rY.cb c5 (hb0.trans (ec04.trans ec5)) (hIb.mono (ec04.trans ec5)) hPR (hHR.mono ec5)
        have hlen : c6.lines.length ≤ b.lines.length + (19000 * G + 4700) * (y :: rest).length :=
          Nat.le_trans (add_step_le (add_step_le (add_step_le (add_step_le (add_step_le lc1 lc2) lc3) lc4) lc5) lc6)
            (Nat.add_le_add_left (by simp only [List.length_cons, Nat.mul_succ]; omega) _)
        refine ⟨c6, (ec04.trans (ec5.trans ec6)), hlen, fun x hx => ?_⟩
        rcases List.mem_cons.mp hx with rfl | hx'
        · exact hQY.mono ec6
        · exact hRest x hx'
  obtain ⟨b8, e8, l8, hEachG⟩ := hAllLoop (List.finRange G) rAny.cb b7 e07 (hInv.mono e07) hPAll
    (hHAllW.mono (e5.trans (e6.trans e7)))
  -- Collapse via `dImpMuxCollapse`!
  have hAnyFold : ((List.finRange G).map fun j => (wB (m j), _vf j.val)).foldr (fun x acc => fregeOr x.1 acc) .falsum =
      (List.finRange G).foldr (fun g acc => fregeOr (wB (m g)) acc) .falsum := by
    clear * -
    induction List.finRange G with
    | nil => rfl
    | cons _ _ ih => simp only [List.map_cons, List.foldr_cons, ih]
  have hAny8 : Derives b8 (.imp H (((List.finRange G).map fun j => (wB (m j), _vf j.val)).foldr
      (fun x acc => fregeOr x.1 acc) .falsum)) := by
    rw [hAnyFold]; exact hAnyD.mono e8
  obtain ⟨b9, e9, l9, hd⟩ := dImpMuxCollapse b8 H Q ((List.finRange G).map fun j => (wB (m j), _vf j.val))
    hAny8 (fun x hx => by obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hx; exact hEachG j hj)
  simp only [List.length_map, List.length_finRange] at l5 l8 l9
  have l15 := add_step_le (add_step_le (add_step_le (add_step_le l1 l2) l3) l4) l5
  have l69 := add_step_le (add_step_le (add_step_le l6 l7) l8) l9
  have h1 : (19000 * G + 4700) * G = 19000 * (G * G) + 4700 * G := by rw [Nat.add_mul, Nat.mul_assoc]
  exact ⟨b9, (e07.trans (e8.trans e9)),
    Nat.le_trans (add_step_le l15 l69) (Nat.add_le_add_left (by clear * - h1; dsimp only [G] at h1 ⊢; omega) _), hd⟩
private def stepOK_fAxK (R : CircuitTFNP) (instSize s n : Nat) (hs : 0 < s) (h8s : 8 * (s * s) ≤ n)
    (t : Fin (dagBudgetConst * (s * s))) :=
  let sm := fun (sl : Nat) (hsl : sl < 9) => stepMaskWire R instSize s n t.val sl t.isLt hsl
  let smV := fun (sl : Nat) (hsl : sl < 9) => stepMaskWire_valid R instSize s n t.val sl t.isLt hsl
  let mkI := cbIsImp R instSize s n hs h8s
  cbSeqAnd (mkI (sm 0 (by decide)) (sm 1 (by decide)) (sm 3 (by decide)) (smV 0 (by decide)) (smV 1 (by decide)) (smV 3 (by decide)))
    (mkI (sm 3 (by decide)) (sm 2 (by decide)) (sm 1 (by decide)) (smV 3 (by decide)) (smV 2 (by decide)) (smV 1 (by decide)))
private def stepOK_fAxS (R : CircuitTFNP) (instSize s n : Nat) (hs : 0 < s) (h8s : 8 * (s * s) ≤ n)
    (t : Fin (dagBudgetConst * (s * s))) :=
  let sm := fun (sl : Nat) (hsl : sl < 9) => stepMaskWire R instSize s n t.val sl t.isLt hsl
  let smV := fun (sl : Nat) (hsl : sl < 9) => stepMaskWire_valid R instSize s n t.val sl t.isLt hsl
  let mkI := cbIsImp R instSize s n hs h8s
  cbSeqAnd (mkI (sm 0 (by decide)) (sm 5 (by decide)) (sm 8 (by decide)) (smV 0 (by decide)) (smV 5 (by decide)) (smV 8 (by decide)))
    (cbSeqAnd (mkI (sm 5 (by decide)) (sm 1 (by decide)) (sm 4 (by decide)) (smV 5 (by decide)) (smV 1 (by decide)) (smV 4 (by decide)))
      (cbSeqAnd (mkI (sm 4 (by decide)) (sm 2 (by decide)) (sm 3 (by decide)) (smV 4 (by decide)) (smV 2 (by decide)) (smV 3 (by decide)))
        (cbSeqAnd (mkI (sm 8 (by decide)) (sm 6 (by decide)) (sm 7 (by decide)) (smV 8 (by decide)) (smV 6 (by decide)) (smV 7 (by decide)))
          (cbSeqAnd (mkI (sm 6 (by decide)) (sm 1 (by decide)) (sm 2 (by decide)) (smV 6 (by decide)) (smV 1 (by decide)) (smV 2 (by decide)))
            (mkI (sm 7 (by decide)) (sm 1 (by decide)) (sm 3 (by decide)) (smV 7 (by decide)) (smV 1 (by decide)) (smV 3 (by decide)))))))
private def stepOK_fAxDN (R : CircuitTFNP) (instSize s n : Nat) (hs : 0 < s) (h8s : 8 * (s * s) ≤ n)
    (t : Fin (dagBudgetConst * (s * s))) :=
  let W := witLenB R instSize s; let G := totalNodes R instSize s
  let sm := fun (sl : Nat) (hsl : sl < 9) => stepMaskWire R instSize s n t.val sl t.isLt hsl
  let smV := fun (sl : Nat) (hsl : sl < 9) => stepMaskWire_valid R instSize s n t.val sl t.isLt hsl
  let cMask := constMaskWire (W + n) G; let cMaskV := fun idx => constMaskWire_valid (W + n) G idx
  let mkI := cbIsImp R instSize s n hs h8s
  cbSeqAnd (mkI (sm 0 (by decide)) (sm 3 (by decide)) (sm 1 (by decide)) (smV 0 (by decide)) (smV 3 (by decide)) (smV 1 (by decide)))
    (cbSeqAnd (mkI (sm 3 (by decide)) (sm 2 (by decide)) (cMask 0) (smV 3 (by decide)) (smV 2 (by decide)) (cMaskV 0))
      (mkI (sm 2 (by decide)) (sm 1 (by decide)) (cMask 0) (smV 2 (by decide)) (smV 1 (by decide)) (cMaskV 0)))
private def stepOK_fMP (R : CircuitTFNP) (instSize s n : Nat) (hs : 0 < s) (h8s : 8 * (s * s) ≤ n)
    (t : Fin (dagBudgetConst * (s * s))) :=
  let sm := fun (sl : Nat) (hsl : sl < 9) => stepMaskWire R instSize s n t.val sl t.isLt hsl
  let smV := fun (sl : Nat) (hsl : sl < 9) => stepMaskWire_valid R instSize s n t.val sl t.isLt hsl
  let mkI := cbIsImp R instSize s n hs h8s
  cbSeqAnd (mkI (sm 2 (by decide)) (sm 1 (by decide)) (sm 0 (by decide)) (smV 2 (by decide)) (smV 1 (by decide)) (smV 0 (by decide)))
    (cbSeqAnd
      (cbFoldAny _ (fun (i : Fin t.val) =>
        cbEqMask0 (stepMaskWire R instSize s n i.val 0 (Nat.lt_trans i.isLt t.isLt) (by decide)) (sm 1 (by decide))
          (stepMaskWire_valid R instSize s n i.val 0 (Nat.lt_trans i.isLt t.isLt) (by decide)) (smV 1 (by decide)))
        (List.finRange t.val))
      (cbFoldAny _ (fun (j : Fin t.val) =>
        cbEqMask0 (stepMaskWire R instSize s n j.val 0 (Nat.lt_trans j.isLt t.isLt) (by decide)) (sm 2 (by decide))
          (stepMaskWire_valid R instSize s n j.val 0 (Nat.lt_trans j.isLt t.isLt) (by decide)) (smV 2 (by decide)))
        (List.finRange t.val)))

section StepOKHelpers
private theorem derives_stepOK_seqOrElim {N Ntot E : Nat} {hyps : List (FregeFormula Ntot)}
    {extDefs : List (FregeFormula (Ntot + E))} {gs : List (InterpGate N)}
    {wF : InterpWire N → FregeFormula (Ntot + E)} {Goal : FregeFormula (Ntot + E)}
    {P1 P2 : Assignment N → Bool}
    (f : (cb1 : CB N) → CBRes N cb1 P1) (g : (cb1 : CB N) → CBRes N cb1 P2)
    (cb1 : CB N) (b : EFBuilder hyps extDefs) (B1 B2 : Nat)
    (hIb : CBInv gs wF b) (hPx : CBPrefix (cbSeqOr f g cb1).cb gs)
    (h1 : CBPrefix (f cb1).cb gs → Step b B1 (.imp (wF (f cb1).wire) Goal))
    (h2 : ∀ b', Extends b b' → CBPrefix (g (f cb1).cb).cb gs → Step b' B2 (.imp (wF (g (f cb1).cb).wire) Goal)) :
    Step b (B1 + B2 + 250) (.imp (wF (cbSeqOr f g cb1).wire) Goal) := by
  let r1 := f cb1; let r2 := g r1.cb
  let rO := cbOr r2.cb r1.wire r2.wire (r2.valid_old r1.wire_valid) r2.wire_valid
  have hP2 : CBPrefix r2.cb gs := CBPrefix.of_res rO hPx
  have hP1 : CBPrefix r1.cb gs := CBPrefix.of_res r2 hP2
  have hOEq := cbInv_or hIb r2.cb r1.wire r2.wire (r2.valid_old r1.wire_valid) r2.wire_valid hPx
  obtain ⟨c1, ec1, lc1, hB1⟩ := h1 hP1
  obtain ⟨c2, ec2, lc2, hB2⟩ := h2 c1 ec1 hP2
  obtain ⟨c3, ec3, lc3, hEl⟩ := dOrElimImp c2 (hB1.mono ec2) hB2
  obtain ⟨c4, ec4, lc4, hOMP⟩ := dIffMP c3 ((hOEq.mono ec1).mono (ec2.trans ec3))
  obtain ⟨c5, ec5, lc5, hd⟩ := dSyll c4 hOMP (hEl.mono ec4)
  exact ⟨c5, (ec1.trans (ec2.trans (ec3.trans (ec4.trans ec5)))),
    Nat.le_trans (add_step_le (add_step_le (add_step_le (add_step_le lc1 lc2) lc3) lc4) lc5) (Nat.add_le_add_left (by omega) _), hd⟩
private theorem derives_stepOK_seqAndSplit {N Ntot E : Nat} {hyps : List (FregeFormula Ntot)}
    {extDefs : List (FregeFormula (Ntot + E))} {gs : List (InterpGate N)}
    {wF : InterpWire N → FregeFormula (Ntot + E)}
    {P1 P2 : Assignment N → Bool}
    (f : (cb1 : CB N) → CBRes N cb1 P1) (g : (cb1 : CB N) → CBRes N cb1 P2)
    (cb1 : CB N) (H : FregeFormula (Ntot + E)) (b : EFBuilder hyps extDefs)
    (hIb : CBInv gs wF b) (hPx : CBPrefix (cbSeqAnd f g cb1).cb gs)
    (hHx : Derives b (.imp H (wF (cbSeqAnd f g cb1).wire))) :
    ∃ b', Extends b b' ∧ b'.lines.length ≤ b.lines.length + 180 ∧
      CBPrefix (f cb1).cb gs ∧ CBPrefix (g (f cb1).cb).cb gs ∧
      Derives b' (.imp H (wF (f cb1).wire)) ∧ Derives b' (.imp H (wF (g (f cb1).cb).wire)) := by
  let r1 := f cb1; let r2 := g r1.cb
  let rA := cbAnd r2.cb r1.wire r2.wire (r2.valid_old r1.wire_valid) r2.wire_valid
  have hP2 : CBPrefix r2.cb gs := CBPrefix.of_res rA hPx
  have hP1 : CBPrefix r1.cb gs := CBPrefix.of_res r2 hP2
  have hAEq := cbInv_and hIb r2.cb r1.wire r2.wire (r2.valid_old r1.wire_valid) r2.wire_valid hPx
  obtain ⟨c1, ec1, lc1, hMP⟩ := dIffMP b hAEq
  obtain ⟨c2, ec2, lc2, hHA⟩ := dSyll c1 (hHx.mono ec1) hMP
  obtain ⟨c3, ec3, lc3, hL⟩ := dImpAndElimL c2 hHA
  obtain ⟨c4, ec4, lc4, hR⟩ := dImpAndElimR c3 (hHA.mono ec3)
  exact ⟨c4, (ec1.trans (ec2.trans (ec3.trans ec4))),
    Nat.le_trans (add_step_le (add_step_le (add_step_le lc1 lc2) lc3) lc4) (Nat.add_le_add_left (by omega) _),
    hP1, hP2, hL.mono ec4, hR⟩
private theorem derives_stepOK_anchor (nA nB nZ mA mB w M G : Nat)
    {hyps : List (FregeFormula (((nA + mA) + (nB + mB) + nZ + w) + M))}
    {extDefs : List (FregeFormula ((((nA + mA) + (nB + mB) + nZ + w) + M) + G))}
    {gs : List (InterpGate (nB + nZ))}
    (line : Fin G → InterpWire (nB + nZ)) (lineV : ∀ k, (line k).valid 0 = true)
    (targetNode : Nat) (htarget : targetNode < G) (cbX : CB (nB + nZ)) (bx : EFBuilder hyps extDefs)
    (hInv : CBInv gs (wFB (nA := nA) (nB := nB) (nZ := nZ) (mA := mA) (mB := mB) (w := w) (M := M) (E := G)) bx)
    (hPx : CBPrefix (cbEqMask0 line (constMaskWire (nB + nZ) G targetNode) lineV
      (constMaskWire_valid (nB + nZ) G targetNode) cbX).cb gs)
    (hTarget : Derives bx (vF (((nA + mA) + (nB + mB) + nZ + w) + M) G targetNode)) :
    Step bx (12500 * G + 700)
      (.imp (wFB (nA := nA) (nB := nB) (nZ := nZ) (mA := mA) (mB := mB) (w := w) (M := M) (E := G)
        (cbEqMask0 line (constMaskWire (nB + nZ) G targetNode) lineV
          (constMaskWire_valid (nB + nZ) G targetNode) cbX).wire)
        (muxAll (nA := nA) (nB := nB) (nZ := nZ) (mA := mA) (mB := mB) (w := w) (M := M) line)) := by
  let D := wFB (nA := nA) (nB := nB) (nZ := nZ) (mA := mA) (mB := mB) (w := w) (M := M) (E := G)
    (cbEqMask0 line (constMaskWire (nB + nZ) G targetNode) lineV
      (constMaskWire_valid (nB + nZ) G targetNode) cbX).wire
  obtain ⟨c0, ec0, lc0, hId⟩ := dId bx D
  obtain ⟨c1, ec1, lc1, hEq⟩ := derives_eqMask_mux line (constMaskWire (nB + nZ) G targetNode) lineV _ D cbX c0
    (hInv.mono ec0) hPx hId
  obtain ⟨c2, ec2, lc2, hC⟩ := derives_muxAll_const (nA := nA) (nB := nB) (nZ := nZ) (mA := mA) (mB := mB)
    (w := w) (M := M) (G := G) c1 targetNode htarget
  obtain ⟨c3, ec3, lc3, hCW⟩ := dWeaken c2 hC D
  obtain ⟨c4, ec4, lc4, hTr⟩ := dImpIffTrans c3 ((hEq.mono ec2).mono ec3) hCW
  obtain ⟨c5, ec5, lc5, hd⟩ := dImpIffDetach c4 hTr
    (hTarget.mono (ec0.trans (ec1.trans (ec2.trans (ec3.trans ec4)))))
  exact ⟨c5, (ec0.trans (ec1.trans (ec2.trans (ec3.trans (ec4.trans ec5))))),
    Nat.le_trans (add_step_le (add_step_le (add_step_le (add_step_le (add_step_le lc0 lc1) lc2) lc3) lc4) lc5) (Nat.add_le_add_left (by omega) _), hd⟩
private theorem dImpIffCongrTrans {n m : Nat} {hyps : List (FregeFormula n)} {extDefs : List (FregeFormula (n + m))}
    (b0 : EFBuilder hyps extDefs) {H A A' B B' C : FregeFormula (n + m)}
    (hH : Derives b0 (.imp H (fregeIff C (.imp A B))))
    (hA : Derives b0 (.imp H (fregeIff A A'))) (hB : Derives b0 (.imp H (fregeIff B B'))) :
    Step b0 710 (.imp H (fregeIff C (.imp A' B'))) := by
  obtain ⟨b1, e1, l1, hC⟩ := dImpIffCongrImp b0 hA hB
  obtain ⟨b2, e2, l2, hd⟩ := dImpIffTrans b1 (hH.mono e1) hC
  exact ⟨b2, e1.trans e2, Nat.le_trans (add_step_le l1 l2) (Nat.add_le_add_left (by omega) _), hd⟩

private theorem stepOK_imp {R : CircuitTFNP} {instSize s n mA mB M : Nat} {hs : 0 < s} {h8s : 8 * (s * s) ≤ n}
    {hyps : List (FregeFormula (vN0 R instSize s n mA mB + R.outLen instSize + M))}
    {gs : List (InterpGate (witLenB R instSize s + n))}
    {m p q hm hp hq H cb}
    {b0 b : EFBuilder hyps (vExtDefs R instSize s n mA mB M hs h8s)}
    (hInv : CBInv gs (vWFB R instSize s n mA mB M) b0) (hVImp : vImpHyp R instSize s n mA mB M hs h8s b0)
    (e : Extends b0 b) (hP : CBPrefix (cbIsImp R instSize s n hs h8s m p q hm hp hq cb).cb gs)
    (hH : Derives b (.imp H (vWFB R instSize s n mA mB M (cbIsImp R instSize s n hs h8s m p q hm hp hq cb).wire))) :
    let G := totalNodes R instSize s
    Step b (22000 * (G * G) + 10000 * G + 2000)
      (.imp H (fregeIff (vMuxAll R instSize s n mA mB M m) (.imp (vMuxAll R instSize s n mA mB M p) (vMuxAll R instSize s n mA mB M q)))) :=
  derives_isImp_imp R instSize s n mA mB M hs h8s m p q hm hp hq H cb b (hInv.mono e) hP (fun g hg h => (hVImp g hg h).mono e) hH

variable {R : CircuitTFNP} {instSize s n mA mB M : Nat} {hs : 0 < s} {h8s : 8 * (s * s) ≤ n}
  {hyps : List (FregeFormula (vNtot R instSize s n mA mB M))}
  {gs : List (InterpGate (witLenB R instSize s + n))}
private theorem derives_stepOK_anyStep
    (t : Fin (dagBudgetConst * (s * s))) (sl : Nat) (hsl : sl < 9) (xs : List (Fin t.val))
    (cbX : CB (witLenB R instSize s + n)) (bx : EFBuilder hyps (vExtDefs R instSize s n mA mB M hs h8s)) (hIx : CBInv gs (vWFB R instSize s n mA mB M) bx)
    (hPrevB : ∀ (i : Nat) (hi : i < t.val),
      Derives bx (vMuxAll R instSize s n mA mB M (stepMaskWire R instSize s n i 0 (Nat.lt_trans hi t.isLt) (by decide))))
    (hPx : CBPrefix (cbFoldAny _ (fun (i : Fin t.val) =>
      cbEqMask0 (stepMaskWire R instSize s n i.val 0 (Nat.lt_trans i.isLt t.isLt) (by decide)) (stepMaskWire R instSize s n t.val sl t.isLt hsl)
        (stepMaskWire_valid R instSize s n i.val 0 (Nat.lt_trans i.isLt t.isLt) (by decide))
        (stepMaskWire_valid R instSize s n t.val sl t.isLt hsl)) xs cbX).cb gs) :
    Step bx ((9500 * totalNodes R instSize s + 600) * xs.length + 100)
      (.imp (vWFB R instSize s n mA mB M (cbFoldAny _ (fun (i : Fin t.val) =>
        cbEqMask0 (stepMaskWire R instSize s n i.val 0 (Nat.lt_trans i.isLt t.isLt) (by decide)) (stepMaskWire R instSize s n t.val sl t.isLt hsl)
          (stepMaskWire_valid R instSize s n i.val 0 (Nat.lt_trans i.isLt t.isLt) (by decide))
          (stepMaskWire_valid R instSize s n t.val sl t.isLt hsl)) xs cbX).wire)
        (vMuxAll R instSize s n mA mB M (stepMaskWire R instSize s n t.val sl t.isLt hsl))) := by
  let _wB := vWFB R instSize s n mA mB M; let _sm := stepMaskWire R instSize s n; let _smV := stepMaskWire_valid R instSize s n
  let tgt := _sm t.val sl t.isLt hsl
  let tgtV := _smV t.val sl t.isLt hsl
  induction xs generalizing cbX bx with
  | nil =>
      obtain ⟨d1, ed1, ld1, h1⟩ := dIffMP bx hIx.constFalse
      obtain ⟨d2, ed2, ld2, h2⟩ := dExFalso d1 (vMuxAll R instSize s n mA mB M tgt)
      obtain ⟨d3, ed3, ld3, hd⟩ := dSyll d2 (h1.mono ed2) h2
      exact ⟨d3, (ed1.trans (ed2.trans ed3)),
        Nat.le_trans (add_step_le (add_step_le ld1 ld2) ld3) (Nat.add_le_add_left (by omega) _), hd⟩
  | cons i rest ih =>
      let stepF := fun (j : Fin t.val) =>
        cbEqMask0 (_sm j.val 0 (Nat.lt_trans j.isLt t.isLt) (by decide)) tgt
          (_smV j.val 0 (Nat.lt_trans j.isLt t.isLt) (by decide)) tgtV
      let rY := stepF i cbX; let rR := cbFoldAny _ stepF rest rY.cb
      let rO := cbOr rR.cb rY.wire rR.wire (rR.valid_old rY.wire_valid) rR.wire_valid
      have hPR : CBPrefix rR.cb gs := CBPrefix.of_res rO hPx
      have hPY : CBPrefix rY.cb gs := CBPrefix.of_res rR hPR
      have hOEq := cbInv_or hIx rR.cb rY.wire rR.wire (rR.valid_old rY.wire_valid) rR.wire_valid hPx
      obtain ⟨d0, ed0, ld0, hIdY⟩ := dId bx (_wB rY.wire)
      obtain ⟨d1, ed1, ld1, hEqY⟩ := derives_eqMask_mux _ tgt _ tgtV (_wB rY.wire) cbX d0
        (hIx.mono ed0) hPY hIdY
      obtain ⟨d2, ed2, ld2, hFwd⟩ := dImpAndElimL d1 hEqY
      obtain ⟨d3, ed3, ld3, hPrW⟩ := dWeaken d2 ((hPrevB i.val i.isLt).mono (ed0.trans (ed1.trans ed2))) (_wB rY.wire)
      obtain ⟨d4, ed4, ld4, hY⟩ := dImpMP d3 (hFwd.mono ed3) hPrW
      let e04 := ed0.trans (ed1.trans (ed2.trans (ed3.trans ed4)))
      obtain ⟨d5, ed5, ld5, hR⟩ := ih rY.cb d4 (hIx.mono e04) (fun j hj => (hPrevB j hj).mono e04) hPR
      obtain ⟨d6, ed6, ld6, hEl⟩ := dOrElimImp d5 (hY.mono ed5) hR
      obtain ⟨d7, ed7, ld7, hOMP⟩ := dIffMP d6 ((hOEq.mono e04).mono (ed5.trans ed6))
      obtain ⟨d8, ed8, ld8, hd⟩ := dSyll d7 hOMP (hEl.mono ed7)
      have lA := add_step_le (add_step_le (add_step_le (add_step_le ld0 ld1) ld2) ld3) ld4
      have lB := add_step_le (add_step_le (add_step_le ld5 ld6) ld7) ld8
      exact ⟨d8, (e04.trans (ed5.trans (ed6.trans (ed7.trans ed8)))),
        Nat.le_trans (add_step_le lA lB) (Nat.add_le_add_left (by simp only [List.length_cons, Nat.mul_succ]; omega) _), hd⟩
private theorem derives_stepOK_axS (t : Fin (dagBudgetConst * (s * s)))
    (cbS : CB (witLenB R instSize s + n)) (b1 : EFBuilder hyps (vExtDefs R instSize s n mA mB M hs h8s)) (hInv : CBInv gs (vWFB R instSize s n mA mB M)
        b1) (hVImp : (vImpHyp R instSize s n mA mB M hs h8s) b1)
    (hPS : CBPrefix (stepOK_fAxS R instSize s n hs h8s t cbS).cb gs) :
    Step b1 (135000 * (totalNodes R instSize s * totalNodes R instSize s) + 65000 * totalNodes R instSize s + 16000)
      (.imp (vWFB R instSize s n mA mB M (stepOK_fAxS R instSize s n hs h8s t cbS).wire) (vMuxAll R instSize s n mA mB M (stepMaskWire R instSize s n
          t.val 0 t.isLt (by decide)))) := by
  let _mx := vMuxAll R instSize s n mA mB M
  let sm := fun (sl : Nat) (hsl : sl < 9) => stepMaskWire R instSize s n t.val sl t.isLt hsl
  let sm1 := _mx (sm 1 (by decide)); let sm2 := _mx (sm 2 (by decide)); let sm3 := _mx (sm 3 (by decide))
  let D := vWFB R instSize s n mA mB M (stepOK_fAxS R instSize s n hs h8s t cbS).wire
  obtain ⟨c0, ec0, lc0, hId⟩ := dId b1 D
  obtain ⟨c1, ec1, lc1, hP1, hPa, hW1, hWa⟩ := derives_stepOK_seqAndSplit _ _ cbS D c0 (hInv.mono ec0) hPS hId
  let e01 := ec0.trans ec1
  obtain ⟨c2, ec2, lc2, hP2, hPb, hW2, hWb⟩ := derives_stepOK_seqAndSplit _ _ _ D c1 (hInv.mono e01) hPa hWa
  let e02 := e01.trans ec2
  obtain ⟨c3, ec3, lc3, hP3, hPc, hW3, hWc⟩ := derives_stepOK_seqAndSplit _ _ _ D c2 (hInv.mono e02) hPb hWb
  let e03 := e02.trans ec3
  obtain ⟨c4, ec4, lc4, hP4, hPd, hW4, hWd⟩ := derives_stepOK_seqAndSplit _ _ _ D c3 (hInv.mono e03) hPc hWc
  let e04 := e03.trans ec4
  obtain ⟨c5, ec5, lc5, hP5, hP6, hW5, hW6⟩ := derives_stepOK_seqAndSplit _ _ _ D c4 (hInv.mono e04) hPd hWd
  let e05 := e04.trans ec5
  let e35 := ec3.trans (ec4.trans ec5)
  obtain ⟨c6, ec6, lc6, hI1⟩ := stepOK_imp hInv hVImp e05 hP1 (hW1.mono (ec2.trans e35))
  obtain ⟨c7, ec7, lc7, hI2⟩ := stepOK_imp hInv hVImp (e05.trans ec6) hP2 (hW2.mono (e35.trans ec6))
  let e07 := e05.trans (ec6.trans ec7); let e57 := ec5.trans (ec6.trans ec7)
  obtain ⟨c8, ec8, lc8, hI3⟩ := stepOK_imp hInv hVImp e07 hP3 (hW3.mono (ec4.trans e57))
  obtain ⟨c9, ec9, lc9, hI4⟩ := stepOK_imp hInv hVImp (e07.trans ec8) hP4 (hW4.mono (e57.trans ec8))
  let e09 := e07.trans (ec8.trans ec9); let e69 := ec6.trans (ec7.trans (ec8.trans ec9))
  obtain ⟨c10, ec10, lc10, hI5⟩ := stepOK_imp hInv hVImp e09 hP5 (hW5.mono e69)
  obtain ⟨c11, ec11, lc11, hI6⟩ := stepOK_imp hInv hVImp (e09.trans ec10) hP6 (hW6.mono (e69.trans ec10))
  obtain ⟨c12, ec12, lc12, hS1R⟩ := dIffRefl c11 sm1
  obtain ⟨c13, ec13, lc13, hS1W⟩ := dWeaken c12 hS1R D
  let e113 := ec11.trans (ec12.trans ec13)
  obtain ⟨c14, ec14, lc14, hS5⟩ := dImpIffCongrTrans c13
    (hI2.mono (ec8.trans (ec9.trans (ec10.trans e113)))) hS1W (hI3.mono (ec9.trans (ec10.trans e113)))
  let e124 := ec12.trans (ec13.trans ec14)
  obtain ⟨c15, ec15, lc15, hS8⟩ := dImpIffCongrTrans c14
    (hI4.mono (ec10.trans (ec11.trans e124))) (hI5.mono (ec11.trans e124)) (hI6.mono e124)
  let e715 := ec7.trans (ec8.trans (ec9.trans (ec10.trans (ec11.trans (ec12.trans (ec13.trans (ec14.trans ec15)))))))
  obtain ⟨c16, ec16, lc16, hL⟩ := dImpIffCongrTrans c15 (hI1.mono e715) (hS5.mono ec15) hS8
  obtain ⟨c17, ec17, lc17, hS⟩ := dAxS c16 sm1 sm2 sm3
  obtain ⟨c18, ec18, lc18, hd⟩ := dImpIffDetach c17 (hL.mono ec17) hS
  have lA := add_step_le (add_step_le (add_step_le (add_step_le (add_step_le (add_step_le lc0 lc1) lc2) lc3) lc4) lc5) lc6
  have lB := add_step_le (add_step_le (add_step_le (add_step_le (add_step_le lc7 lc8) lc9) lc10) lc11) lc12
  have lC := add_step_le (add_step_le (add_step_le (add_step_le (add_step_le lc13 lc14) lc15) lc16) lc17) lc18
  exact ⟨c18, e05.trans (ec6.trans (e715.trans (ec16.trans (ec17.trans ec18)))),
    Nat.le_trans (add_step_le (add_step_le lA lB) lC) (Nat.add_le_add_left (by omega) _), hd⟩

private theorem derives_stepOK_axDN (t : Fin (dagBudgetConst * (s * s)))
    (cbDN : CB (witLenB R instSize s + n)) (b2 : EFBuilder hyps (vExtDefs R instSize s n mA mB M hs h8s)) (hInv : CBInv gs (vWFB R instSize s n mA mB M) b2)
    (hV0 : Derives b2 (fregeIff (vF (vNtot R instSize s n mA mB M) (totalNodes R instSize s) 0) .falsum)) (hVImp : (vImpHyp R instSize s n mA mB M hs h8s) b2)
    (hPDN : CBPrefix (stepOK_fAxDN R instSize s n hs h8s t cbDN).cb gs) :
    Step b2 (70000 * (totalNodes R instSize s * totalNodes R instSize s) + 40000 * totalNodes R instSize s + 10000)
      (.imp (vWFB R instSize s n mA mB M (stepOK_fAxDN R instSize s n hs h8s t cbDN).wire) (vMuxAll R instSize s n mA mB M (stepMaskWire R instSize s n
          t.val 0 t.isLt (by decide)))) := by
  let sm := fun (sl : Nat) (hsl : sl < 9) => stepMaskWire R instSize s n t.val sl t.isLt hsl
  let sm1 := vMuxAll R instSize s n mA mB M (sm 1 (by decide))
  let D := vWFB R instSize s n mA mB M (stepOK_fAxDN R instSize s n hs h8s t cbDN).wire
  obtain ⟨c0, ec0, lc0, hId⟩ := dId b2 D
  obtain ⟨c1, ec1, lc1, hP1, hPa, hW1, hWa⟩ := derives_stepOK_seqAndSplit _ _ cbDN D c0 (hInv.mono ec0) hPDN hId
  obtain ⟨c2, ec2, lc2, hP2, hP3, hW2, hW3⟩ := derives_stepOK_seqAndSplit _ _ _ D c1 (hInv.mono (ec0.trans ec1)) hPa hWa
  let e02 := ec0.trans (ec1.trans ec2)
  obtain ⟨c3, ec3, lc3, hI1⟩ := stepOK_imp hInv hVImp e02 hP1 (hW1.mono ec2)
  obtain ⟨c4, ec4, lc4, hI2⟩ := stepOK_imp hInv hVImp (e02.trans ec3) hP2 (hW2.mono ec3)
  obtain ⟨c5, ec5, lc5, hI3⟩ := stepOK_imp hInv hVImp (e02.trans (ec3.trans ec4)) hP3 ((hW3.mono ec3).mono ec4)
  obtain ⟨c6, ec6, lc6, hM0⟩ := derives_muxAll_const (nA := s) (nB := witLenB R instSize s) (nZ := n) (mA := mA) (mB := mB)
    (w := R.outLen instSize) (M := M) (G := totalNodes R instSize s) c5 0 (botNode_lt R instSize s)
  obtain ⟨c7, ec7, lc7, hM0F⟩ := dIffTrans c6 hM0 (hV0.mono (e02.trans (ec3.trans (ec4.trans (ec5.trans ec6)))))
  obtain ⟨c8, ec8, lc8, hM0W⟩ := dWeaken c7 hM0F D
  obtain ⟨c9, ec9, lc9, hS1R⟩ := dIffRefl c8 sm1
  obtain ⟨c10, ec10, lc10, hS1W⟩ := dWeaken c9 hS1R D
  let e610 := ec6.trans (ec7.trans (ec8.trans (ec9.trans ec10)))
  let e310 := ec3.trans (ec4.trans (ec5.trans e610))
  let hMW10 := hM0W.mono (ec9.trans ec10)
  obtain ⟨c11, ec11, lc11, hS2⟩ := dImpIffCongrTrans c10 (hI3.mono e610) hS1W hMW10
  obtain ⟨c12, ec12, lc12, hS3⟩ := dImpIffCongrTrans c11 (hI2.mono (ec5.trans (e610.trans ec11))) hS2 (hMW10.mono ec11)
  obtain ⟨c13, ec13, lc13, hL⟩ := dImpIffCongrTrans c12
    (hI1.mono (ec4.trans (ec5.trans (e610.trans (ec11.trans ec12))))) hS3 (hS1W.mono (ec11.trans ec12))
  obtain ⟨c14, ec14, lc14, hDN⟩ := dAxDN c13 sm1
  obtain ⟨c15, ec15, lc15, hd⟩ := dImpIffDetach c14 (hL.mono ec14) hDN
  have lA := add_step_le (add_step_le (add_step_le (add_step_le lc0 lc1) lc2) lc3) lc4
  have lB := add_step_le (add_step_le (add_step_le (add_step_le lc5 lc6) lc7) lc8) lc9
  have lC := add_step_le (add_step_le (add_step_le (add_step_le (add_step_le lc10 lc11) lc12) lc13) lc14) lc15
  exact ⟨c15, e02.trans (e310.trans (ec11.trans (ec12.trans (ec13.trans (ec14.trans ec15))))),
    Nat.le_trans (add_step_le (add_step_le lA lB) lC) (Nat.add_le_add_left (by omega) _), hd⟩

private theorem derives_stepOK_mp (t : Fin (dagBudgetConst * (s * s)))
    (cbMP : CB (witLenB R instSize s + n)) (b3 : EFBuilder hyps (vExtDefs R instSize s n mA mB M hs h8s)) (hInv : CBInv gs (vWFB R instSize s n mA mB M)
        b3) (hVImp : (vImpHyp R instSize s n mA mB M hs h8s) b3)
    (hPrev : ∀ (i : Nat) (hi : i < t.val),
      Derives b3 (vMuxAll R instSize s n mA mB M (stepMaskWire R instSize s n i 0 (Nat.lt_trans hi t.isLt) (by decide))))
    (hPMP : CBPrefix (stepOK_fMP R instSize s n hs h8s t cbMP).cb gs) :
    let T := dagBudgetConst * (s * s)
    Step b3 (25000 * (totalNodes R instSize s * totalNodes R instSize s) + 15000 * totalNodes R instSize s + 20000 * (T * totalNodes R instSize s) + 50000 * T + 4000)
      (.imp (vWFB R instSize s n mA mB M (stepOK_fMP R instSize s n hs h8s t cbMP).wire) (vMuxAll R instSize s n mA mB M (stepMaskWire R instSize s n
          t.val 0 t.isLt (by decide)))) := by
  let _G := totalNodes R instSize s
  let T := dagBudgetConst * (s * s)
  let D := vWFB R instSize s n mA mB M (stepOK_fMP R instSize s n hs h8s t cbMP).wire
  obtain ⟨c0, ec0, lc0, hId⟩ := dId b3 D
  obtain ⟨c1, ec1, lc1, hPI, hPAnys, hWI, hWAnys⟩ := derives_stepOK_seqAndSplit _ _ cbMP D c0 (hInv.mono ec0) hPMP hId
  obtain ⟨c2, ec2, lc2, hPA1, hPA2, hWA1, hWA2⟩ := derives_stepOK_seqAndSplit _ _ _ D c1 (hInv.mono (ec0.trans ec1)) hPAnys hWAnys
  let e02 := ec0.trans (ec1.trans ec2)
  obtain ⟨c3, ec3, lc3, hImp⟩ := stepOK_imp hInv hVImp e02 hPI (hWI.mono ec2)
  let e03 := e02.trans ec3
  obtain ⟨c4, ec4, lc4, hA1⟩ := derives_stepOK_anyStep t 1 (by decide)
    (List.finRange t.val) _ c3 (hInv.mono e03) (fun i hi => (hPrev i hi).mono e03) hPA1
  obtain ⟨c5, ec5, lc5, hS1⟩ := dSyll c4 (hWA1.mono (ec3.trans ec4)) hA1
  let e35 := ec3.trans (ec4.trans ec5); let e05 := e02.trans e35
  obtain ⟨c6, ec6, lc6, hA2⟩ := derives_stepOK_anyStep t 2 (by decide)
    (List.finRange t.val) _ c5 (hInv.mono e05) (fun i hi => (hPrev i hi).mono e05) hPA2
  simp only [List.length_finRange] at lc4 lc6
  obtain ⟨c7, ec7, lc7, hS2⟩ := dSyll c6 (hWA2.mono (e35.trans ec6)) hA2
  obtain ⟨c8, ec8, lc8, hImpFwd⟩ := dImpAndElimL c7 (hImp.mono (ec4.trans (ec5.trans (ec6.trans ec7))))
  obtain ⟨c9, ec9, lc9, hS1L⟩ := dImpMP c8 hImpFwd (hS2.mono ec8)
  obtain ⟨c10, ec10, lc10, hd⟩ := dImpMP c9 hS1L (hS1.mono (ec6.trans (ec7.trans (ec8.trans ec9))))
  have htLeT : t.val ≤ T := Nat.le_of_lt t.isLt
  have hTmul : (9500 * _G + 600) * t.val ≤ 9500 * (T * _G) + 600 * T := by
    rw [Nat.add_mul, Nat.mul_assoc, Nat.mul_comm _G t.val]
    exact Nat.add_le_add (Nat.mul_le_mul_left 9500 (Nat.mul_le_mul_right _G htLeT)) (Nat.mul_le_mul_left 600 htLeT)
  have lA := add_step_le (add_step_le (add_step_le (add_step_le (add_step_le lc0 lc1) lc2) lc3) lc4) lc5
  have lB := add_step_le (add_step_le (add_step_le (add_step_le lc6 lc7) lc8) lc9) lc10
  exact ⟨c10, (e02.trans (ec3.trans (ec4.trans (ec5.trans (ec6.trans (ec7.trans (ec8.trans (ec9.trans ec10)))))))),
    Nat.le_trans (add_step_le lA lB) (Nat.add_le_add_left (by clear * - hTmul; dsimp only [_G, T] at hTmul ⊢; omega) _), hd⟩
/-- Replays one verifier-checked Hilbert step `t < T` (`cbStepOK`), deriving `muxAll (stepMaskWire t 0)`
from previously derived steps `i < t` and the `A`/`R` anchors. -/
private theorem derives_stepOK
    (t : Fin (dagBudgetConst * (s * s))) (cb : CB (witLenB R instSize s + n)) (b0 : EFBuilder hyps (vExtDefs R instSize s n mA mB M hs h8s)) (hInv : CBInv
        gs (vWFB R instSize s n mA mB M) b0)
    (hP : CBPrefix (cbStepOK R instSize s n hs h8s t cb).cb gs)
    (hV0 : Derives b0 (fregeIff (vF (vNtot R instSize s n mA mB M) (totalNodes R instSize s) 0) .falsum)) (hVA : Derives b0 (vF (vNtot R instSize s n mA
        mB M) (totalNodes R instSize s) (aOutNode s)))
    (hVR : Derives b0 (vF (vNtot R instSize s n mA mB M) (totalNodes R instSize s) (rNodeIdx R instSize s))) (hVImp : (vImpHyp R instSize s n mA mB M hs h8s) b0)
    (hPrev : ∀ (i : Nat) (hi : i < t.val), Derives b0 (vMuxAll R instSize s n mA mB M (stepMaskWire R instSize s n i 0 (Nat.lt_trans hi t.isLt) (by decide))))
    (hOK : Derives b0 (vWFB R instSize s n mA mB M (cbStepOK R instSize s n hs h8s t cb).wire)) :
    let T := dagBudgetConst * (s * s)
    Step b0 (300000 * (totalNodes R instSize s * totalNodes R instSize s) + 200000 * totalNodes R instSize s + 20000 * (T * totalNodes R instSize s) + 50000 * T + 50000)
      (vMuxAll R instSize s n mA mB M (stepMaskWire R instSize s n t.val 0 t.isLt (by decide))) := by
  let _G := totalNodes R instSize s; let _W := witLenB R instSize s; let _Ntot := vNtot R instSize s n mA mB M
  let _ext := vExtDefs R instSize s n mA mB M hs h8s; let _wB := vWFB R instSize s n mA mB M; let _mx := vMuxAll R instSize s n mA mB M
  let T := dagBudgetConst * (s * s)
  let line := stepMaskWire R instSize s n t.val 0 t.isLt (by decide); let lineV := stepMaskWire_valid R instSize s n t.val 0 t.isLt (by decide)
  let cMask := constMaskWire (_W + n) _G; let cMaskV := fun idx => constMaskWire_valid (_W + n) _G idx
  -- Helper: from `r = cbSeqOr f g cb1` with `CBPrefix r.cb gs`, prove `wB r.wire → Goal` from both branches.
  have hSeqOrElim := @derives_stepOK_seqOrElim (_W + n) _Ntot _G hyps _ext gs _wB (_mx line)
  -- Helper: unpack `H → wB (cbSeqAnd f g cb1).wire` into `H → wB (f cb1).wire` and `H → wB (g (f cb1).cb).wire`.
  have _ := @derives_stepOK_seqAndSplit (_W + n) _Ntot _G hyps _ext gs _wB
  let fAxK := stepOK_fAxK R instSize s n hs h8s t; let fAxS := stepOK_fAxS R instSize s n hs h8s t
  let fAxDN := stepOK_fAxDN R instSize s n hs h8s t; let fMP := stepOK_fMP R instSize s n hs h8s t
  let fA := cbEqMask0 line (cMask (aOutNode s)) lineV (cMaskV (aOutNode s))
  let fR := cbEqMask0 line (cMask (rNodeIdx R instSize s)) lineV (cMaskV (rNodeIdx R instSize s))
  -- Apply `hSeqOrElim` across the 6 rules!
  have hMain : Step b0 (290000 * (_G * _G) + 190000 * _G + 20000 * (T * _G) + 50000 * T + 45000)
      (.imp (_wB (cbStepOK R instSize s n hs h8s t cb).wire) (_mx line)) := by
    dsimp only [cbStepOK]
    let cb1 := (fAxK cb).cb; let cb2 := (fAxS cb1).cb; let cb3 := (fAxDN cb2).cb; let cbAR := (fMP cb3).cb
    refine Step.weaken (by omega) (hSeqOrElim fAxK (cbSeqOr fAxS (cbSeqOr fAxDN (cbSeqOr fMP (cbSeqOr fA fR))))
      cb b0 (45000 * (_G * _G) + 25000 * _G + 6000) (240000 * (_G * _G) + 160000 * _G + 20000 * (T * _G) + 50000 * T + 35000)
      hInv hP ?_ ?_)
    · -- Rule 1: `axK`
      intro hPK
      let sm := fun (sl : Nat) (hsl : sl < 9) => stepMaskWire R instSize s n t.val sl t.isLt hsl
      let sm1 := _mx (sm 1 (by decide)); let sm2 := _mx (sm 2 (by decide))
      let D := _wB (fAxK cb).wire
      obtain ⟨c0, ec0, lc0, hId⟩ := dId b0 D
      obtain ⟨c1, ec1, lc1, hP1, hP2, hW1, hW2⟩ := derives_stepOK_seqAndSplit _ _ cb D c0 (hInv.mono ec0) hPK hId
      let e01 := ec0.trans ec1
      obtain ⟨c2, ec2, lc2, hI1⟩ := stepOK_imp hInv hVImp e01 hP1 hW1
      obtain ⟨c3, ec3, lc3, hI2⟩ := stepOK_imp hInv hVImp (e01.trans ec2) hP2 (hW2.mono ec2)
      obtain ⟨c4, ec4, lc4, hS1R⟩ := dIffRefl c3 sm1
      obtain ⟨c5, ec5, lc5, hS1W⟩ := dWeaken c4 hS1R D
      obtain ⟨c6, ec6, lc6, hTr⟩ := dImpIffCongrTrans c5 (hI1.mono (ec3.trans (ec4.trans ec5))) hS1W ((hI2.mono ec4).mono ec5)
      obtain ⟨c7, ec7, lc7, hK⟩ := dAxK c6 sm1 sm2
      obtain ⟨c8, ec8, lc8, hd⟩ := dImpIffDetach c7 (hTr.mono ec7) hK
      have l04 := add_step_le (add_step_le (add_step_le (add_step_le lc0 lc1) lc2) lc3) lc4
      have l58 := add_step_le (add_step_le (add_step_le lc5 lc6) lc7) lc8
      exact ⟨c8, e01.trans (ec2.trans (ec3.trans (ec4.trans (ec5.trans (ec6.trans (ec7.trans ec8)))))),
        Nat.le_trans (add_step_le l04 l58) (Nat.add_le_add_left (by dsimp only [_G] at l04 l58 ⊢; omega) _), hd⟩
    · intro b1 eb1 hRest1
      refine Step.weaken (by omega) (hSeqOrElim fAxS (cbSeqOr fAxDN (cbSeqOr fMP (cbSeqOr fA fR)))
        cb1 b1 (135000 * (_G * _G) + 65000 * _G + 16000)
        (100000 * (_G * _G) + 90000 * _G + 20000 * (T * _G) + 50000 * T + 18000) (hInv.mono eb1) hRest1 ?_ ?_)
      · -- Rule 2: `axS`
        exact derives_stepOK_axS t cb1 b1 (hInv.mono eb1) (fun g hg h => (hVImp g hg h).mono eb1)
      · intro b2 eb2 hRest2; let e0b2 := eb1.trans eb2
        refine Step.weaken (by omega) (hSeqOrElim fAxDN (cbSeqOr fMP (cbSeqOr fA fR))
          cb2 b2 (70000 * (_G * _G) + 40000 * _G + 10000)
          (28000 * (_G * _G) + 45000 * _G + 20000 * (T * _G) + 50000 * T + 7000) (hInv.mono e0b2) hRest2 ?_ ?_)
        · -- Rule 3: `axDN`
          exact derives_stepOK_axDN t cb2 b2 (hInv.mono e0b2) (hV0.mono e0b2) (fun g hg h => (hVImp g hg h).mono e0b2)
        · intro b3 eb3 hRest3; let e0b3 := e0b2.trans eb3
          refine Step.weaken (by omega) (hSeqOrElim fMP (cbSeqOr fA fR) cb3 b3
            (25000 * (_G * _G) + 15000 * _G + 20000 * (T * _G) + 50000 * T + 4000) (25000 * _G + 2000) (hInv.mono e0b3) hRest3 ?_ ?_)
          · -- Rule 4: `MP`
            exact derives_stepOK_mp t cb3 b3
              (hInv.mono e0b3) (fun g hg h => (hVImp g hg h).mono e0b3) (fun i hi => (hPrev i hi).mono e0b3)
          · intro b4 eb4 hRest4; let e0b4 := e0b3.trans eb4
            refine Step.weaken (by omega) (hSeqOrElim fA fR cbAR b4 (12500 * _G + 700) (12500 * _G + 700) (hInv.mono e0b4) hRest4 ?_ ?_)
            · -- Rule 5: `A`
              intro hPA
              have haG : aOutNode s < _G := by dsimp only [_G, aOutNode, totalNodes, pfBase, rBase, yNegBase, uNegBase, yBase, fwdBase]; omega
              exact derives_stepOK_anchor s _W n mA mB (R.outLen instSize) M _G line lineV (aOutNode s) haG cbAR b4 (hInv.mono e0b4) hPA (hVA.mono e0b4)
            · -- Rule 6: `R`
              intro b5 eb5 hPR; let e0b5 := e0b4.trans eb5
              have hrG : rNodeIdx R instSize s < _G := by
                have hRWF := R.verifier_wf instSize; dsimp only [rNodeIdx]
                rcases hOut : (R.verifier instSize).output with b | ⟨v, sg⟩ | gi
                · cases b <;> (dsimp only [_G, rWireNode, botNode, topNode, totalNodes, pfBase, rBase, yNegBase, uNegBase, yBase, fwdBase]; omega)
                · dsimp only [rWireNode]; by_cases hv : v.val < instSize
                  · cases sg <;> (simp only [hv, ↓reduceIte, Bool.false_eq_true, _G, uNode, uNegNode, totalNodes, pfBase, rBase, yNegBase, uNegBase,
                      yBase, fwdBase]; omega)
                  · cases sg <;> (simp only [hv, ↓reduceIte, Bool.false_eq_true, _G, yNode, yNegNode, totalNodes, pfBase, rBase, yNegBase, uNegBase,
                      yBase, fwdBase]; omega)
                · have hgi : gi < (R.verifier instSize).gates.length := by have := hRWF.1; rw [hOut] at this; exact of_decide_eq_true this
                  dsimp only [_G, rWireNode, rGateOut, totalNodes, pfBase]; omega
              exact derives_stepOK_anchor s _W n mA mB (R.outLen instSize) M _G line lineV (rNodeIdx R instSize s) hrG (fA cbAR).cb b5 (hInv.mono e0b5)
                  hPR (hVR.mono e0b5)
  obtain ⟨b1, e1, l1, hImp⟩ := hMain
  obtain ⟨b2, e2, l2, hd⟩ := dMP b1 (hOK.mono e1) hImp
  exact ⟨b2, e1.trans e2, Nat.le_trans (add_step_le l1 l2) (Nat.add_le_add_left (by dsimp only [_G, T]; omega) _), hd⟩
end StepOKHelpers

/-- Transport an `⟨EF, R⟩`-refutation across witness-length and circuit equalities. -/
private theorem efTFNPProof_eq_circuits {R : CircuitTFNP} {nA1 nA2 nB1 nB2 nZ : Nat}
    (hA : nA1 = nA2) (hB : nB1 = nB2)
    {C_A1 : InterpCircuit (nA1 + nZ)} {C_A2 : InterpCircuit (nA2 + nZ)}
    {C_B1 : InterpCircuit (nB1 + nZ)} {C_B2 : InterpCircuit (nB2 + nZ)}
    (hCA : castInterpCircuit (congrArg (· + nZ) hA) C_A1 = C_A2)
    (hCB : castInterpCircuit (congrArg (· + nZ) hB) C_B1 = C_B2)
    (π : EFTFNPProof R (circuitPairToSplitCNF C_A1 C_B1).toCNF) :
    ∃ π' : EFTFNPProof R (circuitPairToSplitCNF C_A2 C_B2).toCNF,
      π'.size = π.size := by
  subst hA; subst hB; subst hCA; subst hCB; exact ⟨π, rfl⟩
private theorem extractAllClauses_derives {n instSize E : Nat} (R : CircuitTFNP)
    (cnf : CNF n) (fwd : MultiCircuit n instSize)
    (extDefs : List (FregeFormula (((n + R.outLen instSize) +
      (efTFNPCombined R instSize fwd (constTrueMultiCircuit (n + R.outLen instSize) cnf.length)).gates.length) + E))) :
    let bwd := constTrueMultiCircuit (n + R.outLen instSize) cnf.length
    let C := efTFNPCombined R instSize fwd bwd
    let hyps := (efTFNPGoalDisj (R := R) cnf fwd bwd).neg ::
      (gateEquivHyps C.gates ++ [wireToFrege C.gates.length (C.outputs.getD 0 (.const false))])
    ∃ b : EFBuilder hyps extDefs,
      b.lines.length ≤ 1 + 100 * cnf.length ∧
      (∀ c ∈ cnf, Derives b (liftFormula E (liftClause (R.outLen instSize) C.gates.length c))) := by
  let bwd := constTrueMultiCircuit (n + R.outLen instSize) cnf.length
  let C := efTFNPCombined R instSize fwd bwd
  let hyps := (efTFNPGoalDisj (R := R) cnf fwd bwd).neg ::
    (gateEquivHyps C.gates ++ [wireToFrege C.gates.length (C.outputs.getD 0 (.const false))])
  let b0 : EFBuilder hyps extDefs := EFBuilder.empty hyps extDefs
  let rNeg := bHyp b0 (efTFNPGoalDisj (R := R) cnf fwd bwd).neg List.mem_cons_self
  let rExt := extractAllClauses (R := R) (cnf := cnf) (fwd := fwd) rNeg.b rNeg.has
  refine ⟨rExt.1, ?_, fun c hc => ?_⟩
  · have h1 := rNeg.len_le; have h2 := rExt.2.2.2.1
    dsimp only [b0, EFBuilder.empty] at h1; simp only [List.length_nil] at h1; omega
  · obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hc
    exact ⟨rExt.2.1.getD i 0, rExt.2.2.2.2.2 ⟨i, hi⟩⟩
private theorem efProof_of_botDerives {n instSize E : Nat} {R : CircuitTFNP} {cnf : CNF n}
    (fwd : MultiCircuit n instSize) (hfwd : fwd.WellFormed)
    (extDefs : List (FregeFormula (((n + R.outLen instSize) +
      (efTFNPCombined R instSize fwd (constTrueMultiCircuit (n + R.outLen instSize) cnf.length)).gates.length) + E)))
    (hlen : extDefs.length = E)
    (hval : extDefsValid ((n + R.outLen instSize) +
      (efTFNPCombined R instSize fwd (constTrueMultiCircuit (n + R.outLen instSize) cnf.length)).gates.length) E 0 extDefs = true)
    (b : EFBuilder ((efTFNPGoalDisj (R := R) cnf fwd (constTrueMultiCircuit (n + R.outLen instSize) cnf.length)).neg ::
      (gateEquivHyps (efTFNPCombined R instSize fwd (constTrueMultiCircuit (n + R.outLen instSize) cnf.length)).gates ++
       [wireToFrege (efTFNPCombined R instSize fwd (constTrueMultiCircuit (n + R.outLen instSize) cnf.length)).gates.length
         ((efTFNPCombined R instSize fwd (constTrueMultiCircuit (n + R.outLen instSize) cnf.length)).outputs.getD 0 (.const false))])) extDefs)
    (hBot : Derives b (liftFormula E .falsum)) :
    ∃ π : EFTFNPProof R cnf, π.size ≤ fwd.size + cnf.length + 5 * (E + (b.lines.length + 6)) + 4 := by
  obtain ⟨iBot, hBotHas⟩ := hBot
  let rId := bId b .falsum
  let rLast := bMP rId.b (rId.mono _ _ hBotHas) rId.has
  have hne : rLast.b.steps ≠ [] := by
    intro hemp
    have hl := rLast.b.lines_length; rw [hemp, List.length_nil] at hl
    have := rLast.has.1; omega
  have hlast : rLast.b.HasLine (rLast.b.lines.length - 1) (liftFormula E .falsum) := by
    have hidx : rLast.idx = rLast.b.lines.length - 1 := by
      dsimp only [rLast, bMP]; rw [EFBuilder.push_lines_length]; omega
    rw [← hidx]; exact rLast.has
  let d : EFDeriv _ .falsum := rLast.b.toDeriv hlen hval hne hlast
  let π := efTFNPProofOfGoalNegDeriv fwd hfwd d
  refine ⟨π, ?_⟩
  have hsz := efTFNPProofOfGoalNegDeriv_size_le fwd hfwd d
  have hdSz : d.size = E + rLast.b.lines.length := by
    dsimp only [d, EFDeriv.size, EFBuilder.toDeriv]; rw [← rLast.b.lines_length]
  have hLen : rLast.b.lines.length ≤ b.lines.length + 6 := by
    have h3 := rId.len_le; have h4 := rLast.len_le; omega
  dsimp only [π] at *
  omega

/-- Small-slice (`n < 32`) constant-size `⟨EF, R⟩`-refutation of `(constFalseCircuit, constFalseCircuit)`. -/
private theorem poly_reflection_inactive (R : CircuitTFNP) (n : Nat) :
    ∃ π : EFTFNPProof R (circuitPairToSplitCNF
      (constFalseCircuit (0 + n)) (constFalseCircuit (0 + n))).toCNF,
      π.size ≤ 1200 := by
  let cnf := (circuitPairToSplitCNF
    (constFalseCircuit (0 + n)) (constFalseCircuit (0 + n))).toCNF
  let N0 := (0 + (constFalseCircuit (0 + n)).gates.length) +
            (0 + (constFalseCircuit (0 + n)).gates.length) + n
  let fwd : MultiCircuit N0 0 := constTrueMultiCircuit N0 0
  let bwd := constTrueMultiCircuit (N0 + R.outLen 0) cnf.length
  let C := efTFNPCombined R 0 fwd bwd
  obtain ⟨bExt, hLenExt, hAllCl⟩ := extractAllClauses_derives R cnf fwd
    ([] : List (FregeFormula (((N0 + R.outLen 0) + C.gates.length) + 0)))
  have hcnfLen : cnf.length = 2 := by
    dsimp only [cnf, SplitCNF.toCNF,
      circuitPairToSplitCNF, constFalseCircuit]
    rfl
  have h0lt : 0 < cnf.length := by rw [hcnfLen]; decide
  have hc0 : cnf[0]'h0lt = [] := by
    dsimp only [cnf, SplitCNF.toCNF,
      circuitPairToSplitCNF, constFalseCircuit]
    rfl
  have hBot : Derives bExt (liftFormula 0 .falsum) := by
    have h := hAllCl cnf[0] (List.getElem_mem h0lt)
    rw [hc0] at h
    exact h
  -- Copy `.falsum` to the last line via `bMP` with `bId .falsum`!
  obtain ⟨π, hπSz⟩ := efProof_of_botDerives fwd (constTrueMultiCircuit_wf N0 0)
    ([] : List (FregeFormula (((N0 + R.outLen 0) + C.gates.length) + 0))) rfl rfl bExt hBot
  have hFwdSz : fwd.size = 0 := constTrueMultiCircuit_size N0 0
  exact ⟨π, by omega⟩

/-- Pure linear arithmetic consolidation for the active-slice reflection step bound. -/
private theorem refl_step_arith
    (xL xM xFG xFS xCL xVG xRep xVA xVR xVI xGG xY4 xY5 xMA xMB xG xYB xI xWR : Nat)
    (h1 : xL ≤ 1 + 100 * xCL + (2600 * xMA + 400) + (2600 * xMB + 400) + (xM + 120) + 1 +
          (800 + (xVA + 2000) + (xVR + 20000 * xG + 5000) + xVI) +
        (177 + xRep) +
      (12000 * xG + 1110))
    (h2 : xCL ≤ 3 * xMA + 3 * xMB + 2)
    (h3 : xFS ≤ xY4 + 2 * xYB + xI)
    (h4 : xFG ≤ xFS)
    (h5 : xM ≤ xFG + (xI + xWR) + xVG)
    (h6 : xVA ≤ 12000 * xGG)
    (h7 : xVR = 15000 * xGG)
    (h8 : xVI = 7000 * xGG + 1500 * xG)
    (h9 : xYB ≤ xG)
    (h10 : xY4 ≤ xY5) :
    xL ≤ xRep + 35000 * xGG + 50000 * xG + 2950 * (xMA + xMB) + xVG + xY5 + 3 * (xI + xWR) + 15000 := by
  have hD : 1 + 100 * xCL + (2600 * xMA + 400) + (2600 * xMB + 400) + (xM + 120) + 1 ≤
      2900 * xMA + 2900 * xMB + xY5 + 2 * xG + 2 * xI + xWR + xVG + 1122 := by
    clear h1 h6 h7 h8; omega
  have hE : (800 + (xVA + 2000) + (xVR + 20000 * xG + 5000) + xVI) ≤
      34000 * xGG + 21500 * xG + 7800 := by
    clear h1 h2 h3 h4 h5 h9 h10 hD; omega
  have hFG2 : (177 + xRep) + (12000 * xG + 1110) = xRep + 12000 * xG + 1287 := by omega
  have hDE : (2900 * xMA + 2900 * xMB + xY5 + 2 * xG + 2 * xI + xWR + xVG + 1122) +
      (34000 * xGG + 21500 * xG + 7800) ≤
      35000 * xGG + 25000 * xG + 2950 * (xMA + xMB) + xVG + xY5 + 3 * (xI + xWR) + 9000 := by
    clear h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 hD hE hFG2; omega
  have hSum := Nat.le_trans h1 (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add hD hE) (Nat.le_refl _)) (Nat.le_refl _))
  have hSum2 : xL ≤ (35000 * xGG + 25000 * xG + 2950 * (xMA + xMB) + xVG + xY5 + 3 * (xI + xWR) + 9000) +
      (xRep + 12000 * xG + 1287) := by
    rw [Nat.add_assoc _ (177 + xRep), hFG2] at hSum
    exact Nat.le_trans hSum (Nat.add_le_add_right hDE _)
  clear h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 hD hE hFG2 hDE hSum
  have h1a : (35000 * xGG + 25000 * xG + 2950 * (xMA + xMB) + xVG + xY5 + 3 * (xI + xWR) + 9000) +
      (xRep + 12000 * xG + 1287) =
      xRep + 35000 * xGG + (25000 * xG + 12000 * xG) + 2950 * (xMA + xMB) + xVG + xY5 +
        3 * (xI + xWR) + (9000 + 1287) := by
    ac_rfl
  rw [h1a] at hSum2
  have hG2 : 25000 * xG + 12000 * xG ≤ 50000 * xG := by
    rw [← Nat.add_mul]; exact Nat.mul_le_mul_right xG (by decide)
  have hS1 := Nat.add_le_add_left hG2 (xRep + 35000 * xGG)
  have hS2 := Nat.add_le_add_right hS1 (2950 * (xMA + xMB))
  have hS3 := Nat.add_le_add_right hS2 xVG
  have hS4 := Nat.add_le_add_right hS3 xY5
  have hS5 := Nat.add_le_add_right hS4 (3 * (xI + xWR))
  exact Nat.le_trans hSum2 (Nat.add_le_add hS5 (by decide : 9000 + 1287 ≤ 15000))

private theorem dagBudget_pos (s : Nat) (hs : 0 < s) : 0 < dagBudgetConst * (s * s) := by
  have := Nat.mul_pos hs hs; dsimp only [dagBudgetConst]; omega
section PolyReflHelpers
variable {R : CircuitTFNP} {instSize s n mA mB M : Nat} {hs : 0 < s} {h8s : 8 * (s * s) ≤ n}
  {hyps : List (FregeFormula (vNtot R instSize s n mA mB M))}
private theorem poly_reflection_impLoop (k : Nat) (hk : k ≤ totalNodes R instSize s) (b : EFBuilder hyps (vExtDefs R instSize s n mA mB M hs h8s)) :
    ∃ b', Extends b b' ∧ b'.lines.length ≤ b.lines.length + (7000 * totalNodes R instSize s + 1500) * k ∧
      ∀ g (hg : g < k), (nodeKind R instSize s g).isImp = true →
        Derives b' (fregeIff (vF (vNtot R instSize s n mA mB M) (totalNodes R instSize s) g)
          (.imp (vMuxAll R instSize s n mA mB M (childMaskWire R instSize s n hs h8s false g (Nat.lt_of_lt_of_le hg hk)))
                (vMuxAll R instSize s n mA mB M (childMaskWire R instSize s n hs h8s true g (Nat.lt_of_lt_of_le hg hk))))) := by
  induction k generalizing b with
  | zero => exact ⟨b, Extends.refl b, Nat.le_refl _, fun _ h => by cases h⟩
  | succ k ih =>
      obtain ⟨b1, e1, l1, hPrev⟩ := ih (Nat.le_of_lt hk) b
      by_cases hI : (nodeKind R instSize s k).isImp = true
      · obtain ⟨b2, e2, l2, hK⟩ := derives_vImpNode R instSize s n mA mB M hs h8s b1 k hk hI
        refine ⟨b2, e1.trans e2,
          Nat.le_trans (add_step_le l1 l2) (Nat.add_le_add_left (by simp only [Nat.mul_succ]; omega) _),
          fun g hg hgi => ?_⟩
        by_cases hgk : g < k
        · exact (hPrev g hgk hgi).mono e2
        · have hgeq : g = k := by omega
          subst hgeq; exact hK
      · refine ⟨b1, e1, Nat.le_trans l1 (Nat.add_le_add_left (by simp only [Nat.mul_succ]; omega) _), fun g hg hgi => ?_⟩
        by_cases hgk : g < k
        · exact hPrev g hgk hgi
        · have hgeq : g = k := by omega
          subst hgeq; exact False.elim (hI hgi)
private theorem poly_reflection_replay (b0 : EFBuilder hyps (vExtDefs R instSize s n mA mB M hs h8s))
    (hInvB0 : CBInv (mkVerifierB R instSize s n hs h8s).gates (vWFB R instSize s n mA mB M) b0) (hV00 : Derives b0 (fregeIff (vF (vNtot R instSize s n mA
        mB M) (totalNodes R instSize s) 0) .falsum))
    (hVA0 : Derives b0 (vF (vNtot R instSize s n mA mB M) (totalNodes R instSize s) (aOutNode s)))
    (hVR0 : Derives b0 (vF (vNtot R instSize s n mA mB M) (totalNodes R instSize s) (rNodeIdx R instSize s))) (hVImp0 : (vImpHyp R instSize s n mA mB M hs h8s) b0)
    (hPSteps : CBPrefix (cbFoldAll _ (cbStepOK R instSize s n hs h8s) (List.finRange (dagBudgetConst * (s * s))) (CB.empty _)).cb (mkVerifierB R instSize
        s n hs h8s).gates)
    (hStepsW : Derives b0 (vWFB R instSize s n mA mB M (cbFoldAll _ (cbStepOK R instSize s n hs h8s) (List.finRange (dagBudgetConst * (s * s))) (CB.empty _)).wire)) :
    ∃ b', Extends b0 b' ∧
      b'.lines.length ≤ b0.lines.length + (300000 * (totalNodes R instSize s * totalNodes R instSize s) + 200000 * totalNodes R instSize s + 20000 *
          ((dagBudgetConst * (s * s)) * totalNodes R instSize s) + 50000 * (dagBudgetConst * (s * s)) + 50500) * (dagBudgetConst * (s * s)) ∧
      ∀ i (hi : i < dagBudgetConst * (s * s)), Derives b' (vMuxAll R instSize s n mA mB M (stepMaskWire R instSize s n i 0 hi (by decide))) := by
  let _G := totalNodes R instSize s; let _T := dagBudgetConst * (s * s); let _Ntot := vNtot R instSize s n mA mB M
  let _wB := vWFB R instSize s n mA mB M; let _mx := vMuxAll R instSize s n mA mB M; let _sm := stepMaskWire R instSize s n
  let _cB := mkVerifierB R instSize s n hs h8s; let _fSt := cbFoldAll _ (cbStepOK R instSize s n hs h8s)
  have hGo : ∀ (rem k : Nat) (hkr : k + rem = _T) (cbK : CB (witLenB R instSize s + n)) (b : EFBuilder hyps (vExtDefs R instSize s n mA mB M hs h8s)),
      CBInv (_cB).gates _wB b → Derives b (fregeIff (vF _Ntot _G 0) .falsum) →
      Derives b (vF _Ntot _G (aOutNode s)) → Derives b (vF _Ntot _G (rNodeIdx R instSize s)) → (vImpHyp R instSize s n mA mB M hs h8s) b →
      CBPrefix (_fSt ((List.finRange _T).drop k) cbK).cb (_cB).gates →
      Derives b (_wB (_fSt ((List.finRange _T).drop k) cbK).wire) →
      (∀ i (hi : i < k), Derives b (_mx (_sm i 0 (by omega) (by decide)))) →
      ∃ b', Extends b b' ∧
        b'.lines.length ≤ b.lines.length + (300000 * (_G * _G) + 200000 * _G + 20000 * (_T * _G) + 50000 * _T + 50500) * rem ∧
        ∀ i (hi : i < _T), Derives b' (_mx (_sm i 0 hi (by decide))) := by
    intro rem; induction rem with
    | zero => intro k hkr _ b _ _ _ _ _ _ _ hPr; have hkT : k = _T := by omega
              exact ⟨b, Extends.refl b, Nat.le_refl _, fun i hi => hPr i (hkT ▸ hi)⟩
    | succ rem ih =>
        intro k hkr cbK b hInvB hV0 hVA hVR hVImp hPK hWK hPr
        have hkLt : k < _T := by omega
        let t : Fin _T := ⟨k, hkLt⟩
        have hDrop : (List.finRange _T).drop k = t :: (List.finRange _T).drop (k + 1) := by
          rw [List.drop_eq_getElem_cons (by simp; exact hkLt)]; simp [t]
        let rT := cbStepOK R instSize s n hs h8s t cbK
        let rRest := _fSt ((List.finRange _T).drop (k + 1)) rT.cb
        let rA := cbAnd rRest.cb rT.wire rRest.wire (rRest.valid_old rT.wire_valid) rRest.wire_valid
        have hPA : CBPrefix rA.cb (_cB).gates := by rw [hDrop] at hPK; exact hPK
        have hWA : Derives b (_wB rA.wire) := by rw [hDrop] at hWK; exact hWK
        have hPRest : CBPrefix rRest.cb (_cB).gates := CBPrefix.of_res rA hPA
        have hPT : CBPrefix rT.cb (_cB).gates := CBPrefix.of_res rRest hPRest
        have hAEq := cbInv_and hInvB rRest.cb rT.wire rRest.wire (rRest.valid_old rT.wire_valid) rRest.wire_valid hPA
        obtain ⟨d1, ed1, ld1, hMP⟩ := dIffMP b hAEq
        obtain ⟨d2, ed2, ld2, hAnd⟩ := dMP d1 (hWA.mono ed1) hMP
        obtain ⟨d3, ed3, ld3, hWT⟩ := dAndElimL d2 hAnd
        obtain ⟨d4, ed4, ld4, hWR⟩ := dAndElimR d3 (hAnd.mono ed3)
        let ed04 := ed1.trans (ed2.trans (ed3.trans ed4))
        obtain ⟨d5, ed5, ld5, hLineK⟩ := derives_stepOK t cbK d4
          (hInvB.mono ed04) hPT (hV0.mono ed04) (hVA.mono ed04) (hVR.mono ed04)
          (fun g hg h => (hVImp g hg h).mono ed04) (fun i hi => (hPr i hi).mono ed04) (hWT.mono ed4)
        let ed05 := ed04.trans ed5
        obtain ⟨d6, ed6, ld6, hDone⟩ := ih (k + 1) (by omega) rT.cb d5
          (hInvB.mono ed05) (hV0.mono ed05) (hVA.mono ed05) (hVR.mono ed05)
          (fun g hg h => (hVImp g hg h).mono ed05) hPRest (hWR.mono ed5)
          (fun i hi => by
            by_cases hik : i < k
            · exact (hPr i hik).mono ed05
            · have hieq : i = k := by omega
              subst hieq; exact hLineK)
        have lA := add_step_le (add_step_le (add_step_le (add_step_le ld1 ld2) ld3) ld4) ld5
        exact ⟨d6, ed05.trans ed6,
          Nat.le_trans (add_step_le lA ld6) (Nat.add_le_add_left (by simp only [Nat.mul_succ]; dsimp only [_G, _T, dagBudgetConst] at *; omega) _), hDone⟩
  exact hGo _T 0 (Nat.zero_add _T) (CB.empty _) b0 hInvB0 hV00 hVA0 hVR0 hVImp0 hPSteps hStepsW (fun _ h => by cases h)
end PolyReflHelpers

private theorem poly_reflection_active_bound (R : CircuitTFNP) (instSize s n : Nat)
    (hs : 0 < s) (h8s : 8 * (s * s) ≤ n) :
    let C_A := mkVerifierA s n hs h8s
    let C_B := mkVerifierB R instSize s n hs h8s
    let G := totalNodes R instSize s
    let T := dagBudgetConst * (s * s)
    let cnf := (circuitPairToSplitCNF C_A C_B).toCNF
    let fwd := fwdRefl R instSize s n C_A.gates.length C_B.gates.length hs h8s
    ∀ (L M πSize : Nat),
    L ≤ 1 + 100 * cnf.length + (2600 * C_A.gates.length + 400) + (2600 * C_B.gates.length + 400) + (M + 120) + 1 +
      (800 + (12000 * (2 + 2 * s) * (2 + 2 * s) + 2000) + (15000 * G * G + 20000 * G + 5000) + (7000 * G + 1500) * G) +
      (177 + (300000 * (G * G) + 200000 * G + 20000 * (T * G) + 50000 * T + 50500) * T) + (12000 * G + 1110) →
    M ≤ fwd.gates.length + (instSize + R.outLen instSize) + (R.verifier instSize).gates.length →
    πSize ≤ fwd.size + cnf.length + 5 * (G + L) + 4 →
    πSize ≤ 5 * (G + (300000 * (G * G) + 200000 * G + 20000 * (T * G) + 50000 * T + 51000) * T +
      40000 * (G * G) + 60000 * G + 3000 * (C_A.gates.length + C_B.gates.length) +
      (R.verifier instSize).gates.length + 10 * (yBase instSize s) * (yBase instSize s) +
      5 * (instSize + R.outLen instSize) + 25000) := by
  intro C_A C_B G T cnf fwd L M πSize hL hM hπ
  let mA := C_A.gates.length; let mB := C_B.gates.length
  let W := witLenB R instSize s; let W_R := R.outLen instSize
  have hCnfLen : cnf.length ≤ 3 * mA + 3 * mB + 2 := by
    dsimp only [cnf, SplitCNF.toCNF, circuitPairToSplitCNF]
    rw [List.length_append, List.length_append, List.length_append]
    exact (Nat.add_le_add
      (Nat.add_le_add (tseitinGatesAux_length _ _ _ _) (termsToClauses_length _))
      (Nat.add_le_add (tseitinGatesAux_length _ _ _ _) (termsToClauses_length _))).trans (by simp [mA, mB]; omega)
  let YB := yBase instSize s
  let MT1 := (300000 * (G * G) + 200000 * G + 20000 * (T * G) + 50000 * T + 50500) * T
  let RV := (R.verifier instSize).gates.length
  have hFwdSz : fwd.size ≤ 4 * YB * YB + 2 * YB + instSize := fwdRefl_size_le R instSize s n mA mB hs h8s
  have hFwdGates : fwd.gates.length ≤ fwd.size := by dsimp only [MultiCircuit.size]; omega
  have h2sLeG : 2 + 2 * s ≤ G := by
    dsimp only [G, totalNodes, pfBase, rBase, yNegBase, uNegBase, yBase, fwdBase]; omega
  have hVA_G : 12000 * (2 + 2 * s) * (2 + 2 * s) ≤ 12000 * (G * G) := by rw [Nat.mul_assoc]; exact Nat.mul_le_mul_left 12000 (Nat.mul_le_mul h2sLeG h2sLeG)
  have hVR_G : 15000 * G * G = 15000 * (G * G) := Nat.mul_assoc _ _ _
  have hVI_G : (7000 * G + 1500) * G = 7000 * (G * G) + 1500 * G := by rw [Nat.add_mul, Nat.mul_assoc]
  have hyLeG : YB ≤ G := by
    dsimp only [G, totalNodes, pfBase, rBase, yNegBase, uNegBase]; omega
  have hRepMono : MT1 ≤
      (300000 * (G * G) + 200000 * G + 20000 * (T * G) + 50000 * T + 51000) * T := Nat.mul_le_mul_right T (by omega)
  have hy4 : 4 * YB * YB ≤ 5 * YB * YB := by
    rw [Nat.mul_assoc 4, Nat.mul_assoc 5]; exact Nat.mul_le_mul_right _ (by omega)
  have hy5 : 2 * (5 * YB * YB) = 10 * YB * YB := by
    rw [← Nat.mul_assoc, ← Nat.mul_assoc]
  have h1 : L ≤ MT1 +
      35000 * (G * G) + 50000 * G + 2950 * (mA + mB) + RV +
      5 * YB * YB + 3 * (instSize + W_R) + 15000 :=
    refl_step_arith L M fwd.gates.length fwd.size cnf.length RV
      (MT1)
      (12000 * (2 + 2 * s) * (2 + 2 * s)) (15000 * G * G) ((7000 * G + 1500) * G)
      (G * G) (4 * YB * YB) (5 * YB * YB)
      mA mB G YB instSize W_R hL hCnfLen hFwdSz hFwdGates hM hVA_G hVR_G hVI_G hyLeG hy4
  generalize cnf.length = xCL at hπ hCnfLen; generalize fwd.size = xFS at hπ hFwdSz
  generalize MT1 = xRep1 at h1 hRepMono
  generalize (300000 * (G * G) + 200000 * G + 20000 * (T * G) + 50000 * T + 51000) * T = xRep2 at hRepMono ⊢
  generalize 4 * YB * YB = xY4 at hFwdSz hy4
  generalize 5 * YB * YB = xY5 at h1 hy4 hy5
  generalize 10 * YB * YB = xY10 at hy5 ⊢
  generalize G * G = xGG at h1 ⊢
  clear * - hπ h1 hFwdSz hCnfLen hyLeG hRepMono hy4 hy5; dsimp only [G, mA, mB, W_R, C_A, C_B] at *; omega

/-- Active-slice (`n ≥ 32`) reflection proof for `(DagLayout.mkVerifierA, DagLayout.mkVerifierB)`. -/
private theorem poly_reflection_active (R : CircuitTFNP) (instSize s n : Nat)
    (hs : 0 < s) (h8s : 8 * (s * s) ≤ n) :
    let C_A := mkVerifierA s n hs h8s
    let C_B := mkVerifierB R instSize s n hs h8s
    let G := totalNodes R instSize s
    let T := dagBudgetConst * (s * s)
    ∃ π : EFTFNPProof R (circuitPairToSplitCNF C_A C_B).toCNF,
      π.size ≤ 5 * (G + (300000 * (G * G) + 200000 * G + 20000 * (T * G) + 50000 * T + 51000) * T +
        40000 * (G * G) + 60000 * G + 3000 * (C_A.gates.length + C_B.gates.length) +
        (R.verifier instSize).gates.length + 10 * (yBase instSize s) * (yBase instSize s) +
        5 * (instSize + R.outLen instSize) + 25000) := by
  let C_A := mkVerifierA s n hs h8s
  let C_B := mkVerifierB R instSize s n hs h8s
  let mA := C_A.gates.length; let mB := C_B.gates.length
  let W := witLenB R instSize s
  let N0 := (s + mA) + (W + mB) + n
  let W_R := R.outLen instSize
  let G := totalNodes R instSize s
  let T := dagBudgetConst * (s * s)
  let cnf := (circuitPairToSplitCNF C_A C_B).toCNF
  let fwd := fwdRefl R instSize s n mA mB hs h8s
  let bwd := constTrueMultiCircuit (N0 + W_R) cnf.length
  let C := efTFNPCombined R instSize fwd bwd
  let M := C.gates.length
  let Ntot := (N0 + W_R) + M
  let cOut := C.outputs.getD 0 (.const false)
  let hyps := (efTFNPGoalDisj (R := R) cnf fwd bwd).neg ::
    (gateEquivHyps C.gates ++ [wireToFrege M cOut])
  let extDefs := vExtDefs R instSize s n mA mB M hs h8s
  -- 1. Extract every clause of `cnf`.
  obtain ⟨bExt, lExt, hAllCl⟩ := extractAllClauses_derives R cnf fwd extDefs
  -- 2. Build `CBInv` + outputs for `C_A`, `C_B`, and `C`.
  let wtA := wireToTermA (nA := s) (nB := W) (nZ := n) (mA := mA) (mB := mB)
  let wtB := wireToTermB (nA := s) (nB := W) (nZ := n) (mA := mA) (mB := mB)
  let fA := fun idx => if h : idx < mA then some (splitVarX (s + mA) (W + mB) n ⟨s + idx, by omega⟩) else none
  let fB := fun idx => if h : idx < mB then some (splitVarY (s + mA) (W + mB) n ⟨W + idx, by omega⟩) else none
  obtain ⟨bA, eA, lA, hInvA, hOutA⟩ := derives_circuitCBInv wtA fA C_A (fun u b => wireToTermA_neg u b)
    (fun k hk => ⟨splitVarX (s + mA) (W + mB) n ⟨s + k, by dsimp only [mA]; omega⟩,
      by dsimp only [mA, fA]; simp [hk], by dsimp only [mA, wtA]; simp [wireToTermA, hk]⟩)
    rfl rfl bExt
    (fun c hc => hAllCl c (List.mem_append_left _ (List.mem_append_left _ hc)))
    (fun c hc => hAllCl c (List.mem_append_left _ (List.mem_append_right _ hc)))
  obtain ⟨bB, eB, lB, hInvB, hOutB⟩ := derives_circuitCBInv wtB fB C_B (fun u b => wireToTermB_neg u b)
    (fun k hk => ⟨splitVarY (s + mA) (W + mB) n ⟨W + k, by dsimp only [mB]; omega⟩,
      by dsimp only [mB, fB]; simp [hk], by dsimp only [mB, wtB]; simp [wireToTermB, hk]⟩)
    rfl rfl bA
    (fun c hc => (hAllCl c (List.mem_append_right _ (List.mem_append_left _ hc))).mono eA)
    (fun c hc => (hAllCl c (List.mem_append_right _ (List.mem_append_right _ hc))).mono eA)
  obtain ⟨bC, eC, lC, hInvC⟩ := derives_combCBInv C.gates rfl
    (fun φ hφ => List.mem_cons_of_mem _ (List.mem_append_left _ hφ)) bB
  obtain ⟨bVO, eVO, lVO, hVerOut⟩ : ∃ b' : EFBuilder hyps extDefs, Extends bC b' ∧
      b'.lines.length ≤ bC.lines.length + 1 ∧
      Derives b' (liftFormula G (wireToFrege M cOut)) :=
    let r := bHyp bC (wireToFrege M cOut)
      (List.mem_cons_of_mem _ (List.mem_append_right _ List.mem_cons_self))
    ⟨r.b, r.mono, r.len_le, ⟨r.idx, r.has⟩⟩
  -- 3. Derive `vF 0 ↔ ⊥`, `vF 1 ↔ ⊤`, `vF (aOutNode s)`, `vF (rNodeIdx R instSize s)`, and all `vImpNode g`.
  obtain ⟨bBT, eBT, lBT, hV0, _⟩ := derives_vBotTop R instSize s n mA mB M hs h8s bVO
  obtain ⟨bVA, eVA, lVA, hVA⟩ := derives_vAOut R instSize s n mB M hs h8s C_A rfl bBT
    (hInvA.mono (eB.trans (eC.trans (eVO.trans eBT))))
    (hOutA.mono (eB.trans (eC.trans (eVO.trans eBT))))
  obtain ⟨bVR, eVR, lVR, hVR⟩ := derives_vRNode R instSize s n mA mB cnf.length hs h8s fwd rfl bwd rfl bVA
    (hInvC.mono (eVO.trans (eBT.trans eVA))) (hVerOut.mono (eBT.trans eVA))
  obtain ⟨bVI, eVI, lVI, hVImp⟩ := poly_reflection_impLoop (M := M) G (Nat.le_refl _) bVR
  -- 4. Unpack `C_B.output = cbVerifierB` into all `T` step-OK wires + final `eqMask0` wire.
  let wB := vWFB R instSize s n mA mB M; let mx := vMuxAll R instSize s n mA mB M
  let sm := stepMaskWire R instSize s n; let smV := stepMaskWire_valid R instSize s n
  let fSteps := cbFoldAll (stepOKSpec R instSize s n hs h8s) (cbStepOK R instSize s n hs h8s)
  let eBtoVI := eC.trans (eVO.trans (eBT.trans (eVA.trans (eVR.trans eVI))))
  have hInvB_VI : CBInv C_B.gates wB bVI := hInvB.mono eBtoVI
  have hTpos : 0 < T := dagBudget_pos s hs
  let rSteps := fSteps (List.finRange T) (CB.empty _)
  let rFinEq := cbEqMask0 (sm (T - 1) 0 (by omega) (by decide)) (constMaskWire (W + n) G 0)
    (smV (T - 1) 0 (by omega) (by decide)) (constMaskWire_valid (W + n) G 0) rSteps.cb
  let rVerAnd := cbAnd rFinEq.cb rSteps.wire rFinEq.wire (rFinEq.valid_old rSteps.wire_valid) rFinEq.wire_valid
  have hPVer : CBPrefix rVerAnd.cb C_B.gates := ⟨Nat.le_refl _, fun _ hi => List.getElem?_eq_getElem hi⟩
  have hPSteps : CBPrefix rSteps.cb C_B.gates := CBPrefix.of_res rFinEq (CBPrefix.of_res rVerAnd hPVer)
  have hVerAndEq := cbInv_and hInvB_VI rFinEq.cb rSteps.wire rFinEq.wire (rFinEq.valid_old rSteps.wire_valid) rFinEq.wire_valid hPVer
  obtain ⟨bU1, eU1, lU1, hVerMP⟩ := dIffMP bVI hVerAndEq
  obtain ⟨bU2, eU2, lU2, hVerAnd⟩ := dMP bU1 ((hOutB.mono eBtoVI).mono eU1) hVerMP
  obtain ⟨bU3, eU3, lU3, hStepsW⟩ := dAndElimL bU2 hVerAnd
  obtain ⟨bU, eU4, lU4, hFinEqW⟩ := dAndElimR bU3 (hVerAnd.mono eU3)
  let eU := eU1.trans (eU2.trans (eU3.trans eU4))
  have lU := add_step_le (add_step_le (add_step_le lU1 lU2) lU3) lU4
  -- 5. Unpack `cbFoldAll cbStepOK` and replay steps `t = 0 .. T - 1`!
  let eVItoU := eVI.trans eU
  obtain ⟨bRep, eRep, lRep, hAllSteps⟩ := poly_reflection_replay (M := M) bU
    (hInvB_VI.mono eU)
    (hV0.mono (eVA.trans (eVR.trans eVItoU))) (hVA.mono (eVR.trans eVItoU)) (hVR.mono eVItoU)
    (fun g hg h => (hVImp g hg h).mono eU) hPSteps (hStepsW.mono eU4)
  -- 6. Final contradiction from step `T - 1` + `rFinEq` (`eqMask0` to `constMaskWire 0`) + `vF 0 ↔ ⊥`.
  let eUtoRep := eU.trans eRep
  have hPFin : CBPrefix rFinEq.cb C_B.gates := CBPrefix.of_res rVerAnd hPVer
  obtain ⟨bF1, eF1, lF1, hTop⟩ := dTop bRep
  obtain ⟨bF2, eF2, lF2, hFinW⟩ := dWeaken bF1 ((hFinEqW.mono eRep).mono eF1) fregeTop
  obtain ⟨bF3, eF3, lF3, hMuxEq⟩ := derives_eqMask_mux _ _ _ _ fregeTop rSteps.cb bF2 ((hInvB_VI.mono eUtoRep).mono (eF1.trans eF2)) hPFin hFinW
  obtain ⟨bF4, eF4, lF4, hEqFin⟩ := dMP bF3 ((hTop.mono eF2).mono eF3) hMuxEq
  obtain ⟨bF5, eF5, lF5, hC0⟩ := derives_muxAll_const (nA := s) (nB := W) (nZ := n) (mA := mA) (mB := mB)
    (w := W_R) (M := M) (G := G) bF4 0 (botNode_lt R instSize s)
  let eF15 := eF1.trans (eF2.trans (eF3.trans (eF4.trans eF5)))
  obtain ⟨bF6, eF6, lF6, hTr1⟩ := dIffTrans bF5 (hEqFin.mono eF5) hC0
  obtain ⟨bF7, eF7, lF7, hTr2⟩ := dIffTrans bF6 hTr1 (hV0.mono (eVA.trans (eVR.trans (eVI.trans (eUtoRep.trans (eF15.trans eF6))))))
  obtain ⟨bF8, eF8, lF8, hToBot⟩ := dIffMP bF7 hTr2
  obtain ⟨bBot, eF9, lF9, hBot⟩ := dMP bF8 ((hAllSteps (T - 1) (by omega)).mono (eF15.trans (eF6.trans (eF7.trans eF8)))) hToBot
  have lFB := add_step_le (add_step_le (add_step_le (add_step_le (add_step_le (add_step_le (add_step_le (add_step_le lF1 lF2) lF3) lF4) lF5) lF6) lF7) lF8) lF9
  have hFBound : 5 + 2 + (9000 * G + 200) + 1 + (3000 * G + 300) + 260 + 260 + 75 + 1 ≤ 12000 * G + 1104 := by
    generalize G = xG; omega
  have lBot : bBot.lines.length ≤ bRep.lines.length + (12000 * G + 1104) :=
    Nat.le_trans lFB (Nat.add_le_add_left hFBound _)
  -- Copy `.falsum` to the very last line via `bId` + `bMP` and wrap with `efTFNPProofOfGoalNegDeriv`.
  obtain ⟨π, hπSz⟩ := efProof_of_botDerives fwd (fwdRefl_wf R instSize s n mA mB hs h8s)
    extDefs (vExtDefs_len R instSize s n mA mB M hs h8s)
    (vExtDefs_valid R instSize s n mA mB M hs h8s) bBot hBot
  have hMLen : M ≤ fwd.gates.length + (instSize + W_R) + (R.verifier instSize).gates.length := by
    dsimp only [M, C, efTFNPCombined, pairMultiCircuit, interpToMulti, composeSplitCircuit,
      substMultiCircuit, bwd, constTrueMultiCircuit, castAddMulti]
    simp only [List.length_append, List.length_map, List.length_finRange, List.length_nil, Nat.add_zero]
    omega
  -- Chain every builder step count linearly!
  have hExt0 : bExt.lines.length ≤ 0 + (1 + 100 * cnf.length) := by rw [Nat.zero_add]; exact lExt
  have hChain1 := add_step_le (add_step_le (add_step_le (add_step_le hExt0 lA) lB) lC) lVO
  have hChain2 := add_step_le (add_step_le (add_step_le lBT lVA) lVR) lVI
  have hChain3 := add_step_le lU lRep
  have hChain4 : bBot.lines.length + 6 ≤ bRep.lines.length + (12000 * G + 1110) := by
    clear * - lBot; omega
  have hChainAll := add_step_le (add_step_le (add_step_le hChain1 hChain2) hChain3) hChain4
  rw [Nat.zero_add, show C.gates.length = M from rfl] at hChainAll
  exact ⟨π, poly_reflection_active_bound R instSize s n hs h8s (bBot.lines.length + 6) M π.size
    hChainAll hMLen hπSz⟩

/-- Explicit polynomial reflection leading constant derived from `R`'s output-length and verifier
size constants `(cW, cV)`. -/
def cRefOf (cW cV : Nat) : Nat :=
  let C0 := max 1 (max cW cV)
  let D := 280 + 5 * C0
  5 * (240000000 * (D * D) + 4500000000 * D + 3400000000)

/-- Explicit polynomial reflection degree derived from `R`'s output-length and verifier size
exponents `(kW, kV)`. -/
def kRefOf (kW kV : Nat) : Nat :=
  let K0 := max 1 (max kW kV)
  3 * (K0 + 2) + 4

/-- Explicit-bounds polynomial reflection (`concreteEFTFNPCanonPair_poly_reflection_of_bounds`):
given explicit polynomial bounds `(cW, kW)` for `R.outLen` and `(cV, kV)`
for `R.verifier`, constructs `⟨EF, R⟩`-refutations of `((concreteEFTFNPCanonPair R).splitCNF n).toCNF`
of size at most `cRefOf cW cV * (n + 1) ^ kRefOf kW kV`. -/
theorem concreteEFTFNPCanonPair_poly_reflection_of_bounds (R : CircuitTFNP)
    (cW kW cV kV : Nat)
    (hWPoly : ∀ m : Nat, R.outLen m ≤ cW * (m + 1) ^ kW)
    (hVPoly : ∀ m : Nat, (R.verifier m).size ≤ cV * (m + 1) ^ kV) :
    ∀ n : Nat,
      ∃ π : EFTFNPProof R ((concreteEFTFNPCanonPair R).splitCNF n).toCNF,
        π.size ≤ cRefOf cW cV * (n + 1) ^ kRefOf kW kV := by
  let C0 := max 1 (max cW cV)
  let K0 := max 1 (max kW kV)
  let D := 280 + 5 * C0
  let cRef := 5 * (240000000 * (D * D) + 4500000000 * D + 3400000000)
  let kRef := 3 * (K0 + 2) + 4
  change ∀ n : Nat,
    ∃ π : EFTFNPProof R ((concreteEFTFNPCanonPair R).splitCNF n).toCNF,
      π.size ≤ cRef * (n + 1) ^ kRef
  intro n
  by_cases hn : n < 32
  · obtain ⟨π0, hπ0⟩ := poly_reflection_inactive R n
    have hAeq : (0 : Nat) = (concreteEFTFNPCanonPair R).witnessLenA n := by
      dsimp only [concreteEFTFNPCanonPair]; rw [sliceParams_lt hn]
    have hBeq : (0 : Nat) = (concreteEFTFNPCanonPair R).witnessLenB n := by
      dsimp only [concreteEFTFNPCanonPair, concreteWitLenB]; simp [hn]
    have hCA : castInterpCircuit (congrArg (· + n) hAeq) (constFalseCircuit (0 + n)) =
        (concreteEFTFNPCanonPair R).verifierA n := by
      dsimp only [concreteEFTFNPCanonPair]; simp [hn]
    have hCB : castInterpCircuit (congrArg (· + n) hBeq) (constFalseCircuit (0 + n)) =
        (concreteEFTFNPCanonPair R).verifierB n := by
      dsimp only [concreteEFTFNPCanonPair]; simp [hn]
    obtain ⟨π1, hπ1⟩ := efTFNPProof_eq_circuits hAeq hBeq hCA hCB π0
    dsimp only [DisjointNPVerifierPair.splitCNF]
    refine ⟨π1, ?_⟩
    have hPowPos : 1 ≤ (n + 1) ^ kRef := Nat.pow_pos (Nat.succ_pos n)
    have hcGe : 1200 ≤ cRef := by dsimp only [cRef, D, C0]; omega
    rw [hπ1]
    exact Nat.le_trans hπ0 (Nat.le_trans hcGe (Nat.le_mul_of_pos_right _ hPowPos))
  · let instSize := (sliceParams n).1
    let s := (sliceParams n).2
    have hs : 0 < s := sliceParams_pos hn
    have hBnd := sliceParams_bounds n
    have hInstLe : instSize ≤ n := hBnd.1
    have hsLe : s ≤ n := hBnd.2.1
    have h8s : 8 * (s * s) ≤ n := hBnd.2.2
    obtain ⟨π0, hπ0⟩ := poly_reflection_active R instSize s n hs h8s
    have hAeq : s = (concreteEFTFNPCanonPair R).witnessLenA n := rfl
    have hBeq : witLenB R instSize s = (concreteEFTFNPCanonPair R).witnessLenB n := by
      dsimp only [concreteEFTFNPCanonPair, concreteWitLenB, instSize, s]; simp [hn]
    have hCA : castInterpCircuit (congrArg (· + n) hAeq) (mkVerifierA s n hs h8s) =
        (concreteEFTFNPCanonPair R).verifierA n := by
      dsimp only [concreteEFTFNPCanonPair, s]; simp [hn]; rfl
    have hCB : castInterpCircuit (congrArg (· + n) hBeq) (mkVerifierB R instSize s n hs h8s) =
        (concreteEFTFNPCanonPair R).verifierB n := by
      dsimp only [concreteEFTFNPCanonPair, instSize, s]; simp [hn]
    obtain ⟨π1, hπ1⟩ := efTFNPProof_eq_circuits hAeq hBeq hCA hCB π0
    dsimp only [DisjointNPVerifierPair.splitCNF]
    refine ⟨π1, ?_⟩
    rw [hπ1]
    -- Polynomial bound in `P := (n + 1) ^ (K0 + 2)`.
    let P1 := n + 1; let P := P1 ^ (K0 + 2)
    let Ppos := Nat.succ_pos n
    have hPpos : 1 ≤ P := Nat.pow_pos Ppos
    have hn1P : n + 1 ≤ P := by
      simpa only [Nat.pow_one] using Nat.pow_le_pow_right Ppos (by omega : 1 ≤ K0 + 2)
    have hn2P : P1 * P1 ≤ P := by
      have : P1 ^ 2 ≤ P := Nat.pow_le_pow_right Ppos (by omega : 2 ≤ K0 + 2)
      simpa only [Nat.pow_two] using this
    have hWLe : R.outLen instSize ≤ C0 * P := by
      have h1 := hWPoly instSize
      have h2 : (instSize + 1) ^ kW ≤ P :=
        Nat.le_trans (Nat.pow_le_pow_left (by omega) kW) (Nat.pow_le_pow_right Ppos (by dsimp only [K0]; omega))
      exact Nat.le_trans h1 (Nat.mul_le_mul (by dsimp only [C0]; omega) h2)
    have hVLe : (R.verifier instSize).gates.length ≤ C0 * P := by
      have h0 : (R.verifier instSize).gates.length ≤ (R.verifier instSize).size := by dsimp only [InterpCircuit.size]; omega
      have h1 := Nat.le_trans h0 (hVPoly instSize)
      have h2 : (instSize + 1) ^ kV ≤ P :=
        Nat.le_trans (Nat.pow_le_pow_left (by omega) kV) (Nat.pow_le_pow_right Ppos (by dsimp only [K0]; omega))
      exact Nat.le_trans h1 (Nat.mul_le_mul (by dsimp only [C0]; omega) h2)
    have hTLe : dagBudgetConst * (s * s) ≤ 256 * P := by
      have hss : s * s ≤ P := Nat.le_trans (Nat.mul_le_mul (by omega) (by omega)) hn2P
      dsimp only [dagBudgetConst]; exact Nat.mul_le_mul_left 256 hss
    let VA := mkVerifierA s n hs h8s
    have hGLe : totalNodes R instSize s + 1 ≤ D * P := by
      dsimp only [totalNodes, pfBase, rBase, yNegBase,
        uNegBase, yBase, fwdBase, D]
      have h1 : 2 + 2 * s + (4 * s + 2 * instSize) + instSize + 1 ≤ 10 * P := by omega
      have h2 : 2 * R.outLen instSize + 3 * (R.verifier instSize).gates.length ≤ 5 * C0 * P := by
        rw [Nat.mul_assoc]; omega
      rw [Nat.add_mul]; omega
    have hMALe : (VA).gates.length ≤ 20 * (P * P) := by
      have h0 : (VA).gates.length ≤ (VA).size := by
        dsimp only [InterpCircuit.size]; omega
      have h1 := Nat.le_trans h0 (mkVerifierA_size_le s n hs h8s)
      have h2 : (8 * s + 10) * (2 + 2 * s) ≤ (10 * P1) * (2 * P1) :=
        Nat.mul_le_mul (by omega) (by omega)
      have h3 : (10 * P1) * (2 * P1) = 20 * (P1 * P1) := by
        rw [Nat.mul_assoc, Nat.mul_left_comm P1 2 P1, ← Nat.mul_assoc]
      have h4 : 20 * (P1 * P1) ≤ 20 * P := Nat.mul_le_mul_left 20 hn2P
      have h5 : 20 * P + 1 ≤ 20 * (P * P) := by
        have hP2 : 2 ≤ P := by
          have : 32 ≤ n := by omega
          omega
        have hPmul : 2 * P ≤ P * P := Nat.mul_le_mul_right P hP2
        omega
      omega
    let P2 := P * P; let P3 := P * P2; let D2 := D * D
    have hP2pos : 1 ≤ P2 := Nat.mul_le_mul hPpos hPpos
    have hP3pos : 1 ≤ P3 := Nat.mul_le_mul hPpos hP2pos
    have hP3pow : P3 ≤ P1 ^ kRef := by
      have hEq : P3 = P1 ^ (3 * (K0 + 2)) := by dsimp only [P3, P2, P]; rw [← Nat.pow_add, ← Nat.pow_add]; congr 1; omega
      rw [hEq]; exact Nat.pow_le_pow_right Ppos (by dsimp only [kRef]; omega)
    set G := totalNodes R instSize s; set T := dagBudgetConst * (s * s)
    let VB := mkVerifierB R instSize s n hs h8s; let YB := yBase instSize s
    let RV := (R.verifier instSize).gates.length; let WR := R.outLen instSize
    let MT := (300000 * (G * G) + 200000 * G + 20000 * (T * G) + 50000 * T + 51000) * T
    have hG2 : (G + 1) * (G + 1) ≤ D2 * P2 := by
      have := Nat.mul_le_mul hGLe hGLe; rw [Nat.mul_assoc, Nat.mul_left_comm P D P, ← Nat.mul_assoc] at this; exact this
    have hG2Le : G * G ≤ D2 * P2 := Nat.le_trans (Nat.mul_le_mul (Nat.le_succ G) (Nat.le_succ G)) hG2
    have hG2T : (G + 1) ^ 2 * T ≤ (256 * D2) * P3 := by
      rw [Nat.pow_two]; have := Nat.mul_le_mul hG2 hTLe
      rw [Nat.mul_assoc D2, Nat.mul_left_comm P2 256 P, Nat.mul_comm P2 P, ← Nat.mul_assoc D2 256, Nat.mul_comm D2 256] at this; exact this
    have hTG : T * G ≤ (256 * D) * P2 := by
      have := Nat.mul_le_mul hTLe (Nat.le_trans (Nat.le_succ G) hGLe)
      rw [Nat.mul_assoc 256, Nat.mul_left_comm P D P, ← Nat.mul_assoc 256 D] at this; exact this
    have hT1G1 : (T + 1) * (G + 1) ≤ (257 * D) * P2 := by
      have := Nat.mul_le_mul (by omega : T + 1 ≤ 257 * P) hGLe
      rw [Nat.mul_assoc 257, Nat.mul_left_comm P D P, ← Nat.mul_assoc 257 D] at this; exact this
    have hT1G1T : (T + 1) * (G + 1) * T ≤ (257 * 256 * D) * P3 := by
      have := Nat.mul_le_mul hT1G1 hTLe
      rw [Nat.mul_assoc (257 * D), Nat.mul_left_comm P2 256 P, Nat.mul_comm P2 P, ← Nat.mul_assoc (257 * D) 256, Nat.mul_right_comm 257 D 256] at this; exact this
    have hMBLe : VB.gates.length ≤ (52000 * D2 + 1000000 * D + 10) * P3 := by
      have h0 : VB.gates.length ≤ VB.size := by dsimp only [InterpCircuit.size]; omega
      have h1 : VB.gates.length ≤ 200 * ((G + 1) ^ 2 * T) + 14 * ((T + 1) * (G + 1) * T) + 6 * G + 2 := by
        have hraw := Nat.le_trans h0 (mkVerifierB_size_le R instSize s n hs h8s)
        change _ ≤ (200 * (G + 1) ^ 2 + 14 * (T + 1) * (G + 1)) * T + 6 * G + 2 at hraw
        rw [Nat.add_mul, Nat.mul_assoc 200, Nat.mul_assoc 14, Nat.mul_assoc 14] at hraw; exact hraw
      have hA : 200 * ((G + 1) ^ 2 * T) ≤ (51200 * D2) * P3 :=
        (Nat.mul_le_mul_left 200 hG2T).trans (by rw [← Nat.mul_assoc]; exact Nat.mul_le_mul_right _ (by omega))
      have hB : 14 * ((T + 1) * (G + 1) * T) ≤ (921088 * D) * P3 :=
        (Nat.mul_le_mul_left 14 hT1G1T).trans (by rw [← Nat.mul_assoc]; exact Nat.mul_le_mul_right _ (by omega))
      have hC : 6 * G + 2 ≤ (6 * D + 2) * P3 := by
        have hGP3 : G ≤ D * P3 := Nat.le_trans (Nat.le_trans (Nat.le_succ G) hGLe) (Nat.mul_le_mul_left D (Nat.le_mul_of_pos_right P hP2pos))
        rw [Nat.add_mul, Nat.mul_assoc]; omega
      have hSum : (51200 * D2) * P3 + (921088 * D) * P3 + (6 * D + 2) * P3 ≤ (52000 * D2 + 1000000 * D + 10) * P3 := by
        rw [← Nat.add_mul, ← Nat.add_mul]; exact Nat.mul_le_mul_right _ (by omega)
      omega
    have hMainTerm : MT ≤
        (76800000 * D2 + 1400000000 * D + 3300000000) * P3 := by
      have hG1 : G ≤ D * P2 := Nat.le_trans (Nat.le_trans (Nat.le_succ G) hGLe) (Nat.mul_le_mul_left D (Nat.le_mul_of_pos_right P hPpos))
      have hT1 : T ≤ 256 * P2 := Nat.le_trans hTLe (Nat.mul_le_mul_left 256 (Nat.le_mul_of_pos_right P hPpos))
      have hIn : 300000 * (G * G) + 200000 * G + 20000 * (T * G) + 50000 * T + 51000 ≤
          (300000 * D2 + 5320000 * D + 12851000) * P2 := by
        have a1 : 300000 * (G * G) ≤ (300000 * D2) * P2 := (Nat.mul_le_mul_left 300000 hG2Le).trans (by rw [← Nat.mul_assoc])
        have a2 : 200000 * G ≤ (200000 * D) * P2 := (Nat.mul_le_mul_left 200000 hG1).trans (by rw [← Nat.mul_assoc])
        have a3 : 20000 * (T * G) ≤ (5120000 * D) * P2 :=
          (Nat.mul_le_mul_left 20000 hTG).trans (by rw [← Nat.mul_assoc]; exact Nat.mul_le_mul_right _ (by omega))
        have a4 : 50000 * T ≤ 12800000 * P2 := (Nat.mul_le_mul_left 50000 hT1).trans (by rw [← Nat.mul_assoc])
        have a5 : 51000 ≤ 51000 * P2 := Nat.le_mul_of_pos_right 51000 hP2pos
        refine (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add a1 a2) a3) a4) a5).trans ?_
        generalize P2 = Q2; rw [← Nat.add_mul, ← Nat.add_mul, ← Nat.add_mul, ← Nat.add_mul]
        exact Nat.mul_le_mul_right Q2 (by clear * -; omega)
      have hMul := Nat.mul_le_mul hIn hTLe
      rw [Nat.mul_assoc _ P2, Nat.mul_left_comm P2 256 P, Nat.mul_comm P2 P, ← Nat.mul_assoc _ 256, Nat.mul_comm _ 256] at hMul
      exact Nat.le_trans hMul (Nat.mul_le_mul_right _ (by omega))
    have hP2LeP3 : P2 ≤ P3 := Nat.le_mul_of_pos_left P2 hPpos
    have hPLeP3 : P ≤ P3 := Nat.le_mul_of_pos_right P hP2pos
    have hGLeP3 : G ≤ D * P3 := Nat.le_trans (Nat.le_trans (Nat.le_succ G) hGLe) (Nat.mul_le_mul_left D hPLeP3)
    have hG2LeP3 : G * G ≤ D2 * P3 := Nat.le_trans hG2Le (Nat.mul_le_mul_left D2 hP2LeP3)
    have hyLeG : yBase instSize s ≤ G := by dsimp only [G, totalNodes, pfBase, rBase, yNegBase, uNegBase]; omega
    have hy2Le : YB * YB ≤ D2 * P3 := Nat.le_trans (Nat.mul_le_mul hyLeG hyLeG) hG2LeP3
    have hMA3 : VA.gates.length ≤ 20 * P3 := Nat.le_trans hMALe (Nat.mul_le_mul_left 20 hP2LeP3)
    have hV3 : RV ≤ D * P3 := Nat.le_trans hVLe (Nat.mul_le_mul (by dsimp only [D]; omega) hPLeP3)
    have hW3 : WR ≤ D * P3 := Nat.le_trans hWLe (Nat.mul_le_mul (by dsimp only [D]; omega) hPLeP3)
    have hI3 : instSize ≤ P3 := Nat.le_trans (by omega : instSize ≤ P) hPLeP3
    have hInner : G + MT +
        40000 * (G * G) + 60000 * G + 3000 * (VA.gates.length + VB.gates.length) +
        RV + 10 * YB * YB +
        5 * (instSize + WR) + 25000 ≤ (240000000 * D2 + 4500000000 * D + 3400000000) * P3 := by
      have t1 : 40000 * (G * G) ≤ (40000 * D2) * P3 := (Nat.mul_le_mul_left 40000 hG2LeP3).trans (by rw [← Nat.mul_assoc])
      have t2 : 60001 * G ≤ (60001 * D) * P3 := (Nat.mul_le_mul_left 60001 hGLeP3).trans (by rw [← Nat.mul_assoc])
      have t3 : 3000 * VB.gates.length ≤ (156000000 * D2 + 3000000000 * D + 30000) * P3 := by
        have := Nat.mul_le_mul_left 3000 hMBLe; rw [← Nat.mul_assoc] at this; exact Nat.le_trans this (Nat.mul_le_mul_right _ (by omega))
      have t4 : 10 * (YB * YB) ≤ (10 * D2) * P3 := (Nat.mul_le_mul_left 10 hy2Le).trans (by rw [← Nat.mul_assoc])
      have t5 : 3000 * VA.gates.length + 5 * instSize + 25000 ≤ 90000 * P3 := by
        have : 25000 ≤ 25000 * P3 := Nat.le_mul_of_pos_right 25000 hP3pos; omega
      have t6 : RV + 5 * WR ≤ (6 * D) * P3 := by rw [Nat.mul_assoc]; omega
      have hLHS : G + MT +
          40000 * (G * G) + 60000 * G + 3000 * (VA.gates.length + VB.gates.length) +
          RV + 10 * YB * YB +
          5 * (instSize + WR) + 25000 =
          MT +
          40000 * (G * G) + 60001 * G + 3000 * VB.gates.length +
          10 * (YB * YB) + (3000 * VA.gates.length + 5 * instSize + 25000) +
          (RV + 5 * WR) := by simp only [Nat.mul_add, Nat.mul_assoc]; omega
      rw [hLHS]
      have hTot := Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add
        hMainTerm t1) t2) t3) t4) t5) t6
      have hR1 : (76800000 * D2 + 1400000000 * D + 3300000000) * P3 +
          (40000 * D2) * P3 + (60001 * D) * P3 + (156000000 * D2 + 3000000000 * D + 30000) * P3 +
          (10 * D2) * P3 + 90000 * P3 + (6 * D) * P3 ≤ (240000000 * D2 + 4500000000 * D + 3400000000) * P3 := by
        generalize P3 = Q3
        rw [← Nat.add_mul, ← Nat.add_mul, ← Nat.add_mul, ← Nat.add_mul, ← Nat.add_mul, ← Nat.add_mul]
        exact Nat.mul_le_mul_right Q3 (by clear * -; omega)
      exact hTot.trans hR1
    exact Nat.le_trans hπ0 (Nat.le_trans (Nat.mul_le_mul_left 5 hInner)
      (by
        dsimp only [cRef]
        rw [Nat.mul_assoc]
        exact Nat.mul_le_mul_left 5 (Nat.mul_le_mul_left _ hP3pow)))

/-- Unconditional polynomial reflection (`concreteEFTFNPCanonPair_poly_reflection`):
for every circuit-verified TFNP problem `R : CircuitTFNP`, `⟨EF, R⟩`
refutes the disjointness tautologies `((concreteEFTFNPCanonPair R).splitCNF n).toCNF` in
polynomial size in `n`. -/
theorem concreteEFTFNPCanonPair_poly_reflection (R : CircuitTFNP) :
    ∃ cRef kRef : Nat, ∀ n : Nat,
      ∃ π : EFTFNPProof R ((concreteEFTFNPCanonPair R).splitCNF n).toCNF,
        π.size ≤ cRef * (n + 1) ^ kRef := by
  obtain ⟨cW, kW, hWPoly⟩ := R.outLen_poly
  obtain ⟨cV, kV, hVPoly⟩ := R.verifier_poly
  exact ⟨cRefOf cW cV, kRefOf kW kV,
    concreteEFTFNPCanonPair_poly_reflection_of_bounds R cW kW cV kV hWPoly hVPoly⟩
end Reflection

/-- `liftFormula` commutes with `fregeDisj`. -/
theorem liftFormula_fregeDisj {N : Nat} (E : Nat) (ds : List (FregeFormula N)) :
    liftFormula E (fregeDisj ds) = fregeDisj (ds.map (liftFormula E)) := by
  induction ds with
  | nil => rfl
  | cons d rest ih =>
      simp only [List.map_cons, fregeDisj, fregeOr, FregeFormula.neg, liftFormula, ih]

/-- Length of `efRun extDefs prev steps` equals `prev.length + steps.length`. -/
theorem efRun_length {N E : Nat} (extDefs prev : List (FregeFormula (N + E)))
    (steps : List (EFStep N E)) :
    (efRun extDefs prev steps).length = prev.length + steps.length := by
  induction steps generalizing prev with
  | nil => simp [efRun]
  | cons st rest ih =>
      simp only [efRun, ih, List.length_append, List.length_cons, List.length_nil]; omega

/-- Length of `filterMap` never exceeds the input list length. -/
theorem filterMap_length_le {α β : Type} (f : α → Option β) (xs : List α) :
    (xs.filterMap f).length ≤ xs.length := by
  induction xs with
  | nil => exact Nat.zero_le _
  | cons a rest ih =>
      dsimp only [List.filterMap]
      cases f a <;> simp only [List.length_cons] <;> omega

/-- Transport an `A`-side verifier acceptance at slice `m = encodeSliceLen instSize s0` into
`(concreteEFTFNPCanonPair R).verifierA m`. -/
theorem verifierA_at_encodeSliceLen (R : CircuitTFNP) (instSize s0 : Nat)
    (wA : Assignment (s0 + 1)) (z' : Assignment (encodeSliceLen instSize s0))
    (h8s : 8 * ((s0 + 1) * (s0 + 1)) ≤ encodeSliceLen instSize s0)
    (h : (mkVerifierA (s0 + 1) (encodeSliceLen instSize s0) (Nat.succ_pos s0) h8s).eval
      (concatAssign wA z') = true) :
    ∃ wA' : Assignment ((concreteEFTFNPCanonPair R).witnessLenA (encodeSliceLen instSize s0)),
      ((concreteEFTFNPCanonPair R).verifierA (encodeSliceLen instSize s0)).eval
        (concatAssign wA' z') = true := by
  let m := encodeSliceLen instSize s0
  have hge : ¬ m < 32 := by dsimp only [m, encodeSliceLen]; omega
  have hsEq : (sliceParams m).2 = s0 + 1 := congrArg Prod.snd (sliceParams_encodeSliceLen instSize s0)
  dsimp only [concreteEFTFNPCanonPair]
  split_ifs with hlt
  · exact absurd hlt hge
  · have hAux : ∀ (s' : Nat) (hs' : s' = s0 + 1) (hp : 0 < s') (hb : 8 * (s' * s') ≤ m),
        ∃ wA' : Assignment s', (mkVerifierA s' m hp hb).eval (concatAssign wA' z') = true := by
      intro s' hs' hp hb; subst hs'; exact ⟨wA, h⟩
    exact hAux (sliceParams m).2 hsEq (sliceParams_pos hge) (sliceParams_bounds m).2.2

/-- Transport a `B`-side verifier acceptance at slice `m = encodeSliceLen instSize s0` into
`(concreteEFTFNPCanonPair R).verifierB m`. -/
theorem verifierB_at_encodeSliceLen (R : CircuitTFNP) (instSize s0 : Nat)
    (wB : Assignment (witLenB R instSize (s0 + 1)))
    (z' : Assignment (encodeSliceLen instSize s0))
    (h8s : 8 * ((s0 + 1) * (s0 + 1)) ≤ encodeSliceLen instSize s0)
    (h : (mkVerifierB R instSize (s0 + 1) (encodeSliceLen instSize s0) (Nat.succ_pos s0) h8s).eval
      (concatAssign wB z') = true) :
    ∃ wB' : Assignment ((concreteEFTFNPCanonPair R).witnessLenB (encodeSliceLen instSize s0)),
      ((concreteEFTFNPCanonPair R).verifierB (encodeSliceLen instSize s0)).eval
        (concatAssign wB' z') = true := by
  let m := encodeSliceLen instSize s0
  have hge : ¬ m < 32 := by dsimp only [m, encodeSliceLen]; omega
  have hiEq : (sliceParams m).1 = instSize := congrArg Prod.fst (sliceParams_encodeSliceLen instSize s0)
  have hsEq : (sliceParams m).2 = s0 + 1 := congrArg Prod.snd (sliceParams_encodeSliceLen instSize s0)
  have hAux : ∀ (i' s' : Nat) (hi' : i' = instSize) (hs' : s' = s0 + 1)
      (hp : 0 < s') (hb : 8 * (s' * s') ≤ m)
      (wLen : Nat) (hwEq : witLenB R i' s' + m = wLen + m),
      ∃ wB' : Assignment wLen,
        (castInterpCircuit hwEq (mkVerifierB R i' s' m hp hb)).eval
          (concatAssign wB' z') = true := by
    intro i' s' hi' hs' hp hb wLen hwEq
    subst i'; subst s'
    have hwl : wLen = witLenB R instSize (s0 + 1) := by omega
    subst hwl
    refine ⟨wB, ?_⟩
    rw [castInterpCircuit_eval]
    exact h
  dsimp only [concreteEFTFNPCanonPair]
  split_ifs with hlt
  · exact absurd hlt hge
  · exact hAux (sliceParams m).1 (sliceParams m).2 hiEq hsEq (sliceParams_pos hge)
      (sliceParams_bounds m).2.2 (concreteWitLenB R m) (by simp [concreteWitLenB, hge])

/-- Quadratic upper bound on `cantorPair a b`: `cantorPair a b ≤ (a + b + 1) ^ 2`. -/
theorem cantorPair_le_sq (a b : Nat) : cantorPair a b ≤ (a + b + 1) ^ 2 := by
  dsimp only [cantorPair]
  have h1 : (a + b) * (a + b + 1) / 2 ≤ (a + b) * (a + b + 1) := Nat.div_le_self _ 2
  have h2 : (a + b + 1) ^ 2 = (a + b + 1) * (a + b + 1) := Nat.pow_two _
  have h3 : (a + b) * (a + b + 1) + a ≤ (a + b + 1) * (a + b + 1) := by
    rw [Nat.succ_mul]; omega
  omega

/-- Slice-length capacity `8 * (s0 + 1)^2 ≤ encodeSliceLen instSize s0`. -/
theorem eight_sq_le_encodeSliceLen (instSize s0 : Nat) :
    8 * ((s0 + 1) * (s0 + 1)) ≤ encodeSliceLen instSize s0 := by
  have h := (sliceParams_bounds (encodeSliceLen instSize s0)).2.2
  have hsp : (sliceParams (encodeSliceLen instSize s0)).2 = s0 + 1 :=
    congrArg Prod.snd (sliceParams_encodeSliceLen instSize s0)
  have hge : ¬ encodeSliceLen instSize s0 < 32 := by dsimp only [encodeSliceLen]; omega
  dsimp only [sliceParams] at h hsp
  simp only [hge, ↓reduceIte] at h hsp
  rw [hsp] at h
  exact h
end PNP.EFTFNPCanonicalPair
