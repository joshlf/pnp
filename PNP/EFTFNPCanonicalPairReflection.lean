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

set_option maxHeartbeats 1600000
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

namespace PNP.EFTFNPCanonicalPair

open PNP.FiniteSearch
open PNP.PigeonholeTreeResolution hiding Word
open PNP.DAGResolutionWidthSize
open PNP.BoundedDepthFregeAndInterpolation hiding Word
open PNP.HeytingRefutationLattice hiding Word
open PNP.ParallelKtAndWeakProofBarrier
open PNP.ExtendedFregeTFNPWitnessing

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
  obtain ⟨b5, e5, l5, hEq⟩ := dIffIntro b4 (((h1.mono e2).mono e3).mono e4) h2
  obtain ⟨b6, e6, l6, hR⟩ := dIffRefl b5 R
  obtain ⟨b7, e7, l7, hd⟩ := dIffCongrOr b6 (hEq.mono e6) hR
  exact ⟨b7, e1.trans (e2.trans (e3.trans (e4.trans (e5.trans (e6.trans e7))))), by omega, hd⟩

private theorem dOrBotR (b0 : EFBuilder hyps extDefs) (A : FregeFormula (n + m)) :
    Step b0 100 (fregeIff (fregeOr A .falsum) A) := by
  obtain ⟨b1, e1, l1, h1⟩ := dAxDN b0 A
  obtain ⟨b2, e2, l2, h2⟩ := dDNI b1 A
  obtain ⟨b3, e3, l3, hd⟩ := dIffIntro b2 (h1.mono e2) h2
  exact ⟨b3, e1.trans (e2.trans e3), by omega, hd⟩

private theorem dMuxListBot (b0 : EFBuilder hyps extDefs) (vs : List (FregeFormula (n + m))) :
    Step b0 (600 * vs.length + 60) (fregeIff (muxList (vs.map fun v => (.falsum, v))) .falsum) := by
  induction vs generalizing b0 with
  | nil => obtain ⟨b1, e1, l1, hd⟩ := dIffRefl b0 .falsum; exact ⟨b1, e1, by omega, hd⟩
  | cons v rest ih =>
      obtain ⟨b1, e1, l1, h1⟩ := dMuxBotL b0 v (muxList (rest.map fun u => (.falsum, u)))
      obtain ⟨b2, e2, l2, h2⟩ := ih b1
      obtain ⟨b3, e3, l3, hd⟩ := dIffTrans b2 (h1.mono e2) h2
      have hlen : b3.lines.length ≤ b0.lines.length + (600 * (v :: rest).length + 60) :=
        Nat.le_trans (add_step_le (add_step_le l1 l2) l3)
          (Nat.add_le_add_left (by simp only [List.length_cons, Nat.mul_add]; omega) _)
      exact ⟨b3, e1.trans (e2.trans e3), hlen, hd⟩

private theorem dMuxListCongr (b0 : EFBuilder hyps extDefs)
    (ps qs : List (FregeFormula (n + m) × FregeFormula (n + m))) (hlen : ps.length = qs.length)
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
            Nat.le_trans (add_step_le (add_step_le l1 l2) l3)
              (Nat.add_le_add_left (by simp only [List.length_cons, Nat.mul_add]; omega) _)
          exact ⟨b3, e1.trans (e2.trans e3), hstep, hd⟩

private theorem dMuxListConst (b0 : EFBuilder hyps extDefs) {G : Nat} (vS : Nat → FregeFormula (n + m))
    (idx : Nat) (ks : List (Fin G)) (hmem : idx ∈ ks.map Fin.val) (hnd : ks.Nodup) :
    Step b0 (3000 * ks.length + 300)
      (fregeIff (muxList (ks.map fun k => (if k.val = idx then fregeTop else .falsum, vS k.val))) (vS idx)) := by
  induction ks generalizing b0 with
  | nil => cases hmem
  | cons k rest ih =>
      have hnd' := List.nodup_cons.mp hnd
      by_cases hki : k.val = idx
      · subst hki
        have hNo : ∀ r ∈ rest, r.val ≠ k.val := fun r hr he => hnd'.1 (by have hEq : r = k := Fin.ext he; rw [hEq] at hr; exact hr)
        have hEqMap : rest.map (fun r => (if r.val = k.val then fregeTop else (.falsum : FregeFormula (n + m)), vS r.val)) =
            (rest.map fun r => vS r.val).map (fun v => ((.falsum : FregeFormula (n + m)), v)) := by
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
        obtain ⟨b6, e6, l6, h5⟩ := dIffTrans b5 ((((h1.mono e2).mono e3).mono e4).mono e5) (h3.mono e5)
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
          Nat.le_trans (add_step_le (add_step_le l1 l2) l3)
            (Nat.add_le_add_left (by simp only [List.length_cons, Nat.mul_add]; omega) _)
        exact ⟨b3, e1.trans (e2.trans e3), hstep, hd⟩

private theorem dMuxListAppendBot (b0 : EFBuilder hyps extDefs)
    (ps : List (FregeFormula (n + m) × FregeFormula (n + m))) (vs : List (FregeFormula (n + m))) :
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
      exact ⟨b3, e1.trans (e2.trans e3), by clear * - l1 l2 l3; simp only [List.length_cons]; omega, hd⟩

/-- Implication-guarded `muxList` congruence: from `∀ i, H → (p_i ↔ q_i)`, derives `H → (muxList p ↔ muxList q)`. -/
private theorem dImpMuxEq (b0 : EFBuilder hyps extDefs) (H : FregeFormula (n + m))
    (ps qs : List (FregeFormula (n + m) × FregeFormula (n + m))) (hlen : ps.length = qs.length)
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
          obtain ⟨b9, e9, l9, hd⟩ := dImpIffCongrImp b8 hNotAnd (((((hR.mono e2).mono e3).mono e4).mono e5).mono (e6.trans (e7.trans e8)))
          have hstep : b9.lines.length ≤ b0.lines.length + (2600 * (p :: ps).length + 100) :=
            Nat.le_trans (add_step_le (add_step_le (add_step_le (add_step_le (add_step_le (add_step_le (add_step_le (add_step_le l1 l2) l3) l4) l5) l6) l7) l8) l9)
              (Nat.add_le_add_left (by simp only [List.length_cons, Nat.mul_add]; omega) _)
          refine ⟨b9, e05.trans (e6.trans (e7.trans (e8.trans e9))), hstep, ?_⟩
          change Derives b9 (.imp H (fregeIff (fregeOr (fregeAnd p.1 p.2) (muxList ps)) (fregeOr (fregeAnd q.1 q.2) (muxList qs))))
          rw [← hp2]; exact hd

/-- Implication-guarded `muxList` semantic collapse: from `H → (⋁ m_i)` and `∀ i, H → m_i → (v_i ↔ Q)`,
derives `H → (muxList (m_i, v_i) ↔ Q)` in `O(|ps|)` steps! -/
private theorem dImpMuxCollapse (b0 : EFBuilder hyps extDefs) (H Q : FregeFormula (n + m))
    (ps : List (FregeFormula (n + m) × FregeFormula (n + m)))
    (hAny : Derives b0 (.imp H (ps.foldr (fun p acc => fregeOr p.1 acc) .falsum)))
    (hEach : ∀ p ∈ ps, Derives b0 (.imp H (.imp p.1 (fregeIff p.2 Q)))) :
    Step b0 (900 * ps.length + 300) (.imp H (fregeIff (muxList ps) Q)) := by
  -- Forward: `H → muxList ps → Q` (`O(|ps|)`).
  have hFwd : ∀ (xs : List (FregeFormula (n + m) × FregeFormula (n + m))) (b : EFBuilder hyps extDefs),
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
        obtain ⟨b7, e7, l7, hPQ⟩ := dImpSyll b6 (((((he p List.mem_cons_self).mono e1).mono e2).mono e3).mono (e4.trans (e5.trans e6))) hW1 -- `H → p.1 → (p.2 → Q)`
        -- `H → (p.1 ∧ p.2) → (p.2 → Q)` and `H → (p.1 ∧ p.2) → p.2`, so `H → (p.1 ∧ p.2) → Q`!
        obtain ⟨b8, e8, l8, hWL⟩ := dWeaken b7 (hEL.mono (e4.trans (e5.trans (e6.trans e7)))) H
        obtain ⟨b9, e9, l9, hAPQ⟩ := dImpSyll b8 hWL (hPQ.mono e8) -- `H → (p.1 ∧ p.2) → (p.2 → Q)`
        obtain ⟨b10, e10, l10, hWR⟩ := dWeaken b9 (((hER.mono (e5.trans (e6.trans e7))).mono e8).mono e9) H
        obtain ⟨b11, e11, l11, hS⟩ := dAxS b10 (fregeAnd p.1 p.2) p.2 Q
        obtain ⟨b12, e12, l12, hSW⟩ := dWeaken b11 hS H
        obtain ⟨b13, e13, l13, h1⟩ := dImpMP b12 hSW ((hAPQ.mono e10).mono (e11.trans e12))
        obtain ⟨b14, e14, l14, hP⟩ := dImpMP b13 h1 ((hWR.mono e11).mono (e12.trans e13)) -- `H → (p.1 ∧ p.2) → Q`
        -- Combine `hP : H → (p.1 ∧ p.2) → Q` and `hR : H → muxList rest → Q` into `H → (p.1 ∧ p.2 ∨ muxList rest) → Q`!
        let e114 := e2.trans (e3.trans (e4.trans (e5.trans (e6.trans (e7.trans (e8.trans (e9.trans (e10.trans (e11.trans (e12.trans (e13.trans e14)))))))))))
        obtain ⟨b15, e15, l15, hC1⟩ := dComp3 b14 (fregeAnd p.1 p.2) Q .falsum
        obtain ⟨b16, e16, l16, hSw1⟩ := dSwap b15 hC1 -- `((p.1∧p.2)→Q) → ¬Q → ¬(p.1∧p.2)`
        obtain ⟨b17, e17, l17, hA1⟩ := dSyll b16 ((hP.mono e15).mono e16) hSw1 -- `H → ¬Q → ¬(p.1∧p.2)`
        obtain ⟨b18, e18, l18, hC2⟩ := dComp3 b17 Q.neg (fregeAnd p.1 p.2).neg (muxList rest)
        obtain ⟨b19, e19, l19, hSw2⟩ := dSwap b18 hC2
        obtain ⟨b20, e20, l20, hA2⟩ := dSyll b19 ((hA1.mono e18).mono e19) hSw2 -- `H → ((p.1∧p.2) ∨ muxList rest) → ¬Q → muxList rest`
        -- Swap `H` and `((p.1∧p.2) ∨ muxList rest)`? Simpler: compose with `H → muxList rest → Q` via `dComp3 Q.neg (muxList rest) Q`!
        obtain ⟨b21, e21, l21, hC3⟩ := dComp3 b20 Q.neg (muxList rest) Q
        obtain ⟨b22, e22, l22, hR2⟩ := dSyll b21 ((hR.mono (e114.trans (e15.trans (e16.trans (e17.trans (e18.trans (e19.trans (e20.trans e21)))))))) ) hC3 -- `H → (¬Q → muxList rest) → (¬Q → Q)`
        obtain ⟨b23, e23, l23, hR3⟩ := dImpSyll b22 ((hA2.mono e21).mono e22) hR2 -- `H → (muxList (p::rest)) → (¬Q → Q)`
        obtain ⟨b24, e24, l24, hS2⟩ := dAxS b23 Q.neg Q .falsum
        obtain ⟨b25, e25, l25, hId⟩ := dId b24 Q.neg
        obtain ⟨b26, e26, l26, hNN⟩ := dMP b25 hId (hS2.mono e25)
        obtain ⟨b27, e27, l27, hDN⟩ := dAxDN b26 Q
        obtain ⟨b28, e28, l28, hQQ⟩ := dSyll b27 (hNN.mono e27) hDN -- `(¬Q → Q) → Q`
        obtain ⟨b29, e29, l29, hQQW⟩ := dWeaken b28 hQQ H
        obtain ⟨b30, e30, l30, hd⟩ := dImpSyll b29 (hR3.mono (e24.trans (e25.trans (e26.trans (e27.trans (e28.trans e29)))))) hQQW
        exact ⟨b30, e1.trans (e114.trans (e15.trans (e16.trans (e17.trans (e18.trans (e19.trans
          (e20.trans (e21.trans (e22.trans (e23.trans (e24.trans (e25.trans (e26.trans
            (e27.trans (e28.trans (e29.trans e30)))))))))))))))),
          by clear * - l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11 l12 l13 l14 l15 l16 l17 l18 l19 l20 l21 l22 l23 l24 l25 l26 l27 l28 l29 l30; simp only [List.length_cons]; omega, hd⟩
  -- Backward: `H → Q → muxList ps` from `H → (⋁ m_i)` (`O(|ps|)`).
  have hBwd : ∀ (xs : List (FregeFormula (n + m) × FregeFormula (n + m))) (b : EFBuilder hyps extDefs),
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
        let Goal := FregeFormula.imp Q (muxList (p :: rest))
        obtain ⟨b24, e24, l24, hC4⟩ := dComp3 b23 p.1 Goal .falsum
        obtain ⟨b25, e25, l25, hSw4⟩ := dSwap b24 hC4
        obtain ⟨b26, e26, l26, hB1⟩ := dSyll b25 ((hBranch1.mono (e19.trans (e20.trans (e21.trans (e22.trans (e23.trans e24)))))).mono e25) hSw4
        obtain ⟨b27, e27, l27, hC5⟩ := dComp3 b26 Goal.neg p.1.neg (rest.foldr (fun x acc => fregeOr x.1 acc) .falsum)
        obtain ⟨b28, e28, l28, hSw5⟩ := dSwap b27 hC5
        obtain ⟨b29, e29, l29, hB2⟩ := dSyll b28 ((hB1.mono e27).mono e28) hSw5
        obtain ⟨b30, e30, l30, hC6⟩ := dComp3 b29 Goal.neg (rest.foldr (fun x acc => fregeOr x.1 acc) .falsum) Goal
        obtain ⟨b31, e31, l31, hB3⟩ := dSyll b30 (hBranch2.mono (e24.trans (e25.trans (e26.trans (e27.trans (e28.trans (e29.trans e30))))))) hC6
        obtain ⟨b32, e32, l32, hB4⟩ := dImpSyll b31 ((hB2.mono e30).mono e31) hB3
        obtain ⟨b33, e33, l33, hS2⟩ := dAxS b32 Goal.neg Goal .falsum
        obtain ⟨b34, e34, l34, hId⟩ := dId b33 Goal.neg
        obtain ⟨b35, e35, l35, hNN⟩ := dMP b34 hId (hS2.mono e34)
        obtain ⟨b36, e36, l36, hDN⟩ := dAxDN b35 Goal
        obtain ⟨b37, e37, l37, hGG⟩ := dSyll b36 (hNN.mono e36) hDN
        obtain ⟨b38, e38, l38, hGGW⟩ := dWeaken b37 hGG H
        obtain ⟨b39, e39, l39, hd⟩ := dImpSyll b38 (hB4.mono (e33.trans (e34.trans (e35.trans (e36.trans (e37.trans e38)))))) hGGW
        let e2239 := e23.trans (e24.trans (e25.trans (e26.trans (e27.trans (e28.trans (e29.trans
          (e30.trans (e31.trans (e32.trans (e33.trans (e34.trans (e35.trans (e36.trans
            (e37.trans (e38.trans e39)))))))))))))))
        exact ⟨b39, e1.trans (e122.trans e2239),
          by clear * - l1 l2 l3 l4 l5 l6 l7 l7a l7b l8 l9 l10 l11 l12 l13 l14 l15 l16 l17 l18
               l19 l20 l21 l22 l23 l24 l25 l26 l27 l28 l29 l30 l31 l32 l33 l34 l35 l36 l37 l38 l39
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
  obtain ⟨b4, e4, l4, hF⟩ := dMP b3 (((hT.mono e2).mono e3)) hSw
  obtain ⟨b5, e5, l5, hB⟩ := dAxK b4 A fregeTop
  obtain ⟨b6, e6, l6, hd⟩ := dIffIntro b5 (hF.mono e5) hB
  exact ⟨b6, e1.trans (e2.trans (e3.trans (e4.trans (e5.trans e6)))),
    Nat.le_trans (add_step_le (add_step_le (add_step_le (add_step_le (add_step_le l1 l2) l3) l4) l5) l6)
      (Nat.add_le_add_left (by omega) _), hd⟩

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
      CBPrefix (DagLayout.cbSideA hs h8s hk i hi isR wires hwlen js cb hwf).cb gs →
      (∀ j : Fin k, Derives b0 (fregeIff (wF (wires[j.val]'(by omega))) (vS j))) →
      Step b0 (3000 * js.length + 60)
        (fregeIff (wF (DagLayout.cbSideA hs h8s hk i hi isR wires hwlen js cb hwf).wire)
          (muxList (js.map fun j =>
            (wF (.lit ⟨s + DagLayout.zChildBit s i j.val isR,
              by have := DagLayout.zChildBit_lt hs h8s hi (Nat.lt_trans j.isLt hk) isR; omega⟩ true),
             vS j)))) := by
  intro js; induction js with
  | nil =>
      intro _ _ b0 hInv _ _
      exact ⟨b0, Extends.refl b0, Nat.le_add_right _ _, hInv.constFalse⟩
  | cons j rest ih =>
      intro cb hwf b0 hInv hP hWS
      let wZ : InterpWire (s + n) := .lit ⟨s + DagLayout.zChildBit s i j.val isR,
        by have := DagLayout.zChildBit_lt hs h8s hi (Nat.lt_trans j.isLt hk) isR; omega⟩ true
      let wJ := wires[j.val]'(by omega)
      let r1 := cbAnd cb wZ wJ rfl (hwf wJ (List.getElem_mem _))
      let r2 := DagLayout.cbSideA hs h8s hk i hi isR wires hwlen rest r1.cb (fun w hw => r1.valid_old (hwf w hw))
      let r3 := cbOr r2.cb r1.wire r2.wire (r2.valid_old r1.wire_valid) r2.wire_valid
      have hP2 : CBPrefix r2.cb gs := CBPrefix.of_res r3 hP
      have hP1 : CBPrefix r1.cb gs := CBPrefix.of_res r2 hP2
      have hA := cbInv_and hInv cb wZ wJ rfl (hwf wJ (List.getElem_mem _)) hP1
      have hO := cbInv_or hInv r2.cb r1.wire r2.wire (r2.valid_old r1.wire_valid) r2.wire_valid hP
      obtain ⟨b1, e1, l1, hR⟩ := ih r1.cb (fun w hw => r1.valid_old (hwf w hw)) b0 hInv hP2 hWS
      obtain ⟨b2, e2, l2, hmRefl⟩ := dIffRefl b1 (wF wZ)
      obtain ⟨b3, e3, l3, hAC⟩ := dIffCongrAnd b2 hmRefl (((hWS j).mono e1).mono e2)
      obtain ⟨b4, e4, l4, hA1⟩ := dIffTrans b3 (((hA.mono e1).mono e2).mono e3) hAC
      obtain ⟨b5, e5, l5, hOC⟩ := dIffCongrOr b4 hA1 (((hR.mono e2).mono e3).mono e4)
      obtain ⟨b6, e6, l6, hd⟩ := dIffTrans b5 (((((hO.mono e1).mono e2).mono e3).mono e4).mono e5) hOC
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
  termToForm (by omega) (BoundedDepthFregeAndInterpolation.wireToTermA
    (nA := nA) (nB := nB) (nZ := nZ) (mA := mA) (mB := mB) wIn false)

/-- Wire-to-formula translation of `wireToTermB` into `FregeFormula (Ntot + E)`. -/
private def wFB {nA nB nZ mA mB w M E : Nat} (wIn : InterpWire (nB + nZ)) :
    FregeFormula ((((nA + mA) + (nB + mB) + nZ + w) + M) + E) :=
  termToForm (by omega) (BoundedDepthFregeAndInterpolation.wireToTermB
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
  · dsimp only [wFB, BoundedDepthFregeAndInterpolation.wireToTermB, termToForm]
    by_cases hv : v.val < nB
    · simp only [hv, ↓reduceDIte, Bool.false_eq_true, ↓reduceIte]
      cases sg <;> simp [formulaUsesVarsLt, FregeFormula.neg, BoundedDepthFregeAndInterpolation.splitVarY] <;> omega
    · simp only [hv, ↓reduceDIte, Bool.false_eq_true, ↓reduceIte]
      cases sg <;> simp [formulaUsesVarsLt, FregeFormula.neg, BoundedDepthFregeAndInterpolation.splitVarZ] <;> omega
  · simp [InterpWire.valid] at hu

/-- `wireToTermA` negation satisfies the `hNeg` requirement of `derives_circuitCBInv`. -/
private theorem wireToTermA_neg {nA nB nZ mA mB w M E : Nat}
    {hyps : List (FregeFormula (((nA + mA) + (nB + mB) + nZ + w) + M))}
    {extDefs : List (FregeFormula ((((nA + mA) + (nB + mB) + nZ + w) + M) + E))}
    (u : InterpWire (nA + nZ)) (b : EFBuilder hyps extDefs) :
    Step b 100 (fregeIff
      (termToForm (Ntot := ((nA + mA) + (nB + mB) + nZ + w) + M) (E := E) (by omega)
        (BoundedDepthFregeAndInterpolation.wireToTermA (nA := nA) (nB := nB) (nZ := nZ) (mA := mA) (mB := mB) u true))
      (termToForm (Ntot := ((nA + mA) + (nB + mB) + nZ + w) + M) (E := E) (by omega)
        (BoundedDepthFregeAndInterpolation.wireToTermA (nA := nA) (nB := nB) (nZ := nZ) (mA := mA) (mB := mB) u false)).neg) := by
  have hReflNeg : ∀ A : FregeFormula _, Step b 100 (fregeIff A A) := fun A => by
    obtain ⟨b1, e1, l1, h⟩ := dIffRefl b A; exact ⟨b1, e1, by omega, h⟩
  have hDN : ∀ A : FregeFormula _, Step b 100 (fregeIff A A.neg.neg) := fun A => by
    obtain ⟨b1, e1, l1, h1⟩ := dDNI b A
    obtain ⟨b2, e2, l2, h2⟩ := dAxDN b1 A
    obtain ⟨b3, e3, l3, hd⟩ := dIffIntro b2 (h1.mono e2) h2
    exact ⟨b3, e1.trans (e2.trans e3), by omega, hd⟩
  have hTNotF : Step b 100 (fregeIff fregeTop FregeFormula.falsum.neg) := hReflNeg _
  have hFNotT : Step b 100 (fregeIff .falsum fregeTop.neg) := by
    obtain ⟨b1, e1, l1, h1⟩ := dExFalso b fregeTop.neg
    obtain ⟨b2, e2, l2, hT⟩ := dTop b1
    obtain ⟨b3, e3, l3, hId⟩ := dId b2 fregeTop.neg
    obtain ⟨b4, e4, l4, hSw⟩ := dSwap b3 hId
    obtain ⟨b5, e5, l5, h2⟩ := dMP b4 ((hT.mono e3).mono e4) hSw
    obtain ⟨b6, e6, l6, hd⟩ := dIffIntro b5 (h1.mono (e2.trans (e3.trans (e4.trans e5)))) h2
    exact ⟨b6, e1.trans (e2.trans (e3.trans (e4.trans (e5.trans e6)))), by omega, hd⟩
  rcases u with (_ | _) | ⟨v, (_ | _)⟩ | idx
  · exact hTNotF
  · exact hFNotT
  · dsimp only [BoundedDepthFregeAndInterpolation.wireToTermA]
    by_cases hv : v.val < nA <;>
      simp only [hv, ↓reduceDIte, termToForm, Bool.not_false, Bool.false_eq_true, ↓reduceIte] <;>
      exact hDN _
  · dsimp only [BoundedDepthFregeAndInterpolation.wireToTermA]
    by_cases hv : v.val < nA <;>
      simp only [hv, ↓reduceDIte, termToForm, Bool.not_true, Bool.false_eq_true, ↓reduceIte] <;>
      exact hReflNeg _
  · dsimp only [BoundedDepthFregeAndInterpolation.wireToTermA]
    by_cases hi : idx < mA
    · simp only [hi, ↓reduceDIte, termToForm, Bool.not_false, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      exact hReflNeg _
    · simp only [hi, ↓reduceDIte, termToForm]
      exact hTNotF

/-- `wireToTermB` negation satisfies the `hNeg` requirement of `derives_circuitCBInv`. -/
private theorem wireToTermB_neg {nA nB nZ mA mB w M E : Nat}
    {hyps : List (FregeFormula (((nA + mA) + (nB + mB) + nZ + w) + M))}
    {extDefs : List (FregeFormula ((((nA + mA) + (nB + mB) + nZ + w) + M) + E))}
    (u : InterpWire (nB + nZ)) (b : EFBuilder hyps extDefs) :
    Step b 100 (fregeIff
      (termToForm (Ntot := ((nA + mA) + (nB + mB) + nZ + w) + M) (E := E) (by omega)
        (BoundedDepthFregeAndInterpolation.wireToTermB (nA := nA) (nB := nB) (nZ := nZ) (mA := mA) (mB := mB) u true))
      (termToForm (Ntot := ((nA + mA) + (nB + mB) + nZ + w) + M) (E := E) (by omega)
        (BoundedDepthFregeAndInterpolation.wireToTermB (nA := nA) (nB := nB) (nZ := nZ) (mA := mA) (mB := mB) u false)).neg) := by
  have hReflNeg : ∀ A : FregeFormula _, Step b 100 (fregeIff A A) := fun A => by
    obtain ⟨b1, e1, l1, h⟩ := dIffRefl b A; exact ⟨b1, e1, by omega, h⟩
  have hDN : ∀ A : FregeFormula _, Step b 100 (fregeIff A A.neg.neg) := fun A => by
    obtain ⟨b1, e1, l1, h1⟩ := dDNI b A
    obtain ⟨b2, e2, l2, h2⟩ := dAxDN b1 A
    obtain ⟨b3, e3, l3, hd⟩ := dIffIntro b2 (h1.mono e2) h2
    exact ⟨b3, e1.trans (e2.trans e3), by omega, hd⟩
  have hTNotF : Step b 100 (fregeIff fregeTop FregeFormula.falsum.neg) := hReflNeg _
  have hFNotT : Step b 100 (fregeIff .falsum fregeTop.neg) := by
    obtain ⟨b1, e1, l1, h1⟩ := dExFalso b fregeTop.neg
    obtain ⟨b2, e2, l2, hT⟩ := dTop b1
    obtain ⟨b3, e3, l3, hId⟩ := dId b2 fregeTop.neg
    obtain ⟨b4, e4, l4, hSw⟩ := dSwap b3 hId
    obtain ⟨b5, e5, l5, h2⟩ := dMP b4 ((hT.mono e3).mono e4) hSw
    obtain ⟨b6, e6, l6, hd⟩ := dIffIntro b5 (h1.mono (e2.trans (e3.trans (e4.trans e5)))) h2
    exact ⟨b6, e1.trans (e2.trans (e3.trans (e4.trans (e5.trans e6)))), by omega, hd⟩
  rcases u with (_ | _) | ⟨v, (_ | _)⟩ | idx
  · exact hTNotF
  · exact hFNotT
  · dsimp only [BoundedDepthFregeAndInterpolation.wireToTermB]
    by_cases hv : v.val < nB <;>
      simp only [hv, ↓reduceDIte, termToForm, Bool.not_false, Bool.false_eq_true, ↓reduceIte] <;>
      exact hDN _
  · dsimp only [BoundedDepthFregeAndInterpolation.wireToTermB]
    by_cases hv : v.val < nB <;>
      simp only [hv, ↓reduceDIte, termToForm, Bool.not_true, Bool.false_eq_true, ↓reduceIte] <;>
      exact hReflNeg _
  · dsimp only [BoundedDepthFregeAndInterpolation.wireToTermB]
    by_cases hi : idx < mB
    · simp only [hi, ↓reduceDIte, termToForm, Bool.not_false, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      exact hReflNeg _
    · simp only [hi, ↓reduceDIte, termToForm]
      exact hTNotF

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
    (hg : g < DagLayout.totalNodes R instSize s) :
    FregeFormula ((((s + mA) + (DagLayout.witLenB R instSize s + mB) + n + R.outLen instSize) + M) +
      DagLayout.totalNodes R instSize s) :=
  muxList ((List.finRange g).map fun j =>
    (wFB (nA := s) (nB := DagLayout.witLenB R instSize s) (nZ := n) (mA := mA) (mB := mB)
       (w := R.outLen instSize) (M := M) (E := DagLayout.totalNodes R instSize s)
       (DagLayout.childMaskWire R instSize s n hs h8s isR g hg ⟨j.val, Nat.lt_trans j.isLt hg⟩),
     vF (((s + mA) + (DagLayout.witLenB R instSize s + mB) + n + R.outLen instSize) + M)
       (DagLayout.totalNodes R instSize s) j.val))

/-- Defining formula for DAG node `g < totalNodes R instSize s`, referencing only nodes `< g`. -/
private def vDef (R : CircuitTFNP) (instSize s n mA mB M : Nat)
    (hs : 0 < s) (h8s : 8 * (s * s) ≤ n) (g : Nat) (hg : g < DagLayout.totalNodes R instSize s) :
    FregeFormula ((((s + mA) + (DagLayout.witLenB R instSize s + mB) + n + R.outLen instSize) + M) +
      DagLayout.totalNodes R instSize s) :=
  let N0 := (s + mA) + (DagLayout.witLenB R instSize s + mB) + n
  let Ntot := (N0 + R.outLen instSize) + M
  let G := DagLayout.totalNodes R instSize s
  match DagLayout.nodeKind R instSize s g with
  | .leaf =>
      if h0 : g = 0 then .falsum
      else if h2 : g < DagLayout.aGateBase s then .var ⟨g - 2, by dsimp only [DagLayout.aGateBase] at h2; omega⟩
      else if hY : DagLayout.yBase instSize s ≤ g ∧ g < DagLayout.uNegBase R instSize s then
        .var ⟨N0 + (g - DagLayout.yBase instSize s), by
          dsimp only [DagLayout.uNegBase] at hY; omega⟩
      else .falsum
  | .fixed l r => .imp (vF Ntot G l) (vF Ntot G r)
  | .aGate _ => .imp (childMux R instSize s n mA mB M hs h8s false g hg)
                     (childMux R instSize s n mA mB M hs h8s true g hg)
  | .wit _ => .imp (childMux R instSize s n mA mB M hs h8s false g hg)
                   (childMux R instSize s n mA mB M hs h8s true g hg)

/-- List of `G = totalNodes R instSize s` acyclic extension definitions for the reflection proof. -/
private def vExtDefs (R : CircuitTFNP) (instSize s n mA mB M : Nat)
    (hs : 0 < s) (h8s : 8 * (s * s) ≤ n) :
    List (FregeFormula ((((s + mA) + (DagLayout.witLenB R instSize s + mB) + n + R.outLen instSize) + M) +
      DagLayout.totalNodes R instSize s)) :=
  (List.finRange (DagLayout.totalNodes R instSize s)).map fun g =>
    vDef R instSize s n mA mB M hs h8s g.val g.isLt

private theorem vExtDefs_len (R : CircuitTFNP) (instSize s n mA mB M : Nat)
    (hs : 0 < s) (h8s : 8 * (s * s) ≤ n) :
    (vExtDefs R instSize s n mA mB M hs h8s).length = DagLayout.totalNodes R instSize s := by
  simp [vExtDefs]

private theorem vExtDefs_valid (R : CircuitTFNP) (instSize s n mA mB M : Nat)
    (hs : 0 < s) (h8s : 8 * (s * s) ≤ n) :
    extDefsValid (((s + mA) + (DagLayout.witLenB R instSize s + mB) + n + R.outLen instSize) + M)
      (DagLayout.totalNodes R instSize s) 0 (vExtDefs R instSize s n mA mB M hs h8s) = true := by
  let N0 := (s + mA) + (DagLayout.witLenB R instSize s + mB) + n
  let Ntot := (N0 + R.outLen instSize) + M
  let G := DagLayout.totalNodes R instSize s
  have hVBound : ∀ (k g : Nat), k < g → formulaUsesVarsLt (Ntot + g) (vF Ntot G k) = true := fun k g hkg => by
    dsimp only [vF]; split_ifs
    · simp only [formulaUsesVarsLt, decide_eq_true_eq]; omega
    · rfl
  have hChildBound : ∀ (isR : Bool) (g : Nat) (hg : g < G),
      formulaUsesVarsLt (Ntot + g) (childMux R instSize s n mA mB M hs h8s isR g hg) = true := fun isR g hg => by
    refine muxList_varBound _ fun p hp => ?_
    obtain ⟨j, _, rfl⟩ := List.mem_map.mp hp
    exact ⟨wFB_valid0_varBound _ (DagLayout.childMaskWire_valid R instSize s n hs h8s isR g hg _) _ (Nat.le_add_right _ _),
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
        have hInv := DagLayout.nodeKind_inv R instSize s g.val g.isLt
        dsimp only [vDef]
        cases hnk : DagLayout.nodeKind R instSize s g.val with
        | leaf =>
            dsimp only; split_ifs with h0 h2 hY
            · rfl
            · simp only [formulaUsesVarsLt, decide_eq_true_eq]; dsimp only [DagLayout.aGateBase] at h2; omega
            · simp only [formulaUsesVarsLt, decide_eq_true_eq]; dsimp only [DagLayout.uNegBase] at hY; omega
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
    (hs : 0 < s) (h8s : 8 * (s * s) ≤ n) (g : Nat) (hg : g < DagLayout.totalNodes R instSize s) :
    GetElem.getElem (vExtDefs R instSize s n mA mB M hs h8s) g (by rw [vExtDefs_len]; exact hg) =
      vDef R instSize s n mA mB M hs h8s g hg := by
  simp [vExtDefs]

/-- For every node `g < totalNodes` with `(nodeKind g).isImp = true`, derives
`vF g ↔ (muxAll (childMaskWire false g) → muxAll (childMaskWire true g))` in `O(G)` steps. -/
private theorem derives_vImpNode (R : CircuitTFNP) (instSize s n mA mB M : Nat)
    (hs : 0 < s) (h8s : 8 * (s * s) ≤ n)
    {hyps : List (FregeFormula (((s + mA) + (DagLayout.witLenB R instSize s + mB) + n + R.outLen instSize) + M))}
    (b0 : EFBuilder hyps (vExtDefs R instSize s n mA mB M hs h8s))
    (g : Nat) (hg : g < DagLayout.totalNodes R instSize s)
    (hImp : (DagLayout.nodeKind R instSize s g).isImp = true) :
    let N0 := (s + mA) + (DagLayout.witLenB R instSize s + mB) + n
    let Ntot := (N0 + R.outLen instSize) + M
    let G := DagLayout.totalNodes R instSize s
    Step b0 (7000 * G + 1500)
      (fregeIff (vF Ntot G g)
        (.imp (muxAll (nA := s) (nB := DagLayout.witLenB R instSize s) (nZ := n) (mA := mA) (mB := mB)
                (w := R.outLen instSize) (M := M) (DagLayout.childMaskWire R instSize s n hs h8s false g hg))
              (muxAll (nA := s) (nB := DagLayout.witLenB R instSize s) (nZ := n) (mA := mA) (mB := mB)
                (w := R.outLen instSize) (M := M) (DagLayout.childMaskWire R instSize s n hs h8s true g hg)))) := by
  let N0 := (s + mA) + (DagLayout.witLenB R instSize s + mB) + n
  let Ntot := (N0 + R.outLen instSize) + M
  let G := DagLayout.totalNodes R instSize s
  obtain ⟨b1, e1, l1, hExt⟩ := dExtIff (vExtDefs_len R instSize s n mA mB M hs h8s) b0 g hg
  have hDefEq := vExtDefs_getElem R instSize s n mA mB M hs h8s g hg
  have hvEq : vF Ntot G g = .var ⟨Ntot + g, by omega⟩ := by dsimp only [vF]; rw [dite_eq_left_of_eq_true (eq_true hg)]
  rw [hDefEq, ← hvEq] at hExt
  have hInv := DagLayout.nodeKind_inv R instSize s g hg
  have hSideMux : ∀ (isR : Bool), (∃ i, DagLayout.nodeKind R instSize s g = .aGate i) ∨
      (∃ wIdx, DagLayout.nodeKind R instSize s g = .wit wIdx) →
      ∀ (b : EFBuilder hyps (vExtDefs R instSize s n mA mB M hs h8s)),
      Step b (1900 * G + 300)
        (fregeIff (muxAll (nA := s) (nB := DagLayout.witLenB R instSize s) (nZ := n) (mA := mA) (mB := mB)
            (w := R.outLen instSize) (M := M) (DagLayout.childMaskWire R instSize s n hs h8s isR g hg))
          (childMux R instSize s n mA mB M hs h8s isR g hg)) := fun isR hKind b => by
    have hSplit : List.finRange G =
        (List.finRange g).map (fun j => ⟨j.val, Nat.lt_trans j.isLt hg⟩) ++
        (List.finRange (G - g)).map (fun j => ⟨g + j.val, by omega⟩) := by
      refine List.ext_getElem (by simp; omega) fun idx hi1 hi2 => ?_
      simp only [List.getElem_finRange]
      by_cases hlt : idx < g
      · rw [List.getElem_append_left (by simp [hlt]), List.getElem_map, List.getElem_finRange]; rfl
      · rw [List.getElem_append_right (by simp; omega), List.getElem_map, List.getElem_finRange]
        simp only [List.length_map, List.length_finRange]; apply Fin.ext; dsimp; omega
    have hTailFalse : ∀ (j : Fin (G - g)),
        wFB (nA := s) (nB := DagLayout.witLenB R instSize s) (nZ := n) (mA := mA) (mB := mB)
          (w := R.outLen instSize) (M := M) (E := G)
          (DagLayout.childMaskWire R instSize s n hs h8s isR g hg ⟨g + j.val, by omega⟩) = .falsum := fun j => by
      dsimp only [DagLayout.childMaskWire]
      rcases hKind with ⟨i, hnk⟩ | ⟨wIdx, hnk⟩
      · rw [hnk]; dsimp only
        have hno : ¬ (i < s ∧ g + j.val < g ∧ g + j.val < 2 + 2 * s) := by omega
        rw [dite_eq_right_of_eq_false (eq_false hno)]; rfl
      · rw [hnk]; dsimp only
        have hno : ¬ (wIdx < (4 * s + 2 * instSize) + dagBudgetConst * (s * s) ∧ g + j.val < g) := by omega
        rw [dite_eq_right_of_eq_false (eq_false hno)]; rfl
    have hMapEq : ((List.finRange G).map fun j =>
          (wFB (nA := s) (nB := DagLayout.witLenB R instSize s) (nZ := n) (mA := mA) (mB := mB)
            (w := R.outLen instSize) (M := M) (E := G) (DagLayout.childMaskWire R instSize s n hs h8s isR g hg j),
           vF Ntot G j.val)) =
        ((List.finRange g).map fun j =>
          (wFB (nA := s) (nB := DagLayout.witLenB R instSize s) (nZ := n) (mA := mA) (mB := mB)
            (w := R.outLen instSize) (M := M) (E := G)
            (DagLayout.childMaskWire R instSize s n hs h8s isR g hg ⟨j.val, Nat.lt_trans j.isLt hg⟩),
           vF Ntot G j.val)) ++
        ((List.finRange (G - g)).map fun j => vF Ntot G (g + j.val)).map (fun v => ((.falsum : FregeFormula (Ntot + G)), v)) := by
      rw [hSplit, List.map_append, List.map_map, List.map_map, List.map_map]
      congr 1; refine List.map_congr_left fun j _ => ?_
      dsimp only [Function.comp]; rw [hTailFalse j]
    dsimp only [muxAll, childMux]
    rw [hMapEq]
    obtain ⟨b2, e2, l2, hd⟩ := dMuxListAppendBot b
      ((List.finRange g).map fun j =>
        (wFB (nA := s) (nB := DagLayout.witLenB R instSize s) (nZ := n) (mA := mA) (mB := mB)
          (w := R.outLen instSize) (M := M) (E := G)
          (DagLayout.childMaskWire R instSize s n hs h8s isR g hg ⟨j.val, Nat.lt_trans j.isLt hg⟩),
         vF Ntot G j.val))
      ((List.finRange (G - g)).map fun j => vF Ntot G (g + j.val))
    simp only [List.length_map, List.length_finRange] at l2
    exact ⟨b2, e2, by clear * - l2 hg; omega, hd⟩
  cases hnk : DagLayout.nodeKind R instSize s g with
  | leaf => rw [hnk] at hImp; cases hImp
  | fixed l r =>
      obtain ⟨hl, hr⟩ := hInv.1 l r hnk
      have hLMap : ∀ (isR : Bool) (idx : Nat), idx = cond isR r l →
          ((List.finRange G).map fun j =>
            (wFB (nA := s) (nB := DagLayout.witLenB R instSize s) (nZ := n) (mA := mA) (mB := mB)
              (w := R.outLen instSize) (M := M) (E := G) (DagLayout.childMaskWire R instSize s n hs h8s isR g hg j),
             vF Ntot G j.val)) =
          (List.finRange G).map (fun k => (if k.val = idx then fregeTop else (.falsum : FregeFormula (Ntot + G)), vF Ntot G k.val)) := by
        intro isR idx hidx; refine List.map_congr_left fun k _ => ?_
        dsimp only [DagLayout.childMaskWire]; rw [hnk]; dsimp only; rw [← hidx]
        dsimp only [DagLayout.constMaskWire, wFB, BoundedDepthFregeAndInterpolation.wireToTermB, termToForm]
        by_cases hk : k.val = idx <;> simp [hk]
      have hMemL : l ∈ (List.finRange G).map Fin.val := List.mem_map.mpr ⟨⟨l, Nat.lt_trans hl hg⟩, List.mem_finRange _, rfl⟩
      have hMemR : r ∈ (List.finRange G).map Fin.val := List.mem_map.mpr ⟨⟨r, Nat.lt_trans hr hg⟩, List.mem_finRange _, rfl⟩
      obtain ⟨b2, e2, l2, hML⟩ := dMuxListConst b1 (vF Ntot G) l (List.finRange G) hMemL (List.nodup_finRange G)
      obtain ⟨b3, e3, l3, hMR⟩ := dMuxListConst b2 (vF Ntot G) r (List.finRange G) hMemR (List.nodup_finRange G)
      rw [← hLMap false l rfl] at hML; rw [← hLMap true r rfl] at hMR
      obtain ⟨b4, e4, l4, hMLs⟩ := dIffSymm b3 (hML.mono e3)
      obtain ⟨b5, e5, l5, hMRs⟩ := dIffSymm b4 (hMR.mono e4)
      obtain ⟨b6, e6, l6, hImpIff⟩ := dIffCongrImp b5 (hMLs.mono e5) hMRs
      have hvDefFixed : vDef R instSize s n mA mB M hs h8s g hg = .imp (vF Ntot G l) (vF Ntot G r) := by
        dsimp only [vDef]; rw [hnk]
      rw [hvDefFixed] at hExt
      obtain ⟨b7, e7, l7, hd⟩ := dIffTrans b6
        ((((((hExt.mono e2).mono e3).mono e4).mono e5).mono e6)) hImpIff
      simp only [List.length_finRange] at l2 l3
      exact ⟨b7, e1.trans (e2.trans (e3.trans (e4.trans (e5.trans (e6.trans e7))))),
        Nat.le_trans (add_step_le (add_step_le (add_step_le (add_step_le (add_step_le (add_step_le l1 l2) l3) l4) l5) l6) l7)
          (Nat.add_le_add_left (by omega) _), hd⟩
  | aGate i =>
      obtain ⟨b2, e2, l2, hML⟩ := hSideMux false (Or.inl ⟨i, hnk⟩) b1
      obtain ⟨b3, e3, l3, hMR⟩ := hSideMux true (Or.inl ⟨i, hnk⟩) b2
      obtain ⟨b4, e4, l4, hMLs⟩ := dIffSymm b3 (hML.mono e3)
      obtain ⟨b5, e5, l5, hMRs⟩ := dIffSymm b4 (hMR.mono e4)
      obtain ⟨b6, e6, l6, hImpIff⟩ := dIffCongrImp b5 (hMLs.mono e5) hMRs
      have hvDefA : vDef R instSize s n mA mB M hs h8s g hg =
          .imp (childMux R instSize s n mA mB M hs h8s false g hg)
               (childMux R instSize s n mA mB M hs h8s true g hg) := by
        dsimp only [vDef]; rw [hnk]
      rw [hvDefA] at hExt
      obtain ⟨b7, e7, l7, hd⟩ := dIffTrans b6
        ((((((hExt.mono e2).mono e3).mono e4).mono e5).mono e6)) hImpIff
      exact ⟨b7, e1.trans (e2.trans (e3.trans (e4.trans (e5.trans (e6.trans e7))))),
        Nat.le_trans (add_step_le (add_step_le (add_step_le (add_step_le (add_step_le (add_step_le l1 l2) l3) l4) l5) l6) l7)
          (Nat.add_le_add_left (by omega) _), hd⟩
  | wit wIdx =>
      obtain ⟨b2, e2, l2, hML⟩ := hSideMux false (Or.inr ⟨wIdx, hnk⟩) b1
      obtain ⟨b3, e3, l3, hMR⟩ := hSideMux true (Or.inr ⟨wIdx, hnk⟩) b2
      obtain ⟨b4, e4, l4, hMLs⟩ := dIffSymm b3 (hML.mono e3)
      obtain ⟨b5, e5, l5, hMRs⟩ := dIffSymm b4 (hMR.mono e4)
      obtain ⟨b6, e6, l6, hImpIff⟩ := dIffCongrImp b5 (hMLs.mono e5) hMRs
      have hvDefW : vDef R instSize s n mA mB M hs h8s g hg =
          .imp (childMux R instSize s n mA mB M hs h8s false g hg)
               (childMux R instSize s n mA mB M hs h8s true g hg) := by
        dsimp only [vDef]; rw [hnk]
      rw [hvDefW] at hExt
      obtain ⟨b7, e7, l7, hd⟩ := dIffTrans b6
        ((((((hExt.mono e2).mono e3).mono e4).mono e5).mono e6)) hImpIff
      exact ⟨b7, e1.trans (e2.trans (e3.trans (e4.trans (e5.trans (e6.trans e7))))),
        Nat.le_trans (add_step_le (add_step_le (add_step_le (add_step_le (add_step_le (add_step_le l1 l2) l3) l4) l5) l6) l7)
          (Nat.add_le_add_left (by omega) _), hd⟩

/-- Derives `vF 0 ↔ ⊥` and `vF 1 ↔ ⊤` in `600` steps. -/
private theorem derives_vBotTop (R : CircuitTFNP) (instSize s n mA mB M : Nat)
    (hs : 0 < s) (h8s : 8 * (s * s) ≤ n)
    {hyps : List (FregeFormula (((s + mA) + (DagLayout.witLenB R instSize s + mB) + n + R.outLen instSize) + M))}
    (b0 : EFBuilder hyps (vExtDefs R instSize s n mA mB M hs h8s)) :
    let N0 := (s + mA) + (DagLayout.witLenB R instSize s + mB) + n
    let Ntot := (N0 + R.outLen instSize) + M
    let G := DagLayout.totalNodes R instSize s
    ∃ b, Extends b0 b ∧ b.lines.length ≤ b0.lines.length + 800 ∧
      Derives b (fregeIff (vF Ntot G 0) .falsum) ∧
      Derives b (fregeIff (vF Ntot G 1) fregeTop) := by
  let N0 := (s + mA) + (DagLayout.witLenB R instSize s + mB) + n
  let Ntot := (N0 + R.outLen instSize) + M
  let G := DagLayout.totalNodes R instSize s
  have h0 : 0 < G := DagLayout.botNode_lt R instSize s
  have h1 : 1 < G := by
    dsimp only [G, DagLayout.totalNodes, DagLayout.pfBase, DagLayout.rBase, DagLayout.yNegBase,
      DagLayout.uNegBase, DagLayout.yBase, DagLayout.fwdBase]; omega
  obtain ⟨b1, e1, l1, hE0⟩ := dExtIff (vExtDefs_len R instSize s n mA mB M hs h8s) b0 0 h0
  have hD0 : vDef R instSize s n mA mB M hs h8s 0 h0 = .falsum := by
    simp [vDef, DagLayout.nodeKind]
  have hv0 : vF Ntot G 0 = .var ⟨Ntot + 0, by omega⟩ := by dsimp only [vF]; rw [dite_eq_left_of_eq_true (eq_true h0)]
  rw [vExtDefs_getElem R instSize s n mA mB M hs h8s 0 h0, hD0, ← hv0] at hE0
  obtain ⟨b2, e2, l2, hE1⟩ := dExtIff (vExtDefs_len R instSize s n mA mB M hs h8s) b1 1 h1
  have hD1 : vDef R instSize s n mA mB M hs h8s 1 h1 = .imp (vF Ntot G 0) (vF Ntot G 0) := by
    simp [vDef, DagLayout.nodeKind]; rfl
  have hv1 : vF Ntot G 1 = .var ⟨Ntot + 1, by omega⟩ := by dsimp only [vF]; rw [dite_eq_left_of_eq_true (eq_true h1)]
  rw [vExtDefs_getElem R instSize s n mA mB M hs h8s 1 h1, hD1, ← hv1] at hE1
  obtain ⟨b3, e3, l3, hImp⟩ := dIffCongrImp b2 (hE0.mono e2) (hE0.mono e2)
  obtain ⟨b4, e4, l4, hT⟩ := dIffTrans b3 (hE1.mono e3) hImp
  exact ⟨b4, e1.trans (e2.trans (e3.trans e4)),
    Nat.le_trans (add_step_le (add_step_le (add_step_le l1 l2) l3) l4) (Nat.add_le_add_left (by omega) _),
    hE0.mono (e2.trans (e3.trans e4)), hT⟩

/-- Anchor `A`: derives `vF (aOutNode s)` from `CBInv` and `wFA C_A.output` in `O(s^2)` steps. -/
private theorem derives_vAOut (R : CircuitTFNP) (instSize s n mB M : Nat)
    (hs : 0 < s) (h8s : 8 * (s * s) ≤ n)
    (C_A : InterpCircuit (s + n)) (hCA : C_A = DagLayout.mkVerifierA s n hs h8s)
    {hyps : List (FregeFormula (((s + C_A.gates.length) + (DagLayout.witLenB R instSize s + mB) + n + R.outLen instSize) + M))}
    (b0 : EFBuilder hyps (vExtDefs R instSize s n C_A.gates.length mB M hs h8s))
    (hInvA : CBInv C_A.gates
      (wFA (nA := s) (nB := DagLayout.witLenB R instSize s) (nZ := n) (mA := C_A.gates.length)
        (mB := mB) (w := R.outLen instSize) (M := M) (E := DagLayout.totalNodes R instSize s)) b0)
    (hOutA : Derives b0 (wFA (nA := s) (nB := DagLayout.witLenB R instSize s) (nZ := n)
      (mA := C_A.gates.length) (mB := mB) (w := R.outLen instSize) (M := M)
      (E := DagLayout.totalNodes R instSize s) C_A.output)) :
    let N0 := (s + C_A.gates.length) + (DagLayout.witLenB R instSize s + mB) + n
    let Ntot := (N0 + R.outLen instSize) + M
    let G := DagLayout.totalNodes R instSize s
    Step b0 (12000 * (2 + 2 * s) * (2 + 2 * s) + 2000) (vF Ntot G (DagLayout.aOutNode s)) := by
  subst hCA
  let mA := (DagLayout.mkVerifierA s n hs h8s).gates.length
  let N0 := (s + mA) + (DagLayout.witLenB R instSize s + mB) + n
  let Ntot := (N0 + R.outLen instSize) + M
  let G := DagLayout.totalNodes R instSize s
  let wA := wFA (nA := s) (nB := DagLayout.witLenB R instSize s) (nZ := n) (mA := mA) (mB := mB)
    (w := R.outLen instSize) (M := M) (E := G)
  obtain ⟨b1, e1, l1, hV0, hV1⟩ := derives_vBotTop R instSize s n mA mB M hs h8s b0
  have hLoop : ∀ (k : Nat) (hk : k ≤ 2 + 2 * s)
      (b : EFBuilder hyps (vExtDefs R instSize s n mA mB M hs h8s)),
      Extends b1 b →
      CBPrefix (DagLayout.buildImpCircA hs h8s k).cb (DagLayout.mkVerifierA s n hs h8s).gates →
      ∃ b', Extends b b' ∧ b'.lines.length ≤ b.lines.length + (7000 * k * k + 4000 * k) ∧
        ∀ (j : Nat) (hj : j < k),
          Derives b' (fregeIff (wA ((DagLayout.buildImpCircA hs h8s k).wires[j]'(by rw [(DagLayout.buildImpCircA hs h8s k).wires_len]; exact hj))) (vF Ntot G j)) := by
    intro k; induction k with
    | zero => intro _ b _ _; exact ⟨b, Extends.refl b, Nat.le_refl _, fun _ h => by cases h⟩
    | succ k ih =>
        intro hk b hb1 hPref
        have hkp : k < 2 + 2 * s := Nat.lt_of_succ_le hk
        have hkg : k < G := by dsimp only [G, DagLayout.totalNodes, DagLayout.pfBase, DagLayout.rBase, DagLayout.yNegBase, DagLayout.uNegBase, DagLayout.yBase, DagLayout.fwdBase]; omega
        set st := DagLayout.buildImpCircA hs h8s k
        have hPreSt : CBPrefix st.cb (DagLayout.mkVerifierA s n hs h8s).gates := by
          dsimp only [DagLayout.buildImpCircA] at hPref
          split_ifs at hPref
          all_goals first | exact hPref | exact CBPrefix.of_res _ (CBPrefix.of_res _ (CBPrefix.of_res _ hPref))
        obtain ⟨b2, e2, l2, hPrev⟩ := ih (Nat.le_of_lt hk) b hb1 hPreSt
        have hInv2 : CBInv (DagLayout.mkVerifierA s n hs h8s).gates wA b2 :=
          hInvA.mono (e1.trans (hb1.trans e2))
        have hStepK : Step b2 (7000 * k + 4000)
            (fregeIff (wA ((DagLayout.buildImpCircA hs h8s (k + 1)).wires[k]'(by rw [(DagLayout.buildImpCircA hs h8s (k + 1)).wires_len]; exact Nat.lt_succ_self k))) (vF Ntot G k)) := by
          have hStepDef : ∀ (wNew : InterpWire (s + n)),
              (DagLayout.buildImpCircA hs h8s (k + 1)).wires[k]'(by rw [(DagLayout.buildImpCircA hs h8s (k + 1)).wires_len]; exact Nat.lt_succ_self k) = wNew →
              Step b2 (7000 * k + 4000) (fregeIff (wA wNew) (vF Ntot G k)) →
              Step b2 (7000 * k + 4000)
                (fregeIff (wA ((DagLayout.buildImpCircA hs h8s (k + 1)).wires[k]'
                  (by rw [(DagLayout.buildImpCircA hs h8s (k + 1)).wires_len]; exact Nat.lt_succ_self k)))
                  (vF Ntot G k)) := fun wNew heq hs' => by rw [heq]; exact hs'
          by_cases h0 : k = 0
          · subst h0
            refine hStepDef (.const false) (by simp [DagLayout.buildImpCircA, st.wires_len]) ?_
            obtain ⟨b3, e3, l3, hs'⟩ := dIffSymm b2 (hV0.mono (hb1.trans e2))
            exact ⟨b3, e3, by clear * - l3; omega, hs'⟩
          · by_cases h1 : k = 1
            · subst h1
              refine hStepDef (.const true) (by simp [DagLayout.buildImpCircA, st.wires_len]) ?_
              obtain ⟨b3, e3, l3, hs'⟩ := dIffSymm b2 (hV1.mono (hb1.trans e2))
              exact ⟨b3, e3, by clear * - l3; omega, hs'⟩
            · by_cases h2 : k < 2 + s
              · refine hStepDef (.lit ⟨k - 2, by omega⟩ true) (by
                  simp only [DagLayout.buildImpCircA, h0, h1, h2, ↓reduceDIte]
                  rw [List.getElem_append_right (by rw [st.wires_len])]
                  simp [st.wires_len]) ?_
                obtain ⟨b3, e3, l3, hE⟩ := dExtIff (vExtDefs_len R instSize s n mA mB M hs h8s) b2 k hkg
                have hD : vDef R instSize s n mA mB M hs h8s k hkg =
                    wA (.lit ⟨k - 2, by omega⟩ true) := by
                  simp only [vDef, DagLayout.nodeKind, DagLayout.aGateBase, h0, h1, h2, ↓reduceIte, ↓reduceDIte]
                  dsimp only [wA, wFA, BoundedDepthFregeAndInterpolation.wireToTermA, termToForm]
                  have hlt : k - 2 < s := by omega
                  simp only [hlt, ↓reduceDIte, Bool.false_eq_true, ↓reduceIte,
                    BoundedDepthFregeAndInterpolation.splitVarX]
                have hvk : vF Ntot G k = .var ⟨Ntot + k, by omega⟩ := by dsimp only [vF]; rw [dite_eq_left_of_eq_true (eq_true hkg)]
                rw [vExtDefs_getElem R instSize s n mA mB M hs h8s k hkg, hD, ← hvk] at hE
                obtain ⟨b4, e4, l4, hd⟩ := dIffSymm b3 hE
                exact ⟨b4, e3.trans e4, Nat.le_trans (add_step_le l3 l4) (Nat.add_le_add_left (by omega) _), hd⟩
              · have h3 : k < 2 + 2 * s := hkp
                let i := k - (2 + s); have hi : i < s := by omega
                let rL := DagLayout.cbSideA hs h8s h3 i hi false st.wires st.wires_len (List.finRange k) st.cb st.wires_valid
                let rR := DagLayout.cbSideA hs h8s h3 i hi true st.wires st.wires_len (List.finRange k) rL.cb (fun w hw => rL.valid_old (st.wires_valid w hw))
                let rImp := cbImp rR.cb rL.wire rR.wire (rR.valid_old rL.wire_valid) rR.wire_valid
                refine hStepDef rImp.wire (by
                  have hw : (DagLayout.buildImpCircA hs h8s (k + 1)).wires = st.wires ++ [rImp.wire] := by
                    dsimp only [DagLayout.buildImpCircA]
                    rw [dite_eq_right_of_eq_false (eq_false h0), dite_eq_right_of_eq_false (eq_false h1),
                      dite_eq_right_of_eq_false (eq_false h2), dite_eq_left_of_eq_true (eq_true h3)]
                  simp only [hw, List.getElem_append_right (by rw [st.wires_len]), st.wires_len,
                    Nat.sub_self, List.getElem_cons_zero]) ?_
                have hPImp : CBPrefix rImp.cb (DagLayout.mkVerifierA s n hs h8s).gates := by
                  simpa only [DagLayout.buildImpCircA, h0, h1, h2, h3, ↓reduceDIte, st, rL, rR, rImp] using hPref
                have hPR : CBPrefix rR.cb (DagLayout.mkVerifierA s n hs h8s).gates := CBPrefix.of_res rImp hPImp
                have hPL : CBPrefix rL.cb (DagLayout.mkVerifierA s n hs h8s).gates := CBPrefix.of_res rR hPR
                obtain ⟨b3, e3, l3, hL⟩ := cbInv_sideA hs h8s h3 i hi false st.wires st.wires_len
                  (fun j => vF Ntot G j.val) (List.finRange k) st.cb st.wires_valid b2 hInv2 hPL (fun j => hPrev j.val j.isLt)
                obtain ⟨b4, e4, l4, hR⟩ := cbInv_sideA hs h8s h3 i hi true st.wires st.wires_len
                  (fun j => vF Ntot G j.val) (List.finRange k) rL.cb (fun w hw => rL.valid_old (st.wires_valid w hw)) b3
                  (hInv2.mono e3) hPR (fun j => (hPrev j.val j.isLt).mono e3)
                obtain ⟨b4a, e4a, l4a, hI⟩ := cbInv_imp (hInv2.mono (e3.trans e4)) rR.cb rL.wire rR.wire (rR.valid_old rL.wire_valid) rR.wire_valid hPImp
                obtain ⟨b5, e5, l5, hIC⟩ := dIffCongrImp b4a ((hL.mono e4).mono e4a) (hR.mono e4a)
                obtain ⟨b6, e6, l6, hWT⟩ := dIffTrans b5 (hI.mono e5) hIC
                obtain ⟨b7, e7, l7, hExt⟩ := dExtIff (vExtDefs_len R instSize s n mA mB M hs h8s) b6 k hkg
                have hSideEq : ∀ (isR : Bool),
                    muxList ((List.finRange k).map fun j =>
                      (wA (.lit ⟨s + DagLayout.zChildBit s i j.val isR,
                        by have := DagLayout.zChildBit_lt hs h8s hi (Nat.lt_trans j.isLt h3) isR; omega⟩ true),
                       vF Ntot G j.val)) =
                    childMux R instSize s n mA mB M hs h8s isR k hkg := fun isR => by
                  dsimp only [childMux]; congr 1; refine List.map_congr_left fun j _ => ?_
                  congr 1
                  have hnk : DagLayout.nodeKind R instSize s k = .aGate i := by
                    dsimp only [DagLayout.nodeKind, DagLayout.aGateBase, DagLayout.fwdBase, i]
                    simp only [h0, h1, h2, h3, ↓reduceIte]
                  dsimp only [DagLayout.childMaskWire]; rw [hnk]; dsimp only
                  have hcond : i < s ∧ j.val < k ∧ j.val < 2 + 2 * s := ⟨hi, j.isLt, Nat.lt_trans j.isLt h3⟩
                  rw [dite_eq_left_of_eq_true (eq_true hcond)]
                  dsimp only [wA, wFA, wFB, BoundedDepthFregeAndInterpolation.wireToTermA,
                    BoundedDepthFregeAndInterpolation.wireToTermB, termToForm]
                  have h1' : ¬ (s + DagLayout.zChildBit s i j.val isR < s) := by omega
                  have h2' : ¬ (DagLayout.witLenB R instSize s + DagLayout.zChildBit s i j.val isR < DagLayout.witLenB R instSize s) := by omega
                  simp [h1', h2']
                have hD : vDef R instSize s n mA mB M hs h8s k hkg =
                    .imp (childMux R instSize s n mA mB M hs h8s false k hkg)
                         (childMux R instSize s n mA mB M hs h8s true k hkg) := by
                  dsimp only [vDef]
                  have hnk : DagLayout.nodeKind R instSize s k = .aGate i := by
                    dsimp only [DagLayout.nodeKind, DagLayout.aGateBase, DagLayout.fwdBase, i]
                    simp only [h0, h1, h2, h3, ↓reduceIte]
                  rw [hnk]
                have hvk : vF Ntot G k = .var ⟨Ntot + k, by omega⟩ := by dsimp only [vF]; rw [dite_eq_left_of_eq_true (eq_true hkg)]
                rw [vExtDefs_getElem R instSize s n mA mB M hs h8s k hkg, hD, ← hvk] at hExt
                obtain ⟨b8, e8, l8, hExtS⟩ := dIffSymm b7 hExt
                rw [hSideEq false, hSideEq true] at hWT
                obtain ⟨b9, e9, l9, hd⟩ := dIffTrans b8 ((hWT.mono e7).mono e8) hExtS
                simp only [List.length_finRange] at l3 l4
                exact ⟨b9, e3.trans (e4.trans (e4a.trans (e5.trans (e6.trans (e7.trans (e8.trans e9)))))),
                  Nat.le_trans (add_step_le (add_step_le (add_step_le (add_step_le (add_step_le (add_step_le (add_step_le l3 l4) l4a) l5) l6) l7) l8) l9)
                    (Nat.add_le_add_left (by omega) _), hd⟩
        obtain ⟨b3, e3, l3, hK⟩ := hStepK
        have hSq : 7000 * (k + 1) * (k + 1) + 4000 * (k + 1) =
            (7000 * k * k + 4000 * k) + 14000 * k + 11000 := by
          simp only [Nat.mul_add, Nat.add_mul]; omega
        refine ⟨b3, e2.trans e3, Nat.le_trans (add_step_le l2 l3) (Nat.add_le_add_left (by omega) _), fun j hj => ?_⟩
        by_cases hjk : j < k
        · have hGet : (DagLayout.buildImpCircA hs h8s (k + 1)).wires[j]'(by rw [(DagLayout.buildImpCircA hs h8s (k + 1)).wires_len]; exact hj) =
              st.wires[j]'(by rw [st.wires_len]; exact hjk) := by
            dsimp only [DagLayout.buildImpCircA]; split_ifs <;>
              exact List.getElem_append_left (by rw [st.wires_len]; exact hjk)
          rw [hGet]; exact (hPrev j hjk).mono e3
        · have hjeq : j = k := by omega
          subst hjeq; exact hK
  obtain ⟨b2, e2, l2, hAll⟩ := hLoop (2 + 2 * s) (Nat.le_refl _) b1 (Extends.refl b1)
    ⟨Nat.le_refl _, fun _ hi => List.getElem?_eq_getElem hi⟩
  have haLt : DagLayout.aOutNode s < 2 + 2 * s := by dsimp only [DagLayout.aOutNode]; omega
  have hOutEq : (DagLayout.mkVerifierA s n hs h8s).output =
      (DagLayout.buildImpCircA hs h8s (2 + 2 * s)).wires[DagLayout.aOutNode s]'(by
        rw [(DagLayout.buildImpCircA hs h8s (2 + 2 * s)).wires_len]; exact haLt) := by
    dsimp only [DagLayout.mkVerifierA]
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by rw [(DagLayout.buildImpCircA hs h8s (2 + 2 * s)).wires_len]; exact haLt), Option.getD_some]
  have hIffA := hAll (DagLayout.aOutNode s) haLt
  rw [← hOutEq] at hIffA
  obtain ⟨b3, e3, l3, hImpA⟩ := dIffMP b2 hIffA
  obtain ⟨b4, e4, l4, hd⟩ := dMP b3 (((hOutA.mono e1).mono e2).mono e3) hImpA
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

/-- Anchor `R`: derives `vF (rNodeIdx R instSize s)` from `CBInv C.gates` and the `R`-verifier output
hypothesis `verOut` in `O(G^2)` steps. -/
private theorem derives_vRNode (R : CircuitTFNP) (instSize s n mA mB outLen : Nat)
    (hs : 0 < s) (h8s : 8 * (s * s) ≤ n)
    (fwd : MultiCircuit ((s + mA) + (DagLayout.witLenB R instSize s + mB) + n) instSize)
    (hfwdEq : fwd = fwdRefl R instSize s n mA mB hs h8s)
    (bwd : MultiCircuit (((s + mA) + (DagLayout.witLenB R instSize s + mB) + n) + R.outLen instSize) outLen)
    (hbwdEq : bwd = constTrueMultiCircuit (((s + mA) + (DagLayout.witLenB R instSize s + mB) + n) +
      R.outLen instSize) outLen)
    {hyps : List (FregeFormula ((((s + mA) + (DagLayout.witLenB R instSize s + mB) + n) + R.outLen instSize) +
      (efTFNPCombined R instSize fwd bwd).gates.length))}
    (b0 : EFBuilder hyps (vExtDefs R instSize s n mA mB (efTFNPCombined R instSize fwd bwd).gates.length hs h8s))
    (hInvC : CBInv (efTFNPCombined R instSize fwd bwd).gates
      (wFC (N0 := (s + mA) + (DagLayout.witLenB R instSize s + mB) + n) (w := R.outLen instSize)
        (M := (efTFNPCombined R instSize fwd bwd).gates.length) (E := DagLayout.totalNodes R instSize s)) b0)
    (hVerOut : Derives b0 (wFC (N0 := (s + mA) + (DagLayout.witLenB R instSize s + mB) + n)
      (w := R.outLen instSize) (M := (efTFNPCombined R instSize fwd bwd).gates.length)
      (E := DagLayout.totalNodes R instSize s) ((efTFNPCombined R instSize fwd bwd).outputs.getD 0 (.const false)))) :
    let N0 := (s + mA) + (DagLayout.witLenB R instSize s + mB) + n
    let M := (efTFNPCombined R instSize fwd bwd).gates.length
    let Ntot := (N0 + R.outLen instSize) + M
    let G := DagLayout.totalNodes R instSize s
    Step b0 (15000 * G * G + 20000 * G + 5000) (vF Ntot G (DagLayout.rNodeIdx R instSize s)) := by
  subst hfwdEq; subst hbwdEq
  let N0 := (s + mA) + (DagLayout.witLenB R instSize s + mB) + n
  let W_R := R.outLen instSize
  let fwd := fwdRefl R instSize s n mA mB hs h8s
  let bwd := constTrueMultiCircuit (N0 + W_R) outLen
  let C := efTFNPCombined R instSize fwd bwd
  let M := C.gates.length
  let Ntot := (N0 + W_R) + M
  let G := DagLayout.totalNodes R instSize s
  let wC : InterpWire (N0 + W_R) → FregeFormula (Ntot + G) :=
    wFC (N0 := N0) (w := W_R) (M := M) (E := G)
  let wF0 : InterpWire N0 → FregeFormula (Ntot + G) := fun u => wC (castAddWire W_R u)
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
  have hFwdLoop : ∀ (k : Nat) (hk : k ≤ DagLayout.yBase instSize s)
      (b : EFBuilder hyps (vExtDefs R instSize s n mA mB M hs h8s)),
      Extends b1 b →
      CBPrefix (buildFwdNodes R instSize s n mA mB hs h8s k hk).cb fwd.gates →
      ∃ b', Extends b b' ∧ b'.lines.length ≤ b.lines.length + (7000 * k * k + 4000 * k) ∧
        ∀ (j : Nat) (hj : j < k),
          Derives b' (fregeIff (wF0 ((buildFwdNodes R instSize s n mA mB hs h8s k hk).ws[j]'(by
            rw [(buildFwdNodes R instSize s n mA mB hs h8s k hk).ws_len]; exact hj))) (vF Ntot G j)) := by
    intro k; induction k with
    | zero => intro _ b _ _; exact ⟨b, Extends.refl b, Nat.le_refl _, fun _ h => by cases h⟩
    | succ k ih =>
        intro hk b hb1 hPref
        have hkg : k < G := by
          dsimp only [G, DagLayout.totalNodes, DagLayout.pfBase, DagLayout.rBase,
            DagLayout.yNegBase, DagLayout.uNegBase]
          omega
        set st := buildFwdNodes R instSize s n mA mB hs h8s k (Nat.le_of_lt hk)
        have hPreSt : CBPrefix st.cb fwd.gates := by
          dsimp only [buildFwdNodes] at hPref
          split_ifs at hPref
          all_goals first
            | exact hPref
            | exact CBPrefix.of_res _ hPref
            | exact CBPrefix.of_out _ (CBPrefix.of_out _ (CBPrefix.of_res _ hPref))
        obtain ⟨b2, e2, l2, hPrev⟩ := ih (Nat.le_of_lt hk) b hb1 hPreSt
        have hInv2 : CBInv fwd.gates wF0 b2 := hInvFwd.mono (e1.trans (hb1.trans e2))
        have hStepK : Step b2 (7000 * k + 4000)
            (fregeIff (wF0 ((buildFwdNodes R instSize s n mA mB hs h8s (k + 1) hk).ws[k]'(by
              rw [(buildFwdNodes R instSize s n mA mB hs h8s (k + 1) hk).ws_len]; exact Nat.lt_succ_self k)))
              (vF Ntot G k)) := by
          have hStepDef : ∀ (wNew : InterpWire N0),
              (buildFwdNodes R instSize s n mA mB hs h8s (k + 1) hk).ws[k]'(by
                rw [(buildFwdNodes R instSize s n mA mB hs h8s (k + 1) hk).ws_len]; exact Nat.lt_succ_self k) = wNew →
              Step b2 (7000 * k + 4000) (fregeIff (wF0 wNew) (vF Ntot G k)) →
              Step b2 (7000 * k + 4000)
                (fregeIff (wF0 ((buildFwdNodes R instSize s n mA mB hs h8s (k + 1) hk).ws[k]'(by
                  rw [(buildFwdNodes R instSize s n mA mB hs h8s (k + 1) hk).ws_len]; exact Nat.lt_succ_self k)))
                  (vF Ntot G k)) := fun wNew heq hs' => by rw [heq]; exact hs'
          by_cases h0 : k = 0
          · subst h0
            refine hStepDef (.const false) (by simp [buildFwdNodes, st.ws_len]) ?_
            obtain ⟨b3, e3, l3, hs'⟩ := dIffSymm b2 (hV0.mono (hb1.trans e2))
            exact ⟨b3, e3, by clear * - l3; omega, hs'⟩
          · by_cases h1 : k = 1
            · subst h1
              let w0 := st.ws[0]'(by rw [st.ws_len]; omega)
              let r := cbImp st.cb w0 w0 (st.ws_valid _ (List.getElem_mem _)) (st.ws_valid _ (List.getElem_mem _))
              refine hStepDef r.wire (by
                have hws : (buildFwdNodes R instSize s n mA mB hs h8s (1 + 1) hk).ws = st.ws ++ [r.wire] := by
                  dsimp only [buildFwdNodes]; simp only [h0, ↓reduceDIte]; rfl
                simp only [hws, List.getElem_append_right (by rw [st.ws_len]), st.ws_len,
                  Nat.sub_self, List.getElem_cons_zero]) ?_
              have hPr : CBPrefix r.cb fwd.gates := by
                simpa only [buildFwdNodes, h0, ↓reduceDIte, st, w0, r] using hPref
              obtain ⟨b3, e3, l3, hI⟩ := cbInv_imp hInv2 st.cb w0 w0
                (st.ws_valid _ (List.getElem_mem _)) (st.ws_valid _ (List.getElem_mem _)) hPr
              have hW0 : Derives b2 (fregeIff (wF0 w0) (vF Ntot G 0)) := hPrev 0 (by omega)
              obtain ⟨b4, e4, l4, h0F⟩ := dIffTrans b3 (hW0.mono e3) ((hV0.mono (hb1.trans e2)).mono e3)
              obtain ⟨b5, e5, l5, hIC⟩ := dIffCongrImp b4 h0F h0F
              obtain ⟨b6, e6, l6, hWT⟩ := dIffTrans b5 ((hI.mono e4).mono e5) hIC
              obtain ⟨b7, e7, l7, hV1s⟩ := dIffSymm b6 ((((hV1.mono (hb1.trans e2)).mono e3).mono e4).mono (e5.trans e6))
              obtain ⟨b8, e8, l8, hd⟩ := dIffTrans b7 (hWT.mono e7) hV1s
              exact ⟨b8, e3.trans (e4.trans (e5.trans (e6.trans (e7.trans e8)))),
                Nat.le_trans (add_step_le (add_step_le (add_step_le (add_step_le (add_step_le l3 l4) l5) l6) l7) l8)
                  (Nat.add_le_add_left (by omega) _), hd⟩
            · by_cases h2 : k < 2 + s
              · let xw : InterpWire N0 :=
                  .lit (BoundedDepthFregeAndInterpolation.splitVarX (s + mA) (DagLayout.witLenB R instSize s + mB) n
                    ⟨k - 2, by omega⟩) true
                refine hStepDef xw (by
                  have hws : (buildFwdNodes R instSize s n mA mB hs h8s (k + 1) hk).ws = st.ws ++ [xw] := by
                    dsimp only [buildFwdNodes]
                    rw [dite_eq_right_of_eq_false (eq_false h0), dite_eq_right_of_eq_false (eq_false h1),
                      dite_eq_left_of_eq_true (eq_true h2)]
                  simp only [hws, List.getElem_append_right (by rw [st.ws_len]), st.ws_len,
                    Nat.sub_self, List.getElem_cons_zero]) ?_
                obtain ⟨b3, e3, l3, hE⟩ := dExtIff (vExtDefs_len R instSize s n mA mB M hs h8s) b2 k hkg
                have hD : vDef R instSize s n mA mB M hs h8s k hkg = wF0 xw := by
                  simp only [vDef, DagLayout.nodeKind, DagLayout.aGateBase, h0, h1, h2, ↓reduceIte, ↓reduceDIte]
                  rfl
                have hvk : vF Ntot G k = .var ⟨Ntot + k, by omega⟩ := by
                  dsimp only [vF]; rw [dite_eq_left_of_eq_true (eq_true hkg)]
                rw [vExtDefs_getElem R instSize s n mA mB M hs h8s k hkg, hD, ← hvk] at hE
                obtain ⟨b4, e4, l4, hd⟩ := dIffSymm b3 hE
                exact ⟨b4, e3.trans e4, Nat.le_trans (add_step_le l3 l4) (Nat.add_le_add_left (by omega) _), hd⟩
              · by_cases h3 : k < 2 + 2 * s
                · let i := k - (2 + s); have hi : i < s := by omega
                  let mZ (isR : Bool) : Fin k → InterpWire N0 := fun j =>
                    .lit (BoundedDepthFregeAndInterpolation.splitVarZ (s + mA) (DagLayout.witLenB R instSize s + mB) n
                      ⟨DagLayout.zChildBit s i j.val isR, DagLayout.zChildBit_lt hs h8s hi (Nat.lt_trans j.isLt h3) isR⟩) true
                  let rL := cbMuxFold (mZ false) (fun _ => rfl) st.ws st.ws_len (List.finRange k) st.cb st.ws_valid
                  let rR := cbMuxFold (mZ true) (fun _ => rfl) st.ws st.ws_len (List.finRange k) rL.cb
                    (fun w hw => InterpWire.valid_mono rL.len_ge (st.ws_valid w hw))
                  let rI := cbImp rR.cb rL.wire rR.wire (InterpWire.valid_mono rR.len_ge rL.wire_valid) rR.wire_valid
                  refine hStepDef rI.wire (by
                    have hws : (buildFwdNodes R instSize s n mA mB hs h8s (k + 1) hk).ws = st.ws ++ [rI.wire] := by
                      dsimp only [buildFwdNodes]
                      rw [dite_eq_right_of_eq_false (eq_false h0), dite_eq_right_of_eq_false (eq_false h1),
                        dite_eq_right_of_eq_false (eq_false h2), dite_eq_left_of_eq_true (eq_true h3)]
                    simp only [hws, List.getElem_append_right (by rw [st.ws_len]), st.ws_len,
                      Nat.sub_self, List.getElem_cons_zero]) ?_
                  have hPI : CBPrefix rI.cb fwd.gates := by
                    simpa only [buildFwdNodes, h0, h1, h2, h3, ↓reduceDIte, st, i, mZ, rL, rR, rI] using hPref
                  have hPR : CBPrefix rR.cb fwd.gates := CBPrefix.of_res rI hPI
                  have hPL : CBPrefix rL.cb fwd.gates := CBPrefix.of_out rR hPR
                  obtain ⟨b3, e3, l3, hL⟩ := cbInv_muxFold (mZ false) (fun _ => rfl) st.ws st.ws_len
                    (fun j => vF Ntot G j.val) (List.finRange k) st.cb st.ws_valid b2 hInv2 hPL (fun j => hPrev j.val j.isLt)
                  obtain ⟨b4, e4, l4, hR⟩ := cbInv_muxFold (mZ true) (fun _ => rfl) st.ws st.ws_len
                    (fun j => vF Ntot G j.val) (List.finRange k) rL.cb
                    (fun w hw => InterpWire.valid_mono rL.len_ge (st.ws_valid w hw)) b3
                    (hInv2.mono e3) hPR (fun j => (hPrev j.val j.isLt).mono e3)
                  obtain ⟨b4a, e4a, l4a, hI⟩ := cbInv_imp (hInv2.mono (e3.trans e4)) rR.cb rL.wire rR.wire
                    (InterpWire.valid_mono rR.len_ge rL.wire_valid) rR.wire_valid hPI
                  obtain ⟨b5, e5, l5, hIC⟩ := dIffCongrImp b4a ((hL.mono e4).mono e4a) (hR.mono e4a)
                  obtain ⟨b6, e6, l6, hWT⟩ := dIffTrans b5 (hI.mono e5) hIC
                  obtain ⟨b7, e7, l7, hExt⟩ := dExtIff (vExtDefs_len R instSize s n mA mB M hs h8s) b6 k hkg
                  have hSideEq : ∀ (isR : Bool),
                      muxList ((List.finRange k).map fun j => (wF0 (mZ isR j), vF Ntot G j.val)) =
                      childMux R instSize s n mA mB M hs h8s isR k hkg := fun isR => by
                    dsimp only [childMux]; congr 1; refine List.map_congr_left fun j _ => ?_
                    congr 1
                    have hnk : DagLayout.nodeKind R instSize s k = .aGate i := by
                      dsimp only [DagLayout.nodeKind, DagLayout.aGateBase, DagLayout.fwdBase, i]
                      simp only [h0, h1, h2, h3, ↓reduceIte]
                    dsimp only [DagLayout.childMaskWire]; rw [hnk]; dsimp only
                    have hcond : i < s ∧ j.val < k ∧ j.val < 2 + 2 * s := ⟨hi, j.isLt, Nat.lt_trans j.isLt h3⟩
                    rw [dite_eq_left_of_eq_true (eq_true hcond)]
                    dsimp only [wF0, wC, wFC, mZ, wFB, BoundedDepthFregeAndInterpolation.wireToTermB, termToForm]
                    have h2' : ¬ (DagLayout.witLenB R instSize s + DagLayout.zChildBit s i j.val isR < DagLayout.witLenB R instSize s) := by omega
                    simp only [h2', ↓reduceDIte, Bool.false_eq_true, ↓reduceIte, Nat.add_sub_cancel_left]
                    rfl
                  have hD : vDef R instSize s n mA mB M hs h8s k hkg =
                      .imp (childMux R instSize s n mA mB M hs h8s false k hkg)
                           (childMux R instSize s n mA mB M hs h8s true k hkg) := by
                    dsimp only [vDef]
                    have hnk : DagLayout.nodeKind R instSize s k = .aGate i := by
                      dsimp only [DagLayout.nodeKind, DagLayout.aGateBase, DagLayout.fwdBase, i]
                      simp only [h0, h1, h2, h3, ↓reduceIte]
                    rw [hnk]
                  have hvk : vF Ntot G k = .var ⟨Ntot + k, by omega⟩ := by
                    dsimp only [vF]; rw [dite_eq_left_of_eq_true (eq_true hkg)]
                  rw [vExtDefs_getElem R instSize s n mA mB M hs h8s k hkg, hD, ← hvk] at hExt
                  obtain ⟨b8, e8, l8, hExtS⟩ := dIffSymm b7 hExt
                  rw [hSideEq false, hSideEq true] at hWT
                  obtain ⟨b9, e9, l9, hd⟩ := dIffTrans b8 ((hWT.mono e7).mono e8) hExtS
                  simp only [List.length_finRange] at l3 l4
                  exact ⟨b9, e3.trans (e4.trans (e4a.trans (e5.trans (e6.trans (e7.trans (e8.trans e9)))))),
                    Nat.le_trans (add_step_le (add_step_le (add_step_le (add_step_le (add_step_le (add_step_le (add_step_le l3 l4) l4a) l5) l6) l7) l8) l9)
                      (Nat.add_le_add_left (by omega) _), hd⟩
                · let wIdx := k - DagLayout.fwdBase s
                  have hwIdx : wIdx < (4 * s + 2 * instSize) + dagBudgetConst * (s * s) := by
                    dsimp only [wIdx, DagLayout.yBase, DagLayout.fwdBase] at hk ⊢; omega
                  let mW (isR : Bool) : Fin k → InterpWire N0 := fun j =>
                    .lit (BoundedDepthFregeAndInterpolation.splitVarY (s + mA) (DagLayout.witLenB R instSize s + mB) n
                      ⟨DagLayout.witChildBit G wIdx j.val isR,
                       Nat.lt_of_lt_of_le (DagLayout.witChildBit_lt R instSize s wIdx j.val isR hwIdx (by omega))
                         (Nat.le_add_right _ mB)⟩) true
                  let rL := cbMuxFold (mW false) (fun _ => rfl) st.ws st.ws_len (List.finRange k) st.cb st.ws_valid
                  let rR := cbMuxFold (mW true) (fun _ => rfl) st.ws st.ws_len (List.finRange k) rL.cb
                    (fun w hw => InterpWire.valid_mono rL.len_ge (st.ws_valid w hw))
                  let rI := cbImp rR.cb rL.wire rR.wire (InterpWire.valid_mono rR.len_ge rL.wire_valid) rR.wire_valid
                  refine hStepDef rI.wire (by
                    have hws : (buildFwdNodes R instSize s n mA mB hs h8s (k + 1) hk).ws = st.ws ++ [rI.wire] := by
                      dsimp only [buildFwdNodes]
                      rw [dite_eq_right_of_eq_false (eq_false h0), dite_eq_right_of_eq_false (eq_false h1),
                        dite_eq_right_of_eq_false (eq_false h2), dite_eq_right_of_eq_false (eq_false h3)]
                    simp only [hws, List.getElem_append_right (by rw [st.ws_len]), st.ws_len,
                      Nat.sub_self, List.getElem_cons_zero]) ?_
                  have hPI : CBPrefix rI.cb fwd.gates := by
                    simpa only [buildFwdNodes, h0, h1, h2, h3, ↓reduceDIte, st, wIdx, mW, rL, rR, rI] using hPref
                  have hPR : CBPrefix rR.cb fwd.gates := CBPrefix.of_res rI hPI
                  have hPL : CBPrefix rL.cb fwd.gates := CBPrefix.of_out rR hPR
                  obtain ⟨b3, e3, l3, hL⟩ := cbInv_muxFold (mW false) (fun _ => rfl) st.ws st.ws_len
                    (fun j => vF Ntot G j.val) (List.finRange k) st.cb st.ws_valid b2 hInv2 hPL (fun j => hPrev j.val j.isLt)
                  obtain ⟨b4, e4, l4, hR⟩ := cbInv_muxFold (mW true) (fun _ => rfl) st.ws st.ws_len
                    (fun j => vF Ntot G j.val) (List.finRange k) rL.cb
                    (fun w hw => InterpWire.valid_mono rL.len_ge (st.ws_valid w hw)) b3
                    (hInv2.mono e3) hPR (fun j => (hPrev j.val j.isLt).mono e3)
                  obtain ⟨b4a, e4a, l4a, hI⟩ := cbInv_imp (hInv2.mono (e3.trans e4)) rR.cb rL.wire rR.wire
                    (InterpWire.valid_mono rR.len_ge rL.wire_valid) rR.wire_valid hPI
                  obtain ⟨b5, e5, l5, hIC⟩ := dIffCongrImp b4a ((hL.mono e4).mono e4a) (hR.mono e4a)
                  obtain ⟨b6, e6, l6, hWT⟩ := dIffTrans b5 (hI.mono e5) hIC
                  obtain ⟨b7, e7, l7, hExt⟩ := dExtIff (vExtDefs_len R instSize s n mA mB M hs h8s) b6 k hkg
                  have hnk : DagLayout.nodeKind R instSize s k = .wit wIdx := by
                    dsimp only [DagLayout.nodeKind, DagLayout.aGateBase, DagLayout.fwdBase, wIdx]
                    have hky : k < DagLayout.yBase instSize s := Nat.lt_of_succ_le hk
                    simp only [h0, h1, h2, h3, hky, ↓reduceIte]
                  have hSideEq : ∀ (isR : Bool),
                      muxList ((List.finRange k).map fun j => (wF0 (mW isR j), vF Ntot G j.val)) =
                      childMux R instSize s n mA mB M hs h8s isR k hkg := fun isR => by
                    dsimp only [childMux]; congr 1; refine List.map_congr_left fun j _ => ?_
                    congr 1
                    dsimp only [DagLayout.childMaskWire]; rw [hnk]; dsimp only
                    have hcond : wIdx < (4 * s + 2 * instSize) + dagBudgetConst * (s * s) ∧ j.val < k := ⟨hwIdx, j.isLt⟩
                    rw [dite_eq_left_of_eq_true (eq_true hcond)]
                    dsimp only [wF0, wC, wFC, mW, wFB, BoundedDepthFregeAndInterpolation.wireToTermB, termToForm]
                    have hlt : DagLayout.witChildBit (DagLayout.totalNodes R instSize s) wIdx j.val isR < DagLayout.witLenB R instSize s :=
                      DagLayout.witChildBit_lt R instSize s wIdx j.val isR hwIdx (by omega)
                    simp only [hlt, ↓reduceDIte, Bool.false_eq_true, ↓reduceIte]
                    rfl
                  have hD : vDef R instSize s n mA mB M hs h8s k hkg =
                      .imp (childMux R instSize s n mA mB M hs h8s false k hkg)
                           (childMux R instSize s n mA mB M hs h8s true k hkg) := by
                    dsimp only [vDef]; rw [hnk]
                  have hvk : vF Ntot G k = .var ⟨Ntot + k, by omega⟩ := by
                    dsimp only [vF]; rw [dite_eq_left_of_eq_true (eq_true hkg)]
                  rw [vExtDefs_getElem R instSize s n mA mB M hs h8s k hkg, hD, ← hvk] at hExt
                  obtain ⟨b8, e8, l8, hExtS⟩ := dIffSymm b7 hExt
                  rw [hSideEq false, hSideEq true] at hWT
                  obtain ⟨b9, e9, l9, hd⟩ := dIffTrans b8 ((hWT.mono e7).mono e8) hExtS
                  simp only [List.length_finRange] at l3 l4
                  exact ⟨b9, e3.trans (e4.trans (e4a.trans (e5.trans (e6.trans (e7.trans (e8.trans e9)))))),
                    Nat.le_trans (add_step_le (add_step_le (add_step_le (add_step_le (add_step_le (add_step_le (add_step_le l3 l4) l4a) l5) l6) l7) l8) l9)
                      (Nat.add_le_add_left (by omega) _), hd⟩
        obtain ⟨b3, e3, l3, hK⟩ := hStepK
        have hSq : 7000 * (k + 1) * (k + 1) + 4000 * (k + 1) =
            (7000 * k * k + 4000 * k) + 14000 * k + 11000 := by
          simp only [Nat.mul_add, Nat.add_mul]; omega
        refine ⟨b3, e2.trans e3, Nat.le_trans (add_step_le l2 l3) (Nat.add_le_add_left (by omega) _), fun j hj => ?_⟩
        by_cases hjk : j < k
        · have hGet : (buildFwdNodes R instSize s n mA mB hs h8s (k + 1) hk).ws[j]'(by
              rw [(buildFwdNodes R instSize s n mA mB hs h8s (k + 1) hk).ws_len]; exact hj) =
              st.ws[j]'(by rw [st.ws_len]; exact hjk) := by
            dsimp only [buildFwdNodes]; split_ifs <;>
              exact List.getElem_append_left (by rw [st.ws_len]; exact hjk)
          rw [hGet]; exact (hPrev j hjk).mono e3
        · have hjeq : j = k := by omega
          subst hjeq; exact hK
  obtain ⟨b2, e2, l2, hFwdAll⟩ := hFwdLoop (DagLayout.yBase instSize s) (Nat.le_refl _) b1 (Extends.refl b1)
    ⟨Nat.le_refl _, fun _ hi => List.getElem?_eq_getElem hi⟩
  -- Step 2: `inWires` and `negGates` equivalences for all `i < instSize + W_R`.
  have hInLoop : ∀ (k : Nat) (hk : k ≤ instSize + W_R)
      (b : EFBuilder hyps (vExtDefs R instSize s n mA mB M hs h8s)),
      Extends b2 b →
      ∃ b', Extends b b' ∧ b'.lines.length ≤ b.lines.length + 2500 * k ∧
        ∀ (i : Nat) (hi : i < k),
          let v : Fin (instSize + W_R) := ⟨i, Nat.lt_of_lt_of_le hi hk⟩
          Derives b' (fregeIff (wC (inWires v)) (vF Ntot G (DagLayout.rWireNode R instSize s (.lit v true)))) ∧
          Derives b' (fregeIff (wC (.gate (fwd.gates.length + i))) (vF Ntot G (DagLayout.rWireNode R instSize s (.lit v false)))) := by
    intro k; induction k with
    | zero => intro _ b _; exact ⟨b, Extends.refl b, Nat.le_refl _, fun _ h => by cases h⟩
    | succ k ih =>
        intro hk b hb2
        obtain ⟨b3, e3, l3, hPrev⟩ := ih (Nat.le_of_lt hk) b hb2
        let v : Fin (instSize + W_R) := ⟨k, hk⟩
        have hPos : Step b3 300
            (fregeIff (wC (inWires v)) (vF Ntot G (DagLayout.rWireNode R instSize s (.lit v true)))) := by
          by_cases hvi : k < instSize
          · have hInEq : inWires v = castAddWire W_R (fwd.outputs[k]'(by rw [fwd.outputs_len]; exact hvi)) := by
              dsimp only [inWires, v]; rw [dite_eq_left_of_eq_true (eq_true hvi)]
              simp [castAddMulti]
            let stF := buildFwdNodes R instSize s n mA mB hs h8s (DagLayout.yBase instSize s) (Nat.le_refl _)
            have hOutEq : fwd.outputs[k]'(by rw [fwd.outputs_len]; exact hvi) =
                stF.ws[DagLayout.uNode instSize s k]'(by
                  rw [stF.ws_len]; dsimp only [DagLayout.uNode, DagLayout.yBase]; omega) := by
              have hEq : fwd.outputs[k]? = some (stF.ws[DagLayout.uNode instSize s k]'(by
                  rw [stF.ws_len]; dsimp only [DagLayout.uNode, DagLayout.yBase]; omega)) := by
                dsimp only [fwd, fwdRefl, stF]
                rw [List.getElem?_map, List.getElem?_eq_getElem (by simp; exact hvi), Option.map_some,
                  List.getElem_finRange, List.getD_eq_getElem?_getD,
                  List.getElem?_eq_getElem (by
                    rw [(buildFwdNodes R instSize s n mA mB hs h8s (DagLayout.yBase instSize s) (Nat.le_refl _)).ws_len]
                    dsimp only [DagLayout.uNode, DagLayout.yBase]; omega), Option.getD_some]
                rfl
              rw [List.getElem?_eq_getElem (by rw [fwd.outputs_len]; exact hvi)] at hEq
              exact Option.some.inj hEq
            have hrw : DagLayout.rWireNode R instSize s (.lit v true) = DagLayout.uNode instSize s k := by
              dsimp only [DagLayout.rWireNode, v]; simp [hvi]
            rw [hInEq, hOutEq, hrw]
            exact ⟨b3, Extends.refl b3, Nat.le_add_right _ _,
              (hFwdAll (DagLayout.uNode instSize s k) (by dsimp only [DagLayout.uNode, DagLayout.yBase]; omega)).mono (hb2.trans e3)⟩
          · have hrw : DagLayout.rWireNode R instSize s (.lit v true) = DagLayout.yNode instSize s (k - instSize) := by
              dsimp only [DagLayout.rWireNode, v]; simp [hvi]
            have hInEq : inWires v = .lit ⟨N0 + (k - instSize), by omega⟩ true := by
              dsimp only [inWires, v]; rw [dite_eq_right_of_eq_false (eq_false hvi)]
            let yn := DagLayout.yNode instSize s (k - instSize)
            have hynG : yn < G := by
              dsimp only [yn, G, DagLayout.yNode, DagLayout.totalNodes, DagLayout.pfBase, DagLayout.rBase,
                DagLayout.yNegBase, DagLayout.uNegBase]; omega
            obtain ⟨b4, e4, l4, hE⟩ := dExtIff (vExtDefs_len R instSize s n mA mB M hs h8s) b3 yn hynG
            have hD : vDef R instSize s n mA mB M hs h8s yn hynG = wC (.lit ⟨N0 + (k - instSize), by omega⟩ true) := by
              have hnk : DagLayout.nodeKind R instSize s yn = .leaf := by
                dsimp only [DagLayout.nodeKind, yn, DagLayout.yNode]
                have h1 : ¬ (DagLayout.yBase instSize s + (k - instSize) = 0) := by dsimp only [DagLayout.yBase, DagLayout.fwdBase]; omega
                have h2 : ¬ (DagLayout.yBase instSize s + (k - instSize) = 1) := by dsimp only [DagLayout.yBase, DagLayout.fwdBase]; omega
                have h3 : ¬ (DagLayout.yBase instSize s + (k - instSize) < DagLayout.aGateBase s) := by dsimp only [DagLayout.yBase, DagLayout.fwdBase, DagLayout.aGateBase]; omega
                have h4 : ¬ (DagLayout.yBase instSize s + (k - instSize) < DagLayout.fwdBase s) := by dsimp only [DagLayout.yBase, DagLayout.fwdBase]; omega
                have h5 : ¬ (DagLayout.yBase instSize s + (k - instSize) < DagLayout.yBase instSize s) := by omega
                have h6 : DagLayout.yBase instSize s + (k - instSize) < DagLayout.uNegBase R instSize s := by dsimp only [DagLayout.uNegBase]; omega
                simp only [h1, h2, h3, h4, h5, h6, ↓reduceIte]
              dsimp only [vDef]; rw [hnk]; dsimp only
              have h1 : ¬ (yn = 0) := by dsimp only [yn, DagLayout.yNode, DagLayout.yBase, DagLayout.fwdBase]; omega
              have h2 : ¬ (yn < DagLayout.aGateBase s) := by dsimp only [yn, DagLayout.yNode, DagLayout.yBase, DagLayout.fwdBase, DagLayout.aGateBase]; omega
              have h3 : DagLayout.yBase instSize s ≤ yn ∧ yn < DagLayout.uNegBase R instSize s := by
                dsimp only [yn, DagLayout.yNode, DagLayout.uNegBase]; omega
              simp only [h1, h2, h3, ↓reduceDIte]
              have hsub : yn - DagLayout.yBase instSize s = k - instSize := by dsimp only [yn, DagLayout.yNode]; omega
              simp only [hsub]; rfl
            have hvyn : vF Ntot G yn = .var ⟨Ntot + yn, by omega⟩ := by
              dsimp only [vF]; rw [dite_eq_left_of_eq_true (eq_true hynG)]
            rw [vExtDefs_getElem R instSize s n mA mB M hs h8s yn hynG, hD, ← hvyn] at hE
            obtain ⟨b5, e5, l5, hd⟩ := dIffSymm b4 hE
            rw [hInEq, hrw]
            exact ⟨b5, e4.trans e5, Nat.le_trans (add_step_le l4 l5) (Nat.add_le_add_left (by omega) _), hd⟩
        obtain ⟨b4, e4, l4, hPosD⟩ := hPos
        -- Negation gate `C.gates[fwd.gates.length + k] = .not (inWires v)`.
        have hNegLt : fwd.gates.length + k < C.gates.length := by rw [hCGatesEq]; simp [hFwdLenEq]; omega
        have hNegG : C.gates[fwd.gates.length + k]'hNegLt = .not (inWires v) := by
          let negL := (List.finRange (instSize + W_R)).map (fun i => InterpGate.not (inWires i))
          have h1 : fwd.gates.length + k < ((castAddMulti W_R fwd).gates ++ negL).length := by
            rw [List.length_append, hFwdLenEq]; simp [negL]; omega
          have hEq : C.gates[fwd.gates.length + k]? = negL[k]? := by
            rw [hCGatesEq, List.getElem?_append_left h1,
              List.getElem?_append_right (by rw [hFwdLenEq]; omega)]
            simp [hFwdLenEq]
          rw [List.getElem?_eq_getElem hNegLt, List.getElem?_eq_getElem (by simp [negL]; exact hk)] at hEq
          have hget : negL[k]'(by simp [negL]; exact hk) = .not (inWires v) := by
            dsimp only [negL]; simp only [List.getElem_map, List.getElem_finRange]; rfl
          rw [hget] at hEq
          exact Option.some.inj hEq
        have hCGate := (hInvC.gate_eq (fwd.gates.length + k) hNegLt).mono (e1.trans (e2.trans (hb2.trans (e3.trans e4))))
        rw [hNegG] at hCGate
        let negNode := DagLayout.rWireNode R instSize s (.lit v false)
        have hNegNodeG : negNode < G := by
          dsimp only [W_R] at hk
          dsimp only [negNode, DagLayout.rWireNode, v]
          simp only [Bool.false_eq_true, ↓reduceIte]
          split_ifs <;>
            (dsimp only [G, DagLayout.uNegNode, DagLayout.yNegNode, DagLayout.totalNodes, DagLayout.pfBase,
              DagLayout.rBase, DagLayout.yNegBase, DagLayout.uNegBase]; omega)
        obtain ⟨b5, e5, l5, hExtN⟩ := dExtIff (vExtDefs_len R instSize s n mA mB M hs h8s) b4 negNode hNegNodeG
        have hDN : vDef R instSize s n mA mB M hs h8s negNode hNegNodeG =
            .imp (vF Ntot G (DagLayout.rWireNode R instSize s (.lit v true))) (vF Ntot G 0) := by
          dsimp only [W_R] at hk
          dsimp only [vDef, negNode, DagLayout.rWireNode, v]
          by_cases hvi : k < instSize
          · simp only [hvi, ↓reduceIte, Bool.false_eq_true]
            have hnk : DagLayout.nodeKind R instSize s (DagLayout.uNegNode R instSize s k) =
                .fixed (DagLayout.uNode instSize s k) 0 := by
              dsimp only [DagLayout.nodeKind, DagLayout.uNegNode]
              have h1 : ¬ (DagLayout.uNegBase R instSize s + k = 0) := by dsimp only [DagLayout.uNegBase, DagLayout.yBase, DagLayout.fwdBase]; omega
              have h2 : ¬ (DagLayout.uNegBase R instSize s + k = 1) := by dsimp only [DagLayout.uNegBase, DagLayout.yBase, DagLayout.fwdBase]; omega
              have h3 : ¬ (DagLayout.uNegBase R instSize s + k < DagLayout.aGateBase s) := by dsimp only [DagLayout.uNegBase, DagLayout.yBase, DagLayout.fwdBase, DagLayout.aGateBase]; omega
              have h4 : ¬ (DagLayout.uNegBase R instSize s + k < DagLayout.fwdBase s) := by dsimp only [DagLayout.uNegBase, DagLayout.yBase, DagLayout.fwdBase]; omega
              have h5 : ¬ (DagLayout.uNegBase R instSize s + k < DagLayout.yBase instSize s) := by dsimp only [DagLayout.uNegBase]; omega
              have h6 : ¬ (DagLayout.uNegBase R instSize s + k < DagLayout.uNegBase R instSize s) := by omega
              have h7 : DagLayout.uNegBase R instSize s + k < DagLayout.yNegBase R instSize s := by dsimp only [DagLayout.yNegBase]; omega
              simp only [h1, h2, h3, h4, h5, h6, h7, ↓reduceIte, Nat.add_sub_cancel_left]
            rw [hnk]
          · simp only [hvi, ↓reduceIte, Bool.false_eq_true]
            have hnk : DagLayout.nodeKind R instSize s (DagLayout.yNegNode R instSize s (k - instSize)) =
                .fixed (DagLayout.yNode instSize s (k - instSize)) 0 := by
              dsimp only [DagLayout.nodeKind, DagLayout.yNegNode]
              have h1 : ¬ (DagLayout.yNegBase R instSize s + (k - instSize) = 0) := by dsimp only [DagLayout.yNegBase, DagLayout.uNegBase, DagLayout.yBase, DagLayout.fwdBase]; omega
              have h2 : ¬ (DagLayout.yNegBase R instSize s + (k - instSize) = 1) := by dsimp only [DagLayout.yNegBase, DagLayout.uNegBase, DagLayout.yBase, DagLayout.fwdBase]; omega
              have h3 : ¬ (DagLayout.yNegBase R instSize s + (k - instSize) < DagLayout.aGateBase s) := by
                dsimp only [DagLayout.yNegBase, DagLayout.uNegBase, DagLayout.yBase, DagLayout.fwdBase, DagLayout.aGateBase]; omega
              have h4 : ¬ (DagLayout.yNegBase R instSize s + (k - instSize) < DagLayout.fwdBase s) := by dsimp only [DagLayout.yNegBase, DagLayout.uNegBase, DagLayout.yBase, DagLayout.fwdBase]; omega
              have h5 : ¬ (DagLayout.yNegBase R instSize s + (k - instSize) < DagLayout.yBase instSize s) := by dsimp only [DagLayout.yNegBase, DagLayout.uNegBase]; omega
              have h6 : ¬ (DagLayout.yNegBase R instSize s + (k - instSize) < DagLayout.uNegBase R instSize s) := by dsimp only [DagLayout.yNegBase]; omega
              have h7 : ¬ (DagLayout.yNegBase R instSize s + (k - instSize) < DagLayout.yNegBase R instSize s) := by omega
              have h8 : DagLayout.yNegBase R instSize s + (k - instSize) < DagLayout.rBase R instSize s := by dsimp only [DagLayout.rBase]; omega
              simp only [h1, h2, h3, h4, h5, h6, h7, h8, ↓reduceIte, Nat.add_sub_cancel_left]
            rw [hnk]
        have hvN : vF Ntot G negNode = .var ⟨Ntot + negNode, by omega⟩ := by
          dsimp only [vF]; rw [dite_eq_left_of_eq_true (eq_true hNegNodeG)]
        rw [vExtDefs_getElem R instSize s n mA mB M hs h8s negNode hNegNodeG, hDN, ← hvN] at hExtN
        obtain ⟨b6, e6, l6, hNotC⟩ := dIffCongrNot b5 (hPosD.mono e5)
        obtain ⟨b7, e7, l7, hGNot⟩ := dIffTrans b6 ((hCGate.mono e5).mono e6) hNotC
        obtain ⟨b8, e8, l8, hV0s⟩ := dIffSymm b7 (((((hV0.mono e2).mono hb2).mono e3).mono (e4.trans (e5.trans (e6.trans e7)))))
        obtain ⟨b9, e9, l9, hRRefl⟩ := dIffRefl b8 (vF Ntot G (DagLayout.rWireNode R instSize s (.lit v true)))
        obtain ⟨b10, e10, l10, hImp0⟩ := dIffCongrImp b9 hRRefl (hV0s.mono e9)
        obtain ⟨b11, e11, l11, hExtNs⟩ := dIffSymm b10 (hExtN.mono (e6.trans (e7.trans (e8.trans (e9.trans e10)))))
        obtain ⟨b12, e12, l12, hG2⟩ := dIffTrans b11 ((hGNot.mono (e8.trans (e9.trans e10))).mono e11) (hImp0.mono e11)
        obtain ⟨b13, e13, l13, hNegD⟩ := dIffTrans b12 hG2 (hExtNs.mono e12)
        have hlen : b13.lines.length ≤ b.lines.length + 2500 * (k + 1) :=
          Nat.le_trans (add_step_le (add_step_le (add_step_le (add_step_le (add_step_le (add_step_le (add_step_le (add_step_le (add_step_le (add_step_le l3 l4) l5) l6) l7) l8) l9) l10) l11) l12) l13)
            (Nat.add_le_add_left (by simp only [Nat.mul_add]; omega) _)
        refine ⟨b13, e3.trans (e4.trans (e5.trans (e6.trans (e7.trans (e8.trans (e9.trans (e10.trans (e11.trans (e12.trans e13))))))))), hlen, fun i hi => ?_⟩
        by_cases hik : i < k
        · have hp := hPrev i hik
          exact ⟨hp.1.mono (e4.trans (e5.trans (e6.trans (e7.trans (e8.trans (e9.trans (e10.trans (e11.trans (e12.trans e13))))))))),
                 hp.2.mono (e4.trans (e5.trans (e6.trans (e7.trans (e8.trans (e9.trans (e10.trans (e11.trans (e12.trans e13)))))))))⟩
        · have hieq : i = k := by omega
          subst hieq
          exact ⟨hPosD.mono (e5.trans (e6.trans (e7.trans (e8.trans (e9.trans (e10.trans (e11.trans (e12.trans e13)))))))), hNegD⟩
  obtain ⟨b3, e3, l3, hInAll⟩ := hInLoop (instSize + W_R) (Nat.le_refl _) b2 (Extends.refl b2)
  -- Helper: from gate equivalences `< q`, deduce wire equivalence for any wire valid at `q`.
  have hWireStep : ∀ (q : Nat) (b : EFBuilder hyps (vExtDefs R instSize s n mA mB M hs h8s)),
      Extends b3 b →
      (∀ r (hr : r < q), Derives b (fregeIff (wC (.gate (fwd.gates.length + (instSize + W_R) + r)))
        (vF Ntot G (DagLayout.rGateOut R instSize s r)))) →
      ∀ (u : InterpWire (instSize + W_R)), u.valid q = true →
      Step b 200 (fregeIff (wC (substWire fwd.gates.length inWires u)) (vF Ntot G (DagLayout.rWireNode R instSize s u))) := fun q b hb3 hGates u hu => by
    rcases u with (_ | _) | ⟨v, (_ | _)⟩ | r
    · obtain ⟨b', e', l', hs'⟩ := dIffSymm b ((hV0.mono (e2.trans e3)).mono hb3)
      exact ⟨b', e', by clear * - l'; omega, hs'⟩
    · obtain ⟨b', e', l', hs'⟩ := dIffSymm b ((hV1.mono (e2.trans e3)).mono hb3)
      exact ⟨b', e', by clear * - l'; omega, hs'⟩
    · exact ⟨b, Extends.refl b, Nat.le_add_right _ _, (hInAll v.val v.isLt).2.mono hb3⟩
    · exact ⟨b, Extends.refl b, Nat.le_add_right _ _, (hInAll v.val v.isLt).1.mono hb3⟩
    · exact ⟨b, Extends.refl b, Nat.le_add_right _ _, hGates r (of_decide_eq_true hu)⟩
  -- Step 3: Invert `(R.verifier instSize).gates` one 3-node gadget at a time.
  have hRWF := R.verifier_wf instSize
  have hRGateLoop : ∀ (q : Nat) (hq : q ≤ (R.verifier instSize).gates.length)
      (b : EFBuilder hyps (vExtDefs R instSize s n mA mB M hs h8s)),
      Extends b3 b →
      ∃ b', Extends b b' ∧ b'.lines.length ≤ b.lines.length + 12000 * q ∧
        ∀ r (hr : r < q), Derives b' (fregeIff (wC (.gate (fwd.gates.length + (instSize + W_R) + r)))
          (vF Ntot G (DagLayout.rGateOut R instSize s r))) := by
    intro q; induction q with
    | zero => intro _ b _; exact ⟨b, Extends.refl b, Nat.le_refl _, fun _ h => by cases h⟩
    | succ q ih =>
        intro hq b hb3
        obtain ⟨b4, e4, l4, hPrev⟩ := ih (Nat.le_of_lt hq) b hb3
        have hqLt : q < (R.verifier instSize).gates.length := hq
        have hCGIdxLt : fwd.gates.length + (instSize + W_R) + q < C.gates.length := by
          rw [hCGatesEq]; simp [hFwdLenEq]; omega
        have hCG : C.gates[fwd.gates.length + (instSize + W_R) + q]'hCGIdxLt =
            substGate fwd.gates.length inWires ((R.verifier instSize).gates[q]'hqLt) := by
          let cL := (R.verifier instSize).gates.map (substGate (castAddMulti W_R fwd).gates.length inWires)
          have hPrefLen : ((castAddMulti W_R fwd).gates ++
              (List.finRange (instSize + W_R)).map (fun i => InterpGate.not (inWires i))).length =
              fwd.gates.length + (instSize + W_R) := by
            rw [List.length_append, hFwdLenEq, List.length_map, List.length_finRange]
          have hEq : C.gates[fwd.gates.length + (instSize + W_R) + q]? = cL[q]? := by
            rw [hCGatesEq, List.getElem?_append_right (by rw [hPrefLen]; omega), hPrefLen, Nat.add_sub_cancel_left]
          rw [List.getElem?_eq_getElem hCGIdxLt, List.getElem?_eq_getElem (by simp [cL]; exact hqLt)] at hEq
          have hget : cL[q]'(by simp [cL]; exact hqLt) =
              substGate fwd.gates.length inWires ((R.verifier instSize).gates[q]'hqLt) := by
            dsimp only [cL]; simp only [List.getElem_map, hFwdLenEq]
          rw [hget] at hEq
          exact Option.some.inj hEq
        have hGateC := (hInvC.gate_eq (fwd.gates.length + (instSize + W_R) + q) hCGIdxLt).mono
          (e1.trans (e2.trans (e3.trans (hb3.trans e4))))
        rw [hCG] at hGateC
        let bIdx := DagLayout.rBase R instSize s + 3 * q
        have hb0G : bIdx < G := by
          dsimp only [bIdx, G, DagLayout.totalNodes, DagLayout.pfBase]; omega
        have hb1G : bIdx + 1 < G := by
          dsimp only [bIdx, G, DagLayout.totalNodes, DagLayout.pfBase]; omega
        have hb2G : bIdx + 2 < G := by
          dsimp only [bIdx, G, DagLayout.totalNodes, DagLayout.pfBase]; omega
        have hNKSub : ∀ (sub : Nat) (hsub : sub < 3),
            DagLayout.nodeKind R instSize s (bIdx + sub) =
              match (R.verifier instSize).gates[q]'hqLt with
              | .not w => if sub = 0 then .fixed (DagLayout.rWireNode R instSize s w) 0 else if sub = 1 then .fixed 1 bIdx else .fixed 1 (bIdx + 1)
              | .and l r => if sub = 0 then .fixed (DagLayout.rWireNode R instSize s r) 0 else if sub = 1 then .fixed (DagLayout.rWireNode R instSize s l) bIdx else .fixed (bIdx + 1) 0
              | .or l r => if sub = 0 then .fixed (DagLayout.rWireNode R instSize s l) 0 else if sub = 1 then .fixed bIdx (DagLayout.rWireNode R instSize s r) else .fixed 1 (bIdx + 1) := by
          intro sub hsub
          dsimp only [DagLayout.nodeKind, bIdx]
          have h1 : ¬ (DagLayout.rBase R instSize s + 3 * q + sub = 0) := by dsimp only [DagLayout.rBase, DagLayout.yNegBase, DagLayout.uNegBase, DagLayout.yBase, DagLayout.fwdBase]; omega
          have h2 : ¬ (DagLayout.rBase R instSize s + 3 * q + sub = 1) := by dsimp only [DagLayout.rBase, DagLayout.yNegBase, DagLayout.uNegBase, DagLayout.yBase, DagLayout.fwdBase]; omega
          have h3 : ¬ (DagLayout.rBase R instSize s + 3 * q + sub < DagLayout.aGateBase s) := by
            dsimp only [DagLayout.rBase, DagLayout.yNegBase, DagLayout.uNegBase, DagLayout.yBase, DagLayout.fwdBase, DagLayout.aGateBase]; omega
          have h4 : ¬ (DagLayout.rBase R instSize s + 3 * q + sub < DagLayout.fwdBase s) := by
            dsimp only [DagLayout.rBase, DagLayout.yNegBase, DagLayout.uNegBase, DagLayout.yBase, DagLayout.fwdBase]; omega
          have h5 : ¬ (DagLayout.rBase R instSize s + 3 * q + sub < DagLayout.yBase instSize s) := by dsimp only [DagLayout.rBase, DagLayout.yNegBase, DagLayout.uNegBase]; omega
          have h6 : ¬ (DagLayout.rBase R instSize s + 3 * q + sub < DagLayout.uNegBase R instSize s) := by dsimp only [DagLayout.rBase, DagLayout.yNegBase]; omega
          have h7 : ¬ (DagLayout.rBase R instSize s + 3 * q + sub < DagLayout.yNegBase R instSize s) := by dsimp only [DagLayout.rBase]; omega
          have h8 : ¬ (DagLayout.rBase R instSize s + 3 * q + sub < DagLayout.rBase R instSize s) := by omega
          have h9 : DagLayout.rBase R instSize s + 3 * q + sub < DagLayout.pfBase R instSize s := by dsimp only [DagLayout.pfBase]; omega
          simp only [h1, h2, h3, h4, h5, h6, h7, h8, h9, ↓reduceIte]
          have hSub : DagLayout.rBase R instSize s + 3 * q + sub - DagLayout.rBase R instSize s = 3 * q + sub := by omega
          have hDiv : (3 * q + sub) / 3 = q := by omega
          have hMod : (3 * q + sub) % 3 = sub := by omega
          have hGetD : (R.verifier instSize).gates.getD q (.not (.const false)) = (R.verifier instSize).gates[q]'hqLt := by
            rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hqLt, Option.getD_some]
          simp only [hSub, hDiv, hMod, hGetD]; rfl
        have hExtFixed : ∀ (sub l r : Nat) (hsub : sub < 3) (hbg : bIdx + sub < G)
            (bx : EFBuilder hyps (vExtDefs R instSize s n mA mB M hs h8s)),
            DagLayout.nodeKind R instSize s (bIdx + sub) = .fixed l r →
            Step bx 50 (fregeIff (vF Ntot G (bIdx + sub)) (.imp (vF Ntot G l) (vF Ntot G r))) := fun sub l r _ hbg bx hnk => by
          obtain ⟨bx1, ex1, lx1, hE⟩ := dExtIff (vExtDefs_len R instSize s n mA mB M hs h8s) bx (bIdx + sub) hbg
          have hD : vDef R instSize s n mA mB M hs h8s (bIdx + sub) hbg = .imp (vF Ntot G l) (vF Ntot G r) := by
            dsimp only [vDef]; rw [hnk]
          have hv : vF Ntot G (bIdx + sub) = .var ⟨Ntot + (bIdx + sub), by omega⟩ := by
            dsimp only [vF]; rw [dite_eq_left_of_eq_true (eq_true hbg)]
          rw [vExtDefs_getElem R instSize s n mA mB M hs h8s (bIdx + sub) hbg, hD, ← hv] at hE
          exact ⟨bx1, ex1, lx1, hE⟩
        have hV0_4 : Derives b4 (fregeIff (vF Ntot G 0) .falsum) := hV0.mono (e2.trans (e3.trans (hb3.trans e4)))
        have hV1_4 : Derives b4 (fregeIff (vF Ntot G 1) fregeTop) := hV1.mono (e2.trans (e3.trans (hb3.trans e4)))
        have hStepQ : Step b4 12000 (fregeIff (wC (.gate (fwd.gates.length + (instSize + W_R) + q)))
            (vF Ntot G (DagLayout.rGateOut R instSize s q))) := by
          have hgWF := hRWF.2 q hqLt
          cases hgq : (R.verifier instSize).gates[q]'hqLt with
          | not u =>
              rw [hgq] at hgWF hGateC
              obtain ⟨b5, e5, l5, hu⟩ := hWireStep q b4 (hb3.trans e4) hPrev u hgWF
              obtain ⟨b6, e6, l6, hNotU⟩ := dIffCongrNot b5 hu
              obtain ⟨b7, e7, l7, hG1⟩ := dIffTrans b6 ((hGateC.mono e5).mono e6) hNotU
              have hnk0 : DagLayout.nodeKind R instSize s (bIdx + 0) = .fixed (DagLayout.rWireNode R instSize s u) 0 := by
                have := hNKSub 0 (by decide); rw [hgq] at this; exact this
              have hnk1 : DagLayout.nodeKind R instSize s (bIdx + 1) = .fixed 1 bIdx := by
                have := hNKSub 1 (by decide); rw [hgq] at this; exact this
              have hnk2 : DagLayout.nodeKind R instSize s (bIdx + 2) = .fixed 1 (bIdx + 1) := by
                have := hNKSub 2 (by decide); rw [hgq] at this; exact this
              obtain ⟨b8, e8, l8, hE0⟩ := hExtFixed 0 _ _ (by decide) hb0G b7 hnk0
              obtain ⟨b9, e9, l9, hE1⟩ := hExtFixed 1 _ _ (by decide) hb1G b8 hnk1
              obtain ⟨b10, e10, l10, hE2⟩ := hExtFixed 2 _ _ (by decide) hb2G b9 hnk2
              let e410 := e5.trans (e6.trans (e7.trans (e8.trans (e9.trans e10))))
              obtain ⟨b11, e11, l11, hUR⟩ := dIffRefl b10 (vF Ntot G (DagLayout.rWireNode R instSize s u))
              obtain ⟨b12, e12, l12, h0Imp⟩ := dIffCongrImp b11 hUR ((hV0_4.mono e410).mono e11)
              obtain ⟨b13, e13, l13, hB0⟩ := dIffTrans b12 (((hE0.mono (e9.trans e10)).mono e11).mono e12) h0Imp
              -- `vF (bIdx + 1) ↔ vF bIdx` and `vF (bIdx + 2) ↔ vF (bIdx + 1)` via `dTopImpIff`.
              obtain ⟨b14, e14, l14, h1R⟩ := dIffRefl b13 (vF Ntot G bIdx)
              obtain ⟨b15, e15, l15, h1C⟩ := dIffCongrImp b14 ((hV1_4.mono e410).mono (e11.trans (e12.trans (e13.trans e14)))) h1R
              obtain ⟨b16, e16, l16, h1T⟩ := dTopImpIff b15 (vF Ntot G bIdx)
              obtain ⟨b17, e17, l17, h1A⟩ := dIffTrans b16 ((hE1.mono (e10.trans (e11.trans (e12.trans (e13.trans (e14.trans e15)))))).mono e16) (h1C.mono e16)
              obtain ⟨b18, e18, l18, hB1⟩ := dIffTrans b17 h1A ((h1T.mono e17))
              obtain ⟨b19, e19, l19, h2R⟩ := dIffRefl b18 (vF Ntot G (bIdx + 1))
              obtain ⟨b20, e20, l20, h2C⟩ := dIffCongrImp b19 ((hV1_4.mono e410).mono (e11.trans (e12.trans (e13.trans (e14.trans (e15.trans (e16.trans (e17.trans (e18.trans e19))))))))) h2R
              obtain ⟨b21, e21, l21, h2T⟩ := dTopImpIff b20 (vF Ntot G (bIdx + 1))
              obtain ⟨b22, e22, l22, h2A⟩ := dIffTrans b21
                (hE2.mono (e11.trans (e12.trans (e13.trans (e14.trans (e15.trans (e16.trans
                  (e17.trans (e18.trans (e19.trans (e20.trans e21))))))))))) (h2C.mono e21)
              obtain ⟨b23, e23, l23, hB2⟩ := dIffTrans b22 h2A (h2T.mono e22)
              obtain ⟨b24, e24, l24, h20⟩ := dIffTrans b23 hB2 (hB1.mono (e19.trans (e20.trans (e21.trans (e22.trans e23)))))
              obtain ⟨b25, e25, l25, h2N⟩ := dIffTrans b24 h20 (hB0.mono (e14.trans (e15.trans (e16.trans (e17.trans (e18.trans (e19.trans (e20.trans (e21.trans (e22.trans (e23.trans e24)))))))))))
              obtain ⟨b26, e26, l26, h2Ns⟩ := dIffSymm b25 h2N
              let e826 :=
                e8.trans (e9.trans (e10.trans (e11.trans (e12.trans (e13.trans (e14.trans
                  (e15.trans (e16.trans (e17.trans (e18.trans (e19.trans (e20.trans
                    (e21.trans (e22.trans (e23.trans (e24.trans (e25.trans e26)))))))))))))))))
              obtain ⟨b27, e27, l27, hd⟩ := dIffTrans b26 (hG1.mono e826) h2Ns
              have l516 := add_step_le (add_step_le (add_step_le (add_step_le (add_step_le
                (add_step_le (add_step_le (add_step_le (add_step_le (add_step_le
                  (add_step_le l5 l6) l7) l8) l9) l10) l11) l12) l13) l14) l15) l16
              have l1727 := add_step_le (add_step_le (add_step_le (add_step_le (add_step_le
                (add_step_le (add_step_le (add_step_le (add_step_le (add_step_le
                  l17 l18) l19) l20) l21) l22) l23) l24) l25) l26) l27
              have hlen : b27.lines.length ≤ b4.lines.length + 12000 :=
                Nat.le_trans (add_step_le l516 l1727) (Nat.add_le_add_left (by omega) _)
              exact ⟨b27, e5.trans (e6.trans (e7.trans (e826.trans e27))), hlen, hd⟩
          | and l r =>
              rw [hgq] at hgWF hGateC
              simp only [InterpGate.valid, Bool.and_eq_true] at hgWF
              obtain ⟨b5, e5, l5, hl⟩ := hWireStep q b4 (hb3.trans e4) hPrev l hgWF.1
              obtain ⟨b6, e6, l6, hr⟩ := hWireStep q b5 (hb3.trans (e4.trans e5)) (fun r' hr' => (hPrev r' hr').mono e5) r hgWF.2
              obtain ⟨b7, e7, l7, hAnd⟩ := dIffCongrAnd b6 (hl.mono e6) hr
              obtain ⟨b8, e8, l8, hG1⟩ := dIffTrans b7 (((hGateC.mono e5).mono e6).mono e7) hAnd
              have hnk0 : DagLayout.nodeKind R instSize s (bIdx + 0) = .fixed (DagLayout.rWireNode R instSize s r) 0 := by
                have := hNKSub 0 (by decide); rw [hgq] at this; exact this
              have hnk1 : DagLayout.nodeKind R instSize s (bIdx + 1) = .fixed (DagLayout.rWireNode R instSize s l) bIdx := by
                have := hNKSub 1 (by decide); rw [hgq] at this; exact this
              have hnk2 : DagLayout.nodeKind R instSize s (bIdx + 2) = .fixed (bIdx + 1) 0 := by
                have := hNKSub 2 (by decide); rw [hgq] at this; exact this
              obtain ⟨b9, e9, l9, hE0⟩ := hExtFixed 0 _ _ (by decide) hb0G b8 hnk0
              obtain ⟨b10, e10, l10, hE1⟩ := hExtFixed 1 _ _ (by decide) hb1G b9 hnk1
              obtain ⟨b11, e11, l11, hE2⟩ := hExtFixed 2 _ _ (by decide) hb2G b10 hnk2
              let e411 := e5.trans (e6.trans (e7.trans (e8.trans (e9.trans (e10.trans e11)))))
              obtain ⟨b12, e12, l12, hRR⟩ := dIffRefl b11 (vF Ntot G (DagLayout.rWireNode R instSize s r))
              obtain ⟨b13, e13, l13, h0C⟩ := dIffCongrImp b12 hRR ((hV0_4.mono e411).mono e12)
              obtain ⟨b14, e14, l14, hB0⟩ := dIffTrans b13 (((hE0.mono (e10.trans e11)).mono e12).mono e13) h0C
              obtain ⟨b15, e15, l15, hLR⟩ := dIffRefl b14 (vF Ntot G (DagLayout.rWireNode R instSize s l))
              obtain ⟨b16, e16, l16, h1C⟩ := dIffCongrImp b15 hLR (hB0.mono e15)
              obtain ⟨b17, e17, l17, hB1⟩ := dIffTrans b16 (hE1.mono (e11.trans (e12.trans (e13.trans (e14.trans (e15.trans e16)))))) h1C
              obtain ⟨b18, e18, l18, h2C⟩ := dIffCongrImp b17 hB1 ((hV0_4.mono e411).mono (e12.trans (e13.trans (e14.trans (e15.trans (e16.trans e17))))))
              obtain ⟨b19, e19, l19, hB2⟩ := dIffTrans b18 (hE2.mono (e12.trans (e13.trans (e14.trans (e15.trans (e16.trans (e17.trans e18))))))) h2C
              obtain ⟨b20, e20, l20, hB2s⟩ := dIffSymm b19 hB2
              obtain ⟨b21, e21, l21, hd⟩ := dIffTrans b20
                (hG1.mono (e9.trans (e10.trans (e11.trans (e12.trans (e13.trans (e14.trans
                  (e15.trans (e16.trans (e17.trans (e18.trans (e19.trans e20)))))))))))) hB2s
              have hlen : b21.lines.length ≤ b4.lines.length + 12000 :=
                Nat.le_trans (add_step_le (add_step_le (add_step_le (add_step_le (add_step_le
                  (add_step_le (add_step_le (add_step_le (add_step_le (add_step_le
                    (add_step_le (add_step_le (add_step_le (add_step_le (add_step_le
                      (add_step_le l5 l6) l7) l8) l9) l10) l11) l12) l13) l14) l15) l16) l17) l18) l19) l20) l21)
                  (Nat.add_le_add_left (by omega) _)
              exact ⟨b21, e411.trans (e12.trans (e13.trans (e14.trans (e15.trans (e16.trans (e17.trans (e18.trans (e19.trans (e20.trans e21))))))))), hlen, hd⟩
          | or l r =>
              rw [hgq] at hgWF hGateC
              simp only [InterpGate.valid, Bool.and_eq_true] at hgWF
              obtain ⟨b5, e5, l5, hl⟩ := hWireStep q b4 (hb3.trans e4) hPrev l hgWF.1
              obtain ⟨b6, e6, l6, hr⟩ := hWireStep q b5 (hb3.trans (e4.trans e5)) (fun r' hr' => (hPrev r' hr').mono e5) r hgWF.2
              obtain ⟨b7, e7, l7, hOr⟩ := dIffCongrOr b6 (hl.mono e6) hr
              obtain ⟨b8, e8, l8, hG1⟩ := dIffTrans b7 (((hGateC.mono e5).mono e6).mono e7) hOr
              have hnk0 : DagLayout.nodeKind R instSize s (bIdx + 0) = .fixed (DagLayout.rWireNode R instSize s l) 0 := by
                have := hNKSub 0 (by decide); rw [hgq] at this; exact this
              have hnk1 : DagLayout.nodeKind R instSize s (bIdx + 1) = .fixed bIdx (DagLayout.rWireNode R instSize s r) := by
                have := hNKSub 1 (by decide); rw [hgq] at this; exact this
              have hnk2 : DagLayout.nodeKind R instSize s (bIdx + 2) = .fixed 1 (bIdx + 1) := by
                have := hNKSub 2 (by decide); rw [hgq] at this; exact this
              obtain ⟨b9, e9, l9, hE0⟩ := hExtFixed 0 _ _ (by decide) hb0G b8 hnk0
              obtain ⟨b10, e10, l10, hE1⟩ := hExtFixed 1 _ _ (by decide) hb1G b9 hnk1
              obtain ⟨b11, e11, l11, hE2⟩ := hExtFixed 2 _ _ (by decide) hb2G b10 hnk2
              let e411 := e5.trans (e6.trans (e7.trans (e8.trans (e9.trans (e10.trans e11)))))
              obtain ⟨b12, e12, l12, hLR⟩ := dIffRefl b11 (vF Ntot G (DagLayout.rWireNode R instSize s l))
              obtain ⟨b13, e13, l13, h0C⟩ := dIffCongrImp b12 hLR ((hV0_4.mono e411).mono e12)
              obtain ⟨b14, e14, l14, hB0⟩ := dIffTrans b13 (((hE0.mono (e10.trans e11)).mono e12).mono e13) h0C
              obtain ⟨b15, e15, l15, hRR⟩ := dIffRefl b14 (vF Ntot G (DagLayout.rWireNode R instSize s r))
              obtain ⟨b16, e16, l16, h1C⟩ := dIffCongrImp b15 (hB0.mono e15) hRR
              obtain ⟨b17, e17, l17, hB1⟩ := dIffTrans b16 (hE1.mono (e11.trans (e12.trans (e13.trans (e14.trans (e15.trans e16)))))) h1C
              obtain ⟨b18, e18, l18, h2R⟩ := dIffRefl b17 (vF Ntot G (bIdx + 1))
              obtain ⟨b19, e19, l19, h2C⟩ := dIffCongrImp b18 ((hV1_4.mono e411).mono (e12.trans (e13.trans (e14.trans (e15.trans (e16.trans (e17.trans e18))))))) h2R
              obtain ⟨b20, e20, l20, h2T⟩ := dTopImpIff b19 (vF Ntot G (bIdx + 1))
              obtain ⟨b21, e21, l21, h2A⟩ := dIffTrans b20 (hE2.mono (e12.trans (e13.trans (e14.trans (e15.trans (e16.trans (e17.trans (e18.trans (e19.trans e20))))))))) (h2C.mono e20)
              obtain ⟨b22, e22, l22, h21⟩ := dIffTrans b21 h2A (h2T.mono e21)
              obtain ⟨b23, e23, l23, hB2⟩ := dIffTrans b22 h21 (hB1.mono (e18.trans (e19.trans (e20.trans (e21.trans e22)))))
              obtain ⟨b24, e24, l24, hB2s⟩ := dIffSymm b23 hB2
              obtain ⟨b25, e25, l25, hd⟩ := dIffTrans b24
                (hG1.mono (e9.trans (e10.trans (e11.trans (e12.trans (e13.trans (e14.trans (e15.trans
                  (e16.trans (e17.trans (e18.trans (e19.trans (e20.trans (e21.trans (e22.trans
                    (e23.trans e24)))))))))))))))) hB2s
              have hlen : b25.lines.length ≤ b4.lines.length + 12000 :=
                Nat.le_trans (add_step_le (add_step_le (add_step_le (add_step_le (add_step_le
                  (add_step_le (add_step_le (add_step_le (add_step_le (add_step_le
                    (add_step_le (add_step_le (add_step_le (add_step_le (add_step_le
                      (add_step_le (add_step_le (add_step_le (add_step_le (add_step_le l5 l6)
                        l7) l8) l9) l10) l11) l12) l13) l14) l15) l16) l17) l18) l19) l20) l21) l22) l23) l24) l25)
                  (Nat.add_le_add_left (by omega) _)
              exact ⟨b25, e411.trans (e12.trans (e13.trans (e14.trans (e15.trans (e16.trans (e17.trans
                (e18.trans (e19.trans (e20.trans (e21.trans (e22.trans (e23.trans (e24.trans e25))))))))))))), hlen, hd⟩
        obtain ⟨b5, e5, l5, hQ⟩ := hStepQ
        refine ⟨b5, e4.trans e5, Nat.le_trans (add_step_le l4 l5) (Nat.add_le_add_left (by simp only [Nat.mul_add]; omega) _), fun r hr => ?_⟩
        by_cases hrq : r < q
        · exact (hPrev r hrq).mono e5
        · have hreq : r = q := by omega
          subst hreq; exact hQ
  obtain ⟨b4, e4, l4, hRGates⟩ := hRGateLoop (R.verifier instSize).gates.length (Nat.le_refl _) b3 (Extends.refl b3)
  -- Step 4: Match `C.outputs.getD 0` with `rNodeIdx R instSize s` and detach via `hVerOut`.
  have hOutEq : C.outputs.getD 0 (.const false) =
      substWire fwd.gates.length inWires (R.verifier instSize).output := by
    dsimp only [C, efTFNPCombined, pairMultiCircuit, interpToMulti, composeSplitCircuit, substMultiCircuit]
    simp only [List.cons_append, List.getD_eq_getElem?_getD, List.getElem?_cons_zero, Option.getD_some,
      List.map_cons, List.get_eq_getElem, List.getElem_cons_zero]
    dsimp only [W_R] at hFwdLenEq
    rw [hFwdLenEq]; rfl
  obtain ⟨b5, e5, l5, hOutIff⟩ := hWireStep (R.verifier instSize).gates.length b4 e4 hRGates
    (R.verifier instSize).output hRWF.1
  rw [← hOutEq] at hOutIff
  obtain ⟨b6, e6, l6, hImp⟩ := dIffMP b5 hOutIff
  obtain ⟨b7, e7, l7, hd⟩ := dMP b6 ((((((hVerOut.mono e1).mono e2).mono e3).mono e4).mono e5).mono e6) hImp
  have hyLeG : DagLayout.yBase instSize s ≤ G := by
    dsimp only [G, DagLayout.totalNodes, DagLayout.pfBase, DagLayout.rBase, DagLayout.yNegBase, DagLayout.uNegBase]; omega
  have hInLeG : instSize + W_R ≤ G := by
    dsimp only [G, W_R, DagLayout.totalNodes, DagLayout.pfBase, DagLayout.rBase, DagLayout.yNegBase, DagLayout.uNegBase]; omega
  have hRLeG : 3 * (R.verifier instSize).gates.length ≤ G := by
    dsimp only [G, DagLayout.totalNodes, DagLayout.pfBase]; omega
  have hBound : 800 + (7000 * DagLayout.yBase instSize s * DagLayout.yBase instSize s + 4000 * DagLayout.yBase instSize s) +
      2500 * (instSize + W_R) + 12000 * (R.verifier instSize).gates.length + 200 + 75 + 1 ≤
      15000 * G * G + 20000 * G + 5000 := by
    have hSq : DagLayout.yBase instSize s * DagLayout.yBase instSize s ≤ G * G := Nat.mul_le_mul hyLeG hyLeG
    have h7 : 7000 * DagLayout.yBase instSize s * DagLayout.yBase instSize s ≤ 15000 * G * G := by
      rw [Nat.mul_assoc, Nat.mul_assoc]; exact Nat.mul_le_mul (by omega) hSq
    omega
  exact ⟨b7, e1.trans (e2.trans (e3.trans (e4.trans (e5.trans (e6.trans e7))))),
    Nat.le_trans (add_step_le (add_step_le (add_step_le (add_step_le (add_step_le (add_step_le l1 l2) l3) l4) l5) l6) l7)
      (Nat.add_le_add_left hBound _), hd⟩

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
      obtain ⟨b4, e4, l4, hd⟩ := dIffTrans b3 (((hO.mono e1).mono e2).mono e3) hOC
      have hlen : b4.lines.length ≤ b0.lines.length + (1300 * (k :: rest).length + 60) :=
        Nat.le_trans (add_step_le (add_step_le (add_step_le l1 l2) l3) l4)
          (Nat.add_le_add_left (by simp only [List.length_cons, Nat.mul_add]; omega) _)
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
  exact ⟨b3, e1.trans (e2.trans e3),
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
          (DagLayout.constMaskWire (nB + nZ) G idx))
        (vF Ntot G idx)) := by
  let Ntot := ((nA + mA) + (nB + mB) + nZ + w) + M
  have hMapEq : ((List.finRange G).map fun j =>
        (wFB (nA := nA) (nB := nB) (nZ := nZ) (mA := mA) (mB := mB) (w := w) (M := M) (E := G)
          (DagLayout.constMaskWire (nB + nZ) G idx j), vF Ntot G j.val)) =
      (List.finRange G).map (fun k =>
        (if k.val = idx then fregeTop else (.falsum : FregeFormula (Ntot + G)), vF Ntot G k.val)) := by
    refine List.map_congr_left fun k _ => ?_
    dsimp only [DagLayout.constMaskWire, wFB, BoundedDepthFregeAndInterpolation.wireToTermB, termToForm]
    by_cases hk : k.val = idx <;> simp [hk]
  have hmem : idx ∈ (List.finRange G).map Fin.val := List.mem_map.mpr ⟨⟨idx, hidx⟩, List.mem_finRange _, rfl⟩
  obtain ⟨b1, e1, l1, hd⟩ := dMuxListConst b0 (vF Ntot G) idx (List.finRange G) hmem (List.nodup_finRange G)
  rw [← hMapEq] at hd; rw [List.length_finRange] at l1
  exact ⟨b1, e1, l1, hd⟩

/-- Syntactic `cbIsImp` reflection: from `H → wFB (cbIsImp m p q cb).wire`, derives
`H → (muxAll m ↔ (muxAll p → muxAll q))` in `O(G^2)` steps! -/
private theorem derives_isImp_imp (R : CircuitTFNP) (instSize s n mA mB M : Nat)
    (hs : 0 < s) (h8s : 8 * (s * s) ≤ n)
    {hyps : List (FregeFormula (((s + mA) + (DagLayout.witLenB R instSize s + mB) + n + R.outLen instSize) + M))}
    {gs : List (InterpGate (DagLayout.witLenB R instSize s + n))}
    (m p q : Fin (DagLayout.totalNodes R instSize s) → InterpWire (DagLayout.witLenB R instSize s + n))
    (hm : ∀ k, (m k).valid 0 = true) (hp : ∀ k, (p k).valid 0 = true) (hq : ∀ k, (q k).valid 0 = true)
    (H : FregeFormula ((((s + mA) + (DagLayout.witLenB R instSize s + mB) + n + R.outLen instSize) + M) +
      DagLayout.totalNodes R instSize s))
    (cb : CB (DagLayout.witLenB R instSize s + n))
    (b0 : EFBuilder hyps (vExtDefs R instSize s n mA mB M hs h8s))
    (hInv : CBInv gs (wFB (nA := s) (nB := DagLayout.witLenB R instSize s) (nZ := n) (mA := mA) (mB := mB)
      (w := R.outLen instSize) (M := M) (E := DagLayout.totalNodes R instSize s)) b0)
    (hP : CBPrefix (DagLayout.cbIsImp R instSize s n hs h8s m p q hm hp hq cb).cb gs)
    (hVImp : ∀ (g : Nat) (hg : g < DagLayout.totalNodes R instSize s),
      (DagLayout.nodeKind R instSize s g).isImp = true →
      Derives b0 (fregeIff
        (vF (((s + mA) + (DagLayout.witLenB R instSize s + mB) + n + R.outLen instSize) + M)
          (DagLayout.totalNodes R instSize s) g)
        (.imp (muxAll (nA := s) (nB := DagLayout.witLenB R instSize s) (nZ := n) (mA := mA) (mB := mB)
                (w := R.outLen instSize) (M := M) (DagLayout.childMaskWire R instSize s n hs h8s false g hg))
              (muxAll (nA := s) (nB := DagLayout.witLenB R instSize s) (nZ := n) (mA := mA) (mB := mB)
                (w := R.outLen instSize) (M := M) (DagLayout.childMaskWire R instSize s n hs h8s true g hg)))))
    (hH : Derives b0 (.imp H (wFB (nA := s) (nB := DagLayout.witLenB R instSize s) (nZ := n) (mA := mA) (mB := mB)
      (w := R.outLen instSize) (M := M) (E := DagLayout.totalNodes R instSize s)
      (DagLayout.cbIsImp R instSize s n hs h8s m p q hm hp hq cb).wire))) :
    let G := DagLayout.totalNodes R instSize s
    Step b0 (22000 * (G * G) + 10000 * G + 2000)
      (.imp H (fregeIff
        (muxAll (nA := s) (nB := DagLayout.witLenB R instSize s) (nZ := n) (mA := mA) (mB := mB)
          (w := R.outLen instSize) (M := M) m)
        (.imp
          (muxAll (nA := s) (nB := DagLayout.witLenB R instSize s) (nZ := n) (mA := mA) (mB := mB)
            (w := R.outLen instSize) (M := M) p)
          (muxAll (nA := s) (nB := DagLayout.witLenB R instSize s) (nZ := n) (mA := mA) (mB := mB)
            (w := R.outLen instSize) (M := M) q)))) := by
  let N0 := (s + mA) + (DagLayout.witLenB R instSize s + mB) + n
  let Ntot := (N0 + R.outLen instSize) + M
  let G := DagLayout.totalNodes R instSize s
  let wB := wFB (nA := s) (nB := DagLayout.witLenB R instSize s) (nZ := n) (mA := mA) (mB := mB)
    (w := R.outLen instSize) (M := M) (E := G)
  let Q := FregeFormula.imp
    (muxAll (nA := s) (nB := DagLayout.witLenB R instSize s) (nZ := n) (mA := mA) (mB := mB)
      (w := R.outLen instSize) (M := M) p)
    (muxAll (nA := s) (nB := DagLayout.witLenB R instSize s) (nZ := n) (mA := mA) (mB := mB)
      (w := R.outLen instSize) (M := M) q)
  let rAny := cbAny0 m hm cb
  let rAll := cbFoldAll _ (DagLayout.cbIsImpGuard R instSize s n hs h8s m p q hm hp hq) (List.finRange G) rAny.cb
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
  obtain ⟨b7, e7, l7, hAnyD⟩ := dSyll b6 (((hHAnyW.mono e4).mono e5).mono e6) hAnyMP
  -- Extract per-node implications via `cbInv_foldAll_imp`.
  have hGuardStep : ∀ (g : Fin G) (cb1 : CB (DagLayout.witLenB R instSize s + n))
      (b : EFBuilder hyps (vExtDefs R instSize s n mA mB M hs h8s)),
      Extends b0 b →
      CBInv gs wB b →
      CBPrefix (DagLayout.cbIsImpGuard R instSize s n hs h8s m p q hm hp hq g cb1).cb gs →
      Derives b (.imp H (wB (DagLayout.cbIsImpGuard R instSize s n hs h8s m p q hm hp hq g cb1).wire)) →
      Step b (19000 * G + 4500) (.imp H (.imp (wB (m g)) (fregeIff (vF Ntot G g.val) Q))) := fun g cb1 b hb0 hIb hPg hHg => by
    by_cases hImp : (DagLayout.nodeKind R instSize s g.val).isImp = true
    · let rEqL := cbEqMask0 (DagLayout.childMaskWire R instSize s n hs h8s false g.val g.isLt) p
        (DagLayout.childMaskWire_valid R instSize s n hs h8s false g.val g.isLt) hp cb1
      let rEqR := cbEqMask0 (DagLayout.childMaskWire R instSize s n hs h8s true g.val g.isLt) q
        (DagLayout.childMaskWire_valid R instSize s n hs h8s true g.val g.isLt) hq rEqL.cb
      let rBoth := cbAnd rEqR.cb rEqL.wire rEqR.wire (rEqR.valid_old rEqL.wire_valid) rEqR.wire_valid
      let rImp := cbImp rBoth.cb (m g) rBoth.wire (InterpWire.valid_mono (Nat.zero_le _) (hm g)) rBoth.wire_valid
      have hPImp : CBPrefix rImp.cb gs := by
        simpa only [DagLayout.cbIsImpGuard, hImp, ↓reduceDIte, cbSeqAnd, CBRes.bind2, rEqL, rEqR, rBoth, rImp] using hPg
      have hHImp : Derives b (.imp H (wB rImp.wire)) := by
        simpa only [DagLayout.cbIsImpGuard, hImp, ↓reduceDIte, cbSeqAnd, CBRes.bind2, rEqL, rEqR, rBoth, rImp] using hHg
      have hPBoth : CBPrefix rBoth.cb gs := CBPrefix.of_res rImp hPImp
      have hPR : CBPrefix rEqR.cb gs := CBPrefix.of_res rBoth hPBoth
      have hPL : CBPrefix rEqL.cb gs := CBPrefix.of_res rEqR hPR
      obtain ⟨c1, ec1, lc1, hImpEq⟩ := cbInv_imp hIb rBoth.cb (m g) rBoth.wire
        (InterpWire.valid_mono (Nat.zero_le _) (hm g)) rBoth.wire_valid hPImp
      obtain ⟨c2, ec2, lc2, hImpMP⟩ := dIffMP c1 hImpEq
      obtain ⟨c3, ec3, lc3, hHMB⟩ := dSyll c2 ((hHImp.mono ec1).mono ec2) hImpMP
      obtain ⟨c4, ec4, lc4, hUnc⟩ := dUncurry c3 hHMB -- `(H ∧ wB (m g)) → wB rBoth.wire`
      have hBothEq := cbInv_and (hIb.mono (ec1.trans (ec2.trans (ec3.trans ec4)))) rEqR.cb rEqL.wire rEqR.wire
        (rEqR.valid_old rEqL.wire_valid) rEqR.wire_valid hPBoth
      obtain ⟨c5, ec5, lc5, hBothMP⟩ := dIffMP c4 hBothEq
      obtain ⟨c6, ec6, lc6, hHand⟩ := dSyll c5 (hUnc.mono ec5) hBothMP
      obtain ⟨c7, ec7, lc7, hHL⟩ := dImpAndElimL c6 hHand
      obtain ⟨c8, ec8, lc8, hHR⟩ := dImpAndElimR c7 (hHand.mono ec7)
      let e08 := ec1.trans (ec2.trans (ec3.trans (ec4.trans (ec5.trans (ec6.trans (ec7.trans ec8))))))
      obtain ⟨c9, ec9, lc9, hMuxL⟩ := derives_eqMask_mux _ p _ hp (fregeAnd H (wB (m g))) cb1 c8
        (hIb.mono e08) hPL (hHL.mono ec8)
      obtain ⟨c10, ec10, lc10, hMuxR⟩ := derives_eqMask_mux _ q _ hq (fregeAnd H (wB (m g))) rEqL.cb c9
        (hIb.mono (e08.trans ec9)) hPR (hHR.mono ec9)
      obtain ⟨c11, ec11, lc11, hCongr⟩ := dImpIffCongrImp c10 (hMuxL.mono ec10) hMuxR
      obtain ⟨c12, ec12, lc12, hVW⟩ := dWeaken c11
        (((hVImp g.val g.isLt hImp).mono hb0).mono (e08.trans (ec9.trans (ec10.trans ec11)))) (fregeAnd H (wB (m g)))
      obtain ⟨c13, ec13, lc13, hTr⟩ := dImpIffTrans c12 hVW (hCongr.mono ec12)
      obtain ⟨c14, ec14, lc14, hd⟩ := dCurry c13 hTr
      have l17 := add_step_le (add_step_le (add_step_le (add_step_le (add_step_le (add_step_le lc1 lc2) lc3) lc4) lc5) lc6) lc7
      have l814 := add_step_le (add_step_le (add_step_le (add_step_le (add_step_le (add_step_le lc8 lc9) lc10) lc11) lc12) lc13) lc14
      exact ⟨c14, e08.trans (ec9.trans (ec10.trans (ec11.trans (ec12.trans (ec13.trans ec14))))),
        Nat.le_trans (add_step_le l17 l814) (Nat.add_le_add_left (by omega) _), hd⟩
    · have hNotF : (DagLayout.nodeKind R instSize s g.val).isImp = false := by
        cases hv : (DagLayout.nodeKind R instSize s g.val).isImp
        · rfl
        · exact False.elim (hImp hv)
      let rN := cbNot cb1 (m g) (InterpWire.valid_mono (Nat.zero_le _) (hm g))
      have hPN : CBPrefix rN.cb gs := by
        simpa only [DagLayout.cbIsImpGuard, hNotF, Bool.false_eq_true, ↓reduceDIte, CBRes.castSem, rN] using hPg
      have hHN : Derives b (.imp H (wB rN.wire)) := by
        simpa only [DagLayout.cbIsImpGuard, hNotF, Bool.false_eq_true, ↓reduceDIte, CBRes.castSem, rN] using hHg
      have hNEq := cbInv_not hIb cb1 (m g) (InterpWire.valid_mono (Nat.zero_le _) (hm g)) hPN
      obtain ⟨c1, ec1, lc1, hNMP⟩ := dIffMP b hNEq
      obtain ⟨c2, ec2, lc2, hHNeg⟩ := dSyll c1 (hHN.mono ec1) hNMP -- `H → (wB (m g)).neg`
      obtain ⟨c3, ec3, lc3, hEx⟩ := dExFalso c2 (fregeIff (vF Ntot G g.val) Q)
      obtain ⟨c4, ec4, lc4, hC⟩ := dComp3 c3 (wB (m g)) .falsum (fregeIff (vF Ntot G g.val) Q)
      obtain ⟨c5, ec5, lc5, hM⟩ := dMP c4 ((hEx.mono ec4)) hC
      obtain ⟨c6, ec6, lc6, hd⟩ := dSyll c5 (((hHNeg.mono ec3).mono ec4).mono ec5) hM
      exact ⟨c6, ec1.trans (ec2.trans (ec3.trans (ec4.trans (ec5.trans ec6)))),
        Nat.le_trans (add_step_le (add_step_le (add_step_le (add_step_le (add_step_le lc1 lc2) lc3) lc4) lc5) lc6)
          (Nat.add_le_add_left (by omega) _), hd⟩
  let e07 := e04.trans (e5.trans (e6.trans e7))
  have hAllLoop : ∀ (xs : List (Fin G)) (cb1 : CB (DagLayout.witLenB R instSize s + n))
      (b : EFBuilder hyps (vExtDefs R instSize s n mA mB M hs h8s)),
      Extends b0 b → CBInv gs wB b →
      CBPrefix (cbFoldAll _ (DagLayout.cbIsImpGuard R instSize s n hs h8s m p q hm hp hq) xs cb1).cb gs →
      Derives b (.imp H (wB (cbFoldAll _ (DagLayout.cbIsImpGuard R instSize s n hs h8s m p q hm hp hq) xs cb1).wire)) →
      ∃ b', Extends b b' ∧ b'.lines.length ≤ b.lines.length + (19000 * G + 4700) * xs.length ∧
        ∀ g ∈ xs, Derives b' (.imp H (.imp (wB (m g)) (fregeIff (vF Ntot G g.val) Q))) := by
    intro xs; induction xs with
    | nil => intro _ b _ _ _ _; exact ⟨b, Extends.refl b, Nat.le_refl _, fun _ h => by cases h⟩
    | cons y rest ih =>
        intro cb1 b hb0 hIb hPx hHx
        let rY := DagLayout.cbIsImpGuard R instSize s n hs h8s m p q hm hp hq y cb1
        let rR := cbFoldAll _ (DagLayout.cbIsImpGuard R instSize s n hs h8s m p q hm hp hq) rest rY.cb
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
        refine ⟨c6, ec04.trans (ec5.trans ec6), hlen, fun x hx => ?_⟩
        rcases List.mem_cons.mp hx with rfl | hx'
        · exact hQY.mono ec6
        · exact hRest x hx'
  obtain ⟨b8, e8, l8, hEachG⟩ := hAllLoop (List.finRange G) rAny.cb b7 e07 (hInv.mono e07) hPAll
    (((hHAllW.mono e5).mono e6).mono e7)
  -- Collapse via `dImpMuxCollapse`!
  have hAnyFold : ((List.finRange G).map fun j => (wB (m j), vF Ntot G j.val)).foldr (fun x acc => fregeOr x.1 acc) .falsum =
      (List.finRange G).foldr (fun g acc => fregeOr (wB (m g)) acc) .falsum := by
    clear * -
    induction List.finRange G with
    | nil => rfl
    | cons _ _ ih => simp only [List.map_cons, List.foldr_cons, ih]
  have hAny8 : Derives b8 (.imp H (((List.finRange G).map fun j => (wB (m j), vF Ntot G j.val)).foldr
      (fun x acc => fregeOr x.1 acc) .falsum)) := by
    rw [hAnyFold]; exact hAnyD.mono e8
  obtain ⟨b9, e9, l9, hd⟩ := dImpMuxCollapse b8 H Q ((List.finRange G).map fun j => (wB (m j), vF Ntot G j.val))
    hAny8 (fun x hx => by obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hx; exact hEachG j hj)
  simp only [List.length_map, List.length_finRange] at l5 l8 l9
  have l15 := add_step_le (add_step_le (add_step_le (add_step_le l1 l2) l3) l4) l5
  have l69 := add_step_le (add_step_le (add_step_le l6 l7) l8) l9
  have h1 : (19000 * G + 4700) * G = 19000 * (G * G) + 4700 * G := by rw [Nat.add_mul, Nat.mul_assoc]
  exact ⟨b9, e07.trans (e8.trans e9),
    Nat.le_trans (add_step_le l15 l69) (Nat.add_le_add_left (by clear * - h1; dsimp only [G] at h1 ⊢; omega) _), hd⟩

/-- Replays one verifier-checked Hilbert step `t < T` (`cbStepOK`), deriving `muxAll (stepMaskWire t 0)`
from previously derived steps `i < t` and the `A`/`R` anchors. -/
private theorem derives_stepOK (R : CircuitTFNP) (instSize s n mA mB M : Nat)
    (hs : 0 < s) (h8s : 8 * (s * s) ≤ n)
    {hyps : List (FregeFormula (((s + mA) + (DagLayout.witLenB R instSize s + mB) + n + R.outLen instSize) + M))}
    {gs : List (InterpGate (DagLayout.witLenB R instSize s + n))}
    (t : Fin (dagBudgetConst * (s * s))) (cb : CB (DagLayout.witLenB R instSize s + n))
    (b0 : EFBuilder hyps (vExtDefs R instSize s n mA mB M hs h8s))
    (hInv : CBInv gs (wFB (nA := s) (nB := DagLayout.witLenB R instSize s) (nZ := n) (mA := mA) (mB := mB)
      (w := R.outLen instSize) (M := M) (E := DagLayout.totalNodes R instSize s)) b0)
    (hP : CBPrefix (DagLayout.cbStepOK R instSize s n hs h8s t cb).cb gs)
    (hV0 : Derives b0 (fregeIff (vF (((s + mA) + (DagLayout.witLenB R instSize s + mB) + n + R.outLen instSize) + M)
      (DagLayout.totalNodes R instSize s) 0) .falsum))
    (hVA : Derives b0 (vF (((s + mA) + (DagLayout.witLenB R instSize s + mB) + n + R.outLen instSize) + M)
      (DagLayout.totalNodes R instSize s) (DagLayout.aOutNode s)))
    (hVR : Derives b0 (vF (((s + mA) + (DagLayout.witLenB R instSize s + mB) + n + R.outLen instSize) + M)
      (DagLayout.totalNodes R instSize s) (DagLayout.rNodeIdx R instSize s)))
    (hVImp : ∀ (g : Nat) (hg : g < DagLayout.totalNodes R instSize s),
      (DagLayout.nodeKind R instSize s g).isImp = true →
      Derives b0 (fregeIff
        (vF (((s + mA) + (DagLayout.witLenB R instSize s + mB) + n + R.outLen instSize) + M)
          (DagLayout.totalNodes R instSize s) g)
        (.imp (muxAll (nA := s) (nB := DagLayout.witLenB R instSize s) (nZ := n) (mA := mA) (mB := mB)
                (w := R.outLen instSize) (M := M) (DagLayout.childMaskWire R instSize s n hs h8s false g hg))
              (muxAll (nA := s) (nB := DagLayout.witLenB R instSize s) (nZ := n) (mA := mA) (mB := mB)
                (w := R.outLen instSize) (M := M) (DagLayout.childMaskWire R instSize s n hs h8s true g hg)))))
    (hPrev : ∀ (i : Nat) (hi : i < t.val),
      Derives b0 (muxAll (nA := s) (nB := DagLayout.witLenB R instSize s) (nZ := n) (mA := mA) (mB := mB)
        (w := R.outLen instSize) (M := M)
        (DagLayout.stepMaskWire R instSize s n i 0 (Nat.lt_trans hi t.isLt) (by decide))))
    (hOK : Derives b0 (wFB (nA := s) (nB := DagLayout.witLenB R instSize s) (nZ := n) (mA := mA) (mB := mB)
      (w := R.outLen instSize) (M := M) (E := DagLayout.totalNodes R instSize s)
      (DagLayout.cbStepOK R instSize s n hs h8s t cb).wire)) :
    let G := DagLayout.totalNodes R instSize s
    let T := dagBudgetConst * (s * s)
    Step b0 (300000 * (G * G) + 200000 * G + 20000 * (T * G) + 50000 * T + 50000)
      (muxAll (nA := s) (nB := DagLayout.witLenB R instSize s) (nZ := n) (mA := mA) (mB := mB)
        (w := R.outLen instSize) (M := M) (DagLayout.stepMaskWire R instSize s n t.val 0 t.isLt (by decide))) := by
  let N0 := (s + mA) + (DagLayout.witLenB R instSize s + mB) + n
  let Ntot := (N0 + R.outLen instSize) + M
  let G := DagLayout.totalNodes R instSize s
  let T := dagBudgetConst * (s * s)
  let W := DagLayout.witLenB R instSize s
  let wB := wFB (nA := s) (nB := W) (nZ := n) (mA := mA) (mB := mB) (w := R.outLen instSize) (M := M) (E := G)
  let mx := muxAll (nA := s) (nB := W) (nZ := n) (mA := mA) (mB := mB) (w := R.outLen instSize) (M := M) (G := G)
  let sm := fun (sl : Nat) (hsl : sl < 9) => DagLayout.stepMaskWire R instSize s n t.val sl t.isLt hsl
  let smV := fun (sl : Nat) (hsl : sl < 9) => DagLayout.stepMaskWire_valid R instSize s n t.val sl t.isLt hsl
  let line := sm 0 (by decide); let lineV := smV 0 (by decide)
  let cMask := DagLayout.constMaskWire (W + n) G; let cMaskV := fun idx => DagLayout.constMaskWire_valid (W + n) G idx
  let mkI := DagLayout.cbIsImp R instSize s n hs h8s
  -- Helper: from `r = cbSeqOr f g cb1` with `CBPrefix r.cb gs`, prove `wB r.wire → Goal` from both branches.
  have hSeqOrElim : ∀ {P1 P2 : Assignment (W + n) → Bool}
      (f : (cb1 : CB (W + n)) → CBRes (W + n) cb1 P1)
      (g : (cb1 : CB (W + n)) → CBRes (W + n) cb1 P2)
      (cb1 : CB (W + n)) (b : EFBuilder hyps (vExtDefs R instSize s n mA mB M hs h8s))
      (B1 B2 : Nat)
      (hIb : CBInv gs wB b) (hPx : CBPrefix (cbSeqOr f g cb1).cb gs),
      (CBPrefix (f cb1).cb gs → Step b B1 (.imp (wB (f cb1).wire) (mx line))) →
      (∀ b', Extends b b' → CBPrefix (g (f cb1).cb).cb gs → Step b' B2 (.imp (wB (g (f cb1).cb).wire) (mx line))) →
      Step b (B1 + B2 + 250) (.imp (wB (cbSeqOr f g cb1).wire) (mx line)) := by
    intro P1 P2 f g cb1 b B1 B2 hIb hPx h1 h2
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
    exact ⟨c5, ec1.trans (ec2.trans (ec3.trans (ec4.trans ec5))),
      Nat.le_trans (add_step_le (add_step_le (add_step_le (add_step_le lc1 lc2) lc3) lc4) lc5)
        (Nat.add_le_add_left (by omega) _), hd⟩
  -- Helper: unpack `H → wB (cbSeqAnd f g cb1).wire` into `H → wB (f cb1).wire` and `H → wB (g (f cb1).cb).wire`.
  have hSeqAndSplit : ∀ {P1 P2 : Assignment (W + n) → Bool}
      (f : (cb1 : CB (W + n)) → CBRes (W + n) cb1 P1)
      (g : (cb1 : CB (W + n)) → CBRes (W + n) cb1 P2)
      (cb1 : CB (W + n)) (H : FregeFormula (Ntot + G))
      (b : EFBuilder hyps (vExtDefs R instSize s n mA mB M hs h8s)),
      CBInv gs wB b → CBPrefix (cbSeqAnd f g cb1).cb gs →
      Derives b (.imp H (wB (cbSeqAnd f g cb1).wire)) →
      ∃ b', Extends b b' ∧ b'.lines.length ≤ b.lines.length + 180 ∧
        CBPrefix (f cb1).cb gs ∧ CBPrefix (g (f cb1).cb).cb gs ∧
        Derives b' (.imp H (wB (f cb1).wire)) ∧ Derives b' (.imp H (wB (g (f cb1).cb).wire)) := by
    intro P1 P2 f g cb1 H b hIb hPx hHx
    let r1 := f cb1; let r2 := g r1.cb
    let rA := cbAnd r2.cb r1.wire r2.wire (r2.valid_old r1.wire_valid) r2.wire_valid
    have hP2 : CBPrefix r2.cb gs := CBPrefix.of_res rA hPx
    have hP1 : CBPrefix r1.cb gs := CBPrefix.of_res r2 hP2
    have hAEq := cbInv_and hIb r2.cb r1.wire r2.wire (r2.valid_old r1.wire_valid) r2.wire_valid hPx
    obtain ⟨c1, ec1, lc1, hMP⟩ := dIffMP b hAEq
    obtain ⟨c2, ec2, lc2, hHA⟩ := dSyll c1 (hHx.mono ec1) hMP
    obtain ⟨c3, ec3, lc3, hL⟩ := dImpAndElimL c2 hHA
    obtain ⟨c4, ec4, lc4, hR⟩ := dImpAndElimR c3 (hHA.mono ec3)
    exact ⟨c4, ec1.trans (ec2.trans (ec3.trans ec4)),
      Nat.le_trans (add_step_le (add_step_le (add_step_le lc1 lc2) lc3) lc4) (Nat.add_le_add_left (by omega) _),
      hP1, hP2, hL.mono ec4, hR⟩
  let fAxK := cbSeqAnd (mkI line (sm 1 (by decide)) (sm 3 (by decide)) lineV (smV 1 (by decide)) (smV 3 (by decide)))
    (mkI (sm 3 (by decide)) (sm 2 (by decide)) (sm 1 (by decide)) (smV 3 (by decide)) (smV 2 (by decide)) (smV 1 (by decide)))
  let fAxS := cbSeqAnd (mkI line (sm 5 (by decide)) (sm 8 (by decide)) lineV (smV 5 (by decide)) (smV 8 (by decide)))
    (cbSeqAnd (mkI (sm 5 (by decide)) (sm 1 (by decide)) (sm 4 (by decide)) (smV 5 (by decide)) (smV 1 (by decide)) (smV 4 (by decide)))
      (cbSeqAnd (mkI (sm 4 (by decide)) (sm 2 (by decide)) (sm 3 (by decide)) (smV 4 (by decide)) (smV 2 (by decide)) (smV 3 (by decide)))
        (cbSeqAnd (mkI (sm 8 (by decide)) (sm 6 (by decide)) (sm 7 (by decide)) (smV 8 (by decide)) (smV 6 (by decide)) (smV 7 (by decide)))
          (cbSeqAnd (mkI (sm 6 (by decide)) (sm 1 (by decide)) (sm 2 (by decide)) (smV 6 (by decide)) (smV 1 (by decide)) (smV 2 (by decide)))
            (mkI (sm 7 (by decide)) (sm 1 (by decide)) (sm 3 (by decide)) (smV 7 (by decide)) (smV 1 (by decide)) (smV 3 (by decide)))))))
  let fAxDN := cbSeqAnd (mkI line (sm 3 (by decide)) (sm 1 (by decide)) lineV (smV 3 (by decide)) (smV 1 (by decide)))
    (cbSeqAnd (mkI (sm 3 (by decide)) (sm 2 (by decide)) (cMask 0) (smV 3 (by decide)) (smV 2 (by decide)) (cMaskV 0))
      (mkI (sm 2 (by decide)) (sm 1 (by decide)) (cMask 0) (smV 2 (by decide)) (smV 1 (by decide)) (cMaskV 0)))
  let fMP := cbSeqAnd (mkI (sm 2 (by decide)) (sm 1 (by decide)) line (smV 2 (by decide)) (smV 1 (by decide)) lineV)
    (cbSeqAnd
      (cbFoldAny _ (fun (i : Fin t.val) =>
        cbEqMask0 (DagLayout.stepMaskWire R instSize s n i.val 0 (Nat.lt_trans i.isLt t.isLt) (by decide)) (sm 1 (by decide))
          (DagLayout.stepMaskWire_valid R instSize s n i.val 0 (Nat.lt_trans i.isLt t.isLt) (by decide)) (smV 1 (by decide)))
        (List.finRange t.val))
      (cbFoldAny _ (fun (j : Fin t.val) =>
        cbEqMask0 (DagLayout.stepMaskWire R instSize s n j.val 0 (Nat.lt_trans j.isLt t.isLt) (by decide)) (sm 2 (by decide))
          (DagLayout.stepMaskWire_valid R instSize s n j.val 0 (Nat.lt_trans j.isLt t.isLt) (by decide)) (smV 2 (by decide)))
        (List.finRange t.val)))
  let fA := cbEqMask0 line (cMask (DagLayout.aOutNode s)) lineV (cMaskV (DagLayout.aOutNode s))
  let fR := cbEqMask0 line (cMask (DagLayout.rNodeIdx R instSize s)) lineV (cMaskV (DagLayout.rNodeIdx R instSize s))
  -- Apply `hSeqOrElim` across the 6 rules!
  have hMain : Step b0 (290000 * (G * G) + 190000 * G + 20000 * (T * G) + 50000 * T + 45000)
      (.imp (wB (DagLayout.cbStepOK R instSize s n hs h8s t cb).wire) (mx line)) := by
    dsimp only [DagLayout.cbStepOK]
    refine Step.weaken (by omega) (hSeqOrElim fAxK (cbSeqOr fAxS (cbSeqOr fAxDN (cbSeqOr fMP (cbSeqOr fA fR))))
      cb b0 (45000 * (G * G) + 25000 * G + 6000) (240000 * (G * G) + 160000 * G + 20000 * (T * G) + 50000 * T + 35000)
      hInv hP ?_ ?_)
    · -- Rule 1: `axK`
      intro hPK
      let D := wB (fAxK cb).wire
      obtain ⟨c0, ec0, lc0, hId⟩ := dId b0 D
      obtain ⟨c1, ec1, lc1, hP1, hP2, hW1, hW2⟩ := hSeqAndSplit _ _ cb D c0 (hInv.mono ec0) hPK hId
      let e01 := ec0.trans ec1
      obtain ⟨c2, ec2, lc2, hI1⟩ := derives_isImp_imp R instSize s n mA mB M hs h8s _ _ _ _ _ _ D cb c1
        (hInv.mono e01) hP1 (fun g hg h => (hVImp g hg h).mono e01) hW1
      obtain ⟨c3, ec3, lc3, hI2⟩ := derives_isImp_imp R instSize s n mA mB M hs h8s _ _ _ _ _ _ D _ c2
        (hInv.mono (e01.trans ec2)) hP2 (fun g hg h => (hVImp g hg h).mono (e01.trans ec2)) (hW2.mono ec2)
      obtain ⟨c4, ec4, lc4, hS1R⟩ := dIffRefl c3 (mx (sm 1 (by decide)))
      obtain ⟨c5, ec5, lc5, hS1W⟩ := dWeaken c4 hS1R D
      obtain ⟨c6, ec6, lc6, hCong⟩ := dImpIffCongrImp c5 hS1W ((hI2.mono ec4).mono ec5)
      obtain ⟨c7, ec7, lc7, hTr⟩ := dImpIffTrans c6 ((hI1.mono (ec3.trans (ec4.trans ec5))).mono ec6) hCong
      obtain ⟨c8, ec8, lc8, hK⟩ := dAxK c7 (mx (sm 1 (by decide))) (mx (sm 2 (by decide)))
      obtain ⟨c9, ec9, lc9, hd⟩ := dImpIffDetach c8 (hTr.mono ec8) hK
      have l04 := add_step_le (add_step_le (add_step_le (add_step_le lc0 lc1) lc2) lc3) lc4
      have l59 := add_step_le (add_step_le (add_step_le (add_step_le lc5 lc6) lc7) lc8) lc9
      exact ⟨c9, e01.trans (ec2.trans (ec3.trans (ec4.trans (ec5.trans (ec6.trans (ec7.trans (ec8.trans ec9))))))),
        Nat.le_trans (add_step_le l04 l59) (Nat.add_le_add_left (by dsimp only [G]; omega) _), hd⟩
    · intro b1 eb1 hRest1
      refine Step.weaken (by omega) (hSeqOrElim fAxS (cbSeqOr fAxDN (cbSeqOr fMP (cbSeqOr fA fR)))
        (fAxK cb).cb b1 (135000 * (G * G) + 65000 * G + 16000)
        (100000 * (G * G) + 90000 * G + 20000 * (T * G) + 50000 * T + 18000) (hInv.mono eb1) hRest1 ?_ ?_)
      · -- Rule 2: `axS`
        intro hPS
        let cbS := (fAxK cb).cb; let D := wB (fAxS cbS).wire
        obtain ⟨c0, ec0, lc0, hId⟩ := dId b1 D
        obtain ⟨c1, ec1, lc1, hP1, hPa, hW1, hWa⟩ := hSeqAndSplit _ _ cbS D c0 (hInv.mono (eb1.trans ec0)) hPS hId
        obtain ⟨c2, ec2, lc2, hP2, hPb, hW2, hWb⟩ := hSeqAndSplit _ _ _ D c1 (hInv.mono (eb1.trans (ec0.trans ec1))) hPa hWa
        obtain ⟨c3, ec3, lc3, hP3, hPc, hW3, hWc⟩ := hSeqAndSplit _ _ _ D c2 (hInv.mono (eb1.trans (ec0.trans (ec1.trans ec2)))) hPb hWb
        obtain ⟨c4, ec4, lc4, hP4, hPd, hW4, hWd⟩ := hSeqAndSplit _ _ _ D c3 (hInv.mono (eb1.trans (ec0.trans (ec1.trans (ec2.trans ec3))))) hPc hWc
        obtain ⟨c5, ec5, lc5, hP5, hP6, hW5, hW6⟩ := hSeqAndSplit _ _ _ D c4 (hInv.mono (eb1.trans (ec0.trans (ec1.trans (ec2.trans (ec3.trans ec4)))))) hPd hWd
        let e05 := ec0.trans (ec1.trans (ec2.trans (ec3.trans (ec4.trans ec5))))
        obtain ⟨c6, ec6, lc6, hI1⟩ := derives_isImp_imp R instSize s n mA mB M hs h8s _ _ _ _ _ _ D _ c5
          (hInv.mono (eb1.trans e05)) hP1 (fun g hg h => (hVImp g hg h).mono (eb1.trans e05))
          ((((hW1.mono ec2).mono ec3).mono ec4).mono ec5)
        obtain ⟨c7, ec7, lc7, hI2⟩ := derives_isImp_imp R instSize s n mA mB M hs h8s _ _ _ _ _ _ D _ c6
          (hInv.mono (eb1.trans (e05.trans ec6))) hP2 (fun g hg h => (hVImp g hg h).mono (eb1.trans (e05.trans ec6)))
          ((((hW2.mono ec3).mono ec4).mono ec5).mono ec6)
        obtain ⟨c8, ec8, lc8, hI3⟩ := derives_isImp_imp R instSize s n mA mB M hs h8s _ _ _ _ _ _ D _ c7
          (hInv.mono (eb1.trans (e05.trans (ec6.trans ec7)))) hP3 (fun g hg h => (hVImp g hg h).mono (eb1.trans (e05.trans (ec6.trans ec7))))
          ((((hW3.mono ec4).mono ec5).mono ec6).mono ec7)
        obtain ⟨c9, ec9, lc9, hI4⟩ := derives_isImp_imp R instSize s n mA mB M hs h8s _ _ _ _ _ _ D _ c8
          (hInv.mono (eb1.trans (e05.trans (ec6.trans (ec7.trans ec8))))) hP4 (fun g hg h => (hVImp g hg h).mono (eb1.trans (e05.trans (ec6.trans (ec7.trans ec8)))))
          ((((hW4.mono ec5).mono ec6).mono ec7).mono ec8)
        obtain ⟨c10, ec10, lc10, hI5⟩ := derives_isImp_imp R instSize s n mA mB M hs h8s _ _ _ _ _ _ D _ c9
          (hInv.mono (eb1.trans (e05.trans (ec6.trans (ec7.trans (ec8.trans ec9)))))) hP5 (fun g hg h => (hVImp g hg h).mono (eb1.trans (e05.trans (ec6.trans (ec7.trans (ec8.trans ec9))))))
          ((((hW5.mono ec6).mono ec7).mono ec8).mono ec9)
        obtain ⟨c11, ec11, lc11, hI6⟩ := derives_isImp_imp R instSize s n mA mB M hs h8s _ _ _ _ _ _ D _ c10
          (hInv.mono (eb1.trans (e05.trans (ec6.trans (ec7.trans (ec8.trans (ec9.trans ec10))))))) hP6
          (fun g hg h => (hVImp g hg h).mono (eb1.trans (e05.trans (ec6.trans (ec7.trans (ec8.trans (ec9.trans ec10)))))))
          (((((hW6.mono ec6).mono ec7).mono ec8).mono ec9).mono ec10)
        obtain ⟨c12, ec12, lc12, hS1R⟩ := dIffRefl c11 (mx (sm 1 (by decide)))
        obtain ⟨c13, ec13, lc13, hS1W⟩ := dWeaken c12 hS1R D
        let e613 := ec6.trans (ec7.trans (ec8.trans (ec9.trans (ec10.trans (ec11.trans (ec12.trans ec13))))))
        obtain ⟨c14, ec14, lc14, h5C⟩ := dImpIffCongrImp c13 hS1W
          ((((hI3.mono ec9).mono ec10).mono ec11).mono (ec12.trans ec13))
        obtain ⟨c15, ec15, lc15, hS5⟩ := dImpIffTrans c14
          (((((hI2.mono ec8).mono ec9).mono ec10).mono (ec11.trans (ec12.trans ec13))).mono ec14) h5C
        obtain ⟨c16, ec16, lc16, h8C⟩ := dImpIffCongrImp c15
          ((((hI5.mono ec11).mono ec12).mono ec13).mono (ec14.trans ec15))
          (((hI6.mono ec12).mono ec13).mono (ec14.trans ec15))
        obtain ⟨c17, ec17, lc17, hS8⟩ := dImpIffTrans c16
          (((((hI4.mono ec10).mono ec11).mono ec12).mono (ec13.trans (ec14.trans ec15))).mono ec16) h8C
        obtain ⟨c18, ec18, lc18, hLC⟩ := dImpIffCongrImp c17 ((hS5.mono ec16).mono ec17) hS8
        obtain ⟨c19, ec19, lc19, hL⟩ := dImpIffTrans c18
          ((((((hI1.mono ec7).mono ec8).mono ec9).mono (ec10.trans (ec11.trans (ec12.trans (ec13.trans (ec14.trans (ec15.trans (ec16.trans ec17))))))))).mono ec18) hLC
        obtain ⟨c20, ec20, lc20, hS⟩ := dAxS c19 (mx (sm 1 (by decide))) (mx (sm 2 (by decide))) (mx (sm 3 (by decide)))
        obtain ⟨c21, ec21, lc21, hd⟩ := dImpIffDetach c20 (hL.mono ec20) hS
        have lA := add_step_le (add_step_le (add_step_le (add_step_le (add_step_le (add_step_le (add_step_le lc0 lc1) lc2) lc3) lc4) lc5) lc6) lc7
        have lB := add_step_le (add_step_le (add_step_le (add_step_le (add_step_le (add_step_le lc8 lc9) lc10) lc11) lc12) lc13) lc14
        have lC := add_step_le (add_step_le (add_step_le (add_step_le (add_step_le (add_step_le lc15 lc16) lc17) lc18) lc19) lc20) lc21
        exact ⟨c21, e05.trans (e613.trans (ec14.trans (ec15.trans (ec16.trans (ec17.trans (ec18.trans (ec19.trans (ec20.trans ec21)))))))),
          Nat.le_trans (add_step_le (add_step_le lA lB) lC) (Nat.add_le_add_left (by dsimp only [G]; omega) _), hd⟩
      · intro b2 eb2 hRest2
        refine Step.weaken (by omega) (hSeqOrElim fAxDN (cbSeqOr fMP (cbSeqOr fA fR))
          (fAxS (fAxK cb).cb).cb b2 (70000 * (G * G) + 40000 * G + 10000)
          (28000 * (G * G) + 45000 * G + 20000 * (T * G) + 50000 * T + 7000) (hInv.mono (eb1.trans eb2)) hRest2 ?_ ?_)
        · -- Rule 3: `axDN`
          intro hPDN
          let cbDN := (fAxS (fAxK cb).cb).cb; let D := wB (fAxDN cbDN).wire
          let e0b2 := eb1.trans eb2
          obtain ⟨c0, ec0, lc0, hId⟩ := dId b2 D
          obtain ⟨c1, ec1, lc1, hP1, hPa, hW1, hWa⟩ := hSeqAndSplit _ _ cbDN D c0 (hInv.mono (e0b2.trans ec0)) hPDN hId
          obtain ⟨c2, ec2, lc2, hP2, hP3, hW2, hW3⟩ := hSeqAndSplit _ _ _ D c1 (hInv.mono (e0b2.trans (ec0.trans ec1))) hPa hWa
          let e02 := ec0.trans (ec1.trans ec2)
          obtain ⟨c3, ec3, lc3, hI1⟩ := derives_isImp_imp R instSize s n mA mB M hs h8s _ _ _ _ _ _ D _ c2
            (hInv.mono (e0b2.trans e02)) hP1 (fun g hg h => (hVImp g hg h).mono (e0b2.trans e02)) (hW1.mono ec2)
          obtain ⟨c4, ec4, lc4, hI2⟩ := derives_isImp_imp R instSize s n mA mB M hs h8s _ _ _ _ _ _ D _ c3
            (hInv.mono (e0b2.trans (e02.trans ec3))) hP2 (fun g hg h => (hVImp g hg h).mono (e0b2.trans (e02.trans ec3))) (hW2.mono ec3)
          obtain ⟨c5, ec5, lc5, hI3⟩ := derives_isImp_imp R instSize s n mA mB M hs h8s _ _ _ _ _ _ D _ c4
            (hInv.mono (e0b2.trans (e02.trans (ec3.trans ec4)))) hP3 (fun g hg h => (hVImp g hg h).mono (e0b2.trans (e02.trans (ec3.trans ec4))))
            ((hW3.mono ec3).mono ec4)
          obtain ⟨c6, ec6, lc6, hM0⟩ := derives_muxAll_const (nA := s) (nB := W) (nZ := n) (mA := mA) (mB := mB)
            (w := R.outLen instSize) (M := M) (G := G) c5 0 (DagLayout.botNode_lt R instSize s)
          obtain ⟨c7, ec7, lc7, hM0F⟩ := dIffTrans c6 hM0
            (hV0.mono (e0b2.trans (e02.trans (ec3.trans (ec4.trans (ec5.trans ec6))))))
          obtain ⟨c8, ec8, lc8, hM0W⟩ := dWeaken c7 hM0F D
          obtain ⟨c9, ec9, lc9, hS1R⟩ := dIffRefl c8 (mx (sm 1 (by decide)))
          obtain ⟨c10, ec10, lc10, hS1W⟩ := dWeaken c9 hS1R D
          let e310 := ec3.trans (ec4.trans (ec5.trans (ec6.trans (ec7.trans (ec8.trans (ec9.trans ec10))))))
          obtain ⟨c11, ec11, lc11, hS2C⟩ := dImpIffCongrImp c10 hS1W ((hM0W.mono ec9).mono ec10)
          obtain ⟨c12, ec12, lc12, hS2⟩ := dImpIffTrans c11
            (((((hI3.mono ec6).mono ec7).mono ec8).mono (ec9.trans ec10)).mono ec11) hS2C
          obtain ⟨c13, ec13, lc13, hS3C⟩ := dImpIffCongrImp c12 hS2
            ((((hM0W.mono ec9).mono ec10).mono ec11).mono ec12)
          obtain ⟨c14, ec14, lc14, hS3⟩ := dImpIffTrans c13
            ((((((hI2.mono ec5).mono ec6).mono ec7).mono (ec8.trans (ec9.trans (ec10.trans (ec11.trans ec12)))))).mono ec13) hS3C
          obtain ⟨c15, ec15, lc15, hLC⟩ := dImpIffCongrImp c14 hS3
            ((((hS1W.mono ec11).mono ec12).mono ec13).mono ec14)
          obtain ⟨c16, ec16, lc16, hL⟩ := dImpIffTrans c15
            ((((hI1.mono (ec4.trans (ec5.trans (ec6.trans (ec7.trans (ec8.trans (ec9.trans (ec10.trans (ec11.trans (ec12.trans (ec13.trans ec14)))))))))))).mono ec15)) hLC
          obtain ⟨c17, ec17, lc17, hDN⟩ := dAxDN c16 (mx (sm 1 (by decide)))
          obtain ⟨c18, ec18, lc18, hd⟩ := dImpIffDetach c17 (hL.mono ec17) hDN
          have lA := add_step_le (add_step_le (add_step_le (add_step_le (add_step_le (add_step_le lc0 lc1) lc2) lc3) lc4) lc5) lc6
          have lB := add_step_le (add_step_le (add_step_le (add_step_le (add_step_le lc7 lc8) lc9) lc10) lc11) lc12
          have lC := add_step_le (add_step_le (add_step_le (add_step_le (add_step_le lc13 lc14) lc15) lc16) lc17) lc18
          exact ⟨c18, e02.trans (e310.trans (ec11.trans (ec12.trans (ec13.trans (ec14.trans (ec15.trans (ec16.trans (ec17.trans ec18)))))))),
            Nat.le_trans (add_step_le (add_step_le lA lB) lC) (Nat.add_le_add_left (by dsimp only [G]; omega) _), hd⟩
        · intro b3 eb3 hRest3
          let e0b3 := eb1.trans (eb2.trans eb3)
          refine Step.weaken (by omega) (hSeqOrElim fMP (cbSeqOr fA fR)
            (fAxDN (fAxS (fAxK cb).cb).cb).cb b3
            (25000 * (G * G) + 15000 * G + 20000 * (T * G) + 50000 * T + 4000)
            (25000 * G + 2000) (hInv.mono e0b3) hRest3 ?_ ?_)
          · -- Rule 4: `MP`
            intro hPMP
            let cbMP := (fAxDN (fAxS (fAxK cb).cb).cb).cb; let D := wB (fMP cbMP).wire
            obtain ⟨c0, ec0, lc0, hId⟩ := dId b3 D
            obtain ⟨c1, ec1, lc1, hPI, hPAnys, hWI, hWAnys⟩ := hSeqAndSplit _ _ cbMP D c0 (hInv.mono (e0b3.trans ec0)) hPMP hId
            obtain ⟨c2, ec2, lc2, hPA1, hPA2, hWA1, hWA2⟩ := hSeqAndSplit _ _ _ D c1 (hInv.mono (e0b3.trans (ec0.trans ec1))) hPAnys hWAnys
            let e02 := ec0.trans (ec1.trans ec2)
            obtain ⟨c3, ec3, lc3, hImp⟩ := derives_isImp_imp R instSize s n mA mB M hs h8s _ _ _ _ _ _ D _ c2
              (hInv.mono (e0b3.trans e02)) hPI (fun g hg h => (hVImp g hg h).mono (e0b3.trans e02)) (hWI.mono ec2)
            have hAnyStep : ∀ (sl : Nat) (hsl : sl < 9) (xs : List (Fin t.val)) (cbX : CB (W + n))
                (bx : EFBuilder hyps (vExtDefs R instSize s n mA mB M hs h8s)),
                Extends b0 bx → CBInv gs wB bx →
                CBPrefix (cbFoldAny _ (fun (i : Fin t.val) =>
                  cbEqMask0 (DagLayout.stepMaskWire R instSize s n i.val 0 (Nat.lt_trans i.isLt t.isLt) (by decide)) (sm sl hsl)
                    (DagLayout.stepMaskWire_valid R instSize s n i.val 0 (Nat.lt_trans i.isLt t.isLt) (by decide)) (smV sl hsl))
                  xs cbX).cb gs →
                Step bx ((9500 * G + 600) * xs.length + 100)
                  (.imp (wB (cbFoldAny _ (fun (i : Fin t.val) =>
                    cbEqMask0 (DagLayout.stepMaskWire R instSize s n i.val 0 (Nat.lt_trans i.isLt t.isLt) (by decide)) (sm sl hsl)
                      (DagLayout.stepMaskWire_valid R instSize s n i.val 0 (Nat.lt_trans i.isLt t.isLt) (by decide)) (smV sl hsl))
                    xs cbX).wire) (mx (sm sl hsl))) := fun sl hsl xs => by
              induction xs with
              | nil =>
                  intro _ bx _ hIx _
                  obtain ⟨d1, ed1, ld1, h1⟩ := dIffMP bx hIx.constFalse
                  obtain ⟨d2, ed2, ld2, h2⟩ := dExFalso d1 (mx (sm sl hsl))
                  obtain ⟨d3, ed3, ld3, hd⟩ := dSyll d2 (h1.mono ed2) h2
                  exact ⟨d3, ed1.trans (ed2.trans ed3),
                    Nat.le_trans (add_step_le (add_step_le ld1 ld2) ld3) (Nat.add_le_add_left (by omega) _), hd⟩
              | cons i rest ih =>
                  intro cbX bx hbx hIx hPx
                  let stepF := fun (j : Fin t.val) =>
                    cbEqMask0 (DagLayout.stepMaskWire R instSize s n j.val 0 (Nat.lt_trans j.isLt t.isLt) (by decide)) (sm sl hsl)
                      (DagLayout.stepMaskWire_valid R instSize s n j.val 0 (Nat.lt_trans j.isLt t.isLt) (by decide)) (smV sl hsl)
                  let rY := stepF i cbX; let rR := cbFoldAny _ stepF rest rY.cb
                  let rO := cbOr rR.cb rY.wire rR.wire (rR.valid_old rY.wire_valid) rR.wire_valid
                  have hPR : CBPrefix rR.cb gs := CBPrefix.of_res rO hPx
                  have hPY : CBPrefix rY.cb gs := CBPrefix.of_res rR hPR
                  have hOEq := cbInv_or hIx rR.cb rY.wire rR.wire (rR.valid_old rY.wire_valid) rR.wire_valid hPx
                  obtain ⟨d0, ed0, ld0, hIdY⟩ := dId bx (wB rY.wire)
                  obtain ⟨d1, ed1, ld1, hEqY⟩ := derives_eqMask_mux _ (sm sl hsl) _ (smV sl hsl) (wB rY.wire) cbX d0
                    (hIx.mono ed0) hPY hIdY
                  obtain ⟨d2, ed2, ld2, hFwd⟩ := dImpAndElimL d1 hEqY
                  obtain ⟨d3, ed3, ld3, hPrW⟩ := dWeaken d2 ((hPrev i.val i.isLt).mono (hbx.trans (ed0.trans (ed1.trans ed2)))) (wB rY.wire)
                  obtain ⟨d4, ed4, ld4, hY⟩ := dImpMP d3 (hFwd.mono ed3) hPrW
                  let e04 := ed0.trans (ed1.trans (ed2.trans (ed3.trans ed4)))
                  obtain ⟨d5, ed5, ld5, hR⟩ := ih rY.cb d4 (hbx.trans e04) (hIx.mono e04) hPR
                  obtain ⟨d6, ed6, ld6, hEl⟩ := dOrElimImp d5 (hY.mono ed5) hR
                  obtain ⟨d7, ed7, ld7, hOMP⟩ := dIffMP d6 ((hOEq.mono e04).mono (ed5.trans ed6))
                  obtain ⟨d8, ed8, ld8, hd⟩ := dSyll d7 hOMP (hEl.mono ed7)
                  have lA := add_step_le (add_step_le (add_step_le (add_step_le ld0 ld1) ld2) ld3) ld4
                  have lB := add_step_le (add_step_le (add_step_le ld5 ld6) ld7) ld8
                  exact ⟨d8, e04.trans (ed5.trans (ed6.trans (ed7.trans ed8))),
                    Nat.le_trans (add_step_le lA lB) (Nat.add_le_add_left (by simp only [List.length_cons, Nat.mul_succ]; omega) _), hd⟩
            obtain ⟨c4, ec4, lc4, hA1⟩ := hAnyStep 1 (by decide) (List.finRange t.val) _ c3
              (e0b3.trans (e02.trans ec3)) (hInv.mono (e0b3.trans (e02.trans ec3))) hPA1
            obtain ⟨c5, ec5, lc5, hS1⟩ := dSyll c4 (((hWA1.mono ec3).mono ec4)) hA1
            obtain ⟨c6, ec6, lc6, hA2⟩ := hAnyStep 2 (by decide) (List.finRange t.val) _ c5
              (e0b3.trans (e02.trans (ec3.trans (ec4.trans ec5))))
              (hInv.mono (e0b3.trans (e02.trans (ec3.trans (ec4.trans ec5))))) hPA2
            simp only [List.length_finRange] at lc4 lc6
            obtain ⟨c7, ec7, lc7, hS2⟩ := dSyll c6 (((((hWA2.mono ec3).mono ec4).mono ec5).mono ec6)) hA2
            obtain ⟨c8, ec8, lc8, hImpFwd⟩ := dImpAndElimL c7
              ((((hImp.mono ec4).mono ec5).mono ec6).mono ec7)
            obtain ⟨c9, ec9, lc9, hS1L⟩ := dImpMP c8 hImpFwd (hS2.mono ec8)
            obtain ⟨c10, ec10, lc10, hd⟩ := dImpMP c9 hS1L ((((hS1.mono ec6).mono ec7).mono ec8).mono ec9)
            have htLeT : t.val ≤ T := Nat.le_of_lt t.isLt
            have hTmul : (9500 * G + 600) * t.val ≤ 9500 * (T * G) + 600 * T := by
              rw [Nat.add_mul, Nat.mul_assoc, Nat.mul_comm G t.val]
              exact Nat.add_le_add (Nat.mul_le_mul_left 9500 (Nat.mul_le_mul_right G htLeT))
                (Nat.mul_le_mul_left 600 htLeT)
            have lA := add_step_le (add_step_le (add_step_le (add_step_le (add_step_le lc0 lc1) lc2) lc3) lc4) lc5
            have lB := add_step_le (add_step_le (add_step_le (add_step_le lc6 lc7) lc8) lc9) lc10
            exact ⟨c10, e02.trans (ec3.trans (ec4.trans (ec5.trans (ec6.trans (ec7.trans (ec8.trans (ec9.trans ec10))))))),
              Nat.le_trans (add_step_le lA lB) (Nat.add_le_add_left (by clear * - hTmul; dsimp only [G, T] at hTmul ⊢; omega) _), hd⟩
          · intro b4 eb4 hRest4
            let e0b4 := e0b3.trans eb4
            let cbAR := (fMP (fAxDN (fAxS (fAxK cb).cb).cb).cb).cb
            refine Step.weaken (by omega) (hSeqOrElim fA fR cbAR b4 (12500 * G + 700) (12500 * G + 700)
              (hInv.mono e0b4) hRest4 ?_ ?_)
            · -- Rule 5: `A`
              intro hPA
              let D := wB (fA cbAR).wire
              obtain ⟨c0, ec0, lc0, hId⟩ := dId b4 D
              obtain ⟨c1, ec1, lc1, hEq⟩ := derives_eqMask_mux line (cMask (DagLayout.aOutNode s)) lineV _ D cbAR c0
                (hInv.mono (e0b4.trans ec0)) hPA hId
              have haG : DagLayout.aOutNode s < G := by
                dsimp only [G, DagLayout.aOutNode, DagLayout.totalNodes, DagLayout.pfBase, DagLayout.rBase,
                  DagLayout.yNegBase, DagLayout.uNegBase, DagLayout.yBase, DagLayout.fwdBase]; omega
              obtain ⟨c2, ec2, lc2, hC⟩ := derives_muxAll_const (nA := s) (nB := W) (nZ := n) (mA := mA) (mB := mB)
                (w := R.outLen instSize) (M := M) (G := G) c1 (DagLayout.aOutNode s) haG
              obtain ⟨c3, ec3, lc3, hCW⟩ := dWeaken c2 hC D
              obtain ⟨c4, ec4, lc4, hTr⟩ := dImpIffTrans c3 ((hEq.mono ec2).mono ec3) hCW
              obtain ⟨c5, ec5, lc5, hd⟩ := dImpIffDetach c4 hTr
                (hVA.mono (e0b4.trans (ec0.trans (ec1.trans (ec2.trans (ec3.trans ec4))))))
              exact ⟨c5, ec0.trans (ec1.trans (ec2.trans (ec3.trans (ec4.trans ec5)))),
                Nat.le_trans (add_step_le (add_step_le (add_step_le (add_step_le (add_step_le lc0 lc1) lc2) lc3) lc4) lc5)
                  (Nat.add_le_add_left (by omega) _), hd⟩
            · -- Rule 6: `R`
              intro b5 eb5 hPR
              let e0b5 := e0b4.trans eb5
              let cbR := (fA cbAR).cb; let D := wB (fR cbR).wire
              obtain ⟨c0, ec0, lc0, hId⟩ := dId b5 D
              obtain ⟨c1, ec1, lc1, hEq⟩ := derives_eqMask_mux line (cMask (DagLayout.rNodeIdx R instSize s)) lineV _ D cbR c0
                (hInv.mono (e0b5.trans ec0)) hPR hId
              have hrG : DagLayout.rNodeIdx R instSize s < G := by
                have hRWF := R.verifier_wf instSize
                dsimp only [G, DagLayout.rNodeIdx]
                rcases hOut : (R.verifier instSize).output with b | ⟨v, sg⟩ | gi
                · cases b <;> (dsimp only [DagLayout.rWireNode, DagLayout.botNode,
                    DagLayout.topNode, DagLayout.totalNodes, DagLayout.pfBase, DagLayout.rBase,
                    DagLayout.yNegBase, DagLayout.uNegBase, DagLayout.yBase, DagLayout.fwdBase]; omega)
                · dsimp only [DagLayout.rWireNode]
                  by_cases hv : v.val < instSize
                  · cases sg <;> (simp only [hv, ↓reduceIte, Bool.false_eq_true, DagLayout.uNode, DagLayout.uNegNode,
                      DagLayout.totalNodes, DagLayout.pfBase, DagLayout.rBase, DagLayout.yNegBase, DagLayout.uNegBase,
                      DagLayout.yBase, DagLayout.fwdBase]; omega)
                  · cases sg <;> (simp only [hv, ↓reduceIte, Bool.false_eq_true, DagLayout.yNode, DagLayout.yNegNode,
                      DagLayout.totalNodes, DagLayout.pfBase, DagLayout.rBase, DagLayout.yNegBase, DagLayout.uNegBase,
                      DagLayout.yBase, DagLayout.fwdBase]; omega)
                · have hgi : gi < (R.verifier instSize).gates.length := by
                    have := hRWF.1; rw [hOut] at this; exact of_decide_eq_true this
                  dsimp only [DagLayout.rWireNode, DagLayout.rGateOut, DagLayout.totalNodes,
                    DagLayout.pfBase]; omega
              obtain ⟨c2, ec2, lc2, hC⟩ := derives_muxAll_const (nA := s) (nB := W) (nZ := n) (mA := mA) (mB := mB)
                (w := R.outLen instSize) (M := M) (G := G) c1 (DagLayout.rNodeIdx R instSize s) hrG
              obtain ⟨c3, ec3, lc3, hCW⟩ := dWeaken c2 hC D
              obtain ⟨c4, ec4, lc4, hTr⟩ := dImpIffTrans c3 ((hEq.mono ec2).mono ec3) hCW
              obtain ⟨c5, ec5, lc5, hd⟩ := dImpIffDetach c4 hTr
                (hVR.mono (e0b5.trans (ec0.trans (ec1.trans (ec2.trans (ec3.trans ec4))))))
              exact ⟨c5, ec0.trans (ec1.trans (ec2.trans (ec3.trans (ec4.trans ec5)))),
                Nat.le_trans (add_step_le (add_step_le (add_step_le (add_step_le (add_step_le lc0 lc1) lc2) lc3) lc4) lc5)
                  (Nat.add_le_add_left (by omega) _), hd⟩
  obtain ⟨b1, e1, l1, hImp⟩ := hMain
  obtain ⟨b2, e2, l2, hd⟩ := dMP b1 (hOK.mono e1) hImp
  exact ⟨b2, e1.trans e2, Nat.le_trans (add_step_le l1 l2) (Nat.add_le_add_left (by dsimp only [G, T]; omega) _), hd⟩

/-- Transport an `⟨EF, R⟩`-refutation across witness-length and circuit equalities. -/
private theorem efTFNPProof_eq_circuits {R : CircuitTFNP} {nA1 nA2 nB1 nB2 nZ : Nat}
    (hA : nA1 = nA2) (hB : nB1 = nB2)
    {C_A1 : InterpCircuit (nA1 + nZ)} {C_A2 : InterpCircuit (nA2 + nZ)}
    {C_B1 : InterpCircuit (nB1 + nZ)} {C_B2 : InterpCircuit (nB2 + nZ)}
    (hCA : castInterpCircuit (congrArg (· + nZ) hA) C_A1 = C_A2)
    (hCB : castInterpCircuit (congrArg (· + nZ) hB) C_B1 = C_B2)
    (π : EFTFNPProof R (BoundedDepthFregeAndInterpolation.circuitPairToSplitCNF C_A1 C_B1).toCNF) :
    ∃ π' : EFTFNPProof R (BoundedDepthFregeAndInterpolation.circuitPairToSplitCNF C_A2 C_B2).toCNF,
      π'.size = π.size := by
  subst hA; subst hB; subst hCA; subst hCB; exact ⟨π, rfl⟩

/-- Small-slice (`n < 32`) constant-size `⟨EF, R⟩`-refutation of `(constFalseCircuit, constFalseCircuit)`. -/
private theorem poly_reflection_inactive (R : CircuitTFNP) (n : Nat) :
    ∃ π : EFTFNPProof R (BoundedDepthFregeAndInterpolation.circuitPairToSplitCNF
      (constFalseCircuit (0 + n)) (constFalseCircuit (0 + n))).toCNF,
      π.size ≤ 1200 := by
  let cnf := (BoundedDepthFregeAndInterpolation.circuitPairToSplitCNF
    (constFalseCircuit (0 + n)) (constFalseCircuit (0 + n))).toCNF
  let N0 := (0 + (constFalseCircuit (0 + n)).gates.length) +
            (0 + (constFalseCircuit (0 + n)).gates.length) + n
  let fwd : MultiCircuit N0 0 := constTrueMultiCircuit N0 0
  let bwd := constTrueMultiCircuit (N0 + R.outLen 0) cnf.length
  let C := efTFNPCombined R 0 fwd bwd
  let hyps := (efTFNPGoalDisj (R := R) cnf fwd bwd).neg ::
    (gateEquivHyps C.gates ++ [wireToFrege C.gates.length (C.outputs.getD 0 (.const false))])
  let b0 : EFBuilder hyps ([] : List (FregeFormula (((N0 + R.outLen 0) + C.gates.length) + 0))) :=
    EFBuilder.empty hyps []
  let rNeg := bHyp b0 (efTFNPGoalDisj (R := R) cnf fwd bwd).neg List.mem_cons_self
  let rExt := extractAllClauses (R := R) (cnf := cnf) (fwd := fwd) rNeg.b rNeg.has
  have hcnfLen : cnf.length = 2 := by
    dsimp only [cnf, BoundedDepthFregeAndInterpolation.SplitCNF.toCNF,
      BoundedDepthFregeAndInterpolation.circuitPairToSplitCNF, constFalseCircuit]
    rfl
  have h0lt : 0 < cnf.length := by rw [hcnfLen]; decide
  have hc0 : cnf[0]'h0lt = [] := by
    dsimp only [cnf, BoundedDepthFregeAndInterpolation.SplitCNF.toCNF,
      BoundedDepthFregeAndInterpolation.circuitPairToSplitCNF, constFalseCircuit]
    rfl
  have hBotHas : rExt.1.HasLine (rExt.2.1.getD 0 0) .falsum := by
    have h := rExt.2.2.2.2.2 ⟨0, h0lt⟩
    rw [hc0] at h
    exact h
  -- Copy `.falsum` to the last line via `bMP` with `bId .falsum`!
  let rId := bId rExt.1 .falsum
  let rLast := bMP rId.b (rId.mono _ _ hBotHas) rId.has
  have hne : rLast.b.steps ≠ [] := by
    intro hemp
    have hl := rLast.b.lines_length
    rw [hemp, List.length_nil] at hl
    have := rLast.has.1; omega
  have hlast : rLast.b.HasLine (rLast.b.lines.length - 1) (liftFormula 0 .falsum) := by
    have hidx : rLast.idx = rLast.b.lines.length - 1 := by
      dsimp only [rLast, bMP]; rw [EFBuilder.push_lines_length]; omega
    rw [← hidx]; exact rLast.has
  let d : EFDeriv hyps .falsum := rLast.b.toDeriv rfl rfl hne hlast
  let π := efTFNPProofOfGoalNegDeriv fwd (constTrueMultiCircuit_wf N0 0) d
  refine ⟨π, ?_⟩
  have hsz := efTFNPProofOfGoalNegDeriv_size_le fwd (constTrueMultiCircuit_wf N0 0) d
  have hdSz : d.size = rLast.b.lines.length := by
    dsimp only [d, EFDeriv.size, EFBuilder.toDeriv]
    rw [Nat.zero_add, ← rLast.b.lines_length]
  have hLenB : rLast.b.lines.length ≤ 1 + 100 * cnf.length + 5 + 1 := by
    have h1 := rNeg.len_le; have h2 := rExt.2.2.2.1; have h3 := rId.len_le; have h4 := rLast.len_le
    dsimp only [b0, EFBuilder.empty] at h1; simp only [List.length_nil] at h1
    omega
  have hFwdSz : fwd.size = 0 := constTrueMultiCircuit_size N0 0
  dsimp only [π] at *
  omega

/-- Pure linear arithmetic consolidation for the active-slice reflection step bound. -/
private theorem refl_step_arith
    (xL xM xFG xFS xCL xVG xRep xVA xVR xVI xGG xY4 xY5 xMA xMB xG xYB xI xWR : Nat)
    (h1 : xL ≤ 1 + 100 * xCL + (2600 * xMA + 400) + (2600 * xMB + 400) + (xM + 120) + 1 +
          (800 + (xVA + 2000) + (xVR + 20000 * xG + 5000) + xVI) +
        (75 + 1 + 75 + 26 + xRep) +
      (5 + 2 + (9000 * xG + 200) + 1 + (3000 * xG + 300) + 260 + 260 + 75 + 1 + 5 + 1))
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
  have hF : (75 + 1 + 75 + 26 + xRep) ≤ xRep + 177 := by
    clear h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 hD hE; omega
  have hG : (5 + 2 + (9000 * xG + 200) + 1 + (3000 * xG + 300) + 260 + 260 + 75 + 1 + 5 + 1) ≤
      12000 * xG + 1110 := by
    clear h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 hD hE hF; omega
  have hFG2 : (xRep + 177) + (12000 * xG + 1110) = xRep + 12000 * xG + 1287 := by
    clear h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 hD hE hF hG; omega
  have hDE : (2900 * xMA + 2900 * xMB + xY5 + 2 * xG + 2 * xI + xWR + xVG + 1122) +
      (34000 * xGG + 21500 * xG + 7800) ≤
      35000 * xGG + 25000 * xG + 2950 * (xMA + xMB) + xVG + xY5 + 3 * (xI + xWR) + 9000 := by
    clear h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 hD hE hF hG hFG2; omega
  have hSum := Nat.le_trans h1 (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add hD hE) hF) hG)
  have hSum2 : xL ≤ (35000 * xGG + 25000 * xG + 2950 * (xMA + xMB) + xVG + xY5 + 3 * (xI + xWR) + 9000) +
      (xRep + 12000 * xG + 1287) := by
    rw [Nat.add_assoc _ (xRep + 177), hFG2] at hSum
    exact Nat.le_trans hSum (Nat.add_le_add_right hDE _)
  clear h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 hD hE hF hG hFG2 hDE hSum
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

/-- Active-slice (`n ≥ 32`) reflection proof for `(DagLayout.mkVerifierA, DagLayout.mkVerifierB)`. -/
private theorem poly_reflection_active (R : CircuitTFNP) (instSize s n : Nat)
    (hs : 0 < s) (h8s : 8 * (s * s) ≤ n) :
    let C_A := DagLayout.mkVerifierA s n hs h8s
    let C_B := DagLayout.mkVerifierB R instSize s n hs h8s
    let G := DagLayout.totalNodes R instSize s
    let T := dagBudgetConst * (s * s)
    ∃ π : EFTFNPProof R (BoundedDepthFregeAndInterpolation.circuitPairToSplitCNF C_A C_B).toCNF,
      π.size ≤ 5 * (G + (300000 * (G * G) + 200000 * G + 20000 * (T * G) + 50000 * T + 51000) * T +
        40000 * (G * G) + 60000 * G + 3000 * (C_A.gates.length + C_B.gates.length) +
        (R.verifier instSize).gates.length + 10 * (DagLayout.yBase instSize s) * (DagLayout.yBase instSize s) +
        5 * (instSize + R.outLen instSize) + 25000) := by
  let C_A := DagLayout.mkVerifierA s n hs h8s
  let C_B := DagLayout.mkVerifierB R instSize s n hs h8s
  let mA := C_A.gates.length; let mB := C_B.gates.length
  let W := DagLayout.witLenB R instSize s
  let N0 := (s + mA) + (W + mB) + n
  let W_R := R.outLen instSize
  let G := DagLayout.totalNodes R instSize s
  let T := dagBudgetConst * (s * s)
  let cnf := (BoundedDepthFregeAndInterpolation.circuitPairToSplitCNF C_A C_B).toCNF
  let fwd := fwdRefl R instSize s n mA mB hs h8s
  let bwd := constTrueMultiCircuit (N0 + W_R) cnf.length
  let C := efTFNPCombined R instSize fwd bwd
  let M := C.gates.length
  let Ntot := (N0 + W_R) + M
  let hyps := (efTFNPGoalDisj (R := R) cnf fwd bwd).neg ::
    (gateEquivHyps C.gates ++ [wireToFrege M (C.outputs.getD 0 (.const false))])
  let extDefs := vExtDefs R instSize s n mA mB M hs h8s
  let b0 : EFBuilder hyps extDefs := EFBuilder.empty hyps extDefs
  -- 1. Extract every clause of `cnf`.
  let rNeg := bHyp b0 (efTFNPGoalDisj (R := R) cnf fwd bwd).neg List.mem_cons_self
  let rExt := extractAllClauses (R := R) (cnf := cnf) (fwd := fwd) rNeg.b rNeg.has
  have hAllCl : ∀ c ∈ cnf, Derives rExt.1 (liftFormula G (liftClause W_R M c)) := fun c hc => by
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hc
    exact ⟨rExt.2.1.getD i 0, rExt.2.2.2.2.2 ⟨i, hi⟩⟩
  -- 2. Build `CBInv` + outputs for `C_A`, `C_B`, and `C`.
  have hClA_gates : ∀ c ∈ BoundedDepthFregeAndInterpolation.tseitinGatesAux
      (BoundedDepthFregeAndInterpolation.wireToTermA (nA := s) (nB := W) (nZ := n) (mA := mA) (mB := mB))
      (fun idx => if h : idx < mA then some (BoundedDepthFregeAndInterpolation.splitVarX (s + mA) (W + mB) n ⟨s + idx, by omega⟩) else none)
      0 C_A.gates, Derives rExt.1 (liftFormula G (liftClause W_R M c)) := fun c hc =>
    hAllCl c (List.mem_append_left _ (List.mem_append_left _ hc))
  have hClA_out : ∀ c ∈ BoundedDepthFregeAndInterpolation.termsToClauses
      [BoundedDepthFregeAndInterpolation.wireToTermA (nA := s) (nB := W) (nZ := n) (mA := mA) (mB := mB) C_A.output false],
      Derives rExt.1 (liftFormula G (liftClause W_R M c)) := fun c hc =>
    hAllCl c (List.mem_append_left _ (List.mem_append_right _ hc))
  obtain ⟨bA, eA, lA, hInvA, hOutA⟩ := derives_circuitCBInv
    (BoundedDepthFregeAndInterpolation.wireToTermA (nA := s) (nB := W) (nZ := n) (mA := mA) (mB := mB))
    (fun idx => if h : idx < mA then some (BoundedDepthFregeAndInterpolation.splitVarX (s + mA) (W + mB) n ⟨s + idx, by omega⟩) else none)
    C_A (fun u b => wireToTermA_neg u b)
    (fun k hk => ⟨BoundedDepthFregeAndInterpolation.splitVarX (s + mA) (W + mB) n ⟨s + k, by dsimp only [mA]; omega⟩,
      by dsimp only [mA]; simp [hk], by dsimp only [mA]; simp [BoundedDepthFregeAndInterpolation.wireToTermA, hk]⟩)
    rfl rfl rExt.1 hClA_gates hClA_out
  have hClB_gates : ∀ c ∈ BoundedDepthFregeAndInterpolation.tseitinGatesAux
      (BoundedDepthFregeAndInterpolation.wireToTermB (nA := s) (nB := W) (nZ := n) (mA := mA) (mB := mB))
      (fun idx => if h : idx < mB then some (BoundedDepthFregeAndInterpolation.splitVarY (s + mA) (W + mB) n ⟨W + idx, by omega⟩) else none)
      0 C_B.gates, Derives bA (liftFormula G (liftClause W_R M c)) := fun c hc =>
    (hAllCl c (List.mem_append_right _ (List.mem_append_left _ hc))).mono eA
  have hClB_out : ∀ c ∈ BoundedDepthFregeAndInterpolation.termsToClauses
      [BoundedDepthFregeAndInterpolation.wireToTermB (nA := s) (nB := W) (nZ := n) (mA := mA) (mB := mB) C_B.output false],
      Derives bA (liftFormula G (liftClause W_R M c)) := fun c hc =>
    (hAllCl c (List.mem_append_right _ (List.mem_append_right _ hc))).mono eA
  obtain ⟨bB, eB, lB, hInvB, hOutB⟩ := derives_circuitCBInv
    (BoundedDepthFregeAndInterpolation.wireToTermB (nA := s) (nB := W) (nZ := n) (mA := mA) (mB := mB))
    (fun idx => if h : idx < mB then some (BoundedDepthFregeAndInterpolation.splitVarY (s + mA) (W + mB) n ⟨W + idx, by omega⟩) else none)
    C_B (fun u b => wireToTermB_neg u b)
    (fun k hk => ⟨BoundedDepthFregeAndInterpolation.splitVarY (s + mA) (W + mB) n ⟨W + k, by dsimp only [mB]; omega⟩,
      by dsimp only [mB]; simp [hk], by dsimp only [mB]; simp [BoundedDepthFregeAndInterpolation.wireToTermB, hk]⟩)
    rfl rfl bA hClB_gates hClB_out
  obtain ⟨bC, eC, lC, hInvC⟩ := derives_combCBInv C.gates rfl
    (fun φ hφ => List.mem_cons_of_mem _ (List.mem_append_left _ hφ)) bB
  let rVerOut := bHyp bC (wireToFrege M (C.outputs.getD 0 (.const false)))
    (List.mem_cons_of_mem _ (List.mem_append_right _ List.mem_cons_self))
  -- 3. Derive `vF 0 ↔ ⊥`, `vF 1 ↔ ⊤`, `vF (aOutNode s)`, `vF (rNodeIdx R instSize s)`, and all `vImpNode g`.
  obtain ⟨bBT, eBT, lBT, hV0, _⟩ := derives_vBotTop R instSize s n mA mB M hs h8s rVerOut.b
  obtain ⟨bVA, eVA, lVA, hVA⟩ := derives_vAOut R instSize s n mB M hs h8s C_A rfl bBT
    (hInvA.mono (eB.trans (eC.trans (Extends.trans rVerOut.mono eBT))))
    (hOutA.mono (eB.trans (eC.trans (Extends.trans rVerOut.mono eBT))))
  obtain ⟨bVR, eVR, lVR, hVR⟩ := derives_vRNode R instSize s n mA mB cnf.length hs h8s fwd rfl bwd rfl bVA
    (hInvC.mono (Extends.trans rVerOut.mono (eBT.trans eVA)))
    (Derives.mono (eBT.trans eVA) ⟨rVerOut.idx, rVerOut.has⟩)
  have hImpLoop : ∀ (k : Nat) (hk : k ≤ G) (b : EFBuilder hyps extDefs),
      ∃ b', Extends b b' ∧ b'.lines.length ≤ b.lines.length + (7000 * G + 1500) * k ∧
        ∀ g (hg : g < k), (DagLayout.nodeKind R instSize s g).isImp = true →
          Derives b' (fregeIff (vF Ntot G g)
            (.imp (muxAll (nA := s) (nB := W) (nZ := n) (mA := mA) (mB := mB) (w := W_R) (M := M)
                    (DagLayout.childMaskWire R instSize s n hs h8s false g (Nat.lt_of_lt_of_le hg hk)))
                  (muxAll (nA := s) (nB := W) (nZ := n) (mA := mA) (mB := mB) (w := W_R) (M := M)
                    (DagLayout.childMaskWire R instSize s n hs h8s true g (Nat.lt_of_lt_of_le hg hk))))) := by
    intro k; induction k with
    | zero => intro _ b; exact ⟨b, Extends.refl b, Nat.le_refl _, fun _ h => by cases h⟩
    | succ k ih =>
        intro hk b
        obtain ⟨b1, e1, l1, hPrev⟩ := ih (Nat.le_of_lt hk) b
        by_cases hI : (DagLayout.nodeKind R instSize s k).isImp = true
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
  obtain ⟨bVI, eVI, lVI, hVImp⟩ := hImpLoop G (Nat.le_refl _) bVR
  -- 4. Unpack `C_B.output = cbVerifierB` into all `T` step-OK wires + final `eqMask0` wire.
  let eBtoVI := eC.trans (Extends.trans rVerOut.mono (eBT.trans (eVA.trans (eVR.trans eVI))))
  have hInvB_VI : CBInv C_B.gates
      (wFB (nA := s) (nB := W) (nZ := n) (mA := mA) (mB := mB) (w := W_R) (M := M) (E := G)) bVI :=
    hInvB.mono eBtoVI
  have hTpos : 0 < T := by have := Nat.mul_pos hs hs; dsimp only [T, dagBudgetConst]; omega
  let rSteps := cbFoldAll _ (DagLayout.cbStepOK R instSize s n hs h8s) (List.finRange T) (CB.empty _)
  let rFinEq := cbEqMask0 (DagLayout.stepMaskWire R instSize s n (T - 1) 0 (by omega) (by decide))
    (DagLayout.constMaskWire (W + n) G 0)
    (DagLayout.stepMaskWire_valid R instSize s n (T - 1) 0 (by omega) (by decide))
    (DagLayout.constMaskWire_valid (W + n) G 0) rSteps.cb
  let rVerAnd := cbAnd rFinEq.cb rSteps.wire rFinEq.wire (rFinEq.valid_old rSteps.wire_valid) rFinEq.wire_valid
  have hPVer : CBPrefix rVerAnd.cb C_B.gates := ⟨Nat.le_refl _, fun _ hi => List.getElem?_eq_getElem hi⟩
  have hPFin : CBPrefix rFinEq.cb C_B.gates := CBPrefix.of_res rVerAnd hPVer
  have hPSteps : CBPrefix rSteps.cb C_B.gates := CBPrefix.of_res rFinEq hPFin
  have hVerAndEq := cbInv_and hInvB_VI rFinEq.cb rSteps.wire rFinEq.wire (rFinEq.valid_old rSteps.wire_valid) rFinEq.wire_valid hPVer
  obtain ⟨bU1, eU1, lU1, hVerMP⟩ := dIffMP bVI hVerAndEq
  obtain ⟨bU2, eU2, lU2, hVerAnd⟩ := dMP bU1 ((hOutB.mono eBtoVI).mono eU1) hVerMP
  obtain ⟨bU3, eU3, lU3, hStepsW⟩ := dAndElimL bU2 hVerAnd
  obtain ⟨bU4, eU4, lU4, hFinEqW⟩ := dAndElimR bU3 (hVerAnd.mono eU3)
  let eU := eU1.trans (eU2.trans (eU3.trans eU4))
  -- 5. Unpack `cbFoldAll cbStepOK` and replay steps `t = 0 .. T - 1`!
  have hReplay : ∀ (k : Nat) (hk : k ≤ T) (cbK : CB (W + n))
      (b : EFBuilder hyps extDefs),
      Extends bU4 b →
      CBPrefix (cbFoldAll _ (DagLayout.cbStepOK R instSize s n hs h8s)
        ((List.finRange T).drop k) cbK).cb C_B.gates →
      Derives b (wFB (nA := s) (nB := W) (nZ := n) (mA := mA) (mB := mB) (w := W_R) (M := M) (E := G)
        (cbFoldAll _ (DagLayout.cbStepOK R instSize s n hs h8s) ((List.finRange T).drop k) cbK).wire) →
      (∀ i (hi : i < k), Derives b (muxAll (nA := s) (nB := W) (nZ := n) (mA := mA) (mB := mB)
        (w := W_R) (M := M) (DagLayout.stepMaskWire R instSize s n i 0 (Nat.lt_of_lt_of_le hi hk) (by decide)))) →
      ∃ b', Extends b b' ∧
        b'.lines.length ≤ b.lines.length +
          (300000 * (G * G) + 200000 * G + 20000 * (T * G) + 50000 * T + 50500) * (T - k) ∧
        ∀ i (hi : i < T), Derives b' (muxAll (nA := s) (nB := W) (nZ := n) (mA := mA) (mB := mB)
          (w := W_R) (M := M) (DagLayout.stepMaskWire R instSize s n i 0 hi (by decide))) := by
    have hGo : ∀ (rem : Nat) (k : Nat) (hkr : k + rem = T) (cbK : CB (W + n))
        (b : EFBuilder hyps extDefs),
        Extends bU4 b →
        CBPrefix (cbFoldAll _ (DagLayout.cbStepOK R instSize s n hs h8s)
          ((List.finRange T).drop k) cbK).cb C_B.gates →
        Derives b (wFB (nA := s) (nB := W) (nZ := n) (mA := mA) (mB := mB) (w := W_R) (M := M) (E := G)
          (cbFoldAll _ (DagLayout.cbStepOK R instSize s n hs h8s) ((List.finRange T).drop k) cbK).wire) →
        (∀ i (hi : i < k), Derives b (muxAll (nA := s) (nB := W) (nZ := n) (mA := mA) (mB := mB)
          (w := W_R) (M := M) (DagLayout.stepMaskWire R instSize s n i 0 (by omega) (by decide)))) →
        ∃ b', Extends b b' ∧
          b'.lines.length ≤ b.lines.length +
            (300000 * (G * G) + 200000 * G + 20000 * (T * G) + 50000 * T + 50500) * rem ∧
          ∀ i (hi : i < T), Derives b' (muxAll (nA := s) (nB := W) (nZ := n) (mA := mA) (mB := mB)
            (w := W_R) (M := M) (DagLayout.stepMaskWire R instSize s n i 0 hi (by decide))) := by
      intro rem; induction rem with
      | zero =>
          intro k hkr _ b _ _ _ hPr
          have hkT : k = T := by omega
          subst hkT
          exact ⟨b, Extends.refl b, Nat.le_refl _, hPr⟩
      | succ rem ih =>
          intro k hkr cbK b hbU hPK hWK hPr
          have hkLt : k < T := by omega
          let t : Fin T := ⟨k, hkLt⟩
          have hDrop : (List.finRange T).drop k = t :: (List.finRange T).drop (k + 1) := by
            rw [List.drop_eq_getElem_cons (by simp; exact hkLt)]; simp [t]
          let rT := DagLayout.cbStepOK R instSize s n hs h8s t cbK
          let rRest := cbFoldAll _ (DagLayout.cbStepOK R instSize s n hs h8s) ((List.finRange T).drop (k + 1)) rT.cb
          let rA := cbAnd rRest.cb rT.wire rRest.wire (rRest.valid_old rT.wire_valid) rRest.wire_valid
          have hPA : CBPrefix rA.cb C_B.gates := by
            rw [hDrop] at hPK
            exact hPK
          have hWA : Derives b (wFB (nA := s) (nB := W) (nZ := n) (mA := mA) (mB := mB) (w := W_R) (M := M) (E := G) rA.wire) := by
            rw [hDrop] at hWK
            exact hWK
          have hPRest : CBPrefix rRest.cb C_B.gates := CBPrefix.of_res rA hPA
          have hPT : CBPrefix rT.cb C_B.gates := CBPrefix.of_res rRest hPRest
          have hIb := hInvB_VI.mono (eU.trans hbU)
          have hAEq := cbInv_and hIb rRest.cb rT.wire rRest.wire (rRest.valid_old rT.wire_valid) rRest.wire_valid hPA
          obtain ⟨d1, ed1, ld1, hMP⟩ := dIffMP b hAEq
          obtain ⟨d2, ed2, ld2, hAnd⟩ := dMP d1 (hWA.mono ed1) hMP
          obtain ⟨d3, ed3, ld3, hWT⟩ := dAndElimL d2 hAnd
          obtain ⟨d4, ed4, ld4, hWR⟩ := dAndElimR d3 (hAnd.mono ed3)
          let ed04 := ed1.trans (ed2.trans (ed3.trans ed4))
          let eAll4 := eU.trans (hbU.trans ed04)
          obtain ⟨d5, ed5, ld5, hLineK⟩ := derives_stepOK R instSize s n mA mB M hs h8s t cbK d4
            (hInvB_VI.mono eAll4) hPT
            (hV0.mono (eVA.trans (eVR.trans (eVI.trans eAll4))))
            (hVA.mono (eVR.trans (eVI.trans eAll4)))
            (hVR.mono (eVI.trans eAll4))
            (fun g hg h => (hVImp g hg h).mono eAll4)
            (fun i hi => (hPr i hi).mono ed04)
            (hWT.mono ed4)
          obtain ⟨d6, ed6, ld6, hDone⟩ := ih (k + 1) (by omega) rT.cb d5 (hbU.trans (ed04.trans ed5)) hPRest
            (hWR.mono ed5) (fun i hi => by
              by_cases hik : i < k
              · exact (hPr i hik).mono (ed04.trans ed5)
              · have hieq : i = k := by omega
                subst hieq; exact hLineK)
          have lA := add_step_le (add_step_le (add_step_le (add_step_le ld1 ld2) ld3) ld4) ld5
          exact ⟨d6, ed04.trans (ed5.trans ed6),
            Nat.le_trans (add_step_le lA ld6)
              (Nat.add_le_add_left (by simp only [Nat.mul_succ]; dsimp only [G, T]; omega) _), hDone⟩
    intro k hk cbK b hbU hPK hWK hPr
    exact hGo (T - k) k (by omega) cbK b hbU hPK hWK hPr
  obtain ⟨bRep, eRep, lRep, hAllSteps⟩ := hReplay 0 (Nat.zero_le _) (CB.empty _) bU4 (Extends.refl bU4)
    (by exact hPSteps) (by exact hStepsW.mono eU4)
    (fun _ h => by cases h)
  -- 6. Final contradiction from step `T - 1` + `rFinEq` (`eqMask0` to `constMaskWire 0`) + `vF 0 ↔ ⊥`.
  let eUtoRep := eU.trans eRep
  obtain ⟨bF1, eF1, lF1, hTop⟩ := dTop bRep
  obtain ⟨bF2, eF2, lF2, hFinW⟩ := dWeaken bF1 ((hFinEqW.mono eRep).mono eF1) fregeTop
  obtain ⟨bF3, eF3, lF3, hMuxEq⟩ := derives_eqMask_mux _ _ _ _ fregeTop rSteps.cb bF2
    (hInvB_VI.mono (eUtoRep.trans (eF1.trans eF2))) hPFin hFinW
  obtain ⟨bF4, eF4, lF4, hEqFin⟩ := dMP bF3 ((hTop.mono eF2).mono eF3) hMuxEq
  obtain ⟨bF5, eF5, lF5, hC0⟩ := derives_muxAll_const (nA := s) (nB := W) (nZ := n) (mA := mA) (mB := mB)
    (w := W_R) (M := M) (G := G) bF4 0 (DagLayout.botNode_lt R instSize s)
  let eF15 := eF1.trans (eF2.trans (eF3.trans (eF4.trans eF5)))
  obtain ⟨bF6, eF6, lF6, hTr1⟩ := dIffTrans bF5 (hEqFin.mono eF5) hC0
  obtain ⟨bF7, eF7, lF7, hTr2⟩ := dIffTrans bF6 hTr1
    (hV0.mono (eVA.trans (eVR.trans (eVI.trans (eUtoRep.trans (eF15.trans eF6))))))
  obtain ⟨bF8, eF8, lF8, hToBot⟩ := dIffMP bF7 hTr2
  obtain ⟨bF9, eF9, lF9, hBot⟩ := dMP bF8
    ((hAllSteps (T - 1) (by omega)).mono (eF15.trans (eF6.trans (eF7.trans eF8)))) hToBot
  obtain ⟨iBot, hBotHas⟩ := hBot
  -- Copy `.falsum` to the very last line via `bId` + `bMP` and wrap with `efTFNPProofOfGoalNegDeriv`.
  let rId := bId bF9 .falsum
  let rLast := bMP rId.b (rId.mono _ _ hBotHas) rId.has
  have hne : rLast.b.steps ≠ [] := by
    intro hemp
    have hl := rLast.b.lines_length; rw [hemp, List.length_nil] at hl
    have := rLast.has.1; omega
  have hlast : rLast.b.HasLine (rLast.b.lines.length - 1) (liftFormula G .falsum) := by
    have hidx : rLast.idx = rLast.b.lines.length - 1 := by
      dsimp only [rLast, bMP]; rw [EFBuilder.push_lines_length]; omega
    rw [← hidx]; exact rLast.has
  let d : EFDeriv hyps .falsum :=
    rLast.b.toDeriv (vExtDefs_len R instSize s n mA mB M hs h8s)
      (vExtDefs_valid R instSize s n mA mB M hs h8s) hne hlast
  let π := efTFNPProofOfGoalNegDeriv fwd (fwdRefl_wf R instSize s n mA mB hs h8s) d
  refine ⟨π, ?_⟩
  have hπSz := efTFNPProofOfGoalNegDeriv_size_le fwd (fwdRefl_wf R instSize s n mA mB hs h8s) d
  have hdSz : d.size = G + rLast.b.lines.length := by
    dsimp only [d, EFDeriv.size, EFBuilder.toDeriv]
    rw [← rLast.b.lines_length]
  have hCnfLen : cnf.length ≤ 3 * mA + 3 * mB + 2 := by
    dsimp only [cnf, BoundedDepthFregeAndInterpolation.SplitCNF.toCNF,
      BoundedDepthFregeAndInterpolation.circuitPairToSplitCNF]
    rw [List.length_append, List.length_append, List.length_append]
    have h1 := BoundedDepthFregeAndInterpolation.tseitinGatesAux_length
      (BoundedDepthFregeAndInterpolation.wireToTermA (nA := s) (nB := W) (nZ := n) (mA := mA) (mB := mB))
      (fun idx => if h : idx < mA then some (BoundedDepthFregeAndInterpolation.splitVarX (s + mA) (W + mB) n ⟨s + idx, by omega⟩) else none)
      0 C_A.gates
    have h2 := BoundedDepthFregeAndInterpolation.termsToClauses_length
      [BoundedDepthFregeAndInterpolation.wireToTermA (nA := s) (nB := W) (nZ := n) (mA := mA) (mB := mB) C_A.output false]
    have h3 := BoundedDepthFregeAndInterpolation.tseitinGatesAux_length
      (BoundedDepthFregeAndInterpolation.wireToTermB (nA := s) (nB := W) (nZ := n) (mA := mA) (mB := mB))
      (fun idx => if h : idx < mB then some (BoundedDepthFregeAndInterpolation.splitVarY (s + mA) (W + mB) n ⟨W + idx, by omega⟩) else none)
      0 C_B.gates
    have h4 := BoundedDepthFregeAndInterpolation.termsToClauses_length
      [BoundedDepthFregeAndInterpolation.wireToTermB (nA := s) (nB := W) (nZ := n) (mA := mA) (mB := mB) C_B.output false]
    dsimp only [mA, mB, W] at h1 h2 h3 h4 ⊢
    omega
  have hFwdSz : fwd.size ≤ 4 * (DagLayout.yBase instSize s) * (DagLayout.yBase instSize s) +
      2 * DagLayout.yBase instSize s + instSize := fwdRefl_size_le R instSize s n mA mB hs h8s
  have hFwdGates : fwd.gates.length ≤ fwd.size := by dsimp only [MultiCircuit.size]; omega
  have hMLen : M ≤ fwd.gates.length + (instSize + W_R) + (R.verifier instSize).gates.length := by
    dsimp only [M, C, efTFNPCombined, pairMultiCircuit, interpToMulti, composeSplitCircuit,
      substMultiCircuit, bwd, constTrueMultiCircuit, castAddMulti]
    simp only [List.length_append, List.length_map, List.length_finRange, List.length_nil, Nat.add_zero]
    omega
  have h2sLeG : 2 + 2 * s ≤ G := by
    dsimp only [G, DagLayout.totalNodes, DagLayout.pfBase, DagLayout.rBase, DagLayout.yNegBase,
      DagLayout.uNegBase, DagLayout.yBase, DagLayout.fwdBase]; omega
  have h2sSq : (2 + 2 * s) * (2 + 2 * s) ≤ G * G := Nat.mul_le_mul h2sLeG h2sLeG
  have hVA_G : 12000 * (2 + 2 * s) * (2 + 2 * s) ≤ 12000 * (G * G) := by
    rw [Nat.mul_assoc]; exact Nat.mul_le_mul_left 12000 h2sSq
  have hVR_G : 15000 * G * G = 15000 * (G * G) := Nat.mul_assoc _ _ _
  have hVI_G : (7000 * G + 1500) * G = 7000 * (G * G) + 1500 * G := by rw [Nat.add_mul, Nat.mul_assoc]
  have hyLeG : DagLayout.yBase instSize s ≤ G := by
    dsimp only [G, DagLayout.totalNodes, DagLayout.pfBase, DagLayout.rBase, DagLayout.yNegBase,
      DagLayout.uNegBase]; omega
  -- Chain every builder step count linearly!
  have h0Len : b0.lines.length = 0 := rfl
  have hNegLen := rNeg.len_le
  have hExtLen := rExt.2.2.2.1
  have hVerOutLen := rVerOut.len_le
  have hIdLen := rId.len_le
  have hLastLen := rLast.len_le
  simp only [Nat.sub_zero] at lRep
  have hChain1 := add_step_le (add_step_le (add_step_le (add_step_le (add_step_le hNegLen hExtLen) lA) lB) lC) hVerOutLen
  have hChain2 := add_step_le (add_step_le (add_step_le lBT lVA) lVR) lVI
  have hChain3 := add_step_le (add_step_le (add_step_le (add_step_le lU1 lU2) lU3) lU4) lRep
  have hChain4 := add_step_le (add_step_le (add_step_le (add_step_le (add_step_le
    (add_step_le (add_step_le (add_step_le (add_step_le (add_step_le lF1 lF2) lF3) lF4)
      lF5) lF6) lF7) lF8) lF9) hIdLen) hLastLen
  have hChainAll := add_step_le (add_step_le (add_step_le hChain1 hChain2) hChain3) hChain4
  rw [h0Len, Nat.zero_add] at hChainAll
  have hRepMono : (300000 * (G * G) + 200000 * G + 20000 * (T * G) + 50000 * T + 50500) * T ≤
      (300000 * (G * G) + 200000 * G + 20000 * (T * G) + 50000 * T + 51000) * T :=
    Nat.mul_le_mul_right T (by omega)
  have hy4 : 4 * (DagLayout.yBase instSize s) * (DagLayout.yBase instSize s) ≤
      5 * (DagLayout.yBase instSize s) * (DagLayout.yBase instSize s) := by
    rw [Nat.mul_assoc 4, Nat.mul_assoc 5]; exact Nat.mul_le_mul_right _ (by omega)
  have hy5 : 2 * (5 * (DagLayout.yBase instSize s) * (DagLayout.yBase instSize s)) =
      10 * (DagLayout.yBase instSize s) * (DagLayout.yBase instSize s) := by
    rw [← Nat.mul_assoc, ← Nat.mul_assoc]
  have h1 : rLast.b.lines.length ≤
      (300000 * (G * G) + 200000 * G + 20000 * (T * G) + 50000 * T + 50500) * T +
      35000 * (G * G) + 50000 * G + 2950 * (mA + mB) + (R.verifier instSize).gates.length +
      5 * (DagLayout.yBase instSize s) * (DagLayout.yBase instSize s) + 3 * (instSize + W_R) + 15000 :=
    refl_step_arith _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
      hChainAll hCnfLen hFwdSz hFwdGates hMLen hVA_G hVR_G hVI_G hyLeG hy4
  dsimp only [π] at hπSz ⊢
  generalize (efTFNPProofOfGoalNegDeriv fwd (fwdRefl_wf R instSize s n mA mB hs h8s) d).size = xPi at hπSz ⊢
  generalize d.size = xD at hπSz hdSz
  generalize rLast.b.lines.length = xL at hdSz h1
  generalize cnf.length = xCL at hπSz hCnfLen
  generalize fwd.size = xFS at hπSz hFwdSz
  generalize (300000 * (G * G) + 200000 * G + 20000 * (T * G) + 50000 * T + 50500) * T = xRep1 at h1 hRepMono
  generalize (300000 * (G * G) + 200000 * G + 20000 * (T * G) + 50000 * T + 51000) * T = xRep2 at hRepMono ⊢
  generalize 4 * (DagLayout.yBase instSize s) * (DagLayout.yBase instSize s) = xY4 at hFwdSz hy4
  generalize 5 * (DagLayout.yBase instSize s) * (DagLayout.yBase instSize s) = xY5 at h1 hy4 hy5
  generalize 10 * (DagLayout.yBase instSize s) * (DagLayout.yBase instSize s) = xY10 at hy5 ⊢
  generalize G * G = xGG at h1 ⊢
  clear * - hπSz hdSz h1 hFwdSz hCnfLen hyLeG hRepMono hy4 hy5
  dsimp only [G, mA, mB, W_R, C_A, C_B] at *
  omega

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
    dsimp only [BoundedDepthFregeAndInterpolation.DisjointNPVerifierPair.splitCNF]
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
    have hBeq : DagLayout.witLenB R instSize s = (concreteEFTFNPCanonPair R).witnessLenB n := by
      dsimp only [concreteEFTFNPCanonPair, concreteWitLenB, instSize, s]; simp [hn]
    have hCA : castInterpCircuit (congrArg (· + n) hAeq) (DagLayout.mkVerifierA s n hs h8s) =
        (concreteEFTFNPCanonPair R).verifierA n := by
      dsimp only [concreteEFTFNPCanonPair, s]; simp [hn]; rfl
    have hCB : castInterpCircuit (congrArg (· + n) hBeq) (DagLayout.mkVerifierB R instSize s n hs h8s) =
        (concreteEFTFNPCanonPair R).verifierB n := by
      dsimp only [concreteEFTFNPCanonPair, instSize, s]; simp [hn]
    obtain ⟨π1, hπ1⟩ := efTFNPProof_eq_circuits hAeq hBeq hCA hCB π0
    dsimp only [BoundedDepthFregeAndInterpolation.DisjointNPVerifierPair.splitCNF]
    refine ⟨π1, ?_⟩
    rw [hπ1]
    -- Polynomial bound in `P := (n + 1) ^ (K0 + 2)`.
    let P := (n + 1) ^ (K0 + 2)
    have hPpos : 1 ≤ P := Nat.pow_pos (Nat.succ_pos n)
    have hn1P : n + 1 ≤ P := by
      simpa only [Nat.pow_one] using Nat.pow_le_pow_right (Nat.succ_pos n) (by omega : 1 ≤ K0 + 2)
    have hn2P : (n + 1) * (n + 1) ≤ P := by
      have : (n + 1) ^ 2 ≤ P := Nat.pow_le_pow_right (Nat.succ_pos n) (by omega : 2 ≤ K0 + 2)
      simpa only [Nat.pow_two] using this
    have hWLe : R.outLen instSize ≤ C0 * P := by
      have h1 := hWPoly instSize
      have h2 : (instSize + 1) ^ kW ≤ P :=
        Nat.le_trans (Nat.pow_le_pow_left (by omega) kW) (Nat.pow_le_pow_right (Nat.succ_pos n) (by dsimp only [K0]; omega))
      exact Nat.le_trans h1 (Nat.mul_le_mul (by dsimp only [C0]; omega) h2)
    have hVLe : (R.verifier instSize).gates.length ≤ C0 * P := by
      have h0 : (R.verifier instSize).gates.length ≤ (R.verifier instSize).size := by dsimp only [InterpCircuit.size]; omega
      have h1 := Nat.le_trans h0 (hVPoly instSize)
      have h2 : (instSize + 1) ^ kV ≤ P :=
        Nat.le_trans (Nat.pow_le_pow_left (by omega) kV) (Nat.pow_le_pow_right (Nat.succ_pos n) (by dsimp only [K0]; omega))
      exact Nat.le_trans h1 (Nat.mul_le_mul (by dsimp only [C0]; omega) h2)
    have hTLe : dagBudgetConst * (s * s) ≤ 256 * P := by
      have hss : s * s ≤ P := Nat.le_trans (Nat.mul_le_mul (by omega) (by omega)) hn2P
      dsimp only [dagBudgetConst]; exact Nat.mul_le_mul_left 256 hss
    have hGLe : DagLayout.totalNodes R instSize s + 1 ≤ D * P := by
      dsimp only [DagLayout.totalNodes, DagLayout.pfBase, DagLayout.rBase, DagLayout.yNegBase,
        DagLayout.uNegBase, DagLayout.yBase, DagLayout.fwdBase, D]
      have h1 : 2 + 2 * s + (4 * s + 2 * instSize) + instSize + 1 ≤ 10 * P := by omega
      have h2 : 2 * R.outLen instSize + 3 * (R.verifier instSize).gates.length ≤ 5 * C0 * P := by
        rw [Nat.mul_assoc]; omega
      rw [Nat.add_mul]; omega
    have hMALe : (DagLayout.mkVerifierA s n hs h8s).gates.length ≤ 20 * (P * P) := by
      have h0 : (DagLayout.mkVerifierA s n hs h8s).gates.length ≤ (DagLayout.mkVerifierA s n hs h8s).size := by
        dsimp only [InterpCircuit.size]; omega
      have h1 := Nat.le_trans h0 (DagLayout.mkVerifierA_size_le s n hs h8s)
      have h2 : (8 * s + 10) * (2 + 2 * s) ≤ (10 * (n + 1)) * (2 * (n + 1)) :=
        Nat.mul_le_mul (by omega) (by omega)
      have h3 : (10 * (n + 1)) * (2 * (n + 1)) = 20 * ((n + 1) * (n + 1)) := by
        rw [Nat.mul_assoc, Nat.mul_left_comm (n + 1) 2 (n + 1), ← Nat.mul_assoc]
      have h4 : 20 * ((n + 1) * (n + 1)) ≤ 20 * P := Nat.mul_le_mul_left 20 hn2P
      have h5 : 20 * P + 1 ≤ 20 * (P * P) := by
        have hP2 : 2 ≤ P := by
          have : 32 ≤ n := by omega
          omega
        have hPmul : 2 * P ≤ P * P := Nat.mul_le_mul_right P hP2
        omega
      omega
    have hP2pos : 1 ≤ P * P := Nat.mul_le_mul hPpos hPpos
    have hP3pos : 1 ≤ P * (P * P) := Nat.mul_le_mul hPpos hP2pos
    have hP3pow : P * (P * P) ≤ (n + 1) ^ kRef := by
      have hEq : P * (P * P) = (n + 1) ^ (3 * (K0 + 2)) := by
        dsimp only [P]
        rw [← Nat.pow_add, ← Nat.pow_add]
        congr 1; omega
      rw [hEq]
      exact Nat.pow_le_pow_right (Nat.succ_pos n) (by dsimp only [kRef]; omega)
    set G := DagLayout.totalNodes R instSize s
    set T := dagBudgetConst * (s * s)
    have hG2 : (G + 1) * (G + 1) ≤ (D * D) * (P * P) := by
      have := Nat.mul_le_mul hGLe hGLe
      rw [Nat.mul_assoc, Nat.mul_left_comm P D P, ← Nat.mul_assoc] at this
      exact this
    have hG2Le : G * G ≤ (D * D) * (P * P) :=
      Nat.le_trans (Nat.mul_le_mul (Nat.le_succ G) (Nat.le_succ G)) hG2
    have hG2T : (G + 1) ^ 2 * T ≤ (256 * (D * D)) * (P * (P * P)) := by
      rw [Nat.pow_two]
      have := Nat.mul_le_mul hG2 hTLe
      calc (G + 1) * (G + 1) * T ≤ (D * D) * (P * P) * (256 * P) := this
        _ = (256 * (D * D)) * (P * (P * P)) := by
            rw [Nat.mul_assoc, Nat.mul_left_comm (P * P) 256 P, Nat.mul_comm (P * P) P, ← Nat.mul_assoc, Nat.mul_comm (D * D) 256]
    have hTG : T * G ≤ (256 * D) * (P * P) := by
      have hG1 : G ≤ D * P := Nat.le_trans (Nat.le_succ G) hGLe
      have := Nat.mul_le_mul hTLe hG1
      calc T * G ≤ (256 * P) * (D * P) := this
        _ = (256 * D) * (P * P) := by
            rw [Nat.mul_assoc, Nat.mul_left_comm P D P, ← Nat.mul_assoc]
    have hT2 : T * T ≤ (256 * 256) * (P * P) := by
      have := Nat.mul_le_mul hTLe hTLe
      calc T * T ≤ (256 * P) * (256 * P) := this
        _ = (256 * 256) * (P * P) := by
            rw [Nat.mul_assoc, Nat.mul_left_comm P 256 P, ← Nat.mul_assoc]
    have hT1G1 : (T + 1) * (G + 1) ≤ (257 * D) * (P * P) := by
      have hT1 : T + 1 ≤ 257 * P := by omega
      have := Nat.mul_le_mul hT1 hGLe
      calc (T + 1) * (G + 1) ≤ (257 * P) * (D * P) := this
        _ = (257 * D) * (P * P) := by
            rw [Nat.mul_assoc, Nat.mul_left_comm P D P, ← Nat.mul_assoc]
    have hT1G1T : (T + 1) * (G + 1) * T ≤ (257 * 256 * D) * (P * (P * P)) := by
      have := Nat.mul_le_mul hT1G1 hTLe
      calc (T + 1) * (G + 1) * T ≤ (257 * D) * (P * P) * (256 * P) := this
        _ = (257 * D * 256) * (P * (P * P)) := by
            rw [Nat.mul_assoc, Nat.mul_left_comm (P * P) 256 P, Nat.mul_comm (P * P) P, ← Nat.mul_assoc]
        _ = (257 * 256 * D) * (P * (P * P)) := by
            congr 1; rw [Nat.mul_right_comm]
    have hMBLe : (DagLayout.mkVerifierB R instSize s n hs h8s).gates.length ≤
        (52000 * (D * D) + 1000000 * D + 10) * (P * (P * P)) := by
      have h0 : (DagLayout.mkVerifierB R instSize s n hs h8s).gates.length ≤
          (DagLayout.mkVerifierB R instSize s n hs h8s).size := by dsimp only [InterpCircuit.size]; omega
      have h1 : (DagLayout.mkVerifierB R instSize s n hs h8s).gates.length ≤
          200 * ((G + 1) ^ 2 * T) + 14 * ((T + 1) * (G + 1) * T) + 6 * G + 2 := by
        have hraw := Nat.le_trans h0 (DagLayout.mkVerifierB_size_le R instSize s n hs h8s)
        change _ ≤ (200 * (G + 1) ^ 2 + 14 * (T + 1) * (G + 1)) * T + 6 * G + 2 at hraw
        rw [Nat.add_mul, Nat.mul_assoc 200, Nat.mul_assoc 14, Nat.mul_assoc 14] at hraw
        exact hraw
      have hA : 200 * ((G + 1) ^ 2 * T) ≤ (51200 * (D * D)) * (P * (P * P)) :=
        calc 200 * ((G + 1) ^ 2 * T) ≤ 200 * ((256 * (D * D)) * (P * (P * P))) := Nat.mul_le_mul_left 200 hG2T
          _ = (51200 * (D * D)) * (P * (P * P)) := by rw [← Nat.mul_assoc]; congr 1; rw [← Nat.mul_assoc]
      have hB : 14 * ((T + 1) * (G + 1) * T) ≤ (921088 * D) * (P * (P * P)) :=
        calc 14 * ((T + 1) * (G + 1) * T) ≤ 14 * ((257 * 256 * D) * (P * (P * P))) := Nat.mul_le_mul_left 14 hT1G1T
          _ = (921088 * D) * (P * (P * P)) := by rw [← Nat.mul_assoc]; congr 1; rw [← Nat.mul_assoc]
      have hC : 6 * G + 2 ≤ (6 * D + 2) * (P * (P * P)) := by
        have hGP3 : G ≤ D * (P * (P * P)) :=
          Nat.le_trans (Nat.le_trans (Nat.le_succ G) hGLe) (Nat.mul_le_mul_left D (Nat.le_mul_of_pos_right P hP2pos))
        rw [Nat.add_mul, Nat.mul_assoc]; omega
      have hSum : (51200 * (D * D)) * (P * (P * P)) + (921088 * D) * (P * (P * P)) + (6 * D + 2) * (P * (P * P)) ≤
          (52000 * (D * D) + 1000000 * D + 10) * (P * (P * P)) := by
        rw [← Nat.add_mul, ← Nat.add_mul]
        exact Nat.mul_le_mul_right _ (by omega)
      omega
    have hMainTerm : (300000 * (G * G) + 200000 * G + 20000 * (T * G) + 50000 * T + 51000) * T ≤
        (76800000 * (D * D) + 1400000000 * D + 3300000000) * (P * (P * P)) := by
      have hG1 : G ≤ D * (P * P) := Nat.le_trans (Nat.le_trans (Nat.le_succ G) hGLe) (Nat.mul_le_mul_left D (Nat.le_mul_of_pos_right P hPpos))
      have hT1 : T ≤ 256 * (P * P) := Nat.le_trans hTLe (Nat.mul_le_mul_left 256 (Nat.le_mul_of_pos_right P hPpos))
      have hIn : 300000 * (G * G) + 200000 * G + 20000 * (T * G) + 50000 * T + 51000 ≤
          (300000 * (D * D) + 5320000 * D + 12851000) * (P * P) := by
        have a1 : 300000 * (G * G) ≤ (300000 * (D * D)) * (P * P) := by
          rw [Nat.mul_assoc]; exact Nat.mul_le_mul_left 300000 hG2Le
        have a2 : 200000 * G ≤ (200000 * D) * (P * P) := by
          rw [Nat.mul_assoc]; exact Nat.mul_le_mul_left 200000 hG1
        have a3 : 20000 * (T * G) ≤ (5120000 * D) * (P * P) :=
          calc 20000 * (T * G) ≤ 20000 * ((256 * D) * (P * P)) := Nat.mul_le_mul_left 20000 hTG
            _ = (5120000 * D) * (P * P) := by rw [← Nat.mul_assoc]; congr 1; rw [← Nat.mul_assoc]
        have a4 : 50000 * T ≤ 12800000 * (P * P) :=
          calc 50000 * T ≤ 50000 * (256 * (P * P)) := Nat.mul_le_mul_left 50000 hT1
            _ = 12800000 * (P * P) := by rw [← Nat.mul_assoc]
        have a5 : 51000 ≤ 51000 * (P * P) := Nat.le_mul_of_pos_right 51000 hP2pos
        have hDsum : (200000 * D) * (P * P) + (5120000 * D) * (P * P) = (5320000 * D) * (P * P) := by
          rw [← Nat.add_mul]; congr 1; omega
        rw [Nat.add_mul, Nat.add_mul]; omega
      have hMul := Nat.mul_le_mul hIn hTLe
      calc (300000 * (G * G) + 200000 * G + 20000 * (T * G) + 50000 * T + 51000) * T
          ≤ (300000 * (D * D) + 5320000 * D + 12851000) * (P * P) * (256 * P) := hMul
        _ = (256 * (300000 * (D * D) + 5320000 * D + 12851000)) * (P * (P * P)) := by
            rw [Nat.mul_assoc, Nat.mul_left_comm (P * P) 256 P, Nat.mul_comm (P * P) P, ← Nat.mul_assoc, Nat.mul_comm _ 256]
        _ ≤ (76800000 * (D * D) + 1400000000 * D + 3300000000) * (P * (P * P)) :=
            Nat.mul_le_mul_right _ (by omega)
    have hP2LeP3 : P * P ≤ P * (P * P) := Nat.le_mul_of_pos_left (P * P) hPpos
    have hPLeP3 : P ≤ P * (P * P) := Nat.le_mul_of_pos_right P hP2pos
    have hGLeP3 : G ≤ D * (P * (P * P)) := Nat.le_trans (Nat.le_trans (Nat.le_succ G) hGLe) (Nat.mul_le_mul_left D hPLeP3)
    have hG2LeP3 : G * G ≤ (D * D) * (P * (P * P)) := Nat.le_trans hG2Le (Nat.mul_le_mul_left (D * D) hP2LeP3)
    have hyLeG : DagLayout.yBase instSize s ≤ G := by
      dsimp only [G, DagLayout.totalNodes, DagLayout.pfBase, DagLayout.rBase, DagLayout.yNegBase,
        DagLayout.uNegBase]; omega
    have hy2Le : (DagLayout.yBase instSize s) * (DagLayout.yBase instSize s) ≤ (D * D) * (P * (P * P)) :=
      Nat.le_trans (Nat.mul_le_mul hyLeG hyLeG) hG2LeP3
    have hMA3 : (DagLayout.mkVerifierA s n hs h8s).gates.length ≤ 20 * (P * (P * P)) :=
      Nat.le_trans hMALe (Nat.mul_le_mul_left 20 hP2LeP3)
    have hV3 : (R.verifier instSize).gates.length ≤ D * (P * (P * P)) :=
      Nat.le_trans hVLe (Nat.mul_le_mul (by dsimp only [D]; omega) hPLeP3)
    have hW3 : R.outLen instSize ≤ D * (P * (P * P)) :=
      Nat.le_trans hWLe (Nat.mul_le_mul (by dsimp only [D]; omega) hPLeP3)
    have hI3 : instSize ≤ P * (P * P) := Nat.le_trans (by omega : instSize ≤ P) hPLeP3
    have hInner : G + (300000 * (G * G) + 200000 * G + 20000 * (T * G) + 50000 * T + 51000) * T +
        40000 * (G * G) + 60000 * G + 3000 * ((DagLayout.mkVerifierA s n hs h8s).gates.length +
          (DagLayout.mkVerifierB R instSize s n hs h8s).gates.length) +
        (R.verifier instSize).gates.length + 10 * (DagLayout.yBase instSize s) * (DagLayout.yBase instSize s) +
        5 * (instSize + R.outLen instSize) + 25000 ≤
        (240000000 * (D * D) + 4500000000 * D + 3400000000) * (P * (P * P)) := by
      have t1 : 40000 * (G * G) ≤ (40000 * (D * D)) * (P * (P * P)) := by
        rw [Nat.mul_assoc]; exact Nat.mul_le_mul_left 40000 hG2LeP3
      have t2 : 60001 * G ≤ (60001 * D) * (P * (P * P)) := by
        rw [Nat.mul_assoc]; exact Nat.mul_le_mul_left 60001 hGLeP3
      have t3 : 3000 * (DagLayout.mkVerifierB R instSize s n hs h8s).gates.length ≤
          (156000000 * (D * D) + 3000000000 * D + 30000) * (P * (P * P)) := by
        have := Nat.mul_le_mul_left 3000 hMBLe
        rw [← Nat.mul_assoc] at this
        exact Nat.le_trans this (Nat.mul_le_mul_right _ (by omega))
      have t4 : 10 * (DagLayout.yBase instSize s) * (DagLayout.yBase instSize s) ≤ (10 * (D * D)) * (P * (P * P)) := by
        rw [Nat.mul_assoc, Nat.mul_assoc]; exact Nat.mul_le_mul_left 10 hy2Le
      have t5 : 3000 * (DagLayout.mkVerifierA s n hs h8s).gates.length + 5 * instSize + 25000 ≤ 90000 * (P * (P * P)) := by
        have : 25000 ≤ 25000 * (P * (P * P)) := Nat.le_mul_of_pos_right 25000 hP3pos
        omega
      have t6 : (R.verifier instSize).gates.length + 5 * R.outLen instSize ≤ (6 * D) * (P * (P * P)) := by
        rw [Nat.mul_assoc]; omega
      have hDist : (240000000 * (D * D) + 4500000000 * D + 3400000000) * (P * (P * P)) =
          (240000000 * (D * D)) * (P * (P * P)) + (4500000000 * D) * (P * (P * P)) + 3400000000 * (P * (P * P)) := by
        rw [Nat.add_mul, Nat.add_mul]
      have hDist1 : (76800000 * (D * D) + 1400000000 * D + 3300000000) * (P * (P * P)) =
          (76800000 * (D * D)) * (P * (P * P)) + (1400000000 * D) * (P * (P * P)) + 3300000000 * (P * (P * P)) := by
        rw [Nat.add_mul, Nat.add_mul]
      have hDist2 : (156000000 * (D * D) + 3000000000 * D + 30000) * (P * (P * P)) =
          (156000000 * (D * D)) * (P * (P * P)) + (3000000000 * D) * (P * (P * P)) + 30000 * (P * (P * P)) := by
        rw [Nat.add_mul, Nat.add_mul]
      have hD2 : (76800000 * (D * D)) * (P * (P * P)) + (40000 * (D * D)) * (P * (P * P)) +
          (156000000 * (D * D)) * (P * (P * P)) + (10 * (D * D)) * (P * (P * P)) ≤
          (240000000 * (D * D)) * (P * (P * P)) := by
        rw [← Nat.add_mul, ← Nat.add_mul, ← Nat.add_mul]
        exact Nat.mul_le_mul_right _ (by omega)
      have hD1 : (1400000000 * D) * (P * (P * P)) + (60001 * D) * (P * (P * P)) +
          (3000000000 * D) * (P * (P * P)) + (6 * D) * (P * (P * P)) ≤
          (4500000000 * D) * (P * (P * P)) := by
        rw [← Nat.add_mul, ← Nat.add_mul, ← Nat.add_mul]
        exact Nat.mul_le_mul_right _ (by omega)
      rw [hDist]
      rw [hDist1] at hMainTerm
      rw [hDist2] at t3
      clear * - hMainTerm t1 t2 t3 t4 t5 t6 hD2 hD1
      omega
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
    (h : (DagLayout.mkVerifierA (s0 + 1) (encodeSliceLen instSize s0) (Nat.succ_pos s0) h8s).eval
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
        ∃ wA' : Assignment s', (DagLayout.mkVerifierA s' m hp hb).eval (concatAssign wA' z') = true := by
      intro s' hs' hp hb; subst hs'; exact ⟨wA, h⟩
    exact hAux (sliceParams m).2 hsEq (sliceParams_pos hge) (sliceParams_bounds m).2.2

/-- Transport a `B`-side verifier acceptance at slice `m = encodeSliceLen instSize s0` into
`(concreteEFTFNPCanonPair R).verifierB m`. -/
theorem verifierB_at_encodeSliceLen (R : CircuitTFNP) (instSize s0 : Nat)
    (wB : Assignment (DagLayout.witLenB R instSize (s0 + 1)))
    (z' : Assignment (encodeSliceLen instSize s0))
    (h8s : 8 * ((s0 + 1) * (s0 + 1)) ≤ encodeSliceLen instSize s0)
    (h : (DagLayout.mkVerifierB R instSize (s0 + 1) (encodeSliceLen instSize s0) (Nat.succ_pos s0) h8s).eval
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
      (wLen : Nat) (hwEq : DagLayout.witLenB R i' s' + m = wLen + m),
      ∃ wB' : Assignment wLen,
        (castInterpCircuit hwEq (DagLayout.mkVerifierB R i' s' m hp hb)).eval
          (concatAssign wB' z') = true := by
    intro i' s' hi' hs' hp hb wLen hwEq
    subst i'; subst s'
    have hwl : wLen = DagLayout.witLenB R instSize (s0 + 1) := by omega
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
