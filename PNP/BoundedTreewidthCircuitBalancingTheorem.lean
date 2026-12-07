/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.BoundedTreewidthCircuitBalancingCore
import PNP.MultDisjointCircuitEquivCore
import PNP.KPRTernaryTreeSeparationCore
import Mathlib.LinearAlgebra.Matrix.Trace

/-!
# Bounded-Treewidth Circuit Balancing (`Jansen–Sarma '10/'14`) & Monotone Hierarchy Guards

This module completes the Jansen–Sarma (`'10`/`'14`) bounded-treewidth circuit balancing theorem
and bundles it with the `VP_{md}` depth-balancing companion, the KPR (`'22`/`'23`) strict monotone
homomorphism hierarchy `mVF ⊊ mVBP ⊊ mVP`, and the mandatory falsifier scope guards:

1. **Full Correctness & `SC^0[tw=O(1)] ⊆ NC^1` (`sc0_boundedTw_subset_nc1`):**
   - Proves semantic equivalence `jansenSarmaCompileBool_eval_eq` of the `1`-hole centroid separator
     compiler `jansenSarmaCompileBool` (*MFCS '10*, `doi:10.1007/978-3-642-13182-0_21`,
     `arXiv:0910.1427`; *Theory Comput. Syst.* 2014, `doi:10.1007/s00224-013-9519-3`) over any
     well-formed `BoolDAG n` with width-`k` decomposition `DAGTreeDecomp G k`.
   - Proves `boolFormula_size_le_two_pow_depth_add_one` (`size ≤ 2 ^ (depth + 1)`) and concludes
     `InBoolBoundedTw k L → InBoolNC1 L` (`sc0_boundedTw_subset_nc1`), together with the algebraic
     `VP_{md}` depth-balancing companion `vpmd_depth_balancing_companion`.
2. **Strict Monotone Homomorphism Hierarchy (`kpr_monotone_hierarchy_separations`):**
   - Re-exports `mVF ⊊ mVBP ⊊ mVP ⊆ VP` from `PNP.KPRTernaryTreeSeparationCore` (*Algorithmica*
     2023, `doi:10.1007/s00453-023-01108-0`, `arXiv:2011.04778`).
3. **Mandatory Falsifier Scope Guards:**
   - **Monotone-Only Scope of `Hom_{H,n}` (`homK3_traceCube_witness`):** Proves
     `6 * homK3_4 X = Matrix.trace (X * X * X)` on `4×4` symmetric zero-diagonal `Int` matrices,
     with choice-free `decide` witness `8088 / 6 = 1348`, explaining why `Hom_{K_3, n}` drops
     non-monotonically via trace/matrix multiplication.
   - **Syntactic vs. Semantic Non-Transfer Guard (`syntactic_tw_non_transfer_guard`):** Constructs
     equivalent `BoolDAG (k + 1)` circuits `trivialConstX0DAG k` and `gridBloatX0DAG k` both
     computing `x ↦ x 0`, proving `tw = 0` on `trivialConstX0DAG k` versus `k ≤ tw` (via
     `grid2Graph_tw_exact`) on `gridBloatX0DAG k`, showing syntactic `tw(C)` yields neither
     semantic `tw` nor any `B_2` lower bound.

We credit `https://github.com/cslib-community/cslib-frontier`,
`https://github.com/kolinhuang0427/open-math-results` (`Balaji2014SkewCircuits.lean`, `@859c009a`),
`open-goat` (`GrenetMinor.lean`), and `PierreSenellart/descriptive-complexity`
(`Permanent/Minor.lean`) as related prior art.
-/

set_option autoImplicit false

namespace PNP.BoundedTreewidthCircuitBalancingTheorem

open scoped BigOperators
open Matrix
open PNP.DAGResolutionWidthSize
open PNP.GraphBranchWidthAndTreeWidthCore
open PNP.CanonicalGraphWidthFamilies
open PNP.BagTreeCompactionCore
open PNP.WeaklySkewAndABPEquivCore
open PNP.MultDisjointCircuitEquivCore
open PNP.AlgebraicNaturalProofsCore
open PNP.VSBRDepthReduction
open PNP.VSBRBalancedCompilation
open PNP.BoundedTreewidthCircuitBalancingCore
open PNP.MonotoneAlgebraicCore
open PNP.MonotoneHomomorphismHierarchyCore
open PNP.KPRHomomorphismSeparationsCore
open PNP.KPRTernaryTreeSeparationCore

/-! ## Section 1: Semantic Equivalence (`completeness01_combined`, `soundness01_combined`) -/

private theorem completeness01_combined {n : Nat} (G : BoolDAG n) (hWF : G.WellFormed = true)
    (x : Fin n → Bool) (hxG : G.eval x = true) :
    let α := dagWireVal G x
    ∀ M : Nat,
      (∀ (sub : BinBagTree G.gates.length),
        2 * sub.size ≤ M →
        (∀ q s, sub.subtreeAt q = some s → s.bag.Nodup) →
        (compile0 G sub (encodeMask α sub.bag)).eval x = true) ∧
      (∀ (sub : BinBagTree G.gates.length) (hp : List Bool) (sh : BinBagTree G.gates.length),
        2 * holeWeight sub hp + 1 ≤ M →
        hp ≠ [] →
        sub.subtreeAt hp = some sh →
        (∀ q s, sub.subtreeAt q = some s → s.bag.Nodup) →
        (compile1 G sub hp (encodeMask α sub.bag) (encodeMask α sh.bag)).eval x = true) := by
  intro α M
  have hWF_out : G.output < G.gates.length :=
    of_decide_eq_true ((Bool.and_eq_true _ _).mp hWF).1
  have hα_out : α ⟨G.output, hWF_out⟩ = true := by
    simpa [α, dagWireVal, BoolDAG.eval] using hxG
  have hbag_sat : ∀ b : List (Fin G.gates.length), b.Nodup →
      (bagCheckFormula G b (encodeMask α b)).eval x = true := by
    intro b hbnd
    rw [bagCheckFormula_eval_iff G b hbnd (encodeMask α b) x α
      (fun v hv => maskGetBit_encodeMask α b v hbnd hv)]
    intro g _
    refine ⟨fun hg => ?_, fun _ => dagWireVal_gate_eq hWF x g⟩
    have hEq : g = ⟨G.output, hWF_out⟩ := Fin.ext hg
    rw [hEq, hα_out]
  induction M using Nat.strongRecOn with
  | ind M ih =>
      refine ⟨?_, ?_⟩
      · intro sub hM hnd
        by_cases hsz : sub.size ≤ 1
        · rw [compile0, ite_eq_left hsz]
          exact hbag_sat sub.bag (hnd [] sub (subtreeAt_nil sub))
        · rw [compile0, ite_eq_right hsz]
          have hhalf_lt : sub.size / 2 < sub.size := by omega
          let p := findDeepestGT sub (sub.size / 2)
          obtain ⟨sp, hsp_sub, _, hsp_u, hsp_b⟩ :=
            findDeepestGT_spec sub (sub.size / 2) hhalf_lt
          dsimp only
          rw [hsp_sub]
          dsimp only
          have hsp_nd : ∀ q s, sp.subtreeAt q = some s → s.bag.Nodup := by
            intro q s hqs
            apply hnd (p ++ q) s
            rw [subtreeAt_append, hsp_sub]
            exact hqs
          have hsp_bnd : sp.bag.Nodup := hsp_nd [] sp (subtreeAt_nil sp)
          have hchild :
              (match sp with
              | .leaf b => bagCheckFormula G b (encodeMask α sp.bag)
              | .unary b c =>
                  if _ : c.size < sub.size then
                    balAndList [bagCheckFormula G b (encodeMask α sp.bag),
                      maskOr c.bag.length fun m_c =>
                        if compatBool b (encodeMask α sp.bag) c.bag m_c then compile0 G c m_c
                        else .const false]
                  else .const false
              | .binary b l r =>
                  if _ : l.size < sub.size then
                    if _ : r.size < sub.size then
                      balAndList [bagCheckFormula G b (encodeMask α sp.bag),
                        maskOr l.bag.length fun m_l =>
                          if compatBool b (encodeMask α sp.bag) l.bag m_l then compile0 G l m_l
                          else .const false,
                        maskOr r.bag.length fun m_r =>
                          if compatBool b (encodeMask α sp.bag) r.bag m_r then compile0 G r m_r
                          else .const false]
                    else .const false
                  else .const false).eval x = true := by
            cases sp with
            | leaf b => exact hbag_sat b hsp_bnd
            | unary b c =>
                dsimp only
                have hc_lt : c.size < sub.size := lt_of_le_of_lt (hsp_u b c rfl) hhalf_lt
                rw [dite_eq_left hc_lt, balAndList_eval]
                simp only [List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true]
                have hc_nd : ∀ q s, c.subtreeAt q = some s → s.bag.Nodup :=
                  fun q s hqs => hsp_nd (false :: q) s hqs
                have hc_bnd : c.bag.Nodup := hc_nd [] c (subtreeAt_nil c)
                refine ⟨hbag_sat b hsp_bnd, (maskOr_eval_iff c.bag.length _ x).mpr ?_⟩
                refine ⟨encodeMask α c.bag, encodeMask_lt α c.bag, ?_⟩
                have hcm : compatBool b (encodeMask α (BinBagTree.unary b c).bag)
                    c.bag (encodeMask α c.bag) = true := compatBool_encodeMask α hsp_bnd hc_bnd
                rw [ite_eq_left hcm]
                exact (ih (2 * c.size) (by omega)).1 c le_rfl hc_nd
            | binary b l r =>
                dsimp only
                have hlr_le := hsp_b b l r rfl
                have hl_lt : l.size < sub.size := lt_of_le_of_lt hlr_le.1 hhalf_lt
                have hr_lt : r.size < sub.size := lt_of_le_of_lt hlr_le.2 hhalf_lt
                rw [dite_eq_left hl_lt, dite_eq_left hr_lt, balAndList_eval]
                simp only [List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true]
                have hl_nd : ∀ q s, l.subtreeAt q = some s → s.bag.Nodup :=
                  fun q s hqs => hsp_nd (false :: q) s hqs
                have hr_nd : ∀ q s, r.subtreeAt q = some s → s.bag.Nodup :=
                  fun q s hqs => hsp_nd (true :: q) s hqs
                have hl_bnd : l.bag.Nodup := hl_nd [] l (subtreeAt_nil l)
                have hr_bnd : r.bag.Nodup := hr_nd [] r (subtreeAt_nil r)
                refine ⟨hbag_sat b hsp_bnd, (maskOr_eval_iff l.bag.length _ x).mpr ?_,
                  (maskOr_eval_iff r.bag.length _ x).mpr ?_⟩
                · refine ⟨encodeMask α l.bag, encodeMask_lt α l.bag, ?_⟩
                  have hcm : compatBool b (encodeMask α (BinBagTree.binary b l r).bag)
                      l.bag (encodeMask α l.bag) = true := compatBool_encodeMask α hsp_bnd hl_bnd
                  rw [ite_eq_left hcm]
                  exact (ih (2 * l.size) (by omega)).1 l le_rfl hl_nd
                · refine ⟨encodeMask α r.bag, encodeMask_lt α r.bag, ?_⟩
                  have hcm : compatBool b (encodeMask α (BinBagTree.binary b l r).bag)
                      r.bag (encodeMask α r.bag) = true := compatBool_encodeMask α hsp_bnd hr_bnd
                  rw [ite_eq_left hcm]
                  exact (ih (2 * r.size) (by omega)).1 r le_rfl hr_nd
          by_cases hnil : p = []
          · rw [ite_eq_left hnil]
            have hsp_eq : sp = sub := by
              dsimp only [p] at hnil
              rw [hnil, subtreeAt_nil] at hsp_sub; injection hsp_sub with hs; exact hs.symm
            subst hsp_eq
            exact hchild
          · rw [ite_eq_right hnil]
            have hw_eq : holeWeight sub p = sub.size - sp.size := holeWeight_eq_sub hsp_sub
            have hsp_pos : 1 ≤ sp.size := sp.one_le_size
            have hw_lt : holeWeight sub p < sub.size := by omega
            rw [dite_eq_left hw_lt]
            rw [maskOr_eval_iff sp.bag.length _ x]
            refine ⟨encodeMask α sp.bag, encodeMask_lt α sp.bag, ?_⟩
            rw [balAndList_eval]
            simp only [List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true]
            exact ⟨(ih (2 * holeWeight sub p + 1) (by omega)).2 sub p sp le_rfl hnil hsp_sub hnd,
              hchild⟩
      · intro sub hp sh hM hne hsub hnd
        rw [compile1, ite_eq_right hne, hsub]
        dsimp only
        have hw_eq : holeWeight sub hp = sub.size - sh.size := holeWeight_eq_sub hsub
        have hsh_lt : sh.size < sub.size := (subtreeAt_size_le sub hp sh hsub).2 hne
        let W := holeWeight sub hp
        have hj_spec := findPathSplitAux_spec sub hp sh 0 (W / 2)
          hne hsub (Nat.zero_le _) (by dsimp only [W]; omega)
        obtain ⟨hj_lt0, sp, c_d, hsp0, hcd0, hsh_suf0, hup_le, hlow_gt, hsplit_sum⟩ := hj_spec
        let j := pathSplitIdx sub hp
        let p_pre := hp.take j
        let d := hp.getD j false
        let p_suf := hp.drop (j + 1)
        have hj_lt : j < hp.length := hj_lt0
        have hsp_idx : sub.subtreeAt (hp.take (pathSplitIdx sub hp)) = some sp := hsp0
        have hsp : sub.subtreeAt p_pre = some sp := hsp0
        have hsh_suf : c_d.subtreeAt p_suf = some sh := hsh_suf0
        rw [hsp_idx]
        dsimp only
        have hsp_nd : ∀ q s, sp.subtreeAt q = some s → s.bag.Nodup := by
          intro q s hqs
          apply hnd (p_pre ++ q) s
          rw [subtreeAt_append, hsp]
          exact hqs
        have hsp_bnd : sp.bag.Nodup := hsp_nd [] sp (subtreeAt_nil sp)
        have hsh_nd : sh.bag.Nodup := hnd hp sh hsub
        have hstep_eval :
            (match sp with
            | .leaf _ => BoolFormula.const false
            | .unary b c =>
                match d with
                | true => BoolFormula.const false
                | false =>
                    if p_suf = [] then
                      balAndList [bagCheckFormula G b (encodeMask α sp.bag),
                        .const (compatBool b (encodeMask α sp.bag) c.bag (encodeMask α sh.bag))]
                    else
                      if _ : holeWeight c p_suf < W then
                        balAndList [bagCheckFormula G b (encodeMask α sp.bag),
                          maskOr c.bag.length fun m_c =>
                            if compatBool b (encodeMask α sp.bag) c.bag m_c then
                              compile1 G c p_suf m_c (encodeMask α sh.bag)
                            else .const false]
                      else .const false
            | .binary b l r =>
                match d with
                | false =>
                    if _ : r.size < W then
                      balAndList [bagCheckFormula G b (encodeMask α sp.bag),
                        maskOr r.bag.length (fun m_r =>
                          if compatBool b (encodeMask α sp.bag) r.bag m_r then compile0 G r m_r
                          else .const false),
                        if p_suf = [] then
                          .const (compatBool b (encodeMask α sp.bag) l.bag (encodeMask α sh.bag))
                        else if _ : holeWeight l p_suf < W then
                          maskOr l.bag.length fun m_l =>
                            if compatBool b (encodeMask α sp.bag) l.bag m_l then
                              compile1 G l p_suf m_l (encodeMask α sh.bag)
                            else .const false
                        else .const false]
                    else .const false
                | true =>
                    if _ : l.size < W then
                      balAndList [bagCheckFormula G b (encodeMask α sp.bag),
                        maskOr l.bag.length (fun m_l =>
                          if compatBool b (encodeMask α sp.bag) l.bag m_l then compile0 G l m_l
                          else .const false),
                        if p_suf = [] then
                          .const (compatBool b (encodeMask α sp.bag) r.bag (encodeMask α sh.bag))
                        else if _ : holeWeight r p_suf < W then
                          maskOr r.bag.length fun m_r =>
                            if compatBool b (encodeMask α sp.bag) r.bag m_r then
                              compile1 G r p_suf m_r (encodeMask α sh.bag)
                            else .const false
                        else .const false]
                    else .const false).eval x = true := by
          have hsp_sz_sub : sp.size ≤ sub.size := (subtreeAt_size_le sub p_pre sp hsp).1
          cases sp with
          | leaf _ =>
              exfalso
              have hcd : (BinBagTree.leaf _).subtreeAt [d] = some c_d := hcd0
              cases d <;> simp [BinBagTree.subtreeAt] at hcd
          | unary b c =>
              dsimp only
              by_cases hd : d = false
              · rw [hd]
                dsimp only
                have hcd : (BinBagTree.unary b c).subtreeAt [false] = some c_d := by
                  have hc' : (BinBagTree.unary b c).subtreeAt [d] = some c_d := hcd0
                  rwa [hd] at hc'
                have hcd_eq : c_d = c := by
                  dsimp only [BinBagTree.subtreeAt] at hcd
                  rw [subtreeAt_nil] at hcd
                  exact (Option.some.inj hcd).symm
                have hc_nd : ∀ q s, c.subtreeAt q = some s → s.bag.Nodup :=
                  fun q s hqs => hsp_nd (false :: q) s hqs
                have hc_bnd : c.bag.Nodup := hc_nd [] c (subtreeAt_nil c)
                by_cases hps_nil : p_suf = []
                · rw [ite_eq_left hps_nil, balAndList_eval]
                  simp only [List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true,
                    BoolFormula.eval]
                  have hc_sh : c = sh := by
                    rw [hps_nil, subtreeAt_nil] at hsh_suf
                    injection hsh_suf with hs; rw [← hcd_eq, hs]
                  rw [hc_sh]
                  exact ⟨hbag_sat b hsp_bnd, compatBool_encodeMask α hsp_bnd hsh_nd⟩
                · rw [ite_eq_right hps_nil]
                  have hwc : holeWeight c p_suf = c.size - sh.size :=
                    holeWeight_eq_sub (hcd_eq ▸ hsh_suf)
                  have hsh_c : sh.size < c.size :=
                    (subtreeAt_size_le c p_suf sh (hcd_eq ▸ hsh_suf)).2 hps_nil
                  have hcs : c.size ≤ (BinBagTree.unary b c).size :=
                    (subtreeAt_size_le (.unary b c) [false] c (subtreeAt_nil c)).1
                  have hwc_lt : holeWeight c p_suf < W := by
                    have hc_sz : c.size = c_d.size := congrArg BinBagTree.size hcd_eq.symm
                    dsimp only [W]; omega
                  rw [dite_eq_left hwc_lt, balAndList_eval]
                  simp only [List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true]
                  refine ⟨hbag_sat b hsp_bnd, (maskOr_eval_iff c.bag.length _ x).mpr ?_⟩
                  refine ⟨encodeMask α c.bag, encodeMask_lt α c.bag, ?_⟩
                  have hcm : compatBool b (encodeMask α (BinBagTree.unary b c).bag)
                      c.bag (encodeMask α c.bag) = true := compatBool_encodeMask α hsp_bnd hc_bnd
                  rw [ite_eq_left hcm]
                  exact (ih (2 * holeWeight c p_suf + 1) (by omega)).2
                    c p_suf sh le_rfl hps_nil (hcd_eq ▸ hsh_suf) hc_nd
              · exfalso
                have hdt : d = true := Bool.eq_true_of_ne_false hd
                have hcd : (BinBagTree.unary b c).subtreeAt [true] = some c_d := by
                  have hc' : (BinBagTree.unary b c).subtreeAt [d] = some c_d := hcd0
                  rwa [hdt] at hc'
                simp [BinBagTree.subtreeAt] at hcd
          | binary b l r =>
              have hl_nd : ∀ q s, l.subtreeAt q = some s → s.bag.Nodup :=
                fun q s hqs => hsp_nd (false :: q) s hqs
              have hr_nd : ∀ q s, r.subtreeAt q = some s → s.bag.Nodup :=
                fun q s hqs => hsp_nd (true :: q) s hqs
              have hl_bnd : l.bag.Nodup := hl_nd [] l (subtreeAt_nil l)
              have hr_bnd : r.bag.Nodup := hr_nd [] r (subtreeAt_nil r)
              dsimp only
              by_cases hd : d = false
              · rw [hd]
                dsimp only
                have hcd : (BinBagTree.binary b l r).subtreeAt [false] = some c_d := by
                  have hc' : (BinBagTree.binary b l r).subtreeAt [d] = some c_d := hcd0
                  rwa [hd] at hc'
                have hcd_eq : c_d = l := by
                  dsimp only [BinBagTree.subtreeAt] at hcd
                  rw [subtreeAt_nil] at hcd
                  exact (Option.some.inj hcd).symm
                have hsh_le_l : sh.size ≤ l.size :=
                  (subtreeAt_size_le l p_suf sh (hcd_eq ▸ hsh_suf)).1
                have hsp_sz : (BinBagTree.binary b l r).size = 1 + l.size + r.size := rfl
                have hr_ltW : r.size < W := by dsimp only [W]; omega
                rw [dite_eq_left hr_ltW, balAndList_eval]
                simp only [List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true]
                refine ⟨hbag_sat b hsp_bnd, (maskOr_eval_iff r.bag.length _ x).mpr ?_, ?_⟩
                · refine ⟨encodeMask α r.bag, encodeMask_lt α r.bag, ?_⟩
                  have hcm : compatBool b (encodeMask α (BinBagTree.binary b l r).bag)
                      r.bag (encodeMask α r.bag) = true := compatBool_encodeMask α hsp_bnd hr_bnd
                  rw [ite_eq_left hcm]
                  exact (ih (2 * r.size) (by omega)).1 r le_rfl hr_nd
                · by_cases hps_nil : p_suf = []
                  · rw [ite_eq_left hps_nil]; dsimp only [BoolFormula.eval]
                    have hl_sh : l = sh := by
                      rw [hps_nil, subtreeAt_nil] at hsh_suf
                      injection hsh_suf with hs; rw [← hcd_eq, hs]
                    rw [hl_sh]
                    exact compatBool_encodeMask α hsp_bnd hsh_nd
                  · rw [ite_eq_right hps_nil]
                    have hwl : holeWeight l p_suf = l.size - sh.size :=
                      holeWeight_eq_sub (hcd_eq ▸ hsh_suf)
                    have hsh_l : sh.size < l.size :=
                      (subtreeAt_size_le l p_suf sh (hcd_eq ▸ hsh_suf)).2 hps_nil
                    have hwl_lt : holeWeight l p_suf < W := by
                      have hl_sz : l.size = c_d.size := congrArg BinBagTree.size hcd_eq.symm
                      dsimp only [W]; omega
                    rw [dite_eq_left hwl_lt, maskOr_eval_iff l.bag.length _ x]
                    refine ⟨encodeMask α l.bag, encodeMask_lt α l.bag, ?_⟩
                    have hcm : compatBool b (encodeMask α (BinBagTree.binary b l r).bag)
                        l.bag (encodeMask α l.bag) = true := compatBool_encodeMask α hsp_bnd hl_bnd
                    rw [ite_eq_left hcm]
                    exact (ih (2 * holeWeight l p_suf + 1) (by omega)).2
                      l p_suf sh le_rfl hps_nil (hcd_eq ▸ hsh_suf) hl_nd
              · have hdt : d = true := Bool.eq_true_of_ne_false hd
                rw [hdt]
                dsimp only
                have hcd : (BinBagTree.binary b l r).subtreeAt [true] = some c_d := by
                  have hc' : (BinBagTree.binary b l r).subtreeAt [d] = some c_d := hcd0
                  rwa [hdt] at hc'
                have hcd_eq : c_d = r := by
                  dsimp only [BinBagTree.subtreeAt] at hcd
                  rw [subtreeAt_nil] at hcd
                  exact (Option.some.inj hcd).symm
                have hsh_le_r : sh.size ≤ r.size :=
                  (subtreeAt_size_le r p_suf sh (hcd_eq ▸ hsh_suf)).1
                have hsp_sz : (BinBagTree.binary b l r).size = 1 + l.size + r.size := rfl
                have hl_ltW : l.size < W := by dsimp only [W]; omega
                rw [dite_eq_left hl_ltW, balAndList_eval]
                simp only [List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true]
                refine ⟨hbag_sat b hsp_bnd, (maskOr_eval_iff l.bag.length _ x).mpr ?_, ?_⟩
                · refine ⟨encodeMask α l.bag, encodeMask_lt α l.bag, ?_⟩
                  have hcm : compatBool b (encodeMask α (BinBagTree.binary b l r).bag)
                      l.bag (encodeMask α l.bag) = true := compatBool_encodeMask α hsp_bnd hl_bnd
                  rw [ite_eq_left hcm]
                  exact (ih (2 * l.size) (by omega)).1 l le_rfl hl_nd
                · by_cases hps_nil : p_suf = []
                  · rw [ite_eq_left hps_nil]; dsimp only [BoolFormula.eval]
                    have hr_sh : r = sh := by
                      rw [hps_nil, subtreeAt_nil] at hsh_suf
                      injection hsh_suf with hs; rw [← hcd_eq, hs]
                    rw [hr_sh]
                    exact compatBool_encodeMask α hsp_bnd hsh_nd
                  · rw [ite_eq_right hps_nil]
                    have hwr : holeWeight r p_suf = r.size - sh.size :=
                      holeWeight_eq_sub (hcd_eq ▸ hsh_suf)
                    have hsh_r : sh.size < r.size :=
                      (subtreeAt_size_le r p_suf sh (hcd_eq ▸ hsh_suf)).2 hps_nil
                    have hwr_lt : holeWeight r p_suf < W := by
                      have hr_sz : r.size = c_d.size := congrArg BinBagTree.size hcd_eq.symm
                      dsimp only [W]; omega
                    rw [dite_eq_left hwr_lt, maskOr_eval_iff r.bag.length _ x]
                    refine ⟨encodeMask α r.bag, encodeMask_lt α r.bag, ?_⟩
                    have hcm : compatBool b (encodeMask α (BinBagTree.binary b l r).bag)
                        r.bag (encodeMask α r.bag) = true := compatBool_encodeMask α hsp_bnd hr_bnd
                    rw [ite_eq_left hcm]
                    exact (ih (2 * holeWeight r p_suf + 1) (by omega)).2
                      r p_suf sh le_rfl hps_nil (hcd_eq ▸ hsh_suf) hr_nd
        have hcd : sp.subtreeAt [d] = some c_d := hcd0
        by_cases hj0 : j = 0
        · rw [ite_eq_left hj0]
          have hsp_eq : sp = sub := by
            have hp0 : p_pre = [] := by dsimp [p_pre]; rw [hj0, List.take_zero]
            rw [hp0, subtreeAt_nil] at hsp
            injection hsp with hs; exact hs.symm
          subst hsp_eq
          exact hstep_eval
        · rw [ite_eq_right hj0]
          have hp_pre_ne : p_pre ≠ [] := by
            intro hpn
            have hlen : p_pre.length = j := List.length_take_of_le (Nat.le_of_lt hj_lt)
            rw [hpn, List.length_nil] at hlen
            exact hj0 hlen.symm
          have hw_up_eq : holeWeight sub p_pre = sub.size - sp.size := holeWeight_eq_sub hsp
          have hsp_lt : sp.size < sub.size := (subtreeAt_size_le sub p_pre sp hsp).2 hp_pre_ne
          have hw_up_lt : holeWeight sub p_pre < W := by
            have := (subtreeAt_size_le sp [d] c_d hcd).2 (List.cons_ne_nil _ _)
            have := (subtreeAt_size_le c_d p_suf sh hsh_suf).1
            dsimp only [W]; omega
          rw [dite_eq_left hw_up_lt, maskOr_eval_iff sp.bag.length _ x]
          refine ⟨encodeMask α sp.bag, encodeMask_lt α sp.bag, ?_⟩
          rw [balAndList_eval]
          simp only [List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true]
          dsimp only [W] at hw_up_lt
          exact ⟨(ih (2 * holeWeight sub p_pre + 1) (by omega)).2
              sub p_pre sp le_rfl hp_pre_ne hsp hnd,
            hstep_eval⟩

private def BagSat {n : Nat} (G : BoolDAG n) (x : Fin n → Bool)
    (b : List (Fin G.gates.length)) (α : Fin G.gates.length → Bool) : Prop :=
  ∀ g ∈ b, (g.val = G.output → α g = true) ∧
    (gateInputsInBag G b g = true → α g = evalGateStep x α (G.gates[g]))

private theorem bagSat_congr {n : Nat} (G : BoolDAG n) (x : Fin n → Bool)
    (b : List (Fin G.gates.length)) (α α' : Fin G.gates.length → Bool)
    (hagree : ∀ v ∈ b, α' v = α v) (hsat : BagSat G x b α) : BagSat G x b α' := by
  intro g hg
  obtain ⟨hout, hgate⟩ := hsat g hg
  refine ⟨fun h => (hagree g hg).trans (hout h), fun hin => ?_⟩
  rw [hagree g hg, hgate hin]
  cases hgg : G.gates[g] with
  | const _ => rfl
  | var _ => rfl
  | not u =>
      simp only [gateInputsInBag, hgg, BoolGate.inputs, List.all_cons, List.all_nil,
        Bool.and_true] at hin
      split at hin
      next hu =>
        have hum : ⟨u, hu⟩ ∈ b := memBool_iff.mp hin
        simp [evalGateStep, hu, hagree ⟨u, hu⟩ hum]
      next => cases hin
  | and u v =>
      simp only [gateInputsInBag, hgg, BoolGate.inputs, List.all_cons, List.all_nil,
        Bool.and_true, Bool.and_eq_true] at hin
      split at hin
      · next hu =>
        split at hin
        · next hv =>
          have hum : ⟨u, hu⟩ ∈ b := memBool_iff.mp hin.1
          have hvm : ⟨v, hv⟩ ∈ b := memBool_iff.mp hin.2
          simp [evalGateStep, hu, hv, hagree ⟨u, hu⟩ hum, hagree ⟨v, hv⟩ hvm]
        · next => simp at hin
      · next => simp at hin
  | or u v =>
      simp only [gateInputsInBag, hgg, BoolGate.inputs, List.all_cons, List.all_nil,
        Bool.and_true, Bool.and_eq_true] at hin
      split at hin
      · next hu =>
        split at hin
        · next hv =>
          have hum : ⟨u, hu⟩ ∈ b := memBool_iff.mp hin.1
          have hvm : ⟨v, hv⟩ ∈ b := memBool_iff.mp hin.2
          simp [evalGateStep, hu, hv, hagree ⟨u, hu⟩ hum, hagree ⟨v, hv⟩ hvm]
        · next => simp at hin
      · next => simp at hin

private def SubSat {n : Nat} (G : BoolDAG n) (x : Fin n → Bool)
    (sub : BinBagTree G.gates.length) (m_root : Nat) (α : Fin G.gates.length → Bool) : Prop :=
  (∀ v ∈ sub.bag, maskGetBit v m_root sub.bag = α v) ∧
  ∀ q s, sub.subtreeAt q = some s → BagSat G x s.bag α

private def CtxSat {n : Nat} (G : BoolDAG n) (x : Fin n → Bool)
    (sub : BinBagTree G.gates.length) (hp : List Bool) (sh : BinBagTree G.gates.length)
    (m_top m_hole : Nat) (α : Fin G.gates.length → Bool) : Prop :=
  (∀ v ∈ sub.bag, maskGetBit v m_top sub.bag = α v) ∧
  (∀ v ∈ sh.bag, maskGetBit v m_hole sh.bag = α v) ∧
  ∀ q s, sub.subtreeAt q = some s → ¬ (hp <+: q) → BagSat G x s.bag α

private theorem glue_sub_ctx {n : Nat} (G : BoolDAG n) (x : Fin n → Bool)
    (sub : BinBagTree G.gates.length) (p : List Bool) (sp : BinBagTree G.gates.length)
    (m_top m_sp : Nat) (hne : p ≠ []) (hsp : sub.subtreeAt p = some sp)
    (hri : ∀ v : Fin G.gates.length, sub.LocalRI v)
    {α_up α_sp : Fin G.gates.length → Bool}
    (hCtx : CtxSat G x sub p sp m_top m_sp α_up)
    (hSub : SubSat G x sp m_sp α_sp) :
    SubSat G x sub m_top (fun v => if sp.hasVert v then α_sp v else α_up v) := by
  let α := fun v => if sp.hasVert v then α_sp v else α_up v
  have hagree_on_sp : ∀ v ∈ sp.bag, α_sp v = α_up v := fun v hv => by
    rw [← hSub.1 v hv, hCtx.2.1 v hv]
  have hagree_ext : ∀ q s, sub.subtreeAt q = some s → ¬ (p <+: q) →
      ∀ v ∈ s.bag, α v = α_up v := by
    intro q s hqs hnot v hv
    dsimp only [α]
    split_ifs with hspv
    · have hv_sp : v ∈ sp.bag :=
        localRI_hole_interface v sub p sp q s (hri v) hsp hqs hnot hv hspv
      exact hagree_on_sp v hv_sp
    · rfl
  refine ⟨fun v hv => ?_, fun q s hqs => ?_⟩
  · have hnot0 : ¬ (p <+: []) := fun ⟨t, ht⟩ => hne (List.append_eq_nil_iff.mp ht).1
    rw [hCtx.1 v hv]
    exact (hagree_ext [] sub (subtreeAt_nil sub) hnot0 v hv).symm
  · by_cases hpre : p <+: q
    · obtain ⟨q', rfl⟩ := hpre
      rw [subtreeAt_append, hsp] at hqs
      have hin : ∀ v ∈ s.bag, α v = α_sp v := fun v hv => by
        dsimp only [α]
        rw [ite_eq_left (hasVert_of_subtreeAt_mem v sp q' s hqs hv)]
      exact bagSat_congr G x s.bag α_sp α hin (hSub.2 q' s hqs)
    · exact bagSat_congr G x s.bag α_up α (hagree_ext q s hqs hpre) (hCtx.2.2 q s hqs hpre)

private theorem glue_ctx_node {n : Nat} (G : BoolDAG n) (x : Fin n → Bool)
    (sub : BinBagTree G.gates.length) (p_pre : List Bool) (sp : BinBagTree G.gates.length)
    (d : Bool) (p_suf : List Bool) (c_d sh : BinBagTree G.gates.length)
    (m_top m_pre : Nat)
    (hsp : sub.subtreeAt p_pre = some sp)
    (hcd : sp.subtreeAt [d] = some c_d)
    (hsh_suf : c_d.subtreeAt p_suf = some sh)
    (hri : ∀ v : Fin G.gates.length, sub.LocalRI v)
    {α_up α_in : Fin G.gates.length → Bool}
    (hUp : p_pre = [] ∨ CtxSat G x sub p_pre sp m_top m_pre α_up)
    (hm_top : p_pre = [] → m_pre = m_top)
    (hIn_top : ∀ v ∈ sp.bag, maskGetBit v m_pre sp.bag = α_in v)
    (_hIn_hole : ∀ v ∈ sh.bag, α_in v = α_in v)
    (hIn_bags : ∀ q' s, sp.subtreeAt q' = some s → ¬ ([d] ++ p_suf <+: q') → BagSat G x s.bag α_in)
    :
    let hp := p_pre ++ [d] ++ p_suf
    let α := if p_pre = [] then α_in else fun v => if sp.hasVert v then α_in v else α_up v
    (∀ v ∈ sub.bag, maskGetBit v m_top sub.bag = α v) ∧
    (∀ v ∈ sh.bag, α v = α_in v) ∧
    ∀ q s, sub.subtreeAt q = some s → ¬ (hp <+: q) → BagSat G x s.bag α := by
  intro hp α
  have hsh_in : sub.subtreeAt hp = some sh := by
    dsimp only [hp]
    rw [List.append_assoc, subtreeAt_append, hsp]
    dsimp only [Option.bind]
    rw [subtreeAt_append, hcd]
    exact hsh_suf
  by_cases hpn : p_pre = []
  · subst hpn
    have hsp_eq : sp = sub := by
      rw [subtreeAt_nil] at hsp; injection hsp with hs; exact hs.symm
    subst hsp_eq
    have hm_eq : m_pre = m_top := hm_top rfl
    subst hm_eq
    have hα_eq : α = α_in := by dsimp only [α]; simp
    have hhp_nil : hp = [d] ++ p_suf := by dsimp only [hp]; simp
    rw [hα_eq, hhp_nil]
    exact ⟨hIn_top, fun _ _ => rfl, hIn_bags⟩
  · have hCtx : CtxSat G x sub p_pre sp m_top m_pre α_up := hUp.resolve_left hpn
    have hα_def : α = fun v => if sp.hasVert v then α_in v else α_up v := ite_eq_right hpn
    have hagree_sp : ∀ v ∈ sp.bag, α_in v = α_up v := fun v hv => by
      rw [← hIn_top v hv, hCtx.2.1 v hv]
    have hagree_ext : ∀ q s, sub.subtreeAt q = some s → ¬ (p_pre <+: q) →
        ∀ v ∈ s.bag, α v = α_up v := by
      intro q s hqs hnot v hv
      rw [hα_def]
      dsimp only
      split_ifs with hspv
      · have hv_sp : v ∈ sp.bag :=
          localRI_hole_interface v sub p_pre sp q s (hri v) hsp hqs hnot hv hspv
        exact hagree_sp v hv_sp
      · rfl
    refine ⟨fun v hv => ?_, fun v hv => ?_, fun q s hqs hnot_hp => ?_⟩
    · have hnot0 : ¬ (p_pre <+: []) := fun ⟨t, ht⟩ => hpn (List.append_eq_nil_iff.mp ht).1
      rw [hCtx.1 v hv, hagree_ext [] sub (subtreeAt_nil sub) hnot0 v hv]
    · have hsh_q : sp.subtreeAt ([d] ++ p_suf) = some sh := by
        rw [subtreeAt_append, hcd]
        exact hsh_suf
      rw [hα_def]
      dsimp only
      rw [ite_eq_left (hasVert_of_subtreeAt_mem v sp ([d] ++ p_suf) sh hsh_q hv)]
    · by_cases hq_pre : p_pre <+: q
      · obtain ⟨q', rfl⟩ := hq_pre
        rw [subtreeAt_append, hsp] at hqs
        have hnot_suf : ¬ ([d] ++ p_suf <+: q') := by
          intro ⟨t, ht⟩
          exact hnot_hp ⟨t, by dsimp only [hp]; simpa [List.append_assoc] using ht⟩
        have hin : ∀ v ∈ s.bag, α v = α_in v := fun v hv => by
          rw [hα_def]; dsimp only
          rw [ite_eq_left (hasVert_of_subtreeAt_mem v sp q' s hqs hv)]
        exact bagSat_congr G x s.bag α_in α hin (hIn_bags q' s hqs hnot_suf)
      · exact bagSat_congr G x s.bag α_up α (hagree_ext q s hqs hq_pre)
          (hCtx.2.2 q s hqs hq_pre)

private def stepMidTerm {n : Nat} (G : BoolDAG n) (sp : BinBagTree G.gates.length)
    (d : Bool) (p_suf : List Bool) (W m_pre m_hole : Nat) : BoolFormula n :=
  match sp with
  | .leaf _ => .const false
  | .unary b c =>
      match d with
      | true => .const false
      | false =>
          if p_suf = [] then
            balAndList [bagCheckFormula G b m_pre, .const (compatBool b m_pre c.bag m_hole)]
          else
            if _ : holeWeight c p_suf < W then
              balAndList [bagCheckFormula G b m_pre,
                maskOr c.bag.length fun m_c =>
                  if compatBool b m_pre c.bag m_c then compile1 G c p_suf m_c m_hole
                  else .const false]
            else .const false
  | .binary b l r =>
      match d with
      | false =>
          if _ : r.size < W then
            let sibF := maskOr r.bag.length fun m_r =>
              if compatBool b m_pre r.bag m_r then compile0 G r m_r else .const false
            let lowF :=
              if p_suf = [] then .const (compatBool b m_pre l.bag m_hole)
              else if _ : holeWeight l p_suf < W then
                maskOr l.bag.length fun m_l =>
                  if compatBool b m_pre l.bag m_l then compile1 G l p_suf m_l m_hole
                  else .const false
              else .const false
            balAndList [bagCheckFormula G b m_pre, sibF, lowF]
          else .const false
      | true =>
          if _ : l.size < W then
            let sibF := maskOr l.bag.length fun m_l =>
              if compatBool b m_pre l.bag m_l then compile0 G l m_l else .const false
            let lowF :=
              if p_suf = [] then .const (compatBool b m_pre r.bag m_hole)
              else if _ : holeWeight r p_suf < W then
                maskOr r.bag.length fun m_r =>
                  if compatBool b m_pre r.bag m_r then compile1 G r p_suf m_r m_hole
                  else .const false
              else .const false
            balAndList [bagCheckFormula G b m_pre, sibF, lowF]
          else .const false

private theorem soundness01_combined {n : Nat} (G : BoolDAG n) (x : Fin n → Bool) :
    ∀ M : Nat,
      (∀ (sub : BinBagTree G.gates.length) (m_root : Nat),
        2 * sub.size ≤ M →
        (∀ q s, sub.subtreeAt q = some s → s.bag.Nodup) →
        (∀ v : Fin G.gates.length, sub.LocalRI v) →
        (compile0 G sub m_root).eval x = true →
        ∃ α : Fin G.gates.length → Bool, SubSat G x sub m_root α) ∧
      (∀ (sub : BinBagTree G.gates.length) (hp : List Bool) (sh : BinBagTree G.gates.length)
          (m_top m_hole : Nat),
        2 * holeWeight sub hp + 1 ≤ M →
        hp ≠ [] →
        sub.subtreeAt hp = some sh →
        (∀ q s, sub.subtreeAt q = some s → s.bag.Nodup) →
        (∀ v : Fin G.gates.length, sub.LocalRI v) →
        (compile1 G sub hp m_top m_hole).eval x = true →
        ∃ α : Fin G.gates.length → Bool, CtxSat G x sub hp sh m_top m_hole α) := by
  intro M
  induction M using Nat.strongRecOn with
  | ind M ih =>
      have helper_child :
          ∀ (sp : BinBagTree G.gates.length) (bound : Nat) (m_sp : Nat),
            2 * sp.size ≤ M →
            sp.size ≤ bound →
            (∀ q s, sp.subtreeAt q = some s → s.bag.Nodup) →
            (∀ v : Fin G.gates.length, sp.LocalRI v) →
            (∀ (c : BinBagTree G.gates.length) (mc : Nat),
              c.size < bound → c.size < sp.size →
              (∀ q s, c.subtreeAt q = some s → s.bag.Nodup) →
              (∀ v, c.LocalRI v) →
              (compile0 G c mc).eval x = true →
              ∃ α_c, SubSat G x c mc α_c) →
            (match sp with
            | .leaf b => bagCheckFormula G b m_sp
            | .unary b c =>
                if _ : c.size < bound then
                  balAndList [bagCheckFormula G b m_sp,
                    maskOr c.bag.length fun m_c =>
                      if compatBool b m_sp c.bag m_c then compile0 G c m_c else .const false]
                else .const false
            | .binary b l r =>
                if _ : l.size < bound then
                  if _ : r.size < bound then
                    balAndList [bagCheckFormula G b m_sp,
                      maskOr l.bag.length fun m_l =>
                        if compatBool b m_sp l.bag m_l then compile0 G l m_l else .const false,
                      maskOr r.bag.length fun m_r =>
                        if compatBool b m_sp r.bag m_r then compile0 G r m_r else .const false]
                  else .const false
                else .const false).eval x = true →
            ∃ α : Fin G.gates.length → Bool, SubSat G x sp m_sp α := by
        intro sp bound m_sp _ _ hnd_sp hri_sp hrec hev
        cases sp with
        | leaf b =>
            let α : Fin G.gates.length → Bool := fun v => maskGetBit v m_sp b
            have hbc : BagSat G x b α :=
              (bagCheckFormula_eval_iff G b (hnd_sp [] (.leaf b) rfl) m_sp x α
                (fun _ _ => rfl)).mp hev
            refine ⟨α, fun _ _ => rfl, fun q s hqs => ?_⟩
            cases q with
            | nil => injection hqs with hs; subst hs; exact hbc
            | cons _ _ => simp [BinBagTree.subtreeAt] at hqs
        | unary b c =>
            dsimp only at hev
            split_ifs at hev with hclt
            · rw [balAndList_eval] at hev
              simp only [List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true] at hev
              obtain ⟨hbc, hmc⟩ := hev
              obtain ⟨m_c, _, hc_ev⟩ := (maskOr_eval_iff c.bag.length _ x).mp hmc
              split_ifs at hc_ev with hcomp
              · have hc_nd : ∀ q s, c.subtreeAt q = some s → s.bag.Nodup :=
                  fun q s hqs => hnd_sp (false :: q) s hqs
                have hc_ri : ∀ v, c.LocalRI v := fun v => (hri_sp v).1
                have hc_sz : c.size < (BinBagTree.unary b c).size := by
                  dsimp [BinBagTree.size]; omega
                obtain ⟨α_c, hSub_c⟩ := hrec c m_c hclt hc_sz hc_nd hc_ri hc_ev
                let α := fun v => if c.hasVert v then α_c v else maskGetBit v m_sp b
                have hcompat : ∀ v ∈ b, α v = maskGetBit v m_sp b := by
                  intro v hv; dsimp only [α]
                  split_ifs with hcv
                  · have hv_c : v ∈ c.bag := (hri_sp v).2 hv hcv
                    rw [← hSub_c.1 v hv_c]
                    exact (compatBool_eq_of_mem hcomp hv hv_c).symm
                  · rfl
                have hbc_sat := (bagCheckFormula_eval_iff G b
                  (hnd_sp [] (.unary b c) rfl) m_sp x α
                  (fun v hv => (hcompat v hv).symm)).mp hbc
                refine ⟨α, fun v hv => (hcompat v hv).symm, fun q s hqs => ?_⟩
                cases q with
                | nil => injection hqs with hs; subst hs; exact hbc_sat
                | cons d q' =>
                    cases d with
                    | false =>
                        have hin : ∀ v ∈ s.bag, α v = α_c v := fun v hv => by
                          dsimp only [α]
                          rw [ite_eq_left (hasVert_of_subtreeAt_mem v c q' s hqs hv)]
                        exact bagSat_congr G x s.bag α_c α hin (hSub_c.2 q' s hqs)
                    | true => simp [BinBagTree.subtreeAt] at hqs
              · simp [BoolFormula.eval] at hc_ev
            · simp [BoolFormula.eval] at hev
        | binary b l r =>
            dsimp only at hev
            split_ifs at hev with hllt hrlt
            · rw [balAndList_eval] at hev
              simp only [List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true] at hev
              obtain ⟨hbc, hml, hmr⟩ := hev
              obtain ⟨m_l, _, hl_ev⟩ := (maskOr_eval_iff l.bag.length _ x).mp hml
              obtain ⟨m_r, _, hr_ev⟩ := (maskOr_eval_iff r.bag.length _ x).mp hmr
              split_ifs at hl_ev with hcomp_l
              · split_ifs at hr_ev with hcomp_r
                · have hl_nd : ∀ q s, l.subtreeAt q = some s → s.bag.Nodup :=
                    fun q s hqs => hnd_sp (false :: q) s hqs
                  have hr_nd : ∀ q s, r.subtreeAt q = some s → s.bag.Nodup :=
                    fun q s hqs => hnd_sp (true :: q) s hqs
                  have hl_ri : ∀ v, l.LocalRI v := fun v => (hri_sp v).1
                  have hr_ri : ∀ v, r.LocalRI v := fun v => (hri_sp v).2.1
                  have hl_sz : l.size < (BinBagTree.binary b l r).size := by
                    dsimp [BinBagTree.size]; omega
                  have hr_sz : r.size < (BinBagTree.binary b l r).size := by
                    dsimp [BinBagTree.size]; omega
                  obtain ⟨α_l, hSub_l⟩ := hrec l m_l hllt hl_sz hl_nd hl_ri hl_ev
                  obtain ⟨α_r, hSub_r⟩ := hrec r m_r hrlt hr_sz hr_nd hr_ri hr_ev
                  let α := fun v =>
                    if l.hasVert v then α_l v else if r.hasVert v then α_r v else maskGetBit v m_sp b
                  have hcompat_b : ∀ v ∈ b, α v = maskGetBit v m_sp b := by
                    intro v hv; dsimp only [α]
                    split_ifs with hlv hrv
                    · have hvl := (hri_sp v).2.2.1 hv hlv
                      rw [← hSub_l.1 v hvl]; exact (compatBool_eq_of_mem hcomp_l hv hvl).symm
                    · have hvr := (hri_sp v).2.2.2.1 hv hrv
                      rw [← hSub_r.1 v hvr]; exact (compatBool_eq_of_mem hcomp_r hv hvr).symm
                    · rfl
                  have hbc_sat := (bagCheckFormula_eval_iff G b
                    (hnd_sp [] (.binary b l r) rfl) m_sp x α
                    (fun v hv => (hcompat_b v hv).symm)).mp hbc
                  refine ⟨α, fun v hv => (hcompat_b v hv).symm, fun q s hqs => ?_⟩
                  cases q with
                  | nil => injection hqs with hs; subst hs; exact hbc_sat
                  | cons d q' =>
                      cases d with
                      | false =>
                          have hin : ∀ v ∈ s.bag, α v = α_l v := fun v hv => by
                            dsimp only [α]
                            rw [ite_eq_left (hasVert_of_subtreeAt_mem v l q' s hqs hv)]
                          exact bagSat_congr G x s.bag α_l α hin (hSub_l.2 q' s hqs)
                      | true =>
                          have hin : ∀ v ∈ s.bag, α v = α_r v := fun v hv => by
                            have hrv : r.hasVert v = true :=
                              hasVert_of_subtreeAt_mem v r q' s hqs hv
                            dsimp only [α]
                            split_ifs with hlv
                            · have hvb : v ∈ b := (hri_sp v).2.2.2.2 hlv hrv
                              have hvl : v ∈ l.bag := (hri_sp v).2.2.1 hvb hlv
                              have hvr : v ∈ r.bag := (hri_sp v).2.2.2.1 hvb hrv
                              rw [← hSub_l.1 v hvl, ← hSub_r.1 v hvr,
                                ← compatBool_eq_of_mem hcomp_l hvb hvl,
                                ← compatBool_eq_of_mem hcomp_r hvb hvr]
                            · rfl
                          exact bagSat_congr G x s.bag α_r α hin (hSub_r.2 q' s hqs)
                · simp [BoolFormula.eval] at hr_ev
              · simp [BoolFormula.eval] at hl_ev
            · simp [BoolFormula.eval] at hev
            · simp [BoolFormula.eval] at hev
      refine ⟨?_, ?_⟩
      · intro sub m_root hM hnd hri hev
        by_cases hsz : sub.size ≤ 1
        · rw [compile0, ite_eq_left hsz] at hev
          let α : Fin G.gates.length → Bool := fun v => maskGetBit v m_root sub.bag
          have hbc := (bagCheckFormula_eval_iff G sub.bag
            (hnd [] sub (subtreeAt_nil sub)) m_root x α (fun _ _ => rfl)).mp hev
          refine ⟨α, fun _ _ => rfl, fun q s hqs => ?_⟩
          cases sub with
          | leaf b =>
              cases q with
              | nil => injection hqs with hs; subst hs; exact hbc
              | cons _ _ => simp [BinBagTree.subtreeAt] at hqs
          | unary _ c =>
              dsimp [BinBagTree.size] at hsz; have := c.one_le_size; omega
          | binary _ l r =>
              dsimp [BinBagTree.size] at hsz
              have := l.one_le_size; have := r.one_le_size; omega
        · rw [compile0, ite_eq_right hsz] at hev
          have hhalf_lt : sub.size / 2 < sub.size := by omega
          let p := findDeepestGT sub (sub.size / 2)
          obtain ⟨sp, hsp_sub, _, _, _⟩ := findDeepestGT_spec sub (sub.size / 2) hhalf_lt
          dsimp only at hev
          rw [hsp_sub] at hev
          dsimp only at hev
          have hsp_nd : ∀ q s, sp.subtreeAt q = some s → s.bag.Nodup := by
            intro q s hqs; apply hnd (p ++ q) s; rw [subtreeAt_append, hsp_sub]; exact hqs
          have hsp_ri : ∀ v, sp.LocalRI v := fun v => subtreeAt_localRI v sub p sp (hri v) hsp_sub
          have hsp_sz : sp.size ≤ sub.size := (subtreeAt_size_le sub p sp hsp_sub).1
          have hrec_child : ∀ (c : BinBagTree G.gates.length) (mc : Nat),
              c.size < sub.size → c.size < sp.size →
              (∀ q s, c.subtreeAt q = some s → s.bag.Nodup) →
              (∀ v, c.LocalRI v) →
              (compile0 G c mc).eval x = true →
              ∃ α_c, SubSat G x c mc α_c := fun c mc hc_lt _ hc_nd hc_ri hc_ev =>
            (ih (2 * c.size) (by omega)).1 c mc le_rfl hc_nd hc_ri hc_ev
          by_cases hnil : p = []
          · rw [ite_eq_left hnil] at hev
            have hsp_eq : sp = sub := by
              dsimp only [p] at hnil
              rw [hnil, subtreeAt_nil] at hsp_sub; injection hsp_sub with hs; exact hs.symm
            subst hsp_eq
            exact helper_child sp sp.size m_root hM le_rfl hnd hri hrec_child hev
          · rw [ite_eq_right hnil] at hev
            split_ifs at hev with hw_lt
            · obtain ⟨m_sp, _, hmp_ev⟩ := (maskOr_eval_iff sp.bag.length _ x).mp hev
              rw [balAndList_eval] at hmp_ev
              simp only [List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true] at hmp_ev
              obtain ⟨hctx_ev, hch_ev⟩ := hmp_ev
              have hw_p : holeWeight sub p < sub.size := by dsimp only [p]; omega
              obtain ⟨α_up, hCtx⟩ :=
                (ih (2 * holeWeight sub p + 1) (by dsimp only [p]; omega)).2
                  sub p sp m_root m_sp le_rfl hnil hsp_sub hnd hri hctx_ev
              obtain ⟨α_sp, hSub⟩ :=
                helper_child sp sub.size m_sp (by omega) hsp_sz hsp_nd hsp_ri hrec_child hch_ev
              exact ⟨_, glue_sub_ctx G x sub p sp m_root m_sp hnil hsp_sub hri hCtx hSub⟩
            · simp [BoolFormula.eval] at hev
      · intro sub hp sh m_top m_hole hM hne hsub hnd hri hev
        rw [compile1, ite_eq_right hne, hsub] at hev
        dsimp only at hev
        have hw_eq : holeWeight sub hp = sub.size - sh.size := holeWeight_eq_sub hsub
        have hsh_lt : sh.size < sub.size := (subtreeAt_size_le sub hp sh hsub).2 hne
        let W := holeWeight sub hp
        have hj_spec := findPathSplitAux_spec sub hp sh 0 (W / 2)
          hne hsub (Nat.zero_le _) (by dsimp only [W]; omega)
        obtain ⟨hj_lt0, sp, c_d, hsp0, hcd0, hsh_suf0, _, _, _⟩ := hj_spec
        let j := pathSplitIdx sub hp
        let p_pre := hp.take j
        let d := hp.getD j false
        let p_suf := hp.drop (j + 1)
        have hj_lt : j < hp.length := hj_lt0
        have hsp_idx : sub.subtreeAt (hp.take (pathSplitIdx sub hp)) = some sp := hsp0
        have hsp : sub.subtreeAt p_pre = some sp := hsp0
        have hsh_suf : c_d.subtreeAt p_suf = some sh := hsh_suf0
        rw [hsp_idx] at hev
        dsimp only at hev
        have hsp_nd : ∀ q s, sp.subtreeAt q = some s → s.bag.Nodup := by
          intro q s hqs; apply hnd (p_pre ++ q) s; rw [subtreeAt_append, hsp]; exact hqs
        have hsp_ri : ∀ v, sp.LocalRI v := fun v => subtreeAt_localRI v sub p_pre sp (hri v) hsp
        have hsp_sz : sp.size ≤ sub.size := (subtreeAt_size_le sub p_pre sp hsp).1
        have hstep_sound : ∀ (m_pre : Nat),
            (stepMidTerm G sp d p_suf W m_pre m_hole).eval x = true →
            ∃ α_in : Fin G.gates.length → Bool,
              (∀ v ∈ sp.bag, maskGetBit v m_pre sp.bag = α_in v) ∧
              (∀ v ∈ sh.bag, maskGetBit v m_hole sh.bag = α_in v) ∧
              ∀ q' s, sp.subtreeAt q' = some s → ¬ ([d] ++ p_suf <+: q') → BagSat G x s.bag α_in := by
          intro m_pre hsev
          dsimp only [stepMidTerm] at hsev
          cases sp with
          | leaf _ => exfalso; simp [BoolFormula.eval] at hsev
          | unary b c =>
              dsimp only at hsev
              by_cases hd : d = false
              · rw [hd] at hsev ⊢
                dsimp only at hsev
                have hcd : (BinBagTree.unary b c).subtreeAt [false] = some c_d := by
                  have hc' : (BinBagTree.unary b c).subtreeAt [d] = some c_d := hcd0
                  rwa [hd] at hc'
                have hcd_eq : c_d = c := by
                  dsimp only [BinBagTree.subtreeAt] at hcd
                  rw [subtreeAt_nil] at hcd
                  exact (Option.some.inj hcd).symm
                have hc_nd : ∀ q s, c.subtreeAt q = some s → s.bag.Nodup :=
                  fun q s hqs => hsp_nd (false :: q) s hqs
                have hc_ri : ∀ v, c.LocalRI v := fun v => (hsp_ri v).1
                by_cases hps_nil : p_suf = []
                · rw [ite_eq_left hps_nil, balAndList_eval] at hsev
                  simp only [List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true,
                    BoolFormula.eval] at hsev
                  have hc_sh : c = sh := by
                    rw [hps_nil, subtreeAt_nil] at hsh_suf
                    injection hsh_suf with hs; rw [← hcd_eq, hs]
                  subst hc_sh
                  let α_in := fun v => if c.hasVert v then maskGetBit v m_hole c.bag
                    else maskGetBit v m_pre b
                  have hagree_b : ∀ v ∈ b, α_in v = maskGetBit v m_pre b := by
                    intro v hv; dsimp only [α_in]
                    split_ifs with hcv
                    · have hvc := (hsp_ri v).2 hv hcv
                      exact (compatBool_eq_of_mem hsev.2 hv hvc).symm
                    · rfl
                  have hagree_c : ∀ v ∈ c.bag, α_in v = maskGetBit v m_hole c.bag := by
                    intro v hv; dsimp only [α_in]
                    rw [ite_eq_left (hasVert_of_subtreeAt_mem v c [] c (subtreeAt_nil c) hv)]
                  have hbc_sat := (bagCheckFormula_eval_iff G b
                    (hsp_nd [] (.unary b c) rfl) m_pre x α_in
                    (fun v hv => (hagree_b v hv).symm)).mp hsev.1
                  refine ⟨α_in, fun v hv => (hagree_b v hv).symm,
                    fun v hv => (hagree_c v hv).symm, fun q' s hqs hnot => ?_⟩
                  cases q' with
                  | nil => injection hqs with hs; subst hs; exact hbc_sat
                  | cons d' q'' =>
                      cases d' with
                      | false =>
                          exfalso; apply hnot
                          rw [hps_nil, List.append_nil]
                          exact ⟨q'', rfl⟩
                      | true => simp [BinBagTree.subtreeAt] at hqs
                · rw [ite_eq_right hps_nil] at hsev
                  split_ifs at hsev with hwc_lt
                  · rw [balAndList_eval] at hsev
                    simp only [List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true] at hsev
                    obtain ⟨hbc, hmc⟩ := hsev
                    obtain ⟨m_c, _, hc_ev⟩ := (maskOr_eval_iff c.bag.length _ x).mp hmc
                    split_ifs at hc_ev with hcomp_c
                    · obtain ⟨α_c, hCtx_c⟩ :=
                        (ih (2 * holeWeight c p_suf + 1) (by omega)).2
                          c p_suf sh m_c m_hole le_rfl hps_nil (hcd_eq ▸ hsh_suf) hc_nd hc_ri hc_ev
                      let α_in := fun v => if c.hasVert v then α_c v else maskGetBit v m_pre b
                      have hagree_b : ∀ v ∈ b, α_in v = maskGetBit v m_pre b := by
                        intro v hv; dsimp only [α_in]
                        split_ifs with hcv
                        · have hvc := (hsp_ri v).2 hv hcv
                          rw [← hCtx_c.1 v hvc]
                          exact (compatBool_eq_of_mem hcomp_c hv hvc).symm
                        · rfl
                      have hagree_sh : ∀ v ∈ sh.bag, α_in v = maskGetBit v m_hole sh.bag := by
                        intro v hv; dsimp only [α_in]
                        rw [ite_eq_left (hasVert_of_subtreeAt_mem v c p_suf sh (hcd_eq ▸ hsh_suf) hv)]
                        exact (hCtx_c.2.1 v hv).symm
                      have hbc_sat := (bagCheckFormula_eval_iff G b
                        (hsp_nd [] (.unary b c) rfl) m_pre x α_in
                        (fun v hv => (hagree_b v hv).symm)).mp hbc
                      refine ⟨α_in, fun v hv => (hagree_b v hv).symm,
                        fun v hv => (hagree_sh v hv).symm, fun q' s hqs hnot => ?_⟩
                      cases q' with
                      | nil => injection hqs with hs; subst hs; exact hbc_sat
                      | cons d' q'' =>
                          cases d' with
                          | false =>
                              have hnot_suf : ¬ (p_suf <+: q'') := fun ⟨t, ht⟩ =>
                                hnot ⟨t, by simp [ht]⟩
                              have hin : ∀ v ∈ s.bag, α_in v = α_c v := fun v hv => by
                                dsimp only [α_in]
                                rw [ite_eq_left (hasVert_of_subtreeAt_mem v c q'' s hqs hv)]
                              exact bagSat_congr G x s.bag α_c α_in hin
                                (hCtx_c.2.2 q'' s hqs hnot_suf)
                          | true => simp [BinBagTree.subtreeAt] at hqs
                    · simp [BoolFormula.eval] at hc_ev
                  · simp [BoolFormula.eval] at hsev
              · exfalso
                have hdt : d = true := Bool.eq_true_of_ne_false hd
                rw [hdt] at hsev
                simp [BoolFormula.eval] at hsev
          | binary b l r =>
              have hl_nd : ∀ q s, l.subtreeAt q = some s → s.bag.Nodup :=
                fun q s hqs => hsp_nd (false :: q) s hqs
              have hr_nd : ∀ q s, r.subtreeAt q = some s → s.bag.Nodup :=
                fun q s hqs => hsp_nd (true :: q) s hqs
              have hl_ri : ∀ v, l.LocalRI v := fun v => (hsp_ri v).1
              have hr_ri : ∀ v, r.LocalRI v := fun v => (hsp_ri v).2.1
              dsimp only at hsev
              by_cases hd : d = false
              · rw [hd] at hsev ⊢
                dsimp only at hsev
                have hcd : (BinBagTree.binary b l r).subtreeAt [false] = some c_d := by
                  have hc' : (BinBagTree.binary b l r).subtreeAt [d] = some c_d := hcd0
                  rwa [hd] at hc'
                have hcd_eq : c_d = l := by
                  dsimp only [BinBagTree.subtreeAt] at hcd
                  rw [subtreeAt_nil] at hcd
                  exact (Option.some.inj hcd).symm
                by_cases hr_lt : r.size < W
                · rw [dite_eq_left hr_lt, balAndList_eval] at hsev
                  simp only [List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true] at hsev
                  obtain ⟨hbc, hmr, hlow⟩ := hsev
                  obtain ⟨m_r, _, hr_ev⟩ := (maskOr_eval_iff r.bag.length _ x).mp hmr
                  by_cases hcomp_r : compatBool b m_pre r.bag m_r = true
                  · rw [ite_eq_left hcomp_r] at hr_ev
                    obtain ⟨α_r, hSub_r⟩ :=
                      (ih (2 * r.size) (by omega)).1 r m_r le_rfl hr_nd hr_ri hr_ev
                    by_cases hps_nil : p_suf = []
                    · rw [ite_eq_left hps_nil] at hlow
                      dsimp only [BoolFormula.eval] at hlow
                      have hl_sh : l = sh := by
                        rw [hps_nil, subtreeAt_nil] at hsh_suf
                        injection hsh_suf with hs; rw [← hcd_eq, hs]
                      subst hl_sh
                      let α_in := fun v => if l.hasVert v then maskGetBit v m_hole l.bag
                        else if r.hasVert v then α_r v else maskGetBit v m_pre b
                      have hagree_b : ∀ v ∈ b, α_in v = maskGetBit v m_pre b := by
                        intro v hv; dsimp only [α_in]
                        split_ifs with hlv hrv
                        · have hvl := (hsp_ri v).2.2.1 hv hlv
                          exact (compatBool_eq_of_mem hlow hv hvl).symm
                        · have hvr := (hsp_ri v).2.2.2.1 hv hrv
                          rw [← hSub_r.1 v hvr]; exact (compatBool_eq_of_mem hcomp_r hv hvr).symm
                        · rfl
                      have hagree_l : ∀ v ∈ l.bag, α_in v = maskGetBit v m_hole l.bag := by
                        intro v hv; dsimp only [α_in]
                        rw [ite_eq_left (hasVert_of_subtreeAt_mem v l [] l (subtreeAt_nil l) hv)]
                      have hbc_sat := (bagCheckFormula_eval_iff G b
                        (hsp_nd [] (.binary b l r) rfl) m_pre x α_in
                        (fun v hv => (hagree_b v hv).symm)).mp hbc
                      refine ⟨α_in, fun v hv => (hagree_b v hv).symm,
                        fun v hv => (hagree_l v hv).symm, fun q' s hqs hnot => ?_⟩
                      cases q' with
                      | nil => injection hqs with hs; subst hs; exact hbc_sat
                      | cons d' q'' =>
                          cases d' with
                          | false =>
                              exfalso; apply hnot
                              rw [hps_nil, List.append_nil]; exact ⟨q'', rfl⟩
                          | true =>
                              have hin : ∀ v ∈ s.bag, α_in v = α_r v := fun v hv => by
                                have hrv : r.hasVert v = true :=
                                  hasVert_of_subtreeAt_mem v r q'' s hqs hv
                                dsimp only [α_in]
                                split_ifs with hlv
                                · have hvb : v ∈ b := (hsp_ri v).2.2.2.2 hlv hrv
                                  have hvl : v ∈ l.bag := (hsp_ri v).2.2.1 hvb hlv
                                  have hvr : v ∈ r.bag := (hsp_ri v).2.2.2.1 hvb hrv
                                  rw [← hSub_r.1 v hvr, ← compatBool_eq_of_mem hlow hvb hvl,
                                    ← compatBool_eq_of_mem hcomp_r hvb hvr]
                                · rfl
                              exact bagSat_congr G x s.bag α_r α_in hin (hSub_r.2 q'' s hqs)
                    · rw [ite_eq_right hps_nil] at hlow
                      by_cases hwl_lt : holeWeight l p_suf < W
                      · rw [dite_eq_left hwl_lt] at hlow
                        obtain ⟨m_l, _, hl_ev⟩ := (maskOr_eval_iff l.bag.length _ x).mp hlow
                        by_cases hcomp_l : compatBool b m_pre l.bag m_l = true
                        · rw [ite_eq_left hcomp_l] at hl_ev
                          obtain ⟨α_l, hCtx_l⟩ :=
                            (ih (2 * holeWeight l p_suf + 1) (by omega)).2
                              l p_suf sh m_l m_hole le_rfl hps_nil (hcd_eq ▸ hsh_suf)
                              hl_nd hl_ri hl_ev
                          let α_in := fun v => if l.hasVert v then α_l v
                            else if r.hasVert v then α_r v else maskGetBit v m_pre b
                          have hagree_b : ∀ v ∈ b, α_in v = maskGetBit v m_pre b := by
                            intro v hv; dsimp only [α_in]
                            split_ifs with hlv hrv
                            · have hvl := (hsp_ri v).2.2.1 hv hlv
                              rw [← hCtx_l.1 v hvl]; exact (compatBool_eq_of_mem hcomp_l hv hvl).symm
                            · have hvr := (hsp_ri v).2.2.2.1 hv hrv
                              rw [← hSub_r.1 v hvr]; exact (compatBool_eq_of_mem hcomp_r hv hvr).symm
                            · rfl
                          have hagree_sh : ∀ v ∈ sh.bag, α_in v = maskGetBit v m_hole sh.bag := by
                            intro v hv; dsimp only [α_in]
                            rw [ite_eq_left (hasVert_of_subtreeAt_mem v l p_suf sh
                              (hcd_eq ▸ hsh_suf) hv)]
                            exact (hCtx_l.2.1 v hv).symm
                          have hbc_sat := (bagCheckFormula_eval_iff G b
                            (hsp_nd [] (.binary b l r) rfl) m_pre x α_in
                            (fun v hv => (hagree_b v hv).symm)).mp hbc
                          refine ⟨α_in, fun v hv => (hagree_b v hv).symm,
                            fun v hv => (hagree_sh v hv).symm, fun q' s hqs hnot => ?_⟩
                          cases q' with
                          | nil => injection hqs with hs; subst hs; exact hbc_sat
                          | cons d' q'' =>
                              cases d' with
                              | false =>
                                  have hnot_suf : ¬ (p_suf <+: q'') := fun ⟨t, ht⟩ =>
                                    hnot ⟨t, by simp [ht]⟩
                                  have hin : ∀ v ∈ s.bag, α_in v = α_l v := fun v hv => by
                                    dsimp only [α_in]
                                    rw [ite_eq_left (hasVert_of_subtreeAt_mem v l q'' s hqs hv)]
                                  exact bagSat_congr G x s.bag α_l α_in hin
                                    (hCtx_l.2.2 q'' s hqs hnot_suf)
                              | true =>
                                  have hin : ∀ v ∈ s.bag, α_in v = α_r v := fun v hv => by
                                    have hrv : r.hasVert v = true :=
                                      hasVert_of_subtreeAt_mem v r q'' s hqs hv
                                    dsimp only [α_in]
                                    split_ifs with hlv
                                    · have hvb : v ∈ b := (hsp_ri v).2.2.2.2 hlv hrv
                                      have hvl : v ∈ l.bag := (hsp_ri v).2.2.1 hvb hlv
                                      have hvr : v ∈ r.bag := (hsp_ri v).2.2.2.1 hvb hrv
                                      rw [← hCtx_l.1 v hvl, ← hSub_r.1 v hvr,
                                        ← compatBool_eq_of_mem hcomp_l hvb hvl,
                                        ← compatBool_eq_of_mem hcomp_r hvb hvr]
                                    · rfl
                                  exact bagSat_congr G x s.bag α_r α_in hin (hSub_r.2 q'' s hqs)
                        · rw [ite_eq_right hcomp_l] at hl_ev
                          dsimp only [BoolFormula.eval] at hl_ev
                          exact absurd hl_ev Bool.false_ne_true
                      · rw [dite_eq_right hwl_lt] at hlow
                        dsimp only [BoolFormula.eval] at hlow
                        exact absurd hlow Bool.false_ne_true
                  · rw [ite_eq_right hcomp_r] at hr_ev
                    dsimp only [BoolFormula.eval] at hr_ev
                    exact absurd hr_ev Bool.false_ne_true
                · rw [dite_eq_right hr_lt] at hsev
                  dsimp only [BoolFormula.eval] at hsev
                  exact absurd hsev Bool.false_ne_true
              · have hdt : d = true := Bool.eq_true_of_ne_false hd
                rw [hdt] at hsev ⊢
                dsimp only at hsev
                have hcd : (BinBagTree.binary b l r).subtreeAt [true] = some c_d := by
                  have hc' : (BinBagTree.binary b l r).subtreeAt [d] = some c_d := hcd0
                  rwa [hdt] at hc'
                have hcd_eq : c_d = r := by
                  dsimp only [BinBagTree.subtreeAt] at hcd
                  rw [subtreeAt_nil] at hcd
                  exact (Option.some.inj hcd).symm
                by_cases hl_lt : l.size < W
                · rw [dite_eq_left hl_lt, balAndList_eval] at hsev
                  simp only [List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true] at hsev
                  obtain ⟨hbc, hml, hlow⟩ := hsev
                  obtain ⟨m_l, _, hl_ev⟩ := (maskOr_eval_iff l.bag.length _ x).mp hml
                  by_cases hcomp_l : compatBool b m_pre l.bag m_l = true
                  · rw [ite_eq_left hcomp_l] at hl_ev
                    obtain ⟨α_l, hSub_l⟩ :=
                      (ih (2 * l.size) (by omega)).1 l m_l le_rfl hl_nd hl_ri hl_ev
                    by_cases hps_nil : p_suf = []
                    · rw [ite_eq_left hps_nil] at hlow
                      dsimp only [BoolFormula.eval] at hlow
                      have hr_sh : r = sh := by
                        rw [hps_nil, subtreeAt_nil] at hsh_suf
                        injection hsh_suf with hs; rw [← hcd_eq, hs]
                      subst hr_sh
                      let α_in := fun v => if r.hasVert v then maskGetBit v m_hole r.bag
                        else if l.hasVert v then α_l v else maskGetBit v m_pre b
                      have hagree_b : ∀ v ∈ b, α_in v = maskGetBit v m_pre b := by
                        intro v hv; dsimp only [α_in]
                        split_ifs with hrv hlv
                        · have hvr := (hsp_ri v).2.2.2.1 hv hrv
                          exact (compatBool_eq_of_mem hlow hv hvr).symm
                        · have hvl := (hsp_ri v).2.2.1 hv hlv
                          rw [← hSub_l.1 v hvl]; exact (compatBool_eq_of_mem hcomp_l hv hvl).symm
                        · rfl
                      have hagree_r : ∀ v ∈ r.bag, α_in v = maskGetBit v m_hole r.bag := by
                        intro v hv; dsimp only [α_in]
                        rw [ite_eq_left (hasVert_of_subtreeAt_mem v r [] r (subtreeAt_nil r) hv)]
                      have hbc_sat := (bagCheckFormula_eval_iff G b
                        (hsp_nd [] (.binary b l r) rfl) m_pre x α_in
                        (fun v hv => (hagree_b v hv).symm)).mp hbc
                      refine ⟨α_in, fun v hv => (hagree_b v hv).symm,
                        fun v hv => (hagree_r v hv).symm, fun q' s hqs hnot => ?_⟩
                      cases q' with
                      | nil => injection hqs with hs; subst hs; exact hbc_sat
                      | cons d' q'' =>
                          cases d' with
                          | true =>
                              exfalso; apply hnot
                              rw [hps_nil, List.append_nil]; exact ⟨q'', rfl⟩
                          | false =>
                              have hin : ∀ v ∈ s.bag, α_in v = α_l v := fun v hv => by
                                have hlv : l.hasVert v = true :=
                                  hasVert_of_subtreeAt_mem v l q'' s hqs hv
                                dsimp only [α_in]
                                split_ifs with hrv
                                · have hvb : v ∈ b := (hsp_ri v).2.2.2.2 hlv hrv
                                  have hvl : v ∈ l.bag := (hsp_ri v).2.2.1 hvb hlv
                                  have hvr : v ∈ r.bag := (hsp_ri v).2.2.2.1 hvb hrv
                                  rw [← hSub_l.1 v hvl, ← compatBool_eq_of_mem hlow hvb hvr,
                                    ← compatBool_eq_of_mem hcomp_l hvb hvl]
                                · rfl
                              exact bagSat_congr G x s.bag α_l α_in hin (hSub_l.2 q'' s hqs)
                    · rw [ite_eq_right hps_nil] at hlow
                      by_cases hwr_lt : holeWeight r p_suf < W
                      · rw [dite_eq_left hwr_lt] at hlow
                        obtain ⟨m_r, _, hr_ev⟩ := (maskOr_eval_iff r.bag.length _ x).mp hlow
                        by_cases hcomp_r : compatBool b m_pre r.bag m_r = true
                        · rw [ite_eq_left hcomp_r] at hr_ev
                          obtain ⟨α_r, hCtx_r⟩ :=
                            (ih (2 * holeWeight r p_suf + 1) (by omega)).2
                              r p_suf sh m_r m_hole le_rfl hps_nil (hcd_eq ▸ hsh_suf)
                              hr_nd hr_ri hr_ev
                          let α_in := fun v => if r.hasVert v then α_r v
                            else if l.hasVert v then α_l v else maskGetBit v m_pre b
                          have hagree_b : ∀ v ∈ b, α_in v = maskGetBit v m_pre b := by
                            intro v hv; dsimp only [α_in]
                            split_ifs with hrv hlv
                            · have hvr := (hsp_ri v).2.2.2.1 hv hrv
                              rw [← hCtx_r.1 v hvr]; exact (compatBool_eq_of_mem hcomp_r hv hvr).symm
                            · have hvl := (hsp_ri v).2.2.1 hv hlv
                              rw [← hSub_l.1 v hvl]; exact (compatBool_eq_of_mem hcomp_l hv hvl).symm
                            · rfl
                          have hagree_sh : ∀ v ∈ sh.bag, α_in v = maskGetBit v m_hole sh.bag := by
                            intro v hv; dsimp only [α_in]
                            rw [ite_eq_left (hasVert_of_subtreeAt_mem v r p_suf sh
                              (hcd_eq ▸ hsh_suf) hv)]
                            exact (hCtx_r.2.1 v hv).symm
                          have hbc_sat := (bagCheckFormula_eval_iff G b
                            (hsp_nd [] (.binary b l r) rfl) m_pre x α_in
                            (fun v hv => (hagree_b v hv).symm)).mp hbc
                          refine ⟨α_in, fun v hv => (hagree_b v hv).symm,
                            fun v hv => (hagree_sh v hv).symm, fun q' s hqs hnot => ?_⟩
                          cases q' with
                          | nil => injection hqs with hs; subst hs; exact hbc_sat
                          | cons d' q'' =>
                              cases d' with
                              | true =>
                                  have hnot_suf : ¬ (p_suf <+: q'') := fun ⟨t, ht⟩ =>
                                    hnot ⟨t, by simp [ht]⟩
                                  have hin : ∀ v ∈ s.bag, α_in v = α_r v := fun v hv => by
                                    dsimp only [α_in]
                                    rw [ite_eq_left (hasVert_of_subtreeAt_mem v r q'' s hqs hv)]
                                  exact bagSat_congr G x s.bag α_r α_in hin
                                    (hCtx_r.2.2 q'' s hqs hnot_suf)
                              | false =>
                                  have hin : ∀ v ∈ s.bag, α_in v = α_l v := fun v hv => by
                                    have hlv : l.hasVert v = true :=
                                      hasVert_of_subtreeAt_mem v l q'' s hqs hv
                                    dsimp only [α_in]
                                    split_ifs with hrv
                                    · have hvb : v ∈ b := (hsp_ri v).2.2.2.2 hlv hrv
                                      have hvl : v ∈ l.bag := (hsp_ri v).2.2.1 hvb hlv
                                      have hvr : v ∈ r.bag := (hsp_ri v).2.2.2.1 hvb hrv
                                      rw [← hCtx_r.1 v hvr, ← hSub_l.1 v hvl,
                                        ← compatBool_eq_of_mem hcomp_r hvb hvr,
                                        ← compatBool_eq_of_mem hcomp_l hvb hvl]
                                    · rfl
                                  exact bagSat_congr G x s.bag α_l α_in hin (hSub_l.2 q'' s hqs)
                        · rw [ite_eq_right hcomp_r] at hr_ev
                          dsimp only [BoolFormula.eval] at hr_ev
                          exact absurd hr_ev Bool.false_ne_true
                      · rw [dite_eq_right hwr_lt] at hlow
                        dsimp only [BoolFormula.eval] at hlow
                        exact absurd hlow Bool.false_ne_true
                  · rw [ite_eq_right hcomp_l] at hl_ev
                    dsimp only [BoolFormula.eval] at hl_ev
                    exact absurd hl_ev Bool.false_ne_true
                · rw [dite_eq_right hl_lt] at hsev
                  dsimp only [BoolFormula.eval] at hsev
                  exact absurd hsev Bool.false_ne_true
        have hcd : sp.subtreeAt [d] = some c_d := hcd0
        have hhp_eq : hp = p_pre ++ [d] ++ p_suf := by
          dsimp only [p_pre, d, p_suf]
          have h1 : (hp.take j ++ [hp.getD j false]) ++ hp.drop (j + 1) = hp := by
            have hget : hp.getD j false = hp[j]'hj_lt := by
              rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj_lt, Option.getD_some]
            have htake : hp.take j ++ [hp[j]'hj_lt] = hp.take (j + 1) := by
              have hta := List.take_add_one (l := hp) (i := j)
              rw [List.getElem?_eq_getElem hj_lt, Option.toList_some] at hta
              exact hta.symm
            rw [hget, htake]
            exact List.take_append_drop (j + 1) hp
          exact h1.symm
        by_cases hj0 : j = 0
        · rw [ite_eq_left hj0] at hev
          have hpn : p_pre = [] := by dsimp [p_pre]; rw [hj0, List.take_zero]
          have hhev : (stepMidTerm G sp d p_suf W m_top m_hole).eval x = true := hev
          obtain ⟨α_in, htop, hhole, hbags⟩ := hstep_sound m_top hhev
          have hgl := glue_ctx_node (α_up := fun _ => false) G x sub p_pre sp d p_suf c_d sh
            m_top m_top hsp hcd hsh_suf hri (Or.inl hpn) (fun _ => rfl) htop (fun _ _ => rfl) hbags
          rw [← hhp_eq] at hgl
          refine ⟨_, hgl.1, fun v hv => (hhole v hv).trans (hgl.2.1 v hv).symm, hgl.2.2⟩
        · rw [ite_eq_right hj0] at hev
          have hp_pre_ne : p_pre ≠ [] := by
            intro hpn
            have hlen : p_pre.length = j := List.length_take_of_le (Nat.le_of_lt hj_lt)
            rw [hpn, List.length_nil] at hlen
            exact hj0 hlen.symm
          by_cases hw_up_lt : holeWeight sub (hp.take (pathSplitIdx sub hp)) < holeWeight sub hp
          · rw [dite_eq_left hw_up_lt] at hev
            obtain ⟨m_pre, _, hmp_ev⟩ := (maskOr_eval_iff sp.bag.length _ x).mp hev
            rw [balAndList_eval] at hmp_ev
            simp only [List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true] at hmp_ev
            have hw_up_lt' : holeWeight sub p_pre < W := hw_up_lt
            dsimp only [W] at hw_up_lt'
            obtain ⟨α_up, hUp⟩ :=
              (ih (2 * holeWeight sub p_pre + 1) (by omega)).2
                sub p_pre sp m_top m_pre le_rfl hp_pre_ne hsp hnd hri hmp_ev.1
            have hhev2 : (stepMidTerm G sp d p_suf W m_pre m_hole).eval x = true := hmp_ev.2
            obtain ⟨α_in, htop, hhole, hbags⟩ := hstep_sound m_pre hhev2
            have hgl := glue_ctx_node G x sub p_pre sp d p_suf c_d sh m_top m_pre
              hsp hcd hsh_suf hri (Or.inr hUp) (fun h => absurd h hp_pre_ne)
              htop (fun _ _ => rfl) hbags
            rw [← hhp_eq] at hgl
            refine ⟨_, hgl.1, fun v hv => (hhole v hv).trans (hgl.2.1 v hv).symm, hgl.2.2⟩
          · rw [dite_eq_right hw_up_lt] at hev
            dsimp only [BoolFormula.eval] at hev
            exact absurd hev Bool.false_ne_true

/-- Full semantic equivalence of `jansenSarmaCompileBool`: for every well-formed `BoolDAG n`
with `DAGTreeDecomp G k`, `(jansenSarmaCompileBool G td).eval x = G.eval x`. -/
theorem jansenSarmaCompileBool_eval_eq {n k : Nat} (G : BoolDAG n) (td : DAGTreeDecomp G k)
    (hWF : G.WellFormed = true) (x : Fin n → Bool) :
    (jansenSarmaCompileBool G td).eval x = G.eval x := by
  let ctd := (compactDAGTreeDecomp G td).1
  have hnd : ∀ q s, ctd.tree.subtreeAt q = some s → s.bag.Nodup :=
    fun q s hqs => (ctd.bag_bound q s hqs).1
  apply Bool.eq_iff_iff.mpr
  constructor
  · intro hev
    dsimp only [jansenSarmaCompileBool] at hev
    obtain ⟨m_root, _, hm_ev⟩ := (maskOr_eval_iff ctd.tree.bag.length _ x).mp hev
    obtain ⟨α, _, hbags⟩ :=
      (soundness01_combined G x (2 * ctd.tree.size)).1 ctd.tree m_root le_rfl hnd
        ctd.running_intersection hm_ev
    have hlocal : ∀ g : Fin G.gates.length, α g = evalGateStep x α (G.gates[g]) := by
      intro g
      obtain ⟨p, s, hps, hg, hinputs⟩ := ctd.gate_covered g
      have hgate_in : gateInputsInBag G s.bag g = true := by
        dsimp only [gateInputsInBag]
        rw [List.all_eq_true]
        intro u hu
        obtain ⟨hlt, hum⟩ := hinputs u hu
        simp only [hlt, ↓reduceDIte, memBool_iff]
        exact hum
      exact (hbags p s hps g hg).2 hgate_in
    have hα_eq : ∀ g : Fin G.gates.length, α g = dagWireVal G x g :=
      alpha_eq_dagWireVal_of_gates hWF x α hlocal
    have hWF_out : G.output < G.gates.length :=
      of_decide_eq_true ((Bool.and_eq_true _ _).mp hWF).1
    let gOut : Fin G.gates.length := ⟨G.output, hWF_out⟩
    obtain ⟨p, s, hps, hg_out, _⟩ := ctd.gate_covered gOut
    have h1 := (hbags p s hps gOut hg_out).1 rfl
    have h2 : α gOut = G.eval x := hα_eq gOut
    rw [h1] at h2
    exact h2.symm
  · intro hxG
    dsimp only [jansenSarmaCompileBool]
    rw [maskOr_eval_iff ctd.tree.bag.length _ x]
    exact ⟨encodeMask (dagWireVal G x) ctd.tree.bag,
      encodeMask_lt (dagWireVal G x) ctd.tree.bag,
      (completeness01_combined G hWF x hxG (2 * ctd.tree.size)).1 ctd.tree le_rfl hnd⟩


/-! ## Section 2: `size ≤ 2^(depth+1)`, `SC^0[tw=O(1)] ⊆ NC^1`, & `VP_{md}` Companion -/

private theorem boolFormula_size_add_one_le {n : Nat} :
    ∀ f : BoolFormula n, f.size + 1 ≤ 2 ^ (f.depth + 1)
  | .const _ => by dsimp [BoolFormula.size, BoolFormula.depth]; decide
  | .var _ => by dsimp [BoolFormula.size, BoolFormula.depth]; decide
  | .not a => by
      have ih := boolFormula_size_add_one_le a
      have hpow : 2 ^ ((BoolFormula.not a).depth + 1) = 2 * 2 ^ (a.depth + 1) := by
        dsimp only [BoolFormula.depth]
        rw [Nat.add_comm 1 a.depth, Nat.pow_succ']
      dsimp only [BoolFormula.size]
      omega
  | .and a b => by
      have iha := boolFormula_size_add_one_le a
      have ihb := boolFormula_size_add_one_le b
      have ha : 2 ^ (a.depth + 1) ≤ 2 ^ (max a.depth b.depth + 1) :=
        Nat.pow_le_pow_right (by decide) (by omega)
      have hb : 2 ^ (b.depth + 1) ≤ 2 ^ (max a.depth b.depth + 1) :=
        Nat.pow_le_pow_right (by decide) (by omega)
      have hpow : 2 ^ ((BoolFormula.and a b).depth + 1) = 2 * 2 ^ (max a.depth b.depth + 1) := by
        dsimp only [BoolFormula.depth]
        rw [Nat.add_comm 1 (max a.depth b.depth), Nat.pow_succ']
      dsimp only [BoolFormula.size]
      omega
  | .or a b => by
      have iha := boolFormula_size_add_one_le a
      have ihb := boolFormula_size_add_one_le b
      have ha : 2 ^ (a.depth + 1) ≤ 2 ^ (max a.depth b.depth + 1) :=
        Nat.pow_le_pow_right (by decide) (by omega)
      have hb : 2 ^ (b.depth + 1) ≤ 2 ^ (max a.depth b.depth + 1) :=
        Nat.pow_le_pow_right (by decide) (by omega)
      have hpow : 2 ^ ((BoolFormula.or a b).depth + 1) = 2 * 2 ^ (max a.depth b.depth + 1) := by
        dsimp only [BoolFormula.depth]
        rw [Nat.add_comm 1 (max a.depth b.depth), Nat.pow_succ']
      dsimp only [BoolFormula.size]
      omega

/-- Every `BoolFormula n` has `size ≤ 2 ^ (depth + 1)` (`f.size + 1 ≤ 2 ^ (f.depth + 1)`). -/
theorem boolFormula_size_le_two_pow_depth_add_one {n : Nat} (f : BoolFormula n) :
    f.size ≤ 2 ^ (f.depth + 1) :=
  Nat.le_of_succ_le (boolFormula_size_add_one_le f)

private theorem two_pow_log2_le : ∀ t : Nat, 1 ≤ t → 2 ^ Nat.log2 t ≤ t := by
  intro t
  induction t using Nat.strongRecOn with
  | ind t iht =>
      intro ht
      by_cases h2 : 2 ≤ t
      · rw [Nat.log2_def, ite_eq_left h2]
        have ih := iht (t / 2) (by omega) (by omega)
        rw [Nat.pow_succ]; omega
      · have ht1 : t = 1 := by omega
        subst ht1; decide

private theorem lt_two_pow_log2_add_one : ∀ t : Nat, t < 2 ^ (Nat.log2 t + 1) := by
  intro t
  induction t using Nat.strongRecOn with
  | ind t iht =>
      by_cases h2 : 2 ≤ t
      · rw [Nat.log2_def, ite_eq_left h2]
        have ih := iht (t / 2) (by omega)
        rw [show Nat.log2 (t / 2) + 1 + 1 = (Nat.log2 (t / 2) + 1) + 1 from rfl,
          Nat.pow_succ]
        omega
      · have : t = 0 ∨ t = 1 := by omega
        rcases this with rfl | rfl <;> decide

private theorem log2_le_of_le_pow {t e : Nat} (ht : t ≤ 2 ^ e) : Nat.log2 t ≤ e := by
  by_cases h0 : t = 0
  · subst h0; simp
  · have hpos : 1 ≤ t := Nat.pos_of_ne_zero h0
    have hpow : 2 ^ Nat.log2 t ≤ 2 ^ e := le_trans (two_pow_log2_le t hpos) ht
    exact (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp hpow

private theorem log2_mul_pow_le {s c b e : Nat} (_hb : 1 ≤ b) (hs : s ≤ c * b ^ e) :
    Nat.log2 s ≤ e * Nat.log2 b + (Nat.log2 c + 1 + e) := by
  have hc : c < 2 ^ (Nat.log2 c + 1) := lt_two_pow_log2_add_one c
  have hbt : b ≤ 2 ^ (Nat.log2 b + 1) := Nat.le_of_lt (lt_two_pow_log2_add_one b)
  have hbp : b ^ e ≤ (2 ^ (Nat.log2 b + 1)) ^ e := Nat.pow_le_pow_left hbt e
  rw [← Nat.pow_mul] at hbp
  have hmul : s ≤ 2 ^ (Nat.log2 c + 1) * 2 ^ ((Nat.log2 b + 1) * e) :=
    hs.trans (Nat.mul_le_mul (Nat.le_of_lt hc) hbp)
  rw [← Nat.pow_add] at hmul
  have hexp : Nat.log2 c + 1 + (Nat.log2 b + 1) * e =
      e * Nat.log2 b + (Nat.log2 c + 1 + e) := by ring
  rw [hexp] at hmul
  exact log2_le_of_le_pow hmul

private theorem jansenSarma_depth_bound_helper {n k : Nat} (G : BoolDAG n) (td : DAGTreeDecomp G k)
    {cs_g ks_g : Nat} (hsz_g : G.size ≤ cs_g * (n + 2) ^ ks_g) :
    (jansenSarmaCompileBool G td).depth ≤
      (2 * (2 * (k + 1) + 5) * ks_g) * Nat.log2 (n + 2) +
        (2 * (2 * (k + 1) + 5) * (Nat.log2 (2 * cs_g) + 1 + ks_g) +
          (2 * (k + 1) + 5) + (k + 1) + 1) := by
  let B : Nat := k + 1
  let C : Nat := 2 * B + 5
  let ctd := (compactDAGTreeDecomp G td).1
  have hctd_sz : ctd.tree.size ≤ 2 * G.gates.length + 1 :=
    (compactDAGTreeDecomp G td).2
  have hctd_bags : ∀ p s, ctd.tree.subtreeAt p = some s → s.bag.length ≤ B :=
    fun p s hs => (ctd.bag_bound p s hs).2
  have hcomp := (depth01_combined G B (2 * ctd.tree.size)).1 ctd.tree
  have hm_depth : (jansenSarmaCompileBool G td).depth ≤
      2 * C * Nat.log2 ctd.tree.size + C + ctd.tree.bag.length + 1 := by
    dsimp only [jansenSarmaCompileBool]
    exact maskOr_depth_le ctd.tree.bag.length (compile0 G ctd.tree) _
      fun m _ => hcomp m le_rfl hctd_bags
  have hbag0 : ctd.tree.bag.length ≤ B := hctd_bags [] ctd.tree (subtreeAt_nil ctd.tree)
  have hsz2 : ctd.tree.size ≤ 2 * cs_g * (n + 2) ^ ks_g := by
    have hg_sz : G.gates.length + 1 ≤ cs_g * (n + 2) ^ ks_g := hsz_g
    calc ctd.tree.size ≤ 2 * G.gates.length + 1 := hctd_sz
      _ ≤ 2 * (cs_g * (n + 2) ^ ks_g) := by omega
      _ = 2 * cs_g * (n + 2) ^ ks_g := by ring
  have hlog_sz : Nat.log2 ctd.tree.size ≤
      ks_g * Nat.log2 (n + 2) + (Nat.log2 (2 * cs_g) + 1 + ks_g) :=
    log2_mul_pow_le (by omega) hsz2
  have hmul_c : 2 * C * Nat.log2 ctd.tree.size ≤
      (2 * C * ks_g) * Nat.log2 (n + 2) + 2 * C * (Nat.log2 (2 * cs_g) + 1 + ks_g) := by
    calc 2 * C * Nat.log2 ctd.tree.size
        ≤ 2 * C * (ks_g * Nat.log2 (n + 2) + (Nat.log2 (2 * cs_g) + 1 + ks_g)) :=
          Nat.mul_le_mul_left (2 * C) hlog_sz
      _ = (2 * C * ks_g) * Nat.log2 (n + 2) + 2 * C * (Nat.log2 (2 * cs_g) + 1 + ks_g) := by
          ring
  calc (jansenSarmaCompileBool G td).depth
      ≤ 2 * C * Nat.log2 ctd.tree.size + C + ctd.tree.bag.length + 1 := hm_depth
    _ ≤ ((2 * C * ks_g) * Nat.log2 (n + 2) + 2 * C * (Nat.log2 (2 * cs_g) + 1 + ks_g)) + C + B + 1 :=
        by omega
    _ = (2 * (2 * (k + 1) + 5) * ks_g) * Nat.log2 (n + 2) +
          (2 * (2 * (k + 1) + 5) * (Nat.log2 (2 * cs_g) + 1 + ks_g) +
            (2 * (k + 1) + 5) + (k + 1) + 1) := by
        dsimp only [B, C]; ring

/-- **Jansen–Sarma (`'10`/`'14`) Circuit Balancing Theorem (`sc0_boundedTw_subset_nc1`):**
Every Boolean function family computed by polynomial-size `BoolDAG`s of treewidth at most `k`
(`InBoolBoundedTw k L`) belongs to `InBoolNC1 L` (`O(log n)` depth and polynomial formula size). -/
theorem sc0_boundedTw_subset_nc1 {k : Nat} {L : (n : Nat) → (Fin n → Bool) → Bool}
    (h : InBoolBoundedTw k L) : InBoolNC1 L := by
  obtain ⟨G, td, cs_g, ks_g, hWF, hsz_g, hev⟩ := h
  let Φ : (n : Nat) → BoolFormula n := fun n => jansenSarmaCompileBool (G n) (td n)
  let B : Nat := k + 1
  let C : Nat := 2 * B + 5
  let cd : Nat := 2 * C * ks_g
  let dd : Nat := 2 * C * (Nat.log2 (2 * cs_g) + 1 + ks_g) + C + B + 1
  refine ⟨Φ, 2 ^ (dd + 1), cd, cd, dd, fun n => ?_, fun n => ?_, fun n x => ?_⟩
  · have hd : (Φ n).depth ≤ cd * Nat.log2 (n + 2) + dd :=
      jansenSarma_depth_bound_helper (G n) (td n) (hsz_g n)
    have hpow_sz := boolFormula_size_le_two_pow_depth_add_one (Φ n)
    have hdep1 : (Φ n).depth + 1 ≤ cd * Nat.log2 (n + 2) + (dd + 1) := by omega
    calc (Φ n).size
        ≤ 2 ^ ((Φ n).depth + 1) := hpow_sz
      _ ≤ 2 ^ (cd * Nat.log2 (n + 2) + (dd + 1)) := Nat.pow_le_pow_right (by decide) hdep1
      _ = 2 ^ (dd + 1) * (2 ^ Nat.log2 (n + 2)) ^ cd := by
          rw [Nat.pow_add, Nat.pow_mul]; ring
      _ ≤ 2 ^ (dd + 1) * (n + 2) ^ cd :=
          Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (two_pow_log2_le (n + 2) (by omega)) cd)
  · exact jansenSarma_depth_bound_helper (G n) (td n) (hsz_g n)
  · exact (jansenSarmaCompileBool_eval_eq (G n) (td n) (hWF n) x).trans (hev n x)

/-- **Algebraic `VP_{md}` Depth-Balancing Companion (`vpmd_depth_balancing_companion`):**
Pairs the Malod–Portier equivalence `VP_{md} = VP` (`inVPmd_iff_inVP`) with the `VSBR`
logarithmic-depth balancing compiler `vpmd_log_depth_reduction` from
`PNP.MultDisjointCircuitEquivCore`. -/
theorem vpmd_depth_balancing_companion (R : Type) [CommRing R] :
    (∀ P : PNP.IdealProofSystem.PolyFamily R, InVPmd R P ↔ PNP.IdealProofSystem.InVP R P) ∧
    (∀ {n : Nat} (C : ArithDAG R n), dagIsMultDisjoint C = true → ∀ d : Nat,
      C.toMvPoly.IsHomogeneous d →
      let H := strassenHomogenizeAt C d d
      let D := balancedHomogToArithDAG (PNP.VSBRMainTheorem.vsbrCompile H)
      D.WellFormed ∧
      C.degree ≤ C.size ∧
      D.size ≤ (H.size + H.size ^ 2) * (9 * (H.size ^ 4 + H.size ^ 2 + H.size + 1) + 9) ∧
      H.size ≤ C.size * (d + 1) ^ 2 + 1 ∧
      arithDAGMultDepth D ≤ 3 * ceilLog2 d + 1 ∧
      arithDAGBinaryDepth D ≤
        (3 + ceilLog2 (H.size ^ 4 + H.size ^ 2 + H.size + 2)) * ceilLog2 d +
          ceilLog2 (H.size ^ 4 + H.size ^ 2 + H.size + 2) + 1 ∧
      D.toMvPoly = C.toMvPoly) :=
  ⟨fun P => inVPmd_iff_inVP R P, fun C hmd d hhom => vpmd_log_depth_reduction C hmd d hhom⟩

/-- **KPR Monotone Homomorphism Hierarchy Re-Export (`kpr_monotone_hierarchy_separations`):**
`mVF ⊊ mVBP ⊊ mVP ⊆ VP`. -/
theorem kpr_monotone_hierarchy_separations :
    (∀ F, InMVF F → InMVBP F) ∧
    (∀ F, InMVBP F → InMVP F) ∧
    (∀ F, InMVP F → InVP F) ∧
    (InMVBP lhomPathFamily ∧ ¬ InMVF lhomPathFamily) ∧
    (InMVP lhomTernaryTreeFamily ∧ ¬ InMVBP lhomTernaryTreeFamily) :=
  PNP.KPRTernaryTreeSeparationCore.kpr_monotone_hierarchy_separations

/-! ## Section 3: Mandatory Falsifier Scope Guards -/

/-- `4×4` triangle homomorphism polynomial `Hom_{K_3, 4}(X) = ∑_{0 ≤ i < j < k < 4} X_{ij} X_{jk} X_{ki}`
evaluated over `Int`. -/
def homK3_4 (X : Matrix (Fin 4) (Fin 4) Int) : Int :=
  X 0 1 * X 1 2 * X 0 2 +
  X 0 1 * X 1 3 * X 0 3 +
  X 0 2 * X 2 3 * X 0 3 +
  X 1 2 * X 2 3 * X 1 3

/-- Exact `6 * homK3_4 X = Matrix.trace (X * X * X)` identity on every `4×4` symmetric zero-diagonal
`Int` matrix `X`. -/
theorem homK3_traceCube (X : Matrix (Fin 4) (Fin 4) Int)
    (hdiag : ∀ i : Fin 4, X i i = 0)
    (hsym : ∀ i j : Fin 4, X i j = X j i) :
    6 * homK3_4 X = Matrix.trace (X * X * X) := by
  dsimp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, homK3_4]
  simp only [Fin.sum_univ_four]
  have h00 := hdiag 0; have h11 := hdiag 1; have h22 := hdiag 2; have h33 := hdiag 3
  have h10 := hsym 1 0; have h20 := hsym 2 0; have h30 := hsym 3 0
  have h21 := hsym 2 1; have h31 := hsym 3 1; have h32 := hsym 3 2
  rw [h00, h11, h22, h33, h10, h20, h30, h21, h31, h32]
  ring

private def homK3WitnessMat : Matrix (Fin 4) (Fin 4) Int :=
  ![![0, 2, 3, 5],
    ![2, 0, 7, 11],
    ![3, 7, 0, 13],
    ![5, 11, 13, 0]]

/-- **Monotone-Only Scope Witness (`homK3_traceCube_witness`):**
Combines `homK3_traceCube` with a choice-free `decide` witness (`1348 * 6 = 8088`, `8088 / 6 = 1348`)
demonstrating why non-monotone cancellation/division prevents monotone `Θ(n^3)` homomorphism lower
bounds from transferring to non-monotone `O(n^ω)` circuits. -/
theorem homK3_traceCube_witness :
    (∀ (X : Matrix (Fin 4) (Fin 4) Int),
      (∀ i, X i i = 0) → (∀ i j, X i j = X j i) →
      6 * homK3_4 X = Matrix.trace (X * X * X)) ∧
    homK3_4 homK3WitnessMat = 1348 ∧
    Matrix.trace (homK3WitnessMat * homK3WitnessMat * homK3WitnessMat) = 8088 ∧
    8088 / (6 : Int) = 1348 := by
  refine ⟨homK3_traceCube, ?_⟩
  decide

private def boolDAGGraphEdgeList {n : Nat} (G : BoolDAG n) :
    List (Fin G.gates.length × Fin G.gates.length) :=
  (List.finRange G.gates.length).flatMap fun g =>
    (G.gates[g]).inputs.filterMap fun u =>
      if h : u < g.val then some (⟨u, Nat.lt_trans h g.isLt⟩, g) else none

/-- Extract the underlying undirected circuit DAG `TseitinGraph` of a `BoolDAG n`, connecting each
gate `g` to its strictly preceding fan-in wire inputs `u < g`. -/
def boolDAGGraph {n : Nat} (G : BoolDAG n) : TseitinGraph where
  numV := G.gates.length
  numE := (boolDAGGraphEdgeList G).length
  endpoints e := List.get (boolDAGGraphEdgeList G) e
  no_self_loop e := by
    have hmem : List.get (boolDAGGraphEdgeList G) e ∈ boolDAGGraphEdgeList G := List.get_mem _ e
    dsimp only [boolDAGGraphEdgeList] at hmem
    rw [List.mem_flatMap] at hmem
    obtain ⟨g, _, hfm⟩ := hmem
    rw [List.mem_filterMap] at hfm
    obtain ⟨u, _, hsome⟩ := hfm
    by_cases hu : u < g.val
    · rw [dite_eq_left hu] at hsome
      injection hsome with hpair
      intro heq
      have hlt : (List.get (boolDAGGraphEdgeList G) e).1.val <
          (List.get (boolDAGGraphEdgeList G) e).2.val := by
        dsimp only [boolDAGGraphEdgeList]
        rw [← hpair]; exact hu
      rw [heq] at hlt
      exact Nat.lt_irrefl _ hlt
    · rw [dite_eq_right hu] at hsome
      cases hsome

/-- Trivial `1`-gate `BoolDAG (k + 1)` computing `x ↦ x 0` with empty circuit graph (`tw = 0`). -/
def trivialConstX0DAG (k : Nat) : BoolDAG (k + 1) where
  gates := [.var ⟨0, Nat.zero_lt_succ k⟩]
  output := 0

private def gridBloatGate (k m idx : Nat) : BoolGate (k + 1) :=
  let r := idx / m
  let c := idx % m
  if r = 0 ∧ c = 0 then .var ⟨0, Nat.zero_lt_succ k⟩
  else if r = 0 then .and (c - 1) (c - 1)
  else if c = 0 then .and ((r - 1) * m) ((r - 1) * m)
  else .and (r * m + (c - 1)) ((r - 1) * m + c)

/-- Grid-bloated `((max 2 k)^2)`-gate `BoolDAG (k + 1)` computing `x ↦ x 0` identically,
embedding `grid2Graph (max 2 k)` as a subgraph of `boolDAGGraph (gridBloatX0DAG k)`. -/
def gridBloatX0DAG (k : Nat) : BoolDAG (k + 1) :=
  let m := max 2 k
  { gates := (List.finRange (m * m)).map fun v => gridBloatGate k m v.val
    output := m * m - 1 }

private theorem gridBloatX0DAG_gates_length (k : Nat) :
    (gridBloatX0DAG k).gates.length = max 2 k * max 2 k := by
  simp [gridBloatX0DAG]

private theorem gridBloatX0DAG_gates_get (k idx : Nat) (h : idx < max 2 k * max 2 k) :
    (gridBloatX0DAG k).gates[idx]'(by rw [gridBloatX0DAG_gates_length]; exact h) =
      gridBloatGate k (max 2 k) idx := by
  simp only [gridBloatX0DAG, List.getElem_map, List.getElem_finRange, Fin.val_cast]

private theorem mem_boolDAGGraph_edges_iff {n : Nat} (G : BoolDAG n) (u g : Fin G.gates.length)
    (hlt : u.val < g.val) (hin : u.val ∈ (G.gates[g]).inputs) :
    ∃ e : Fin (boolDAGGraph G).numE, (boolDAGGraph G).endpoints e = (u, g) := by
  have hmem : (u, g) ∈ boolDAGGraphEdgeList G := by
    dsimp only [boolDAGGraphEdgeList]
    refine List.mem_flatMap.mpr ⟨g, List.mem_finRange g, List.mem_filterMap.mpr ⟨u.val, hin, ?_⟩⟩
    rw [dite_eq_left hlt]
  obtain ⟨idx, hidx, heq⟩ := List.mem_iff_getElem.mp hmem
  exact ⟨⟨idx, hidx⟩, by dsimp [boolDAGGraph]; exact heq⟩

private theorem grid_bloat_arith_wf (idx m : Nat) (hm : 0 < m) :
    let r := idx / m
    let c := idx % m
    (0 < c → c - 1 < idx) ∧
    (0 < r → (r - 1) * m < idx) ∧
    (0 < r → 0 < c → r * m + (c - 1) < idx ∧ (r - 1) * m + c < idx) := by
  intro r c
  have hdm : r * m + c = idx := Nat.div_add_mod' idx m
  have hc : c < m := Nat.mod_lt _ hm
  have hsub : 0 < r → (r - 1) * m + m = r * m := fun hr0 => by
    calc (r - 1) * m + m = ((r - 1) + 1) * m := by ring
      _ = r * m := by rw [Nat.sub_add_cancel hr0]
  refine ⟨fun hc0 => by omega, fun hr0 => by have := hsub hr0; omega,
    fun hr0 hc0 => ⟨by omega, by have := hsub hr0; omega⟩⟩

private theorem gridBloatX0DAG_wellFormed (k : Nat) :
    (gridBloatX0DAG k).WellFormed = true := by
  let m := max 2 k
  have hm2 : 2 ≤ m := le_max_left 2 k
  have hm_pos : 0 < m := by omega
  have hmm_pos : 0 < m * m := Nat.mul_pos hm_pos hm_pos
  have hlen : (gridBloatX0DAG k).gates.length = m * m := gridBloatX0DAG_gates_length k
  have hout : (gridBloatX0DAG k).output = m * m - 1 := rfl
  dsimp only [BoolDAG.WellFormed]
  rw [Bool.and_eq_true, decide_eq_true_eq]
  refine ⟨by rw [hout, hlen]; omega, ?_⟩
  rw [List.all_eq_true]
  intro i _
  have hi_lt : i.val < m * m := Nat.lt_of_lt_of_eq i.isLt hlen
  change ((gridBloatX0DAG k).gates[i.val]'i.isLt).inputs.all (fun u => decide (u < i.val)) = true
  rw [gridBloatX0DAG_gates_get k i.val hi_lt]
  dsimp only [gridBloatGate]
  have hm_eq : max 2 k = m := rfl
  rw [hm_eq]
  have harith := grid_bloat_arith_wf i.val m hm_pos
  dsimp only at harith
  let r := i.val / m
  let c := i.val % m
  split_ifs with h00 hr0 hc0
  · simp [BoolGate.inputs]
  · have hc_pos : 0 < c := Nat.pos_of_ne_zero fun hc0 => h00 ⟨hr0, hc0⟩
    have h1 := harith.1 hc_pos
    simp only [BoolGate.inputs, List.all_cons, List.all_nil, Bool.and_true, Bool.and_self,
      decide_eq_true_eq]
    exact h1
  · have hr_pos : 0 < r := Nat.pos_of_ne_zero hr0
    have h2 := harith.2.1 hr_pos
    simp only [BoolGate.inputs, List.all_cons, List.all_nil, Bool.and_true, Bool.and_self,
      decide_eq_true_eq]
    exact h2
  · have hr_pos : 0 < r := Nat.pos_of_ne_zero hr0
    have hc_pos : 0 < c := Nat.pos_of_ne_zero hc0
    have h3 := harith.2.2 hr_pos hc_pos
    simp only [BoolGate.inputs, List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true,
      decide_eq_true_eq]
    exact h3

private theorem gridBloatX0DAG_eval (k : Nat) (x : Fin (k + 1) → Bool) :
    (gridBloatX0DAG k).eval x = x ⟨0, Nat.zero_lt_succ k⟩ := by
  let G := gridBloatX0DAG k
  let m := max 2 k
  have hm2 : 2 ≤ m := le_max_left 2 k
  have hm_pos : 0 < m := by omega
  have hmm_pos : 0 < m * m := Nat.mul_pos hm_pos hm_pos
  have hlen : G.gates.length = m * m := gridBloatX0DAG_gates_length k
  have hWF := gridBloatX0DAG_wellFormed k
  have hgate : ∀ (idx : Nat) (hidx : idx < G.gates.length),
      dagWireVal G x ⟨idx, hidx⟩ = x ⟨0, Nat.zero_lt_succ k⟩ := by
    intro idx
    induction idx using Nat.strongRecOn with
    | ind idx ih =>
        intro hidx
        rw [dagWireVal_gate_eq hWF x ⟨idx, hidx⟩]
        have hidx_mm : idx < m * m := Nat.lt_of_lt_of_eq hidx hlen
        change evalGateStep x (dagWireVal G x) (G.gates[idx]'hidx) = _
        rw [gridBloatX0DAG_gates_get k idx hidx_mm]
        dsimp only [gridBloatGate]
        have hm_eq : max 2 k = m := rfl
        rw [hm_eq]
        have harith := grid_bloat_arith_wf idx m hm_pos
        dsimp only at harith
        let r := idx / m
        let c := idx % m
        split_ifs with h00 hr0 hc0
        · rfl
        · have hc_pos : 0 < c := Nat.pos_of_ne_zero fun hc0 => h00 ⟨hr0, hc0⟩
          have hlt : c - 1 < idx := harith.1 hc_pos
          have hltG : c - 1 < G.gates.length := Nat.lt_trans hlt hidx
          dsimp only [evalGateStep]
          rw [dite_eq_left hltG, ih (c - 1) hlt hltG, Bool.and_self]
        · have hr_pos : 0 < r := Nat.pos_of_ne_zero hr0
          have hlt : (r - 1) * m < idx := harith.2.1 hr_pos
          have hltG : (r - 1) * m < G.gates.length := Nat.lt_trans hlt hidx
          dsimp only [evalGateStep]
          rw [dite_eq_left hltG, ih ((r - 1) * m) hlt hltG, Bool.and_self]
        · have hr_pos : 0 < r := Nat.pos_of_ne_zero hr0
          have hc_pos : 0 < c := Nat.pos_of_ne_zero hc0
          have hlt1 : r * m + (c - 1) < idx := (harith.2.2 hr_pos hc_pos).1
          have hlt2 : (r - 1) * m + c < idx := (harith.2.2 hr_pos hc_pos).2
          have hlt1G : r * m + (c - 1) < G.gates.length := Nat.lt_trans hlt1 hidx
          have hlt2G : (r - 1) * m + c < G.gates.length := Nat.lt_trans hlt2 hidx
          dsimp only [evalGateStep]
          rw [dite_eq_left hlt1G, dite_eq_left hlt2G, ih (r * m + (c - 1)) hlt1 hlt1G,
            ih ((r - 1) * m + c) hlt2 hlt2G, Bool.and_self]
  have hout : (gridBloatX0DAG k).output < G.gates.length :=
    of_decide_eq_true ((Bool.and_eq_true _ _).mp hWF).1
  simpa [BoolDAG.eval, dagWireVal] using hgate G.output hout

private theorem bagTree_coversHyperedge_transfer {V E₁ E₂ : Nat}
    {ep₁ : Fin E₁ → Fin V × Fin V} {nl₁ : ∀ e, (ep₁ e).1 ≠ (ep₁ e).2}
    {ep₂ : Fin E₂ → Fin V × Fin V} {nl₂ : ∀ e, (ep₂ e).1 ≠ (ep₂ e).2}
    (e₁ : Fin (tseitinToHypergraph ⟨V, E₁, ep₁, nl₁⟩).numE)
    (e₂ : Fin (tseitinToHypergraph ⟨V, E₂, ep₂, nl₂⟩).numE)
    (h1 : (ep₁ e₁).1 = (ep₂ e₂).1) (h2 : (ep₁ e₁).2 = (ep₂ e₂).2) :
    ∀ t : BagTree V,
      t.coversHyperedge (tseitinToHypergraph ⟨V, E₂, ep₂, nl₂⟩) e₂ = true →
      t.coversHyperedge (tseitinToHypergraph ⟨V, E₁, ep₁, nl₁⟩) e₁ = true
  | .node bag ch => by
      intro hcov
      let H₁ := tseitinToHypergraph ⟨V, E₁, ep₁, nl₁⟩
      let H₂ := tseitinToHypergraph ⟨V, E₂, ep₂, nl₂⟩
      change BagTree.coversHyperedge H₂ e₂ (BagTree.node bag ch) = true at hcov
      change BagTree.coversHyperedge H₁ e₁ (BagTree.node bag ch) = true
      rw [BagTree.coversHyperedge_node H₂ e₂ bag ch, Bool.or_eq_true] at hcov
      rw [BagTree.coversHyperedge_node H₁ e₁ bag ch, Bool.or_eq_true]
      have hverts : H₁.incVerts e₁ = H₂.incVerts e₂ := by
        rw [FiniteHypergraph.incVerts, FiniteHypergraph.incVerts]
        dsimp only [H₁, H₂, tseitinToHypergraph]
        simp only [h1, h2]
      rcases hcov with hbag | hch
      · left; rwa [hverts]
      · right
        obtain ⟨c, hcm, hcc⟩ := List.any_eq_true.mp hch
        have _ : c.treeSize < (BagTree.node bag ch).treeSize := BagTree.treeSize_lt_of_mem hcm
        exact List.any_eq_true.mpr ⟨c, hcm, bagTree_coversHyperedge_transfer e₁ e₂ h1 h2 c hcc⟩
termination_by t => t.treeSize

private theorem tseitin_tw_le_of_edge_sub {G₁ G₂ : TseitinGraph} (hV : G₁.numV = G₂.numV)
    (he : ∀ e₁ : Fin G₁.numE, ∃ e₂ : Fin G₂.numE,
      (G₁.endpoints e₁).1.val = (G₂.endpoints e₂).1.val ∧
      (G₁.endpoints e₁).2.val = (G₂.endpoints e₂).2.val) :
    treeWidth (tseitinToHypergraph G₁) ≤ treeWidth (tseitinToHypergraph G₂) := by
  rcases G₁ with ⟨V₁, E₁, ep₁, nl₁⟩
  rcases G₂ with ⟨V₂, E₂, ep₂, nl₂⟩
  dsimp only at hV he ⊢
  subst hV
  let H₁ := tseitinToHypergraph { numV := V₁, numE := E₁, endpoints := ep₁, no_self_loop := nl₁ }
  let H₂ := tseitinToHypergraph { numV := V₁, numE := E₂, endpoints := ep₂, no_self_loop := nl₂ }
  let td₂ : TreeDecomp H₂ := Classical.choose (hasTreeWidth_treeWidth H₂)
  have htd₂ : td₂.width ≤ treeWidth H₂ := Classical.choose_spec (hasTreeWidth_treeWidth H₂)
  have hcov_edge : ∀ e₁ : Fin H₁.numE, td₂.root.coversHyperedge H₁ e₁ = true := by
    intro e₁
    obtain ⟨e₂, h1, h2⟩ := he e₁
    exact bagTree_coversHyperedge_transfer e₁ e₂ (Fin.ext h1) (Fin.ext h2)
      td₂.root (td₂.edge_covered e₂)
  let td₁ : TreeDecomp H₁ :=
    { root := td₂.root
      vert_covered := td₂.vert_covered
      edge_covered := hcov_edge
      running_intersection := td₂.running_intersection }
  have htw₁ : HasTreeWidth H₁ (treeWidth H₂) := ⟨td₁, htd₂⟩
  exact treeWidth_le_of_hasTreeWidth htw₁

/-- **Syntactic vs. Semantic Circuit Treewidth Non-Transfer Guard
(`syntactic_tw_non_transfer_guard`):**
For every `k : Nat`, constructs two well-formed `BoolDAG (k + 1)` circuits `C₀ = trivialConstX0DAG k`
and `C_k = gridBloatX0DAG k` that compute the identical Boolean function `x ↦ x 0`, yet have
`treeWidth (tseitinToHypergraph (boolDAGGraph C₀)) = 0` while
`k ≤ treeWidth (tseitinToHypergraph (boolDAGGraph C_k))`. Hence syntactic `tw(C) = Ω(k)` gives
no semantic `tw` or functional `B_2` lower bound, leaving non-monotone separations open. -/
theorem syntactic_tw_non_transfer_guard (k : Nat) :
    let C₀ := trivialConstX0DAG k
    let Ck := gridBloatX0DAG k
    C₀.WellFormed = true ∧ Ck.WellFormed = true ∧
    (∀ x : Fin (k + 1) → Bool, C₀.eval x = x ⟨0, Nat.zero_lt_succ k⟩) ∧
    (∀ x : Fin (k + 1) → Bool, Ck.eval x = x ⟨0, Nat.zero_lt_succ k⟩) ∧
    treeWidth (tseitinToHypergraph (boolDAGGraph C₀)) = 0 ∧
    k ≤ treeWidth (tseitinToHypergraph (boolDAGGraph Ck)) := by
  intro C₀ Ck
  have hWF0 : C₀.WellFormed = true := by
    dsimp [C₀, trivialConstX0DAG, BoolDAG.WellFormed, BoolGate.inputs]; simp
  have hWFk : Ck.WellFormed = true := gridBloatX0DAG_wellFormed k
  have hev0 : ∀ x : Fin (k + 1) → Bool, C₀.eval x = x ⟨0, Nat.zero_lt_succ k⟩ := by
    intro x; dsimp [C₀, trivialConstX0DAG, BoolDAG.eval, evalBoolGateList, evalBoolGateAt]; rfl
  have hevk : ∀ x : Fin (k + 1) → Bool, Ck.eval x = x ⟨0, Nat.zero_lt_succ k⟩ :=
    gridBloatX0DAG_eval k
  have htw0 : treeWidth (tseitinToHypergraph (boolDAGGraph C₀)) = 0 := by
    have hle : treeWidth (tseitinToHypergraph (boolDAGGraph C₀)) ≤ 0 := by
      have hnumV0 : (tseitinToHypergraph (boolDAGGraph C₀)).numV = 1 := rfl
      let v0 : Fin (tseitinToHypergraph (boolDAGGraph C₀)).numV :=
        ⟨0, Nat.lt_of_lt_of_eq Nat.zero_lt_one hnumV0.symm⟩
      let td0 : TreeDecomp (tseitinToHypergraph (boolDAGGraph C₀)) :=
        { root := .node [v0] []
          vert_covered := fun v => by
            have hv : v = v0 := by
              ext
              have := v.isLt
              dsimp [tseitinToHypergraph, boolDAGGraph, C₀, trivialConstX0DAG] at this
              omega
            subst hv
            rw [BagTree.hasVert_node, Bool.or_eq_true]
            left
            simp [memBool_iff]
          edge_covered := fun e => by
            have := e.isLt
            dsimp [tseitinToHypergraph, boolDAGGraph, C₀, trivialConstX0DAG] at this
            exact absurd this (Nat.not_lt_zero _)
          running_intersection := fun v => by
            rw [BagTree.localRI_node]
            exact ⟨fun _ hc => absurd hc (List.not_mem_nil),
              fun _ hc => absurd hc (List.not_mem_nil),
              fun _ _ hi => absurd hi (Nat.not_lt_zero _)⟩ }
      refine treeWidth_le_of_hasTreeWidth ⟨td0, ?_⟩
      simp [TreeDecomp.width, td0, BagTree.maxBagCard, BagTree.maxBagCardList,
        dedupLits, memBool, bagCard]
    omega
  have htwk : k ≤ treeWidth (tseitinToHypergraph (boolDAGGraph Ck)) := by
    let m := max 2 k
    have hm2 : 2 ≤ m := le_max_left 2 k
    have hlenCk : Ck.gates.length = m * m := gridBloatX0DAG_gates_length k
    have hex : treeWidth (tseitinToHypergraph (grid2Graph m)) = m := grid2Graph_tw_exact m hm2
    have hV : (grid2Graph m).numV = (boolDAGGraph Ck).numV := by
      simp [grid2Graph, rectGridGraph, boolDAGGraph, Ck, gridBloatX0DAG, m]
    have hsub : treeWidth (tseitinToHypergraph (grid2Graph m)) ≤
        treeWidth (tseitinToHypergraph (boolDAGGraph Ck)) := by
      refine tseitin_tw_le_of_edge_sub hV fun e₁ => ?_
      dsimp only [grid2Graph, rectGridGraph, rectGridEndpoints]
      by_cases hhor : e₁.val < m * (m - 1)
      · rw [dite_eq_left hhor]
        let r := e₁.val / (m - 1)
        let c := e₁.val % (m - 1)
        have hr : r < m := Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact hhor)
        have hc : c < m - 1 := Nat.mod_lt _ (by omega)
        let uIdx : Fin Ck.gates.length := ⟨r * m + c, by
          rw [hlenCk]
          calc r * m + c < r * m + m := Nat.add_lt_add_left (by omega) _
            _ = (r + 1) * m := by ring
            _ ≤ m * m := Nat.mul_le_mul_right m (by omega)⟩
        let gIdx : Fin Ck.gates.length := ⟨r * m + (c + 1), by
          rw [hlenCk]
          calc r * m + (c + 1) < r * m + m := Nat.add_lt_add_left (by omega) _
            _ = (r + 1) * m := by ring
            _ ≤ m * m := Nat.mul_le_mul_right m (by omega)⟩
        have hlt : uIdx.val < gIdx.val := by dsimp [uIdx, gIdx]; omega
        have hin : uIdx.val ∈ (Ck.gates[gIdx.val]'gIdx.isLt).inputs := by
          have hg_mm : gIdx.val < m * m := Nat.lt_of_lt_of_eq gIdx.isLt hlenCk
          rw [gridBloatX0DAG_gates_get k gIdx.val hg_mm]
          dsimp only [gridBloatGate, gIdx]
          have hm_eq : max 2 k = m := rfl
          rw [hm_eq]
          have hdiv : (r * m + (c + 1)) / m = r := by
            rw [Nat.add_comm, Nat.mul_comm r m, Nat.add_mul_div_left _ _ (by omega),
              Nat.div_eq_of_lt (by omega), Nat.zero_add]
          have hmod : (r * m + (c + 1)) % m = c + 1 := by
            rw [Nat.add_comm, Nat.mul_comm r m, Nat.add_mul_mod_self_left,
              Nat.mod_eq_of_lt (by omega)]
          rw [hdiv, hmod]
          by_cases h00 : r = 0 ∧ c + 1 = 0
          · exfalso; omega
          · rw [ite_eq_right h00]
            by_cases hr0 : r = 0
            · rw [ite_eq_left hr0]
              simp only [BoolGate.inputs, List.mem_cons]
              left; dsimp only [uIdx]; rw [hr0]; simp
            · rw [ite_eq_right hr0]
              by_cases hc0 : c + 1 = 0
              · exfalso; omega
              · rw [ite_eq_right hc0]
                simp only [BoolGate.inputs, List.mem_cons]
                left; dsimp only [uIdx]; simp
        obtain ⟨e₂, he₂⟩ := mem_boolDAGGraph_edges_iff Ck uIdx gIdx hlt hin
        refine ⟨e₂, ?_, ?_⟩
        · have := congrArg Prod.fst he₂
          simp only [this, uIdx, rectGridVert]; rfl
        · have := congrArg Prod.snd he₂
          simp only [this, gIdx, rectGridVert]; rfl
      · rw [dite_eq_right hhor]
        have he' : e₁.val - m * (m - 1) < (m - 1) * m := by
          have hlt_e := e₁.isLt
          dsimp only [grid2Graph, rectGridGraph] at hlt_e
          omega
        let r := (e₁.val - m * (m - 1)) / m
        let c := (e₁.val - m * (m - 1)) % m
        have hr : r < m - 1 := Nat.div_lt_of_lt_mul (Nat.lt_of_lt_of_eq he' (Nat.mul_comm _ _))
        have hc : c < m := Nat.mod_lt _ (by omega)
        let uIdx : Fin Ck.gates.length := ⟨r * m + c, by
          rw [hlenCk]
          calc r * m + c < r * m + m := Nat.add_lt_add_left hc _
            _ = (r + 1) * m := by ring
            _ ≤ m * m := Nat.mul_le_mul_right m (by omega)⟩
        let gIdx : Fin Ck.gates.length := ⟨(r + 1) * m + c, by
          rw [hlenCk]
          calc (r + 1) * m + c < (r + 1) * m + m := Nat.add_lt_add_left hc _
            _ = (r + 2) * m := by ring
            _ ≤ m * m := Nat.mul_le_mul_right m (by omega)⟩
        have hlt : uIdx.val < gIdx.val := by
          dsimp [uIdx, gIdx]; rw [Nat.add_mul, Nat.one_mul]; omega
        have hin : uIdx.val ∈ (Ck.gates[gIdx.val]'gIdx.isLt).inputs := by
          have hg_mm : gIdx.val < m * m := Nat.lt_of_lt_of_eq gIdx.isLt hlenCk
          rw [gridBloatX0DAG_gates_get k gIdx.val hg_mm]
          dsimp only [gridBloatGate, gIdx]
          have hm_eq : max 2 k = m := rfl
          rw [hm_eq]
          have hdiv : ((r + 1) * m + c) / m = r + 1 := by
            rw [Nat.add_comm, Nat.mul_comm (r + 1) m, Nat.add_mul_div_left _ _ (by omega),
              Nat.div_eq_of_lt hc, Nat.zero_add]
          have hmod : ((r + 1) * m + c) % m = c := by
            rw [Nat.add_comm, Nat.mul_comm (r + 1) m, Nat.add_mul_mod_self_left,
              Nat.mod_eq_of_lt hc]
          rw [hdiv, hmod]
          by_cases h00 : r + 1 = 0 ∧ c = 0
          · exact absurd h00.1 (Nat.succ_ne_zero r)
          · rw [ite_eq_right h00]
            by_cases hr0 : r + 1 = 0
            · exact absurd hr0 (Nat.succ_ne_zero r)
            · rw [ite_eq_right hr0]
              by_cases hc0 : c = 0
              · rw [ite_eq_left hc0]
                simp only [BoolGate.inputs, List.mem_cons]
                left; dsimp only [uIdx]; rw [hc0]; simp
              · rw [ite_eq_right hc0]
                simp only [BoolGate.inputs, List.mem_cons]
                right; left; dsimp only [uIdx]; simp
        obtain ⟨e₂, he₂⟩ := mem_boolDAGGraph_edges_iff Ck uIdx gIdx hlt hin
        refine ⟨e₂, ?_, ?_⟩
        · have := congrArg Prod.fst he₂
          simp only [this, uIdx, rectGridVert]; rfl
        · have := congrArg Prod.snd he₂
          simp only [this, gIdx, rectGridVert]; rfl
    have hk_le_m : k ≤ m := le_max_right 2 k
    omega
  exact ⟨hWF0, hWFk, hev0, hevk, htw0, htwk⟩

end PNP.BoundedTreewidthCircuitBalancingTheorem
