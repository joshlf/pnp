/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/

import PNP.SchlachterW17PetriRegionsCore
import PNP.SchlachterW17HyperMTSCore
import PNP.SchlachterW17SynthesisAlgCore

/-!
# Modal Transition System Petri Net Synthesis Atlas (`CONCUR 2017` Examples and Guards)

This atlas integrates the core theorems of Schlachter and Wimmel (*k-Bounded Petri Net
Synthesis from Modal Transition Systems*, *CONCUR 2017*, LIPIcs Vol. 85 Art. 6) with
constructive kernel-checked witnesses and negative controls:

1. **Figure 1 (`N_1`, `RG(N_1) = A_1`) and `M_1` Realisation (`Fig. 3-5`):** Explicit
   `4`-place `1`-bounded net `fig1Net` and `4`-state `5`-edge LTS `fig1LTS` implementing
   `specM1`, plus non-emptiness and structural witnesses via `RealiseMTS`.
2. **Figure 2 Complement Regions and Strict Over-Approximation:** Exact `4`-region
   decomposition of `fig2LTS`, pairwise complement invariants `r_1 + r_4 = 1` and
   `r_2 + r_3 = 1`, and strict collapse to the `2`-state `2`-edge `RG(SN_1(fig2LTS))`.
3. **Figures 3-4 (`M_2`, `M_3`, `M_3'`):** Exact separation of `k = 1` (`2` minimal
   `1`-bounded realisations `ab`, `ba`, impossibility of `aa`, `bb`) from `k = 2`
   (`4` pairwise non-isomorphic `2`-bounded realisations `aa`, `ab`, `ba`, `bb`), universal
   unrealisability of `specM3` for all `k >= 1`, and `4`-state `3`-edge realisation of
   `specM3Prime` using a self-loop.
4. **Figure 7 Non-Minimal Region (`r_7`):** Proof that none of the `6` minimal regions
   `r_1..r_6` blocks `b` at `q_6`, no `2`-bounded region blocks `b` at `q_6`
   (`Not (IsKBoundedSolvable fig7LTS 2)`), whereas non-minimal `r_7 = (3,2,2,2,1,0,1)`
   enables exact `3`-bounded synthesis (`[r_1, r_5, r_7]`).
5. **Hypothesis Guards and Master Atlas (`SchlachterW17Atlas`):** Negative controls for
   active-alphabet blocking (`emptyPlaceNet`), `TotallyReachable` in `Theorem 11`,
   `N.IsKBounded k` in `Lemma 18`, minimality in `minExpansions`, and `realiseMTS_eq_of_fuel_some`.
-/

set_option autoImplicit false

namespace PNP.SchlachterW17

open PNP.Huet80AbstractRewritingCore
open PNP.LomazovaBJ22
open Net

/-! ## Section 1: Figure 1 (`N_1`, `RG(N_1) = A_1`) and Deterministic `M_1` Witness -/

/-- Helper proving `IsReachGraph N rg mark` purely from decidable finite `Bool` checks. -/
theorem isReachGraph_of_boolTable {P numAct : Nat} {N : Net P numAct} {rg : FinLTS numAct}
    {mark : Fin rg.numStates -> MS P}
    (hinitB : (List.finRange P).all (fun p => decide (mark rg.init p = N.init p)) = true)
    (htr : rg.TotallyReachable)
    (hinjB : (List.finRange rg.numStates).all (fun q1 => (List.finRange rg.numStates).all (fun q2 =>
      !decide (mark q1 = mark q2) || decide (q1 = q2))) = true)
    (hfwdB : (List.finRange rg.numStates).all (fun q => (List.finRange numAct).all (fun t =>
      (List.finRange rg.numStates).all (fun q' =>
        !(rg.edge q t q') || (N.enabledB (mark q) t && decide (mark q' = N.fireResult (mark q) t))))) = true)
    (hbwdB : (List.finRange rg.numStates).all (fun q => (List.finRange numAct).all (fun t =>
      !(N.enabledB (mark q) t) || ((List.finRange rg.numStates).any (fun q' =>
        decide (mark q' = N.fireResult (mark q) t) && rg.edge q t q')))) = true) :
    IsReachGraph N rg mark := by
  have hinit : mark rg.init = N.init :=
    funext fun p => of_decide_eq_true (List.all_eq_true.mp hinitB p (List.mem_finRange p))
  have hinj : forall q1 q2 : Fin rg.numStates, mark q1 = mark q2 -> q1 = q2 := by
    intro q1 q2 heq
    have h1 := List.all_eq_true.mp hinjB q1 (List.mem_finRange q1)
    have h2 := List.all_eq_true.mp h1 q2 (List.mem_finRange q2)
    rw [Bool.or_eq_true, Bool.not_eq_true', decide_eq_true heq] at h2
    cases h2 with | inl hc => cases hc | inr hok => exact of_decide_eq_true hok
  have hfwd : forall q t q', rg.Step q t q' -> N.Fires (mark q) t (mark q') := by
    intro q t q' hst
    have h1 := List.all_eq_true.mp hfwdB q (List.mem_finRange q)
    have h2 := List.all_eq_true.mp h1 t (List.mem_finRange t)
    have h3 := List.all_eq_true.mp h2 q' (List.mem_finRange q')
    have hed : rg.edge q t q' = true := hst
    rw [Bool.or_eq_true, Bool.not_eq_true', hed] at h3
    cases h3 with
    | inl hc => cases hc
    | inr hok =>
        have ha := (Bool.and_eq_true _ _).mp hok
        exact And.intro ((N.enabledB_eq_true_iff _ _).mp ha.1) (of_decide_eq_true ha.2)
  have hclosed : forall q t, N.Enabled (mark q) t ->
      Exists fun q' => mark q' = N.fireResult (mark q) t /\ rg.Step q t q' := by
    intro q t hen
    have h1 := List.all_eq_true.mp hbwdB q (List.mem_finRange q)
    have h2 := List.all_eq_true.mp h1 t (List.mem_finRange t)
    rw [Bool.or_eq_true, Bool.not_eq_true', (N.enabledB_eq_true_iff _ _).mpr hen] at h2
    cases h2 with
    | inl hc => cases hc
    | inr hok =>
        cases (list_any_eq_true_iff _ _).mp hok with | intro q' hq' =>
          have ha := (Bool.and_eq_true _ _).mp hq'.2
          exact Exists.intro q' (And.intro (of_decide_eq_true ha.1) ha.2)
  have hstep : forall q t q', rg.Step q t q' <-> N.Fires (mark q) t (mark q') := by
    intro q t q'
    refine Iff.intro (hfwd q t q') (fun hf => ?_)
    cases hclosed q t hf.1 with | intro q0 hq0 =>
      have hqeq : q0 = q' := hinj q0 q' (by dsimp only [Net.fireResult] at hq0; rw [hq0.1, <- hf.2])
      rw [<- hqeq]; exact hq0.2
  have hall : forall q : Fin rg.numStates, N.Reachable (mark q) := by
    intro q
    induction htr q with
    | refl => rw [hinit]; exact RedStar.refl _
    | tail _ hs ih =>
        cases hs with | intro t ht =>
          exact RedStar.tail ih (Exists.intro t ((hstep _ t _).mp ht))
  refine IsReachGraph.mk hinit hall hinj hstep (fun q t M' hf => ?_) htr
  cases hclosed q t hf.1 with | intro q' hq' =>
    exact Exists.intro q' (by dsimp only [Net.fireResult] at hq'; rw [hq'.1]; exact hf.2.symm)

/-- Explicit `4`-place, `1`-bounded Petri net `N_1` from Figure 1 (`{a, b, c}`). -/
def fig1Net : Net 4 3 where
  init := fun p => if p.val = 0 \/ p.val = 1 then 1 else 0
  pre := fun t p =>
    match t.val, p.val with
    | 0, 0 => 1
    | 1, 1 => 1
    | 2, 2 => 1
    | 2, 3 => 1
    | _, _ => 0
  post := fun t p =>
    match t.val, p.val with
    | 0, 2 => 1
    | 1, 3 => 1
    | 2, 0 => 1
    | 2, 1 => 1
    | _, _ => 0

/-- Explicit `4`-state `5`-edge LTS `A_1 = RG(N_1)` from Figure 1 and Figure 4. -/
def fig1LTS : FinLTS 3 where
  numStates := 4
  init := Fin.mk 0 (by decide)
  edge := fun q a q' =>
    (decide (q.val = 0) && decide (a.val = 0) && decide (q'.val = 1)) ||
    (decide (q.val = 0) && decide (a.val = 1) && decide (q'.val = 2)) ||
    (decide (q.val = 1) && decide (a.val = 1) && decide (q'.val = 3)) ||
    (decide (q.val = 2) && decide (a.val = 0) && decide (q'.val = 3)) ||
    (decide (q.val = 3) && decide (a.val = 2) && decide (q'.val = 0))

/-- Marking assignment mapping states `0..3` of `fig1LTS` to reachable markings of `fig1Net`. -/
def fig1Mark (q : Fin fig1LTS.numStates) : MS 4 :=
  fun p =>
    match q.val, p.val with
    | 0, 0 => 1 | 0, 1 => 1
    | 1, 1 => 1 | 1, 2 => 1
    | 2, 0 => 1 | 2, 3 => 1
    | 3, 2 => 1 | 3, 3 => 1
    | _, _ => 0

/-- Implementation relation `R` between `fig1LTS` (`A_1` / `A_6`) and `specM1` (`Fig. 4-5`). -/
def fig1RelM1 : StateRel fig1LTS.numStates specM1.numStates :=
  [ (Fin.mk 0 (by decide), Fin.mk 0 (by decide)),
    (Fin.mk 0 (by decide), Fin.mk 3 (by decide)),
    (Fin.mk 1 (by decide), Fin.mk 1 (by decide)),
    (Fin.mk 1 (by decide), Fin.mk 3 (by decide)),
    (Fin.mk 2 (by decide), Fin.mk 3 (by decide)),
    (Fin.mk 2 (by decide), Fin.mk 4 (by decide)),
    (Fin.mk 3 (by decide), Fin.mk 2 (by decide)),
    (Fin.mk 3 (by decide), Fin.mk 3 (by decide)),
    (Fin.mk 3 (by decide), Fin.mk 5 (by decide)) ]

/-- `fig1Net` is `1`-bounded. -/
theorem fig1Net_kBounded : fig1Net.IsKBounded 1 := by
  exact (Net.isKBoundedB_eq_true_iff fig1Net 1).mp (by decide)

/-- `fig1LTS` is the exact reachability graph of `fig1Net` (`Fig. 1`). -/
theorem fig1LTS_isReachGraph : IsReachGraph fig1Net fig1LTS fig1Mark :=
  isReachGraph_of_boolTable (by decide) (by decide) (by decide) (by decide) (by decide)

/-- Structural metrics of `fig1LTS`: `4` states, `5` edges, totally reachable, deterministic. -/
theorem fig1LTS_card_and_props :
    fig1LTS.numStates = 4 /\
    (allEdgesList fig1LTS).length = 5 /\
    fig1LTS.TotallyReachable /\
    fig1LTS.Deterministic := by
  decide

/-- `fig1LTS` implements `specM1` via `fig1RelM1` (`Fig. 4-5`). -/
theorem fig1LTS_implements_specM1 :
    IsImplRel fig1LTS specM1 fig1RelM1 /\ Implements fig1LTS specM1 := by
  have himpl : IsImplRel fig1LTS specM1 fig1RelM1 :=
    (isImplRelB_eq_true_iff fig1LTS specM1 fig1RelM1).mp (by decide)
  exact And.intro himpl (Exists.intro fig1RelM1 himpl)

/-- Soundness and completeness witnesses for `specM1` under `RealiseMTS(1, specM1)`. -/
theorem specM1_realiseMTS_witness :
    Not (realiseMTS 1 (Nat.zero_lt_succ 0) specM1 = []) /\
    (Exists fun cr : SynthCand 3 specM1.numStates =>
      Membership.mem (realiseMTS 1 (Nat.zero_lt_succ 0) specM1) cr /\
      IsKBoundedSolvable cr.1 1 /\
      Implements cr.1 specM1 /\
      EnrichedLTSLeq cr.1 cr.2 fig1LTS fig1RelM1) /\
    (forall cr : SynthCand 3 specM1.numStates,
      Membership.mem (realiseMTS 1 (Nat.zero_lt_succ 0) specM1) cr ->
      IsKBoundedSolvable cr.1 1 /\ Implements cr.1 specM1) := by
  have h1 := Nat.zero_lt_succ 0
  have hiso := isReachGraph_unique_iso fig1LTS_isReachGraph
    (Net.rgOfNet_isReachGraph fig1Net 1 fig1Net_kBounded)
  have himpl_rg : Implements (Net.rgOfNet fig1Net 1 fig1Net_kBounded) specM1 :=
    implements_of_ltsIso hiso fig1LTS_implements_specM1.2
  have hne : Not (realiseMTS 1 h1 specM1 = []) :=
    (cor19_equiv 1 h1 specM1).mpr
      (Exists.intro 4 (Exists.intro fig1Net (Exists.intro fig1Net_kBounded himpl_rg)))
  cases hiso with | intro f hf => cases hf with | intro g hg =>
    let R_rg := imageRel f fig1RelM1
    have himpl_exact : IsImplRel (Net.rgOfNet fig1Net 1 fig1Net_kBounded) specM1 R_rg := by
      have hsub : IsImplRel fig1LTS specM1 fig1RelM1 := fig1LTS_implements_specM1.1
      have hinit : HasInitPair (Net.rgOfNet fig1Net 1 fig1Net_kBounded) specM1 R_rg := by
        cases hsub.1.1 with | intro s0 hs0 =>
          refine Exists.intro s0 (And.intro hs0.1 ?_)
          rw [<- hg.1.1]
          exact (mem_imageRel_iff f fig1RelM1 (f fig1LTS.init) s0).mpr
            (Exists.intro fig1LTS.init (And.intro rfl hs0.2))
      have hsim : IsSimClosed (Net.rgOfNet fig1Net 1 fig1Net_kBounded) specM1 R_rg := by
        intro qrg s act qrg' hqs hst
        cases (mem_imageRel_iff f fig1RelM1 qrg s).mp hqs with | intro q hq =>
          have hst1 : fig1LTS.Step q act (g qrg') := by
            have hg1 := hg.2.1.2 qrg act qrg' hst
            rw [<- hq.1, hg.2.2.1 q] at hg1
            exact hg1
          cases hsub.1.2 q s act (g qrg') hq.2 hst1 with | intro s' hs' =>
            refine Exists.intro s' (And.intro hs'.1 ?_)
            exact (mem_imageRel_iff f fig1RelM1 qrg' s').mpr
              (Exists.intro (g qrg') (And.intro (hg.2.2.2 qrg') hs'.2))
      have hmust : MustSatisfied (Net.rgOfNet fig1Net 1 fig1Net_kBounded) specM1 R_rg := by
        intro qrg s D hqs hM
        cases (mem_imageRel_iff f fig1RelM1 qrg s).mp hqs with | intro q hq =>
          cases hsub.2 q s D hq.2 hM with | intro br hbr =>
            cases hbr.2 with | intro q' hq' =>
              refine Exists.intro br (And.intro hbr.1 (Exists.intro (f q') (And.intro ?_ ?_)))
              . rw [<- hq.1]; exact hg.1.2 q br.1 q' hq'.1
              . exact (mem_imageRel_iff f fig1RelM1 (f q') br.2).mpr
                  (Exists.intro q' (And.intro rfl hq'.2))
      exact And.intro (And.intro hinit hsim) hmust
    cases lem18_completeness 1 h1 specM1 fig1Net fig1Net_kBounded R_rg himpl_exact with
    | intro cr hcr =>
        have hsnd := lem16_soundness 1 h1 specM1 hcr.1
        have hleq_fig1 : EnrichedLTSLeq (Net.rgOfNet fig1Net 1 fig1Net_kBounded) R_rg fig1LTS fig1RelM1 := by
          refine Exists.intro g (And.intro hg.2.1 ?_)
          intro q1 s hq1
          cases (mem_imageRel_iff g R_rg q1 s).mp hq1 with | intro qrg hqrg =>
            cases (mem_imageRel_iff f fig1RelM1 qrg s).mp hqrg.2 with | intro q hq =>
              have hqeq : q = q1 := by rw [<- hqrg.1, <- hq.1, hg.2.2.1 q]
              rw [<- hqeq]; exact hq.2
        refine And.intro hne (And.intro (Exists.intro cr (And.intro hcr.1
          (And.intro hsnd.1 (And.intro hsnd.2.2 (enrichedLTSLeq_trans hcr.2 hleq_fig1))))) ?_)
        intro cr0 hcr0
        have hs0 := lem16_soundness 1 h1 specM1 hcr0
        exact And.intro hs0.1 hs0.2.2

/-! ## Section 2: Figure 2 Complement Regions and Strict `SN_1(A)` Collapse -/

/-- `4`-state sequential LTS `A` from Figure 2 (`q0 -a-> q1 -a-> q2 -b-> q3`). -/
def fig2LTS : FinLTS 2 where
  numStates := 4
  init := Fin.mk 0 (by decide)
  edge := fun q a q' =>
    (decide (q.val = 0) && decide (a.val = 0) && decide (q'.val = 1)) ||
    (decide (q.val = 1) && decide (a.val = 0) && decide (q'.val = 2)) ||
    (decide (q.val = 2) && decide (a.val = 1) && decide (q'.val = 3))

/-- Helper building a vector over `Fin 4`. -/
def mkVec4 (a b c d : Nat) : Fin fig2LTS.numStates -> Nat :=
  fun q => match q.val with | 0 => a | 1 => b | 2 => c | _ => d

/-- Explicit `4` regions of `fig2LTS` from Figure 2 (`r_1 = (0,0,0,0)`, `r_2 = (0,0,0,1)`,
`r_3 = (1,1,1,0)`, `r_4 = (1,1,1,1)`). -/
def fig2_r1 : Fin fig2LTS.numStates -> Nat := mkVec4 0 0 0 0
/-- Second region `r_2 = (0,0,0,1)` of `fig2LTS` (`Fig. 2`). -/
def fig2_r2 : Fin fig2LTS.numStates -> Nat := mkVec4 0 0 0 1
/-- Third region `r_3 = (1,1,1,0)` of `fig2LTS` (`Fig. 2`). -/
def fig2_r3 : Fin fig2LTS.numStates -> Nat := mkVec4 1 1 1 0
/-- Fourth region `r_4 = (1,1,1,1)` of `fig2LTS` (`Fig. 2`). -/
def fig2_r4 : Fin fig2LTS.numStates -> Nat := mkVec4 1 1 1 1

/-- Explicit `IsRegion` verification helper avoiding typeclass synthesis ambiguity. -/
theorem decideIsRegion {numAct : Nat} (A : FinLTS numAct) (k : Nat)
    (r : Fin A.numStates -> Nat)
    (h : @decide (IsRegion A k r) (instDecidableIsRegion A k r) = true) :
    IsRegion A k r :=
  @of_decide_eq_true (IsRegion A k r) (instDecidableIsRegion A k r) h

/-- Exact Figure 2 certificates: `4` `1`-bounded regions, pairwise complement sum `1`, `2`-state
`2`-edge `RG(SN_1(fig2LTS))`, and strict over-approximation `fig2LTS < RG(SN_1(fig2LTS))`. -/
theorem fig2_regions_and_overapprox :
    (allRegions fig2LTS 1).length = 4 /\
    IsRegion fig2LTS 1 fig2_r1 /\ IsRegion fig2LTS 1 fig2_r2 /\
    IsRegion fig2LTS 1 fig2_r3 /\ IsRegion fig2LTS 1 fig2_r4 /\
    (forall q : Fin fig2LTS.numStates, fig2_r1 q + fig2_r4 q = 1 /\ fig2_r2 q + fig2_r3 q = 1) /\
    (Net.rgOfNet (snNet fig2LTS 1) 1 (lem10_sn_kBounded fig2LTS (Nat.zero_lt_succ 0))).numStates = 2 /\
    (allEdgesList (Net.rgOfNet (snNet fig2LTS 1) 1 (lem10_sn_kBounded fig2LTS (Nat.zero_lt_succ 0)))).length = 2 /\
    FinLTS.LTSLeq fig2LTS (Net.rgOfNet (snNet fig2LTS 1) 1 (lem10_sn_kBounded fig2LTS (Nat.zero_lt_succ 0))) /\
    Not (FinLTS.LTSLeq (Net.rgOfNet (snNet fig2LTS 1) 1 (lem10_sn_kBounded fig2LTS (Nat.zero_lt_succ 0))) fig2LTS) := by
  have hlen : (allRegions fig2LTS 1).length = 4 := by decide
  have hr1 : IsRegion fig2LTS 1 fig2_r1 := decideIsRegion fig2LTS 1 fig2_r1 (by decide)
  have hr2 : IsRegion fig2LTS 1 fig2_r2 := decideIsRegion fig2LTS 1 fig2_r2 (by decide)
  have hr3 : IsRegion fig2LTS 1 fig2_r3 := decideIsRegion fig2LTS 1 fig2_r3 (by decide)
  have hr4 : IsRegion fig2LTS 1 fig2_r4 := decideIsRegion fig2LTS 1 fig2_r4 (by decide)
  have hcomp : forall q : Fin fig2LTS.numStates,
      fig2_r1 q + fig2_r4 q = 1 /\ fig2_r2 q + fig2_r3 q = 1 := by decide
  have hst : (Net.rgOfNet (snNet fig2LTS 1) 1
      (lem10_sn_kBounded fig2LTS (Nat.zero_lt_succ 0))).numStates = 2 := by decide
  have hed : (allEdgesList (Net.rgOfNet (snNet fig2LTS 1) 1
      (lem10_sn_kBounded fig2LTS (Nat.zero_lt_succ 0)))).length = 2 := by decide
  have hleq : FinLTS.LTSLeq fig2LTS
      (Net.rgOfNet (snNet fig2LTS 1) 1 (lem10_sn_kBounded fig2LTS (Nat.zero_lt_succ 0))) :=
    (thm11_sn_universal_overapprox fig2LTS (Nat.zero_lt_succ 0)).1 (by decide)
  have hnleq : Not (FinLTS.LTSLeq
      (Net.rgOfNet (snNet fig2LTS 1) 1
        (lem10_sn_kBounded fig2LTS (Nat.zero_lt_succ 0))) fig2LTS) := by decide
  exact And.intro hlen (And.intro hr1 (And.intro hr2 (And.intro hr3 (And.intro hr4
    (And.intro hcomp (And.intro hst (And.intro hed (And.intro hleq hnleq))))))))

/-! ## Section 3: Figures 3-4 (`M_2`, `M_3`, `M_3'`) Concrete Witnesses and Bounds -/

/-- Parameterized `3`-state `2`-edge minimal implementation of `specM2` (`Fig. 4`):
`firstAct`/`secondAct` encode `false -> a`, `true -> b`. -/
def m2CandLTS (firstAct secondAct : Bool) : FinLTS 2 where
  numStates := 3
  init := Fin.mk 0 (by decide)
  edge := fun q a q' =>
    let a1 := if firstAct then 1 else 0
    let a2 := if secondAct then 1 else 0
    (decide (q.val = 0) && decide (a.val = a1) && decide (q'.val = 1)) ||
    (decide (q.val = 1) && decide (a.val = a2) && decide (q'.val = 2))

/-- Canonical state relation `[(0, s0), (1, s1), (2, s2)]` from `m2CandLTS` to `specM2`. -/
def m2CandRel (firstAct secondAct : Bool) :
    StateRel (m2CandLTS firstAct secondAct).numStates specM2.numStates :=
  [ (Fin.mk 0 (Nat.zero_lt_succ 2), Fin.mk 0 (Nat.zero_lt_succ 2)),
    (Fin.mk 1 (Nat.succ_lt_succ (Nat.zero_lt_succ 1)),
     Fin.mk 1 (Nat.succ_lt_succ (Nat.zero_lt_succ 1))),
    (Fin.mk 2 (Nat.lt_succ_self 2), Fin.mk 2 (Nat.lt_succ_self 2)) ]

/-- Explicit `2`-place Petri net solving `m2CandLTS firstAct secondAct` (`1`-bounded when
`firstAct != secondAct`, strictly `2`-bounded when `firstAct == secondAct`). -/
def m2CandNet (firstAct secondAct : Bool) : Net 2 2 where
  init := fun p =>
    if firstAct == secondAct then (if p.val = 0 then 2 else 0)
    else (if p.val = 0 then 1 else 0)
  pre := fun t p =>
    let mainIdx := if firstAct then 1 else 0
    if firstAct == secondAct then
      if p.val = 0 then (if t.val = mainIdx then 1 else 0) else (if t.val = mainIdx then 0 else 3)
    else
      if p.val = 0 then (if t.val = mainIdx then 1 else 0)
      else (if t.val = mainIdx then 0 else 1)
  post := fun t p =>
    let mainIdx := if firstAct then 1 else 0
    if firstAct == secondAct then 0
    else
      if p.val = 0 then 0 else (if t.val = mainIdx then 1 else 0)

/-- Marking map witnessing `IsReachGraph (m2CandNet firstAct secondAct) (m2CandLTS firstAct secondAct)`. -/
def m2CandMark (firstAct secondAct : Bool) (q : Fin (m2CandLTS firstAct secondAct).numStates) : MS 2 :=
  fun p =>
    if firstAct == secondAct then
      match q.val, p.val with
      | 0, 0 => 2
      | 1, 0 => 1
      | _, _ => 0
    else
      match q.val, p.val with
      | 0, 0 => 1
      | 1, 1 => 1
      | _, _ => 0

/-- Exact boundedness, reachability-graph isomorphism, and `specM2` implementation certificates
for all four minimal candidates (`aa`, `ab`, `ba`, `bb`). -/
theorem m2Cand_props (firstAct secondAct : Bool) :
    (m2CandNet firstAct secondAct).IsKBounded (if firstAct == secondAct then 2 else 1) /\
    IsReachGraph (m2CandNet firstAct secondAct) (m2CandLTS firstAct secondAct)
      (m2CandMark firstAct secondAct) /\
    IsImplRel (m2CandLTS firstAct secondAct) specM2 (m2CandRel firstAct secondAct) /\
    Implements (m2CandLTS firstAct secondAct) specM2 /\
    (m2CandLTS firstAct secondAct).TotallyReachable /\
    (m2CandLTS firstAct secondAct).Deterministic := by
  have himpl_fn : (b1 b2 : Bool) ->
      IsImplRel (m2CandLTS b1 b2) specM2 (m2CandRel b1 b2) := by
    intro b1 b2
    cases b1 <;> cases b2 <;> exact (isImplRelB_eq_true_iff _ specM2 _).mp (by decide)
  cases firstAct <;> cases secondAct
  all_goals
    refine And.intro ((Net.isKBoundedB_eq_true_iff _ _).mp (by decide)) ?_
    refine And.intro (isReachGraph_of_boolTable (by decide) (by decide) (by decide)
      (by decide) (by decide)) ?_
    exact And.intro (himpl_fn _ _)
      (And.intro (Exists.intro _ (himpl_fn _ _)) (And.intro (by decide) (by decide)))

/-- Pairwise non-isomorphism of all four minimal `specM2` realisations (`aa`, `ab`, `ba`, `bb`). -/
theorem m2Cand_pairwise_noniso :
    Not (FinLTS.LTSIso (m2CandLTS false false) (m2CandLTS false true)) /\
    Not (FinLTS.LTSIso (m2CandLTS false false) (m2CandLTS true false)) /\
    Not (FinLTS.LTSIso (m2CandLTS false false) (m2CandLTS true true)) /\
    Not (FinLTS.LTSIso (m2CandLTS false true) (m2CandLTS true false)) /\
    Not (FinLTS.LTSIso (m2CandLTS false true) (m2CandLTS true true)) /\
    Not (FinLTS.LTSIso (m2CandLTS true false) (m2CandLTS true true)) := by
  decide

/-- No `1`-bounded Petri net can solve `m2CandLTS act act` (`0 -act-> 1 -act-> 2`): firing `act`
twice within `{0, 1}` forces `pre act p <= post act p` on every place, leaving `act` enabled at `2`. -/
theorem m2Cand_same_not_1bounded_solvable (act : Bool) :
    Not (IsKBoundedSolvable (m2CandLTS act act) 1) := by
  intro hsolv
  cases hsolv with | intro P hP => cases hP with | intro N hN => cases hN with | intro hkb hiso =>
    cases hiso with | intro f hf => cases hf with | intro g hg =>
      let q0 : Fin 3 := Fin.mk 0 (by decide)
      let q1 : Fin 3 := Fin.mk 1 (by decide)
      let q2 : Fin 3 := Fin.mk 2 (by decide)
      let a : Fin 2 := if act then act2B else act2A
      have hs01 : (m2CandLTS act act).Step q0 a q1 := by
        dsimp only [FinLTS.Step, m2CandLTS, q0, q1, a]; cases act <;> exact rfl
      have hs12 : (m2CandLTS act act).Step q1 a q2 := by
        dsimp only [FinLTS.Step, m2CandLTS, q1, q2, a]; cases act <;> exact rfl
      have hrg := Net.rgOfNet_isReachGraph N 1 hkb
      let M0 := Net.rgOfNetMark N 1 hkb (f q0)
      let M1 := Net.rgOfNetMark N 1 hkb (f q1)
      let M2 := Net.rgOfNetMark N 1 hkb (f q2)
      have hf01 : N.Fires M0 a M1 := (hrg.step_iff (f q0) a (f q1)).mp (hg.1.2 q0 a q1 hs01)
      have hf12 : N.Fires M1 a M2 := (hrg.step_iff (f q1) a (f q2)).mp (hg.1.2 q1 a q2 hs12)
      have hen2 : N.Enabled M2 a := by
        intro p
        have hm0 := hkb M0 (hrg.all_reachable (f q0)) p
        have hp0 : N.pre a p <= M0 p := hf01.1 p
        have hp1 : N.pre a p <= M1 p := hf12.1 p
        have heq1 : M1 p = M0 p - N.pre a p + N.post a p := congrFun hf01.2 p
        have heq2 : M2 p = M1 p - N.pre a p + N.post a p := congrFun hf12.2 p
        cases Nat.lt_or_ge (N.post a p) (N.pre a p) with
        | inl hlt =>
            exfalso
            have hle1 : M1 p + 1 <= M0 p := by
              rw [heq1]
              have hsub : M0 p - N.pre a p + (N.post a p + 1) <= M0 p - N.pre a p + N.pre a p :=
                Nat.add_le_add_left hlt (M0 p - N.pre a p)
              rw [Nat.sub_add_cancel hp0, <- Nat.add_assoc] at hsub
              exact hsub
            have hle2 : M2 p + 1 <= M1 p := by
              rw [heq2]
              have hsub : M1 p - N.pre a p + (N.post a p + 1) <= M1 p - N.pre a p + N.pre a p :=
                Nat.add_le_add_left hlt (M1 p - N.pre a p)
              rw [Nat.sub_add_cancel hp1, <- Nat.add_assoc] at hsub
              exact hsub
            have h2 : 2 <= M0 p := Nat.le_trans (Nat.succ_le_succ (Nat.succ_le_succ (Nat.zero_le (M2 p))))
              (Nat.le_trans (Nat.add_le_add_right hle2 1) hle1)
            exact Nat.not_lt_of_le (Nat.le_trans h2 hm0) (Nat.lt_succ_self 1)
        | inr hge =>
            rw [heq2]
            exact Nat.le_trans hge (Nat.le_add_left (N.post a p) (M1 p - N.pre a p))
      cases hrg.closed_fires (f q2) a (N.fireResult M2 a) (And.intro hen2 rfl) with | intro qr hqr =>
        have hst_rg : (Net.rgOfNet N 1 hkb).Step (f q2) a qr :=
          (hrg.step_iff (f q2) a qr).mpr (And.intro hen2 hqr)
        have hst_A : (m2CandLTS act act).Step q2 a (g qr) := by
          have hs := hg.2.1.2 (f q2) a qr hst_rg
          rw [hg.2.2.1 q2] at hs
          exact hs
        cases act <;> (dsimp only [FinLTS.Step, m2CandLTS, q2, a, act2A, act2B] at hst_A; cases hst_A)

/-- Every deterministic totally reachable implementation of `specM2` embedding into `m2CandLTS`
must actually be isomorphic to it (`m2CandLTS` minimality). -/
theorem m2Cand_minimal_iso_of_leq (firstAct secondAct : Bool) {A : FinLTS 2}
    (hAtr : A.TotallyReachable) (hAdet : A.Deterministic)
    {R : StateRel A.numStates specM2.numStates} (himpl : IsImplRel A specM2 R)
    (hleq : FinLTS.LTSLeq A (m2CandLTS firstAct secondAct)) :
    FinLTS.LTSIso A (m2CandLTS firstAct secondAct) := by
  cases hleq with | intro f hf =>
    have hinit : Membership.mem R (A.init, Fin.mk 0 (by decide)) := by
      cases himpl.1.1 with | intro s0 hs0 =>
        have hs0_eq : s0 = Fin.mk 0 (by decide) := by
          have hm : specM2.init s0 = true := hs0.1
          cases hsval : s0.val with
          | zero => exact Fin.ext hsval
          | succ n =>
              exfalso
              dsimp only [HMTS.IsInit, specM2] at hm
              rw [hsval] at hm; simp at hm
        rw [hs0_eq] at hs0; exact hs0.2
    have hm0 : specM2.Must (Fin.mk 0 (by decide))
        [(act2A, Fin.mk 1 (by decide)), (act2B, Fin.mk 1 (by decide))] := by
      dsimp only [HMTS.Must, specM2]; simp
    cases himpl.2 A.init (Fin.mk 0 (by decide))
        [(act2A, Fin.mk 1 (by decide)), (act2B, Fin.mk 1 (by decide))] hinit hm0 with | intro br0 hbr0 =>
      cases hbr0.2 with | intro q1 hq1 =>
        let z0 : Fin (m2CandLTS firstAct secondAct).numStates := Fin.mk 0 (Nat.zero_lt_succ 2)
        let z1 : Fin (m2CandLTS firstAct secondAct).numStates :=
          Fin.mk 1 (Nat.succ_lt_succ (Nat.zero_lt_succ 1))
        let z2 : Fin (m2CandLTS firstAct secondAct).numStates := Fin.mk 2 (Nat.lt_succ_self 2)
        have hstep0 : (m2CandLTS firstAct secondAct).Step z0 br0.1 (f q1) := by
          change (m2CandLTS firstAct secondAct).Step (m2CandLTS firstAct secondAct).init br0.1 (f q1)
          rw [<- hf.1]; exact hf.2 A.init br0.1 q1 hq1.1
        have ha0_eq : br0.1 = (if firstAct then act2B else act2A) /\ f q1 = z1 := by
          dsimp only [FinLTS.Step, m2CandLTS, z0] at hstep0
          simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hstep0
          cases hstep0 with
          | inl h =>
              exact And.intro (Fin.ext (by cases firstAct <;> exact h.1.2)) (Fin.ext h.2)
          | inr h => cases h.1.1
        have hs1_eq : br0.2 = Fin.mk 1 (by decide) := by
          cases List.mem_cons.mp hbr0.1 with
          | inl heq => rw [heq]
          | inr htail =>
              cases List.mem_cons.mp htail with
              | inl heq => rw [heq]
              | inr hnil => cases hnil
        have hq1_r : Membership.mem R (q1, Fin.mk 1 (by decide)) := by
          rw [<- hs1_eq]; exact hq1.2
        have hm1 : specM2.Must (Fin.mk 1 (by decide))
            [(act2A, Fin.mk 2 (by decide)), (act2B, Fin.mk 2 (by decide))] := by
          dsimp only [HMTS.Must, specM2]; simp
        cases himpl.2 q1 (Fin.mk 1 (by decide))
            [(act2A, Fin.mk 2 (by decide)), (act2B, Fin.mk 2 (by decide))] hq1_r hm1 with | intro br1 hbr1 =>
          cases hbr1.2 with | intro q2 hq2 =>
            have hstep1 : (m2CandLTS firstAct secondAct).Step z1 br1.1 (f q2) := by
              rw [<- ha0_eq.2]; exact hf.2 q1 br1.1 q2 hq2.1
            have ha1_eq : br1.1 = (if secondAct then act2B else act2A) /\ f q2 = z2 := by
              dsimp only [FinLTS.Step, m2CandLTS, z1] at hstep1
              simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hstep1
              cases hstep1 with
              | inl h => cases h.1.1
              | inr h =>
                  exact And.intro (Fin.ext (by cases secondAct <;> exact h.1.2)) (Fin.ext h.2)
            let g : Fin (m2CandLTS firstAct secondAct).numStates -> Fin A.numStates := fun i =>
              match i.val with | 0 => A.init | 1 => q1 | _ => q2
            have hg_hom : FinLTS.LTSHom (m2CandLTS firstAct secondAct) A g := by
              refine And.intro rfl (fun x act y hs => ?_)
              have hcases : (x.val = 0 /\ act = (if firstAct then act2B else act2A) /\ y.val = 1) \/
                  (x.val = 1 /\ act = (if secondAct then act2B else act2A) /\ y.val = 2) := by
                dsimp only [FinLTS.Step, m2CandLTS] at hs
                simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hs
                cases hs with
                | inl h =>
                    exact Or.inl (And.intro h.1.1
                      (And.intro (Fin.ext (by cases firstAct <;> exact h.1.2)) h.2))
                | inr h =>
                    exact Or.inr (And.intro h.1.1
                      (And.intro (Fin.ext (by cases secondAct <;> exact h.1.2)) h.2))
              cases hcases with
              | inl h0 =>
                  rw [show g x = A.init from by dsimp only [g]; rw [h0.1]; rfl]
                  rw [show g y = q1 from by dsimp only [g]; rw [h0.2.2]; rfl]
                  rw [h0.2.1, <- ha0_eq.1]; exact hq1.1
              | inr h1 =>
                  rw [show g x = q1 from by dsimp only [g]; rw [h1.1]; rfl]
                  rw [show g y = q2 from by dsimp only [g]; rw [h1.2.2]; rfl]
                  rw [h1.2.1, <- ha1_eq.1]; exact hq2.1
            have hprop := m2Cand_props firstAct secondAct
            exact FinLTS.lem3_lts_antisymm_iso hAtr hAdet hprop.2.2.2.2.1 hprop.2.2.2.2.2
              (Exists.intro f hf) (Exists.intro g hg_hom)

/-- `k = 2` vs `k = 1` separation on `specM2`: `realiseMTS 2 _ specM2` finds `4` pairwise
non-isomorphic realisations (`aa`, `ab`, `ba`, `bb`), whereas `realiseMTS 1 _ specM2` finds the
`2` `1`-bounded realisations (`ab`, `ba`) and produces no `1`-bounded witness isomorphic to `aa` or `bb`. -/
theorem specM2_k1_vs_k2_separation :
    (Exists fun c00 : SynthCand 2 specM2.numStates =>
     Exists fun c01 : SynthCand 2 specM2.numStates =>
     Exists fun c10 : SynthCand 2 specM2.numStates =>
     Exists fun c11 : SynthCand 2 specM2.numStates =>
      Membership.mem (realiseMTS 2 (Nat.zero_lt_succ 1) specM2) c00 /\
      Membership.mem (realiseMTS 2 (Nat.zero_lt_succ 1) specM2) c01 /\
      Membership.mem (realiseMTS 2 (Nat.zero_lt_succ 1) specM2) c10 /\
      Membership.mem (realiseMTS 2 (Nat.zero_lt_succ 1) specM2) c11 /\
      FinLTS.LTSIso c00.1 (m2CandLTS false false) /\
      FinLTS.LTSIso c01.1 (m2CandLTS false true) /\
      FinLTS.LTSIso c10.1 (m2CandLTS true false) /\
      FinLTS.LTSIso c11.1 (m2CandLTS true true) /\
      Not (FinLTS.LTSIso c00.1 c01.1) /\ Not (FinLTS.LTSIso c00.1 c10.1) /\
      Not (FinLTS.LTSIso c00.1 c11.1) /\ Not (FinLTS.LTSIso c01.1 c10.1) /\
      Not (FinLTS.LTSIso c01.1 c11.1) /\ Not (FinLTS.LTSIso c10.1 c11.1)) /\
    (Exists fun d01 : SynthCand 2 specM2.numStates =>
     Exists fun d10 : SynthCand 2 specM2.numStates =>
      Membership.mem (realiseMTS 1 (Nat.zero_lt_succ 0) specM2) d01 /\
      Membership.mem (realiseMTS 1 (Nat.zero_lt_succ 0) specM2) d10 /\
      FinLTS.LTSIso d01.1 (m2CandLTS false true) /\
      FinLTS.LTSIso d10.1 (m2CandLTS true false) /\
      Not (FinLTS.LTSIso d01.1 d10.1)) /\
    (forall cr : SynthCand 2 specM2.numStates,
      Membership.mem (realiseMTS 1 (Nat.zero_lt_succ 0) specM2) cr ->
      Not (FinLTS.LTSIso cr.1 (m2CandLTS false false)) /\
      Not (FinLTS.LTSIso cr.1 (m2CandLTS true true))) := by
  have hk1 := Nat.zero_lt_succ 0
  have hk2 := Nat.zero_lt_succ 1
  have wit_of_cand : forall (k : Nat) (hk : 0 < k) (a1 a2 : Bool)
      (hkb : (m2CandNet a1 a2).IsKBounded k),
      Exists fun cr : SynthCand 2 specM2.numStates =>
        Membership.mem (realiseMTS k hk specM2) cr /\ FinLTS.LTSIso cr.1 (m2CandLTS a1 a2) := by
    intro k hk a1 a2 hkb
    have hp := m2Cand_props a1 a2
    have hiso := isReachGraph_unique_iso hp.2.1 (Net.rgOfNet_isReachGraph (m2CandNet a1 a2) k hkb)
    cases hiso with | intro f hf => cases hf with | intro g hg =>
      let R_rg := imageRel f (m2CandRel a1 a2)
      have himpl_rg : IsImplRel (Net.rgOfNet (m2CandNet a1 a2) k hkb) specM2 R_rg := by
        have hinit : HasInitPair (Net.rgOfNet (m2CandNet a1 a2) k hkb) specM2 R_rg := by
          cases hp.2.2.1.1.1 with | intro s0 hs0 =>
            refine Exists.intro s0 (And.intro hs0.1 ?_)
            rw [<- hg.1.1]
            exact (mem_imageRel_iff f _ (f (m2CandLTS a1 a2).init) s0).mpr
              (Exists.intro (m2CandLTS a1 a2).init (And.intro rfl hs0.2))
        have hsim : IsSimClosed (Net.rgOfNet (m2CandNet a1 a2) k hkb) specM2 R_rg := by
          intro qrg s act qrg' hqs hst
          cases (mem_imageRel_iff f _ qrg s).mp hqs with | intro q hq =>
            have hst1 : (m2CandLTS a1 a2).Step q act (g qrg') := by
              have hg1 := hg.2.1.2 qrg act qrg' hst
              rw [<- hq.1, hg.2.2.1 q] at hg1; exact hg1
            cases hp.2.2.1.1.2 q s act (g qrg') hq.2 hst1 with | intro s' hs' =>
              exact Exists.intro s' (And.intro hs'.1 ((mem_imageRel_iff f _ qrg' s').mpr
                (Exists.intro (g qrg') (And.intro (hg.2.2.2 qrg') hs'.2))))
        have hmust : MustSatisfied (Net.rgOfNet (m2CandNet a1 a2) k hkb) specM2 R_rg := by
          intro qrg s D hqs hM
          cases (mem_imageRel_iff f _ qrg s).mp hqs with | intro q hq =>
            cases hp.2.2.1.2 q s D hq.2 hM with | intro br hbr => cases hbr.2 with | intro q' hq' =>
              refine Exists.intro br (And.intro hbr.1 (Exists.intro (f q') (And.intro ?_ ?_)))
              . rw [<- hq.1]; exact hg.1.2 q br.1 q' hq'.1
              . exact (mem_imageRel_iff f _ (f q') br.2).mpr (Exists.intro q' (And.intro rfl hq'.2))
        exact And.intro (And.intro hinit hsim) hmust
      cases lem18_completeness k hk specM2 (m2CandNet a1 a2) hkb R_rg himpl_rg with | intro cr hcr =>
        have hsnd := lem16_soundness k hk specM2 hcr.1
        cases hsnd.1 with | intro P hP => cases hP with | intro N hN => cases hN with | intro hkbN hisoN =>
          have hrgN := lem5_rg_properties (Net.rgOfNet_isReachGraph N k hkbN)
          have htr_cr : cr.1.TotallyReachable := FinLTS.ltsIso_totallyReachable (FinLTS.ltsIso_symm hisoN) hrgN.1
          have hdet_cr : cr.1.Deterministic := FinLTS.ltsIso_deterministic (FinLTS.ltsIso_symm hisoN) hrgN.2
          have hleq_cr : FinLTS.LTSLeq cr.1 (m2CandLTS a1 a2) := by
            cases hcr.2 with | intro fC hfC =>
              exact Exists.intro (fun q => g (fC q)) (FinLTS.ltsHom_comp hfC.1 hg.2.1)
          exact Exists.intro cr (And.intro hcr.1
            (m2Cand_minimal_iso_of_leq a1 a2 htr_cr hdet_cr hsnd.2.1 hleq_cr))
  have h2_of : forall a1 a2 : Bool, (m2CandNet a1 a2).IsKBounded 2 := by
    intro a1 a2 M hM p
    have hp := (m2Cand_props a1 a2).1 M hM p
    cases a1 <;> cases a2
    all_goals
      exact Nat.le_trans hp (by decide)
  cases wit_of_cand 2 hk2 false false (h2_of false false) with | intro c00 hc00 =>
    cases wit_of_cand 2 hk2 false true (h2_of false true) with | intro c01 hc01 =>
      cases wit_of_cand 2 hk2 true false (h2_of true false) with | intro c10 hc10 =>
        cases wit_of_cand 2 hk2 true true (h2_of true true) with | intro c11 hc11 =>
          cases wit_of_cand 1 hk1 false true (m2Cand_props false true).1 with | intro d01 hd01 =>
            cases wit_of_cand 1 hk1 true false (m2Cand_props true false).1 with | intro d10 hd10 =>
              have pni := m2Cand_pairwise_noniso
              have niso : forall {X Y A B : FinLTS 2},
                  FinLTS.LTSIso X A -> FinLTS.LTSIso Y B -> Not (FinLTS.LTSIso A B) ->
                  Not (FinLTS.LTSIso X Y) := fun hXA hYB hn hXY =>
                hn (FinLTS.ltsIso_trans (FinLTS.ltsIso_symm hXA) (FinLTS.ltsIso_trans hXY hYB))
              refine And.intro ?_ (And.intro ?_ ?_)
              . refine Exists.intro c00 (Exists.intro c01 (Exists.intro c10 (Exists.intro c11 ?_)))
                exact And.intro hc00.1 (And.intro hc01.1 (And.intro hc10.1 (And.intro hc11.1
                  (And.intro hc00.2 (And.intro hc01.2 (And.intro hc10.2 (And.intro hc11.2
                    (And.intro (niso hc00.2 hc01.2 pni.1)
                    (And.intro (niso hc00.2 hc10.2 pni.2.1)
                    (And.intro (niso hc00.2 hc11.2 pni.2.2.1)
                    (And.intro (niso hc01.2 hc10.2 pni.2.2.2.1)
                    (And.intro (niso hc01.2 hc11.2 pni.2.2.2.2.1)
                               (niso hc10.2 hc11.2 pni.2.2.2.2.2)))))))))))))
              . refine Exists.intro d01 (Exists.intro d10 ?_)
                exact And.intro hd01.1 (And.intro hd10.1 (And.intro hd01.2 (And.intro hd10.2
                  (niso hd01.2 hd10.2 pni.2.2.2.1))))
              intro cr hcr
              have hsnd := lem16_soundness 1 hk1 specM2 hcr
              have hnot_solv : forall b, IsKBoundedSolvable cr.1 1 ->
                  Not (FinLTS.LTSIso cr.1 (m2CandLTS b b)) := fun b hsolv hiso => by
                cases hsolv with | intro P hP => cases hP with | intro N hN => cases hN with | intro hkb hisoN =>
                  exact m2Cand_same_not_1bounded_solvable b
                    (Exists.intro P (Exists.intro N (Exists.intro hkb
                      (FinLTS.ltsIso_trans (FinLTS.ltsIso_symm hiso) hisoN))))
              exact And.intro (hnot_solv false hsnd.1) (hnot_solv true hsnd.1)

/-- Deterministic non-realisability of `specM3` (`Fig. 3-4`): any deterministic implementation
merges the two forced `a`-successors into one state paired with both `s_1` and deadlocked `s_3`,
causing `IsSimClosed` to contradict `MustSatisfied`. -/
theorem specM3_no_det_impl {A : FinLTS 2} (hdet : A.Deterministic) :
    Not (Implements A specM3) := by
  intro himpl
  cases himpl with | intro R hR =>
    have hs0 : Membership.mem R (A.init, Fin.mk 0 (by decide)) := by
      cases hR.1.1 with | intro s0 hs =>
        have heq : s0 = Fin.mk 0 (by decide) := by
          have hm : specM3.init s0 = true := hs.1
          cases hsv : s0.val with
          | zero => exact Fin.ext hsv
          | succ n =>
              exfalso; dsimp only [HMTS.IsInit, specM3] at hm; rw [hsv] at hm; simp at hm
        rw [heq] at hs; exact hs.2
    have hm3 : specM3.Must (Fin.mk 0 (by decide)) [(act2A, Fin.mk 3 (by decide))] := by
      dsimp only [HMTS.Must, specM3]; simp
    have hm1 : specM3.Must (Fin.mk 0 (by decide)) [(act2A, Fin.mk 1 (by decide))] := by
      dsimp only [HMTS.Must, specM3]; simp
    cases hR.2 A.init (Fin.mk 0 (by decide)) [(act2A, Fin.mk 3 (by decide))] hs0 hm3 with
    | intro br3 hbr3 =>
        cases hbr3.2 with | intro q3 hq3 =>
          have hbr3_eq : br3 = (act2A, Fin.mk 3 (by decide)) := List.mem_singleton.mp hbr3.1
          rw [hbr3_eq] at hq3
          cases hR.2 A.init (Fin.mk 0 (by decide)) [(act2A, Fin.mk 1 (by decide))] hs0 hm1 with
          | intro br1 hbr1 =>
              cases hbr1.2 with | intro q1 hq1 =>
                have hbr1_eq : br1 = (act2A, Fin.mk 1 (by decide)) := List.mem_singleton.mp hbr1.1
                rw [hbr1_eq] at hq1
                have hq_eq : q3 = q1 := hdet A.init act2A q3 q1 hq3.1 hq1.1
                rw [<- hq_eq] at hq1
                have hm_s1 : specM3.Must (Fin.mk 1 (by decide))
                    [(act2A, Fin.mk 4 (by decide)), (act2A, Fin.mk 2 (by decide)),
                     (act2B, Fin.mk 6 (by decide))] := by
                  dsimp only [HMTS.Must, specM3]; simp
                cases hR.2 q3 (Fin.mk 1 (by decide)) _ hq1.2 hm_s1 with | intro br' hbr' =>
                  cases hbr'.2 with | intro q' hq' =>
                    cases hR.1.2 q3 (Fin.mk 3 (by decide)) br'.1 q' hq3.2 hq'.1 with | intro s' hs' =>
                      have hfalse : specM3.may (Fin.mk 3 (by decide)) br'.1 s' = true := hs'.1
                      have hno : forall a s1, specM3.may (Fin.mk 3 (by decide)) a s1 = false := by
                        decide
                      rw [hno br'.1 s'] at hfalse; cases hfalse

/-- Universal empty output for `specM3`: `realiseMTS k hk specM3 = []` for every `k >= 1`. -/
theorem specM3_empty_all_k (k : Nat) (hk : 0 < k) : realiseMTS k hk specM3 = [] := by
  refine (cor19_empty_iff_no_kBounded_realisation k hk specM3).mpr (fun P N hkb => ?_)
  exact specM3_no_det_impl (lem5_rg_properties (Net.rgOfNet_isReachGraph N k hkb)).2

/-- `4`-state `3`-edge LTS witnessing Petri net realisability of modified `specM3Prime`:
`0 -a-> 1`, `0 -b-> 2`, `1 -b-> 3`. -/
def m3pWitnessLTS : FinLTS 2 where
  numStates := 4
  init := Fin.mk 0 (by decide)
  edge := fun q a q' =>
    (decide (q.val = 0) && decide (a.val = 0) && decide (q'.val = 1)) ||
    (decide (q.val = 0) && decide (a.val = 1) && decide (q'.val = 2)) ||
    (decide (q.val = 1) && decide (a.val = 1) && decide (q'.val = 3))

/-- `2`-place `1`-bounded Petri net solving `m3pWitnessLTS` (with self-loop on `a` in place `1`
blocking `a` after `b` at state `2`). -/
def m3pWitnessNet : Net 2 2 where
  init := fun _ => 1
  pre := fun t p => match t.val, p.val with | 0, 0 => 1 | 0, 1 => 1 | 1, 1 => 1 | _, _ => 0
  post := fun t p => match t.val, p.val with | 0, 1 => 1 | _, _ => 0

/-- Marking assignment for `m3pWitnessNet` matching `m3pWitnessLTS`. -/
def m3pWitnessMark (q : Fin m3pWitnessLTS.numStates) : MS 2 :=
  fun p => match q.val, p.val with | 0, _ => 1 | 1, 1 => 1 | 2, 0 => 1 | _, _ => 0

/-- `specM3Prime` is realised by `1`-bounded `m3pWitnessNet` (`4` states, `3` edges), and
`realiseMTS 1 _ specM3Prime` is non-empty. -/
theorem specM3Prime_realisable_k1 :
    m3pWitnessLTS.numStates = 4 /\
    (allEdgesList m3pWitnessLTS).length = 3 /\
    m3pWitnessNet.IsKBounded 1 /\
    IsReachGraph m3pWitnessNet m3pWitnessLTS m3pWitnessMark /\
    Implements m3pWitnessLTS specM3Prime /\
    Not (realiseMTS 1 (Nat.zero_lt_succ 0) specM3Prime = []) := by
  have h1 := Nat.zero_lt_succ 0
  have hcard : m3pWitnessLTS.numStates = 4 /\ (allEdgesList m3pWitnessLTS).length = 3 := by decide
  have hkb : m3pWitnessNet.IsKBounded 1 := (Net.isKBoundedB_eq_true_iff m3pWitnessNet 1).mp (by decide)
  have hrg : IsReachGraph m3pWitnessNet m3pWitnessLTS m3pWitnessMark :=
    isReachGraph_of_boolTable (by decide) (by decide) (by decide) (by decide) (by decide)
  let rel3p : StateRel m3pWitnessLTS.numStates specM3Prime.numStates :=
    [ (Fin.mk 0 (by decide), Fin.mk 0 (by decide)),
      (Fin.mk 1 (by decide), Fin.mk 1 (by decide)),
      (Fin.mk 2 (by decide), Fin.mk 5 (by decide)),
      (Fin.mk 3 (by decide), Fin.mk 6 (by decide)) ]
  have himpl : Implements m3pWitnessLTS specM3Prime :=
    Exists.intro rel3p ((isImplRelB_eq_true_iff m3pWitnessLTS specM3Prime rel3p).mp (by decide))
  have hrg_impl := implements_of_ltsIso
    (isReachGraph_unique_iso hrg (Net.rgOfNet_isReachGraph m3pWitnessNet 1 hkb)) himpl
  have hne : Not (realiseMTS 1 h1 specM3Prime = []) :=
    (cor19_equiv 1 h1 specM3Prime).mpr
      (Exists.intro 2 (Exists.intro m3pWitnessNet (Exists.intro hkb hrg_impl)))
  exact And.intro hcard.1 (And.intro hcard.2 (And.intro hkb (And.intro hrg (And.intro himpl hne))))

/-! ## Section 4: Figure 7 Non-Minimal Region (`r_7`) and `k = 2` vs `k = 3` Synthesis -/

/-- `7`-state `6`-edge LTS from Figure 7 (`q0 -a-> q1 -b-> q2 -b-> q3 -a-> q4 -a-> q5`, `q2 -a-> q6`). -/
def fig7LTS : FinLTS 2 where
  numStates := 7
  init := Fin.mk 0 (by decide)
  edge := fun q a q' =>
    (decide (q.val = 0) && decide (a.val = 0) && decide (q'.val = 1)) ||
    (decide (q.val = 1) && decide (a.val = 1) && decide (q'.val = 2)) ||
    (decide (q.val = 2) && decide (a.val = 1) && decide (q'.val = 3)) ||
    (decide (q.val = 3) && decide (a.val = 0) && decide (q'.val = 4)) ||
    (decide (q.val = 4) && decide (a.val = 0) && decide (q'.val = 5)) ||
    (decide (q.val = 2) && decide (a.val = 0) && decide (q'.val = 6))

/-- Helper building a vector over `Fin fig7LTS.numStates`. -/
def mkVec7 (a b c d e f g : Nat) : Fin fig7LTS.numStates -> Nat :=
  fun q => match q.val with | 0 => a | 1 => b | 2 => c | 3 => d | 4 => e | 5 => f | _ => g

/-- Minimal region `r_1 = (1,0,1,2,1,0,0)` of `fig7LTS` (`Sec. 6`). -/
def fig7_r1 : Fin fig7LTS.numStates -> Nat := mkVec7 1 0 1 2 1 0 0
/-- Minimal region `r_2 = (2,2,1,0,0,0,1)` of `fig7LTS` (`Sec. 6`). -/
def fig7_r2 : Fin fig7LTS.numStates -> Nat := mkVec7 2 2 1 0 0 0 1
/-- Minimal region `r_3 = (1,2,1,0,1,2,2)` of `fig7LTS` (`Sec. 6`). -/
def fig7_r3 : Fin fig7LTS.numStates -> Nat := mkVec7 1 2 1 0 1 2 2
/-- Minimal region `r_4 = (0,2,1,0,2,4,3)` of `fig7LTS` (`Sec. 6`). -/
def fig7_r4 : Fin fig7LTS.numStates -> Nat := mkVec7 0 2 1 0 2 4 3
/-- Minimal region `r_5 = (0,1,1,1,2,3,2)` of `fig7LTS` (`Sec. 6`). -/
def fig7_r5 : Fin fig7LTS.numStates -> Nat := mkVec7 0 1 1 1 2 3 2
/-- Minimal region `r_6 = (0,0,1,2,2,2,1)` of `fig7LTS` (`Sec. 6`). -/
def fig7_r6 : Fin fig7LTS.numStates -> Nat := mkVec7 0 0 1 2 2 2 1
/-- Non-minimal `3`-bounded separating region `r_7 = (3,2,2,2,1,0,1)` (`r_1 <= r_7`, prevents `b` at `q_6`). -/
def fig7_r7 : Fin fig7LTS.numStates -> Nat := mkVec7 3 2 2 2 1 0 1

/-- Every `r_1..r_6` is a valid region of `fig7LTS` whose threshold `mu_r(b)` fails to block `b` at
`q_6`, whereas non-minimal `r_7` (`r_1 <= r_7`) blocks `b` at `q_6` (`1 < 2`). -/
theorem fig7_minimal_regions_and_r7 :
    IsRegion fig7LTS 4 fig7_r1 /\ IsRegion fig7LTS 4 fig7_r2 /\ IsRegion fig7LTS 4 fig7_r3 /\
    IsRegion fig7LTS 4 fig7_r4 /\ IsRegion fig7LTS 4 fig7_r5 /\ IsRegion fig7LTS 4 fig7_r6 /\
    IsRegion fig7LTS 3 fig7_r7 /\
    (forall q, fig7_r1 q <= fig7_r7 q) /\
    Not (IsMinimalRegion fig7LTS 3 fig7_r7) /\
    muNat fig7LTS fig7_r1 act2B 4 <= fig7_r1 (Fin.mk 6 (by decide)) /\
    muNat fig7LTS fig7_r2 act2B 4 <= fig7_r2 (Fin.mk 6 (by decide)) /\
    muNat fig7LTS fig7_r3 act2B 4 <= fig7_r3 (Fin.mk 6 (by decide)) /\
    muNat fig7LTS fig7_r4 act2B 4 <= fig7_r4 (Fin.mk 6 (by decide)) /\
    muNat fig7LTS fig7_r5 act2B 4 <= fig7_r5 (Fin.mk 6 (by decide)) /\
    muNat fig7LTS fig7_r6 act2B 4 <= fig7_r6 (Fin.mk 6 (by decide)) /\
    fig7_r7 (Fin.mk 6 (by decide)) < muNat fig7LTS fig7_r7 act2B 3 := by
  have hr1 : IsRegion fig7LTS 4 fig7_r1 := decideIsRegion fig7LTS 4 fig7_r1 (by decide)
  have hr1_3 : IsRegion fig7LTS 3 fig7_r1 := decideIsRegion fig7LTS 3 fig7_r1 (by decide)
  have hr2 : IsRegion fig7LTS 4 fig7_r2 := decideIsRegion fig7LTS 4 fig7_r2 (by decide)
  have hr3 : IsRegion fig7LTS 4 fig7_r3 := decideIsRegion fig7LTS 4 fig7_r3 (by decide)
  have hr4 : IsRegion fig7LTS 4 fig7_r4 := decideIsRegion fig7LTS 4 fig7_r4 (by decide)
  have hr5 : IsRegion fig7LTS 4 fig7_r5 := decideIsRegion fig7LTS 4 fig7_r5 (by decide)
  have hr6 : IsRegion fig7LTS 4 fig7_r6 := decideIsRegion fig7LTS 4 fig7_r6 (by decide)
  have hr7 : IsRegion fig7LTS 3 fig7_r7 := decideIsRegion fig7LTS 3 fig7_r7 (by decide)
  have hle : forall q, fig7_r1 q <= fig7_r7 q := by decide
  have hnot_min : Not (IsMinimalRegion fig7LTS 3 fig7_r7) := fun hmin => by
    have heq := hmin.2.2 fig7_r1 hr1_3 (Exists.intro (Fin.mk 0 (by decide)) (by decide)) hle
      (Fin.mk 0 (by decide))
    have h13 : (1 : Nat) = 3 := heq
    cases h13
  exact And.intro hr1 (And.intro hr2 (And.intro hr3 (And.intro hr4 (And.intro hr5
    (And.intro hr6 (And.intro hr7 (And.intro hle (And.intro hnot_min (by decide)))))))))

/-- Exhaustive check over `allRegions fig7LTS 2`: NO `2`-bounded region blocks `b` at `q_6`. -/
theorem fig7_k2_no_sep :
    (allRegions fig7LTS 2).all (fun r => decide (muNat fig7LTS r act2B 2 <= r (Fin.mk 6 (by decide)))) = true := by
  decide

/-- Impossibility theorem: `fig7LTS` has NO `2`-bounded Petri net solution (`Not (IsKBoundedSolvable fig7LTS 2)`). -/
theorem fig7_not_2bounded_solvable : Not (IsKBoundedSolvable fig7LTS 2) := by
  intro hsolv
  cases hsolv with | intro P hP => cases hP with | intro N hN => cases hN with | intro hkb hiso =>
    cases hiso with | intro f hf => cases hf with | intro g hg =>
      have hrg := Net.rgOfNet_isReachGraph N 2 hkb
      let M : Fin 7 -> MS P := fun q => Net.rgOfNetMark N 2 hkb (f q)
      let q1 : Fin 7 := Fin.mk 1 (by decide)
      let q2 : Fin 7 := Fin.mk 2 (by decide)
      let q6 : Fin 7 := Fin.mk 6 (by decide)
      have h12 : fig7LTS.Step (Fin.mk 1 (by decide)) act2B (Fin.mk 2 (by decide)) := by decide
      have hdis6 : Not (N.Enabled (M q6) act2B) := fun hen => by
        cases hrg.closed_fires (f q6) act2B (N.fireResult (M q6) act2B) (And.intro hen rfl) with
        | intro qr hqr =>
            have hst_rg : (Net.rgOfNet N 2 hkb).Step (f q6) act2B qr :=
              (hrg.step_iff (f q6) act2B qr).mpr (And.intro hen hqr)
            have hst7 : fig7LTS.Step q6 act2B (g qr) := by
              have hs := hg.2.1.2 (f q6) act2B qr hst_rg
              rw [hg.2.2.1 q6] at hs; exact hs
            dsimp only [FinLTS.Step, fig7LTS, q6, act2B] at hst7; cases hst7
      have hex_p : Exists fun p : Fin P => M q6 p < N.pre act2B p := by
        cases decExistsFin P (fun p => M q6 p < N.pre act2B p) (fun _ => inferInstance) with
        | isTrue he => exact he
        | isFalse hn =>
            exfalso; apply hdis6; intro p
            cases Nat.lt_or_ge (M q6 p) (N.pre act2B p) with
            | inl hlt => exact False.elim (hn (Exists.intro p hlt))
            | inr hge => exact hge
      cases hex_p with | intro p hp_lt =>
        let r : Fin fig7LTS.numStates -> Nat := fun q => M q p
        have hr_reg : IsRegion fig7LTS 2 r := by
          refine And.intro (fun q => hkb (M q) (hrg.all_reachable (f q)) p) ?_
          intro a x1 x1' x2 x2' hx1 hx2
          have hf1 : N.Fires (M x1) a (M x1') := (hrg.step_iff (f x1) a (f x1')).mp (hg.1.2 x1 a x1' hx1)
          have hf2 : N.Fires (M x2) a (M x2') := (hrg.step_iff (f x2) a (f x2')).mp (hg.1.2 x2 a x2' hx2)
          rw [int_fire_diff (hf1.1 p) (congrFun hf1.2 p), int_fire_diff (hf2.1 p) (congrFun hf2.2 p)]
        cases allRegions_complete fig7LTS 2 hr_reg with | intro rc hrc =>
          have hall := List.all_eq_true.mp fig7_k2_no_sep rc hrc.1
          have hmu_le : muNat fig7LTS rc act2B 2 <= rc q6 := of_decide_eq_true hall
          have hrc_sound := allRegions_sound fig7LTS 2 hrc.1
          cases muNat_attained hrc_sound.1 (Exists.intro q1 (Exists.intro q2 h12)) with | intro qa hqa =>
            cases hqa with | intro qb hqb =>
              have hfa : N.Fires (M qa) act2B (M qb) :=
                (hrg.step_iff (f qa) act2B (f qb)).mp (hg.1.2 qa act2B qb hqb.1)
              have hpre_le : N.pre act2B p <= rc qa := by rw [hrc.2 qa]; exact hfa.1 p
              rw [<- hqb.2] at hpre_le
              have hbad : N.pre act2B p <= M q6 p := by
                change N.pre act2B p <= r q6
                rw [<- hrc.2 q6]; exact Nat.le_trans hpre_le hmu_le
              exact Nat.not_lt_of_le hbad hp_lt

/-- Complement region `3 - fig7_r1 = (2,3,2,1,2,3,3)` balancing `fig7_r1` within bound `3`. -/
def fig7_r1_comp : Fin fig7LTS.numStates -> Nat :=
  fun q => 3 - fig7_r1 q

/-- Explicit `4`-place `3`-bounded Petri net built from `[fig7_r1, 3 - fig7_r1, fig7_r5, fig7_r7]`
solving `fig7LTS`. -/
def fig7Net4 : Net 4 2 where
  init := fun p => match p.val with | 0 => 1 | 1 => 2 | 2 => 0 | _ => 3
  pre := fun t p =>
    match t.val, p.val with
    | 0, 0 => 1 | 0, 1 => 0 | 0, 2 => 0 | 0, _ => 1
    | _, 0 => 0 | _, 1 => 2 | _, 2 => 1 | _, _ => 2
  post := fun t p =>
    match t.val, p.val with
    | 0, 0 => 0 | 0, 1 => 1 | 0, 2 => 1 | 0, _ => 0
    | _, 0 => 1 | _, 1 => 1 | _, 2 => 1 | _, _ => 2

/-- Marking assignment for `fig7Net4` corresponding to `(r_1, 3 - r_1, r_5, r_7)`. -/
def fig7Mark (q : Fin fig7LTS.numStates) : MS 4 :=
  fun p => match p.val with | 0 => fig7_r1 q | 1 => fig7_r1_comp q | 2 => fig7_r5 q | _ => fig7_r7 q

/-- `fig7LTS` IS `3`-bounded Petri net solvable (`fig7Net4` witness using non-minimal `r_7`),
contrasting `fig7_not_2bounded_solvable`. -/
theorem fig7_3bounded_solvable :
    fig7Net4.IsKBounded 3 /\
    IsReachGraph fig7Net4 fig7LTS fig7Mark /\
    IsKBoundedSolvable fig7LTS 3 := by
  have hkb : fig7Net4.IsKBounded 3 := (Net.isKBoundedB_eq_true_iff fig7Net4 3).mp (by decide)
  have hrg : IsReachGraph fig7Net4 fig7LTS fig7Mark :=
    isReachGraph_of_boolTable (by decide) (by decide) (by decide) (by decide) (by decide)
  have hiso := isReachGraph_unique_iso hrg (Net.rgOfNet_isReachGraph fig7Net4 3 hkb)
  exact And.intro hkb (And.intro hrg (Exists.intro 4 (Exists.intro fig7Net4 (Exists.intro hkb hiso))))

/-! ## Section 5: Hypothesis Guards, Negative Controls, and Unified Atlas -/

/-- `0`-place Petri net with unconstrained transitions (vacuously `k`-bounded). -/
def emptyPlaceNet (numAct : Nat) : Net 0 numAct where
  init := Fin.elim0
  pre := fun _ => Fin.elim0
  post := fun _ => Fin.elim0

/-- **Negative Control 1 (`Sigma_active(A)` Guard):** Without inactive-action blocking (`pre = k + 1`),
`emptyPlaceNet 1` fires transition `0` in its `1`-state reachability graph and fails to solve
`trivialLTS 1`, contrasting `trivialBlockingNet_kBounded_and_solves`. -/
theorem emptyPlaceNet_fails_trivialLTS (k : Nat) :
    (emptyPlaceNet 1).IsKBounded k /\
    Not (FinLTS.LTSIso (trivialLTS 1)
      (Net.rgOfNet (emptyPlaceNet 1) k (fun _ _ p => Fin.elim0 p))) := by
  have hkb : (emptyPlaceNet 1).IsKBounded k := fun _ _ p => Fin.elim0 p
  refine And.intro hkb (fun hiso => ?_)
  cases hiso with | intro f hf => cases hf with | intro g hg =>
    have hrg := Net.rgOfNet_isReachGraph (emptyPlaceNet 1) k hkb
    let q0 : Fin (Net.rgOfNet (emptyPlaceNet 1) k hkb).numStates :=
      (Net.rgOfNet (emptyPlaceNet 1) k hkb).init
    let a0 : Fin 1 := Fin.mk 0 (by decide)
    have hen : (emptyPlaceNet 1).Enabled (Net.rgOfNetMark (emptyPlaceNet 1) k hkb q0) a0 :=
      fun p => Fin.elim0 p
    cases hrg.closed_fires q0 a0 _ (And.intro hen rfl) with | intro q' hq' =>
      have hst_rg : (Net.rgOfNet (emptyPlaceNet 1) k hkb).Step q0 a0 q' :=
        (hrg.step_iff q0 a0 q').mpr (And.intro hen hq')
      have hst_triv := hg.2.1.2 q0 a0 q' hst_rg
      cases hst_triv

/-- Unreachable `2`-state counterexample LTS (`init = 0`, edge `1 -a-> 1`). -/
def unreachableCounterex : FinLTS 1 where
  numStates := 2
  init := Fin.mk 0 (by decide)
  edge := fun q _ q' => decide (q.val = 1) && decide (q'.val = 1)

/-- **Negative Control 2 (`TotallyReachable` Guard in `Theorem 11`):** Removing total
reachability breaks `A <= RG(SN_k(A))`: `unreachableCounterex` embeds no edge into the deadlocked
`1`-state `RG(SN_1(unreachableCounterex))`. -/
theorem thm11_fails_without_totallyReachable :
    Not unreachableCounterex.TotallyReachable /\
    Not (FinLTS.LTSLeq unreachableCounterex
      (Net.rgOfNet (snNet unreachableCounterex 1) 1
        (lem10_sn_kBounded unreachableCounterex (Nat.zero_lt_succ 0)))) := by
  have hnot_tr : Not unreachableCounterex.TotallyReachable := by decide
  have hno_leq : Not (FinLTS.LTSLeq unreachableCounterex
      (Net.rgOfNet (snNet unreachableCounterex 1) 1
        (lem10_sn_kBounded unreachableCounterex (Nat.zero_lt_succ 0)))) := by
    decide
  exact And.intro hnot_tr hno_leq

/-- **Negative Control 3 (`N.IsKBounded k` Guard in `Lemma 18`):** `m2CandNet false false`
is a valid `2`-bounded Petri net implementing `specM2` whose reachability graph is NOT embedded
in any `1`-bounded `RealiseMTS(1, specM2)` candidate. -/
theorem lem18_requires_kBounded_guard :
    (m2CandNet false false).IsKBounded 2 /\
    Not ((m2CandNet false false).IsKBounded 1) /\
    Implements (m2CandLTS false false) specM2 /\
    forall cr : SynthCand 2 specM2.numStates,
      Membership.mem (realiseMTS 1 (Nat.zero_lt_succ 0) specM2) cr ->
      Not (FinLTS.LTSLeq cr.1 (m2CandLTS false false)) := by
  have h1 := Nat.zero_lt_succ 0
  have hp := m2Cand_props false false
  have hnot1 : Not ((m2CandNet false false).IsKBounded 1) :=
    fun hkb1 => by
      have hbad := (Net.isKBoundedB_eq_true_iff (m2CandNet false false) 1).mpr hkb1
      have hf : (m2CandNet false false).isKBoundedB 1 = false := by decide
      rw [hf] at hbad; cases hbad
  refine And.intro hp.1 (And.intro hnot1 (And.intro hp.2.2.2.1 (fun cr hcr hleq => ?_)))
  have hsnd := lem16_soundness 1 h1 specM2 hcr
  cases hsnd.1 with | intro P hP => cases hP with | intro N hN => cases hN with | intro hkb hiso =>
    have hrg := lem5_rg_properties (Net.rgOfNet_isReachGraph N 1 hkb)
    have htr_cr : cr.1.TotallyReachable := FinLTS.ltsIso_totallyReachable (FinLTS.ltsIso_symm hiso) hrg.1
    have hdet_cr : cr.1.Deterministic := FinLTS.ltsIso_deterministic (FinLTS.ltsIso_symm hiso) hrg.2
    have hiso_aa := m2Cand_minimal_iso_of_leq false false htr_cr hdet_cr hsnd.2.1 hleq
    exact (specM2_k1_vs_k2_separation.2.2 cr hcr).1 hiso_aa

/-- **Negative Control 4 (`minExpansions` Minimality Guard):** Adding a strictly redundant pair
produces a non-minimal expansion relation in `RE` that `minExpansions` excludes. -/
theorem minExpansions_excludes_nonminimal :
    let B : FinLTS 2 := m3pWitnessLTS
    let R_min : StateRel B.numStates specM3Prime.numStates :=
      [ (Fin.mk 0 (by decide), Fin.mk 0 (by decide)),
        (Fin.mk 1 (by decide), Fin.mk 1 (by decide)),
        (Fin.mk 2 (by decide), Fin.mk 5 (by decide)),
        (Fin.mk 3 (by decide), Fin.mk 6 (by decide)) ]
    let R_big : StateRel B.numStates specM3Prime.numStates :=
      relInsert R_min (Fin.mk 3 (by decide), Fin.mk 5 (by decide))
    IsExpansionRel B specM3Prime R_min /\
    IsExpansionRel B specM3Prime R_big /\
    RelStrictSub R_min R_big /\
    Not (Membership.mem (minExpansions B specM3Prime R_min) R_big) := by
  let B : FinLTS 2 := m3pWitnessLTS
  let R_min : StateRel B.numStates specM3Prime.numStates :=
    [ (Fin.mk 0 (by decide), Fin.mk 0 (by decide)),
      (Fin.mk 1 (by decide), Fin.mk 1 (by decide)),
      (Fin.mk 2 (by decide), Fin.mk 5 (by decide)),
      (Fin.mk 3 (by decide), Fin.mk 6 (by decide)) ]
  let R_big : StateRel B.numStates specM3Prime.numStates :=
    relInsert R_min (Fin.mk 3 (by decide), Fin.mk 5 (by decide))
  have h1 : IsExpansionRel B specM3Prime R_min := (isExpansionRelB_eq_true_iff _ _ _).mp (by decide)
  have h2 : IsExpansionRel B specM3Prime R_big := (isExpansionRelB_eq_true_iff _ _ _).mp (by decide)
  have hs : RelStrictSub R_min R_big := (relStrictSubB_eq_true_iff _ _).mp (by decide)
  have hnot : Not (Membership.mem (minExpansions B specM3Prime R_min) R_big) := fun hmem => by
    have hback := minExpansions_is_minimal B specM3Prime R_min R_big R_min hmem h1
      (fun _ _ hm => hm) hs.1
    exact hs.2 hback
  exact And.intro h1 (And.intro h2 (And.intro hs hnot))

/-- Trivial `1`-state hMTS with no must-edges, demonstrating the fuel bridge `realiseMTS_eq_of_fuel_some`. -/
def trivialNoMustHMTS : HMTS 1 where
  numStates := 1
  init := fun _ => true
  may := fun _ _ _ => false
  mustEdges := fun _ => []

/-- Concrete verification of `realiseMTS_eq_of_fuel_some` on `trivialNoMustHMTS` (`fuel = 1`). -/
theorem realiseMTS_fuel_bridge_sanity :
    trivialNoMustHMTS.Valid /\
    realiseMTS 1 (Nat.zero_lt_succ 0) trivialNoMustHMTS =
      [Sigma.mk (trivialLTS 1) [((trivialLTS 1).init, Fin.mk 0 (by decide))]] := by
  have h1 := Nat.zero_lt_succ 0
  have hv : trivialNoMustHMTS.Valid := by decide
  have hf : realiseMTSFuel? 1 h1 1 trivialNoMustHMTS =
      some [Sigma.mk (trivialLTS 1) [((trivialLTS 1).init, Fin.mk 0 (by decide))]] := by
    rfl
  exact And.intro hv (realiseMTS_eq_of_fuel_some 1 h1 trivialNoMustHMTS hf)

/-- Unified formalization atlas bundling all core *CONCUR 2017* theorems (`Lem. 2-18`, `Thm. 11`,
`Cor. 19`), paper figure witnesses (`Fig. 1-7`), and hypothesis negative controls. -/
structure SchlachterW17Atlas : Prop where
  lem2_hom_unique : forall (numAct : Nat) (A B : FinLTS numAct),
    A.TotallyReachable -> B.Deterministic ->
    forall (f f' : Fin A.numStates -> Fin B.numStates),
      FinLTS.LTSHom A B f -> FinLTS.LTSHom A B f' -> forall q, f q = f' q
  lem3_antisymm : forall (numAct : Nat) (A B : FinLTS numAct),
    A.TotallyReachable -> A.Deterministic -> B.TotallyReachable -> B.Deterministic ->
    FinLTS.LTSLeq A B -> FinLTS.LTSLeq B A -> FinLTS.LTSIso A B
  lem5_rg_props : forall (P numAct : Nat) (N : Net P numAct) (rg : FinLTS numAct)
    (mark : Fin rg.numStates -> MS P),
    IsReachGraph N rg mark -> rg.TotallyReachable /\ rg.Deterministic
  lem6_finite_rgs : forall (P numAct k : Nat), 0 < k -> forall (N : Net P numAct)
    (hkb : N.IsKBounded k),
    Exists fun mask => Exists fun hkb' : (netOfMask k numAct mask).IsKBounded k =>
      FinLTS.LTSIso (Net.rgOfNet N k hkb) (Net.rgOfNet (netOfMask k numAct mask) k hkb')
  lem8_pullback : forall (numAct : Nat) (A B : FinLTS numAct) (k : Nat)
    (f : Fin A.numStates -> Fin B.numStates),
    FinLTS.LTSHom A B f -> forall r, IsRegion B k r -> IsRegion A k (fun q => r (f q))
  lem10_sn_bounded : forall (numAct : Nat) (A : FinLTS numAct) (k : Nat), 0 < k ->
    (snNet A k).IsKBounded k
  thm11_overapprox : forall (numAct k : Nat) (A : FinLTS numAct) (hk : 0 < k),
    (A.TotallyReachable -> FinLTS.LTSLeq A (Net.rgOfNet (snNet A k) k (lem10_sn_kBounded A hk))) /\
    (forall P (N : Net P numAct) (hN : N.IsKBounded k),
      FinLTS.LTSLeq A (Net.rgOfNet N k hN) ->
      FinLTS.LTSLeq (Net.rgOfNet (snNet A k) k (lem10_sn_kBounded A hk)) (Net.rgOfNet N k hN))
  lem15_terminates : forall (numAct k : Nat) (hk : 0 < k) (M : HMTS numAct),
    realiseMTSFuel? k hk (maxFuel k M) M = some (realiseMTS k hk M)
  lem16_sound : forall (numAct k : Nat) (hk : 0 < k) (M : HMTS numAct)
    (cr : SynthCand numAct M.numStates),
    Membership.mem (realiseMTS k hk M) cr ->
    IsKBoundedSolvable cr.1 k /\ IsImplRel cr.1 M cr.2 /\ Implements cr.1 M
  lem18_complete : forall (numAct P k : Nat) (hk : 0 < k) (M : HMTS numAct)
    (N : Net P numAct) (hkb : N.IsKBounded k)
    (R_N : StateRel (Net.rgOfNet N k hkb).numStates M.numStates),
    IsImplRel (Net.rgOfNet N k hkb) M R_N ->
    Exists fun cr : SynthCand numAct M.numStates =>
      Membership.mem (realiseMTS k hk M) cr /\
      EnrichedLTSLeq cr.1 cr.2 (Net.rgOfNet N k hkb) R_N
  cor19_decide : forall (numAct k : Nat) (hk : 0 < k) (M : HMTS numAct),
    Not (realiseMTS k hk M = []) <->
      Exists fun P : Nat => Exists fun N : Net P numAct =>
        Exists fun hkb : N.IsKBounded k => Implements (Net.rgOfNet N k hkb) M
  fig1_sol : fig1Net.IsKBounded 1 /\ IsReachGraph fig1Net fig1LTS fig1Mark /\
    fig1LTS.numStates = 4 /\ (allEdgesList fig1LTS).length = 5 /\ Implements fig1LTS specM1
  fig2_comp : (allRegions fig2LTS 1).length = 4 /\
    (Net.rgOfNet (snNet fig2LTS 1) 1 (lem10_sn_kBounded fig2LTS (Nat.zero_lt_succ 0))).numStates = 2 /\
    Not (FinLTS.LTSLeq (Net.rgOfNet (snNet fig2LTS 1) 1 (lem10_sn_kBounded fig2LTS (Nat.zero_lt_succ 0))) fig2LTS)
  m1_witness : Not (realiseMTS 1 (Nat.zero_lt_succ 0) specM1 = [])
  m2_sep : (Not (FinLTS.LTSIso (m2CandLTS false false) (m2CandLTS false true))) /\
    Not (IsKBoundedSolvable (m2CandLTS false false) 1) /\
    Not (IsKBoundedSolvable (m2CandLTS true true) 1)
  m3_empty : forall (k : Nat) (hk : 0 < k), realiseMTS k hk specM3 = []
  m3p_witness : Not (realiseMTS 1 (Nat.zero_lt_succ 0) specM3Prime = [])
  fig7_nonmin : Not (IsMinimalRegion fig7LTS 3 fig7_r7) /\
    Not (IsKBoundedSolvable fig7LTS 2) /\ IsKBoundedSolvable fig7LTS 3
  neg_empty_net : Not (FinLTS.LTSIso (trivialLTS 1)
    (Net.rgOfNet (emptyPlaceNet 1) 1 (fun _ _ p => Fin.elim0 p)))
  neg_unreach : Not (FinLTS.LTSLeq unreachableCounterex
    (Net.rgOfNet (snNet unreachableCounterex 1) 1 (lem10_sn_kBounded unreachableCounterex (Nat.zero_lt_succ 0))))

/-- Master certificate constructing `SchlachterW17Atlas`. -/
theorem schlachterW17_master_atlas : SchlachterW17Atlas :=
  { lem2_hom_unique := fun _ _ _ hA hB _ _ hf hf' => FinLTS.lem2_ltsHom_unique hA hB hf hf'
    lem3_antisymm := fun _ _ _ hAtr hAd hBtr hBd hAB hBA =>
      FinLTS.lem3_lts_antisymm_iso hAtr hAd hBtr hBd hAB hBA
    lem5_rg_props := fun _ _ _ _ _ hrg => lem5_rg_properties hrg
    lem6_finite_rgs := fun _ _ _ hk N hkb => lem6_finite_kBounded_rgs hk N hkb
    lem8_pullback := fun _ _ _ _ _ hf _ hr => lem8_region_pullback hf hr
    lem10_sn_bounded := fun _ A _ hk => lem10_sn_kBounded A hk
    thm11_overapprox := fun _ _ A hk => thm11_sn_universal_overapprox A hk
    lem15_terminates := fun _ k hk M => realiseMTSFuel?_maxFuel_eq k hk M
    lem16_sound := fun _ k hk M _ hm => lem16_soundness k hk M hm
    lem18_complete := fun _ _ k hk M N hkb R_N himpl => lem18_completeness k hk M N hkb R_N himpl
    cor19_decide := fun _ k hk M => cor19_equiv k hk M
    fig1_sol := And.intro fig1Net_kBounded (And.intro fig1LTS_isReachGraph
      (And.intro fig1LTS_card_and_props.1 (And.intro fig1LTS_card_and_props.2.1
        fig1LTS_implements_specM1.2)))
    fig2_comp := And.intro fig2_regions_and_overapprox.1
      (And.intro fig2_regions_and_overapprox.2.2.2.2.2.2.1
        fig2_regions_and_overapprox.2.2.2.2.2.2.2.2.2)
    m1_witness := specM1_realiseMTS_witness.1
    m2_sep := And.intro m2Cand_pairwise_noniso.1
      (And.intro (m2Cand_same_not_1bounded_solvable false) (m2Cand_same_not_1bounded_solvable true))
    m3_empty := specM3_empty_all_k
    m3p_witness := specM3Prime_realisable_k1.2.2.2.2.2
    fig7_nonmin := And.intro fig7_minimal_regions_and_r7.2.2.2.2.2.2.2.2.1
      (And.intro fig7_not_2bounded_solvable fig7_3bounded_solvable.2.2)
    neg_empty_net := (emptyPlaceNet_fails_trivialLTS 1).2
    neg_unreach := thm11_fails_without_totallyReachable.2 }

end PNP.SchlachterW17