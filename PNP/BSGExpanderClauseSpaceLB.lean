/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/

import PNP.BSGMatchingGameSpaceCore
import PNP.AlgebraicVsSemiAlgebraicSpaceAtlas
import PNP.BSWWidthSizeAndExpanderRes

/-!
# Ben-Sasson–Galesi Expander Clause-Space Lower Bounds & Atserias–Dalmau Contrast

Formalizes the expander Resolution clause-space lower bounds of Eli Ben-Sasson and Nicola Galesi
(*Random Structures & Algorithms* **23**(1):92–109, 2003, `doi:10.1002/rsa.10089`; *CCC* 2001,
`doi:10.1109/ccc.2001.933871`) together with general CNF boundary-expander bounds and explicit
contrasts against Atserias–Dalmau width-to-space:

1. **BSG Matching-Game Clause-Space Lower Bounds (`Section 1`, `BSG` Theorem 3.4):**
   - `bsg_matching_clause_space_lb`: any `OnlineMatching cnf s 1` yields `s + 1 ≤ clauseSpace`
     across `ABSRWResProof`, `ResConfigProof`, and `ResSpaceProof` directly from the dynamic
     matching-game invariant (`bsg_matching_game_trace_invariant`).
   - `bsg_expander_clause_space_lb`: any `cnf : CNF n` (arbitrary clause width) satisfying rational
     expansion `IsBSGExpander cnf r (cDen + p) cDen` (`1 ≤ p`, `1 ≤ cDen`, i.e. `c = 1 + p / cDen > 1`)
     requires clause space `≥ (p * (r / 2)) / cDen + 1` in `ABSRWResProof`, `ResConfigProof`, and
     `ResSpaceProof` (with integer specializations `bsg_r2_expander_clause_space_lb` and
     `bsg_int_expander_clause_space_lb`, plus `bsg_expander_total_space_lb`).
2. **General CNF Boundary-Expander Width & Clause-Space Lower Bounds (`Section 2`):**
   - `bsg_boundary_expander_local_sat`: peeling via `clauseBoundary cnf S` proves every `≤ r`-clause
     subset of an `(r, cNum / cDen)`-boundary-expander CNF (`1 ≤ cNum`, `1 ≤ cDen`) is satisfiable.
   - `bsg_boundary_expander_dagRes_width_lb`: proves `cNum * (r / 2 + 1) ≤ cDen * π.width` for
     every `DAGResProof cnf` (hence `cNum * (r / 2 + 1) / cDen ≤ minDAGResWidth cnf`).
   - `bsg_boundary_expander_clause_space_lb`: combines with `resClauseSpace_ge_width_minus_cnfWidth`
     to yield `(cNum * (r / 2 + 1)) / cDen - k ≤ clauseSpace` whenever `cnfWidth cnf ≤ k`.
3. **Explicit Constant-Width Expanders & Atserias–Dalmau Wide-Clause Contrast (`Section 3`):**
   - `ctCNF_treeRes_width_le`: proves `minDAGResWidth (ctCNF n) ≤ n = cnfWidth (ctCNF n)` (`1 ≤ n`),
     so Atserias–Dalmau width-difference `w - cnfWidth = 0` yields no lower bound on `ctCNF n`,
     in stark contrast to its exact `n + 1` clause space (`bsg_vs_atserias_dalmau_wide_clause_contrast`).
   - `bsg_explicit_expander_const_width_space_bounds`: packages explicit `10`-CNF `graphPHPCNF`
     (`Ω(n)`) and `3`-CNF `expanderTseitin3CNF` (`Ω(m)`) clause-space lower bounds with the
     universal `≤ numVars + 1` upper bound.

## References

- Eli Ben-Sasson and Nicola Galesi (2003), *Space complexity of random formulae in resolution*,
  Random Structures & Algorithms 23(1), 92–109 (`doi:10.1002/rsa.10089`).
- Albert Atserias and Víctor Dalmau (2008), *A combinatorial characterization of resolution width*,
  J. Comput. System Sci. 74(3), 323–334.
-/

set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

namespace PNP.BSGExpanderClauseSpaceLB

open PNP.FiniteSearch
open PNP.PigeonholeTreeResolution hiding Word nodup_length_le_of_subset
open PNP.DAGResolutionWidthSize
open PNP.BlackboardProofSpaceCore
open PNP.ResolutionBlackboardSpaceCore
open PNP.ABSRWUnifiedProofSpaceCore
open PNP.PCRShadowLocalityAndMatching
open PNP.ABSRWResolutionClauseSpaceLowerBounds
open PNP.AlgebraicVsSemiAlgebraicSpaceAtlas
open PNP.BSWWidthSizeAndExpanderRes
open PNP.BSGMatchingGameSpaceCore
open PNP.ABSRWGenerator
open PNP.OntoAndBijectivePHPCore
open PNP.GraphBijectivePHPExpanderResLB
open PNP.BonacinaGalesiPHPAndGraphSpaceLB

/-! ## Section 1: BSG Dynamic Matching-Game Clause-Space Lower Bounds (`BSG` Theorem 3.4) -/

/-- **BSG Online-Matching Clause-Space Lower Bound (`bsg_matching_clause_space_lb`):**
if `M : OnlineMatching cnf s 1`, then every `ABSRWResProof cnf`, `ResConfigProof cnf`, and
`ResSpaceProof cnf` requires clause space at least `s + 1`. -/
theorem bsg_matching_clause_space_lb {n s : Nat} {cnf : CNF n} (M : OnlineMatching cnf s 1) :
    (∀ π : ABSRWResProof cnf, s + 1 ≤ π.clauseSpace) ∧
    (∀ π : ResConfigProof cnf, s + 1 ≤ π.clauseSpace) ∧
    (∀ π : ResSpaceProof cnf, s + 1 ≤ resClauseSpace π) := by
  have habsrw : ∀ π : ABSRWResProof cnf, s + 1 ≤ π.clauseSpace := by
    intro π
    by_contra hlt
    have hle : π.clauseSpace ≤ s := by omega
    have hcs : ∀ m ∈ absrwResTrace [] π.steps, cfgResClauseSpace m ≤ s := fun m hm =>
      le_trans (cfgResClauseSpace_le_absrw_clauseSpace π hm) hle
    obtain ⟨L, _, _, hsat⟩ := bsg_matching_game_trace_invariant M π.steps π.valid hcs
    exact not_satByPA_nil (onlineMatchingPA M L) (hsat [] π.derives_nil)
  refine ⟨habsrw, fun π => ?_, fun π => ?_⟩
  · have h := habsrw (resConfig_to_absrwRes π)
    rw [(resConfig_to_absrwRes_preserves π).1] at h
    exact h
  · let sim := resSpace_to_absrwRes π
    exact le_trans (habsrw sim.1) sim.2.1

/-- **BSG Expander Clause-Space Lower Bound (`bsg_expander_clause_space_lb`, `BSG` Theorem 3.4):**
if an arbitrary-width `cnf : CNF n` is a rational `(r, 1 + p / cDen)`-expander (`1 ≤ p`,
`1 ≤ cDen`), then every Resolution refutation of `cnf` requires clause space at least
`(p * (r / 2)) / cDen + 1` in `ABSRWResProof`, `ResConfigProof`, and `ResSpaceProof`. -/
theorem bsg_expander_clause_space_lb {n r p cDen : Nat} {cnf : CNF n}
    (hp : 1 ≤ p) (hcDen : 1 ≤ cDen)
    (hexp : IsBSGExpander cnf r (cDen + p) cDen) :
    (∀ π : ABSRWResProof cnf, (p * (r / 2)) / cDen + 1 ≤ π.clauseSpace) ∧
    (∀ π : ResConfigProof cnf, (p * (r / 2)) / cDen + 1 ≤ π.clauseSpace) ∧
    (∀ π : ResSpaceProof cnf, (p * (r / 2)) / cDen + 1 ≤ resClauseSpace π) := by
  have hexp' : IsBSGExpander cnf (2 * (r / 2)) (cDen + p) cDen :=
    isBSGExpander_mono_r (by omega) hexp
  obtain ⟨M⟩ := bsg_rational_expander_has_online_matching hp hcDen hexp'
  exact bsg_matching_clause_space_lb M

/-- **BSG `(r, 2)`-Expander Specialization (`bsg_r2_expander_clause_space_lb`):**
any `(r, 2)`-expander `cnf : CNF n` requires clause space at least `r / 2 + 1`. -/
theorem bsg_r2_expander_clause_space_lb {n r : Nat} {cnf : CNF n}
    (hexp : IsBSGIntExpander cnf r 2) :
    (∀ π : ABSRWResProof cnf, r / 2 + 1 ≤ π.clauseSpace) ∧
    (∀ π : ResConfigProof cnf, r / 2 + 1 ≤ π.clauseSpace) ∧
    (∀ π : ResSpaceProof cnf, r / 2 + 1 ≤ resClauseSpace π) := by
  have h := bsg_expander_clause_space_lb (n := n) (r := r) (p := 1) (cDen := 1)
    (le_refl 1) (le_refl 1) hexp
  simpa using h

/-- **BSG Integer `(r, 1 + δ)`-Expander Specialization (`bsg_int_expander_clause_space_lb`):**
for `1 ≤ δ`, any `(r, 1 + δ)`-expander requires clause space at least `δ * (r / 2) + 1`. -/
theorem bsg_int_expander_clause_space_lb {n r delta : Nat} {cnf : CNF n}
    (hdelta : 1 ≤ delta) (hexp : IsBSGIntExpander cnf r (1 + delta)) :
    (∀ π : ABSRWResProof cnf, delta * (r / 2) + 1 ≤ π.clauseSpace) ∧
    (∀ π : ResConfigProof cnf, delta * (r / 2) + 1 ≤ π.clauseSpace) ∧
    (∀ π : ResSpaceProof cnf, delta * (r / 2) + 1 ≤ resClauseSpace π) := by
  have h := bsg_expander_clause_space_lb (n := n) (r := r) (p := delta) (cDen := 1)
    hdelta (le_refl 1) hexp
  simpa using h

/-- Total-space lower bound corollary from `(r, 1 + p / cDen)`-expansion. -/
theorem bsg_expander_total_space_lb {n r p cDen : Nat} {cnf : CNF n}
    (hp : 1 ≤ p) (hcDen : 1 ≤ cDen)
    (hexp : IsBSGExpander cnf r (cDen + p) cDen) (π : ABSRWResProof cnf) :
    (p * (r / 2)) / cDen ≤ π.totalSpace := by
  have h1 := (bsg_expander_clause_space_lb hp hcDen hexp).1 π
  have h2 := absrw_clauseSpace_le_totalSpace_add_one π
  omega

/-! ## Section 2: General CNF Boundary-Expander Width & Clause-Space Lower Bounds -/

private theorem clause_eval_update_var {n : Nat} (c : Clause n) (a : Assignment n)
    (v : Fin n) (b : Bool) (hno : ∀ l ∈ c, l.var ≠ v) :
    c.eval (fun w => if w = v then b else a w) = c.eval a := by
  induction c with
  | nil => rfl
  | cons l rest ih =>
      simp only [Clause.eval_cons]
      have hl : l.eval (fun w => if w = v then b else a w) = l.eval a := by
        dsimp only [Lit.eval]
        simp [hno l List.mem_cons_self]
      have hrest := ih (fun l' hl' => hno l' (List.mem_cons_of_mem _ hl'))
      rw [hl, hrest]

private theorem clauseBoundary_unique_clause {n : Nat} {cnf : CNF n}
    {S : Finset (Fin cnf.length)} {v : Fin n} (hv : v ∈ clauseBoundary cnf S) :
    ∃ ci₀ ∈ S, v ∈ clauseVarNbr cnf ci₀ ∧
      ∀ ci ∈ S, ci ≠ ci₀ → v ∉ clauseVarNbr cnf ci := by
  classical
  dsimp only [clauseBoundary] at hv
  have hcard1 := (Finset.mem_filter.mp hv).2
  obtain ⟨ci₀, hci₀⟩ := Finset.card_eq_one.mp hcard1
  have hmem : ci₀ ∈ S.filter (fun ci => v ∈ clauseVarNbr cnf ci) := by
    rw [hci₀]; exact Finset.mem_singleton_self ci₀
  obtain ⟨hci₀S, hvci₀⟩ := Finset.mem_filter.mp hmem
  refine ⟨ci₀, hci₀S, hvci₀, fun ci hciS hne hvin => ?_⟩
  have hmem' : ci ∈ S.filter (fun cj => v ∈ clauseVarNbr cnf cj) :=
    Finset.mem_filter.mpr ⟨hciS, hvin⟩
  rw [hci₀, Finset.mem_singleton] at hmem'
  exact hne hmem'

private theorem boundary_unique_flip_repair {n : Nat} {cnf : CNF n}
    {S : Finset (Fin cnf.length)} {v : Fin n} (hv : v ∈ clauseBoundary cnf S) :
    ∃ ci₀ ∈ S, ∀ a : Assignment n, ∃ b : Bool,
      cnf[ci₀].eval (fun w => if w = v then b else a w) = true ∧
      ∀ ci ∈ S, ci ≠ ci₀ →
        cnf[ci].eval (fun w => if w = v then b else a w) = cnf[ci].eval a := by
  obtain ⟨ci₀, hci₀S, hvci₀, hother⟩ := clauseBoundary_unique_clause hv
  obtain ⟨l₀, hl₀_mem, hl₀_var⟩ := mem_clauseVarNbr_iff.mp hvci₀
  refine ⟨ci₀, hci₀S, fun a => ⟨l₀.sign, ?_, fun ci hciS hne => ?_⟩⟩
  · refine (Clause.eval_eq_true_iff _ _).mpr ⟨l₀, hl₀_mem, ?_⟩
    dsimp only [Lit.eval]
    simp [hl₀_var]
  · refine clause_eval_update_var cnf[ci] a v l₀.sign fun l hl hvar => ?_
    exact hother ci hciS hne (mem_clauseVarNbr_iff.mpr ⟨l, hl, hvar⟩)

/-- **Boundary-Expander Local Satisfiability (`bsg_boundary_expander_local_sat`):**
for any `cnf : CNF n` satisfying `IsBSGBoundaryExpander cnf r cNum cDen` (`1 ≤ cNum`, `1 ≤ cDen`),
every clause subset `S` of size `≤ r` is simultaneously satisfiable. -/
theorem bsg_boundary_expander_local_sat {n r cNum cDen : Nat} {cnf : CNF n}
    (hcNum : 1 ≤ cNum) (_hcDen : 1 ≤ cDen) (hexp : IsBSGBoundaryExpander cnf r cNum cDen)
    {S : Finset (Fin cnf.length)} (hS : S.card ≤ r) :
    ∃ a : Assignment n, ∀ ci ∈ S, cnf[ci].eval a = true := by
  classical
  suffices hgen : ∀ (k : Nat) (T : Finset (Fin cnf.length)),
      T.card ≤ k → T.card ≤ r → ∃ a : Assignment n, ∀ ci ∈ T, cnf[ci].eval a = true from
    hgen S.card S (le_refl _) hS
  intro k
  induction k with
  | zero =>
      intro T hTk _
      have hT0 : T = ∅ := Finset.card_eq_zero.mp (Nat.le_zero.mp hTk)
      subst hT0
      exact ⟨fun _ => false, fun _ h => absurd h (Finset.notMem_empty _)⟩
  | succ k ih =>
      intro T hTk hTr
      by_cases hT0 : T = ∅
      · subst hT0
        exact ⟨fun _ => false, fun _ h => absurd h (Finset.notMem_empty _)⟩
      · have hTpos : 1 ≤ T.card := Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr hT0)
        have hbd := hexp.2 T hTr
        have hBpos : 1 ≤ (clauseBoundary cnf T).card := by
          by_contra h0
          have hB0 : (clauseBoundary cnf T).card = 0 := by omega
          rw [hB0, Nat.mul_zero] at hbd
          have := Nat.mul_pos hcNum hTpos
          omega
        obtain ⟨v, hv⟩ := Finset.card_pos.mp hBpos
        obtain ⟨ci₀, hci₀T, hrepair⟩ := boundary_unique_flip_repair hv
        let T' := T.erase ci₀
        have hT'card : T'.card = T.card - 1 := Finset.card_erase_of_mem hci₀T
        obtain ⟨a, ha⟩ := ih T' (by omega) (by omega)
        obtain ⟨b, hci₀sat, hother⟩ := hrepair a
        refine ⟨fun w => if w = v then b else a w, fun ci hciT => ?_⟩
        by_cases hci : ci = ci₀
        · subst hci; exact hci₀sat
        · rw [hother ci hciT hci]
          exact ha ci (Finset.mem_erase.mpr ⟨hci, hciT⟩)

private def cnfImpliesSet {n : Nat} (cnf : CNF n) (S : Finset (Fin cnf.length))
    (c : Clause n) : Prop :=
  ∀ a : Assignment n, (∀ ci ∈ S, cnf[ci].eval a = true) → c.eval a = true

private def minImplyingSet {n : Nat} (cnf : CNF n) (S : Finset (Fin cnf.length))
    (c : Clause n) : Prop :=
  cnfImpliesSet cnf S c ∧
    ∀ T : Finset (Fin cnf.length), T.card < S.card → ¬ cnfImpliesSet cnf T c

private theorem cnfImpliesSet_weaken {n : Nat} {cnf : CNF n} {S : Finset (Fin cnf.length)}
    {c₀ c : Clause n} (himp : cnfImpliesSet cnf S c₀) (hsub : ∀ l ∈ c₀, l ∈ c) :
    cnfImpliesSet cnf S c := by
  intro a ha
  obtain ⟨l, hl, hla⟩ := (Clause.eval_eq_true_iff _ _).mp (himp a ha)
  exact (Clause.eval_eq_true_iff _ _).mpr ⟨l, hsub l hl, hla⟩

private theorem cnfImpliesSet_resolve {n : Nat} {cnf : CNF n}
    {SL SR : Finset (Fin cnf.length)} {v : Fin n} {cL cR c : Clause n}
    (hL : cnfImpliesSet cnf SL cL) (hR : cnfImpliesSet cnf SR cR)
    (hcL : ∀ l ∈ cL, l = ⟨v, true⟩ ∨ l ∈ c)
    (hcR : ∀ l ∈ cR, l = ⟨v, false⟩ ∨ l ∈ c) :
    cnfImpliesSet cnf (SL ∪ SR) c := by
  intro a ha
  have hsL := hL a (fun ci hci => ha ci (Finset.mem_union_left SR hci))
  have hsR := hR a (fun ci hci => ha ci (Finset.mem_union_right SL hci))
  obtain ⟨lL, hlL, heL⟩ := (Clause.eval_eq_true_iff _ _).mp hsL
  obtain ⟨lR, hlR, heR⟩ := (Clause.eval_eq_true_iff _ _).mp hsR
  rcases hcL lL hlL with rfl | hincL
  · rcases hcR lR hlR with rfl | hincR
    · dsimp only [Lit.eval] at heL heR
      cases hav : a v <;> simp [hav] at heL heR
    · exact (Clause.eval_eq_true_iff _ _).mpr ⟨lR, hincR, heR⟩
  · exact (Clause.eval_eq_true_iff _ _).mpr ⟨lL, hincL, heL⟩

private theorem minImplyingSet_of_exists_le {n : Nat} {cnf : CNF n} {c : Clause n} {r : Nat}
    (hex : ∃ T : Finset (Fin cnf.length), T.card ≤ r ∧ cnfImpliesSet cnf T c) :
    ∃ S : Finset (Fin cnf.length), S.card ≤ r ∧ minImplyingSet cnf S c := by
  classical
  let P : Nat → Prop := fun len =>
    ∃ S : Finset (Fin cnf.length), S.card = len ∧ cnfImpliesSet cnf S c
  have hexP : ∃ len, P len := by rcases hex with ⟨T, _, hT⟩; exact ⟨T.card, T, rfl, hT⟩
  let m := Nat.find hexP
  obtain ⟨S, hScard, hSimp⟩ := Nat.find_spec hexP
  rcases hex with ⟨T₀, hT₀le, hT₀imp⟩
  have hmle : m ≤ T₀.card := Nat.find_min' hexP ⟨T₀, rfl, hT₀imp⟩
  refine ⟨S, by omega, hSimp, fun T hTlt hTimp => ?_⟩
  exact Nat.find_min hexP (by omega : T.card < m) ⟨T, rfl, hTimp⟩

private theorem dagSteps_first_bad_cnf {n r : Nat} {cnf : CNF n} (hr2 : 2 ≤ r)
    (hsat : ∀ S : Finset (Fin cnf.length), S.card ≤ r →
      ∃ a : Assignment n, ∀ ci ∈ S, cnf[ci].eval a = true)
    (π : DAGResProof cnf) :
    ∃ s ∈ π.steps,
      (∀ S : Finset (Fin cnf.length), S.card ≤ r / 2 → ¬ cnfImpliesSet cnf S s.clause) ∧
      (∃ S : Finset (Fin cnf.length), S.card ≤ r ∧ cnfImpliesSet cnf S s.clause) := by
  classical
  let SmallImp : Clause n → Prop := fun c =>
    ∃ S : Finset (Fin cnf.length), S.card ≤ r / 2 ∧ cnfImpliesSet cnf S c
  have hstep : ∀ (steps : List (DAGResStep n)) (prev : List (Clause n)),
      dagStepsValid cnf prev steps = true →
      (∀ c ∈ prev, SmallImp c) →
      (∃ s ∈ steps, ¬ SmallImp s.clause) →
      ∃ s ∈ steps, ¬ SmallImp s.clause ∧
        ∃ S : Finset (Fin cnf.length), S.card ≤ r ∧ cnfImpliesSet cnf S s.clause := by
    intro steps
    induction steps with
    | nil => intro _ _ _ ⟨_, hs, _⟩; cases hs
    | cons d ds ih =>
        intro prev hval hprev hbad
        simp only [dagStepsValid, Bool.and_eq_true] at hval
        obtain ⟨hdval, hdsval⟩ := hval
        by_cases hdS : SmallImp d.clause
        · have hprev' : ∀ c ∈ prev ++ [d.clause], SmallImp c := fun c hc => by
            rcases List.mem_append.mp hc with h | h
            · exact hprev c h
            · rw [List.mem_singleton] at h; exact h ▸ hdS
          have hbad' : ∃ s ∈ ds, ¬ SmallImp s.clause := by
            rcases hbad with ⟨s, hs, hns⟩
            rcases List.mem_cons.mp hs with rfl | hds
            · exact absurd hdS hns
            · exact ⟨s, hds, hns⟩
          obtain ⟨s, hs, hns, hS⟩ := ih (prev ++ [d.clause]) hdsval hprev' hbad'
          exact ⟨s, List.mem_cons_of_mem _ hs, hns, hS⟩
        · refine ⟨d, List.mem_cons_self, hdS, ?_⟩
          cases d with
          | axiomClause c =>
              exfalso; apply hdS
              simp only [DAGResStep.isValid, decide_eq_true_eq] at hdval
              obtain ⟨idx, hlt, rfl⟩ := List.mem_iff_getElem.mp hdval
              refine ⟨{⟨idx, hlt⟩}, by simp; omega, fun a ha => ?_⟩
              exact ha ⟨idx, hlt⟩ (Finset.mem_singleton_self _)
          | weaken idx c =>
              exfalso; apply hdS
              dsimp only [DAGResStep.isValid] at hdval
              cases hget : prev[idx]? with
              | none => rw [hget] at hdval; cases hdval
              | some c₀ =>
                  rw [hget] at hdval
                  simp only [List.all_eq_true, decide_eq_true_eq] at hdval
                  obtain ⟨S, hSle, hSimp⟩ := hprev c₀ (List.mem_of_getElem? hget)
                  exact ⟨S, hSle, cnfImpliesSet_weaken hSimp hdval⟩
          | resolve v iL iR c =>
              dsimp only [DAGResStep.isValid] at hdval
              cases hgetL : prev[iL]? with
              | none => rw [hgetL] at hdval; cases hdval
              | some cL =>
                  cases hgetR : prev[iR]? with
                  | none => rw [hgetL, hgetR] at hdval; cases hdval
                  | some cR =>
                      rw [hgetL, hgetR] at hdval
                      simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
                        Bool.or_eq_true] at hdval
                      obtain ⟨⟨⟨_, _⟩, hcL⟩, hcR⟩ := hdval
                      obtain ⟨SL, hSLle, hSLimp⟩ := hprev cL (List.mem_of_getElem? hgetL)
                      obtain ⟨SR, hSRle, hSRimp⟩ := hprev cR (List.mem_of_getElem? hgetR)
                      refine ⟨SL ∪ SR, ?_, cnfImpliesSet_resolve hSLimp hSRimp hcL hcR⟩
                      have hcu := Finset.card_union_le SL SR
                      omega
  have hnil : ∃ s ∈ π.steps, ¬ SmallImp s.clause := by
    refine ⟨π.steps.getLast π.nonempty, List.getLast_mem π.nonempty, ?_⟩
    rw [π.last_nil]
    rintro ⟨S, hSle, hSimp⟩
    obtain ⟨a, ha⟩ := hsat S (by omega)
    have hf := hSimp a ha
    cases hf
  obtain ⟨s, hs, hns, hex⟩ := hstep π.steps [] π.valid (fun _ h => nomatch h) hnil
  exact ⟨s, hs, fun S hSle h => hns ⟨S, hSle, h⟩, hex⟩

/-- **General CNF Boundary-Expander `DAGRes` Width Lower Bound
(`bsg_boundary_expander_dagRes_width_lb`):**
if `cnf : CNF n` satisfies `IsBSGBoundaryExpander cnf r cNum cDen` with `1 ≤ cNum`, `1 ≤ cDen`, and
`2 ≤ r`, then EVERY `π : DAGResProof cnf` has `cNum * (r / 2 + 1) ≤ cDen * π.width` (and
`(cNum * (r / 2 + 1)) / cDen ≤ minDAGResWidth cnf` whenever `Nonempty (DAGResProof cnf)`). -/
theorem bsg_boundary_expander_dagRes_width_lb {n r cNum cDen : Nat} {cnf : CNF n}
    (hcNum : 1 ≤ cNum) (hcDen : 1 ≤ cDen) (hr2 : 2 ≤ r)
    (hexp : IsBSGBoundaryExpander cnf r cNum cDen) :
    (∀ π : DAGResProof cnf, cNum * (r / 2 + 1) ≤ cDen * π.width) ∧
    (Nonempty (DAGResProof cnf) → (cNum * (r / 2 + 1)) / cDen ≤ minDAGResWidth cnf) := by
  classical
  have hdag : ∀ π : DAGResProof cnf, cNum * (r / 2 + 1) ≤ cDen * π.width := by
    intro π
    have hsat : ∀ S : Finset (Fin cnf.length), S.card ≤ r →
        ∃ a : Assignment n, ∀ ci ∈ S, cnf[ci].eval a = true :=
      fun S hS => bsg_boundary_expander_local_sat hcNum hcDen hexp hS
    obtain ⟨s, hs_mem, hno_small, hex_r⟩ := dagSteps_first_bad_cnf hr2 hsat π
    obtain ⟨S, hSle, hmin⟩ := minImplyingSet_of_exists_le hex_r
    have hS_ge : r / 2 + 1 ≤ S.card := by
      by_contra hlt
      exact hno_small S (by omega) hmin.1
    have hcov : ∀ v ∈ clauseBoundary cnf S, ∃ l ∈ s.clause, l.var = v := by
      intro v hv
      by_contra hno
      have hno' : ∀ l ∈ s.clause, l.var ≠ v := fun l hl heq => hno ⟨l, hl, heq⟩
      obtain ⟨ci₀, hci₀S, hrepair⟩ := boundary_unique_flip_repair hv
      let S' := S.erase ci₀
      have hS'lt : S'.card < S.card := by
        rw [Finset.card_erase_of_mem hci₀S]
        exact Nat.sub_lt (Finset.card_pos.mpr ⟨ci₀, hci₀S⟩) Nat.zero_lt_one
      have hnot : ¬ cnfImpliesSet cnf S' s.clause := hmin.2 S' hS'lt
      have hex_c : ∃ a : Assignment n,
          (∀ ci ∈ S', cnf[ci].eval a = true) ∧ s.clause.eval a = false := by
        by_contra hnone
        apply hnot
        intro a ha
        by_contra hf
        exact hnone ⟨a, ha, Bool.eq_false_of_not_eq_true hf⟩
      obtain ⟨a, haS', hcf⟩ := hex_c
      obtain ⟨b, hb_ci₀, hb_other⟩ := hrepair a
      let a' : Assignment n := fun w => if w = v then b else a w
      have haS : ∀ ci ∈ S, cnf[ci].eval a' = true := by
        intro ci hci
        by_cases hci0 : ci = ci₀
        · subst hci0; exact hb_ci₀
        · rw [hb_other ci hci hci0]
          exact haS' ci (Finset.mem_erase.mpr ⟨hci0, hci⟩)
      have hct := hmin.1 a' haS
      rw [clause_eval_update_var s.clause a v b hno'] at hct
      rw [hct] at hcf
      cases hcf
    have hsub : clauseBoundary cnf S ⊆ (dedupLits s.clause).toFinset.image Lit.var := by
      intro v hv
      obtain ⟨l, hl, rfl⟩ := hcov v hv
      exact Finset.mem_image_of_mem Lit.var (List.mem_toFinset.mpr (mem_dedupLits.mpr hl))
    have hbd_le : (clauseBoundary cnf S).card ≤ clauseWidth s.clause := by
      calc (clauseBoundary cnf S).card
          ≤ ((dedupLits s.clause).toFinset.image Lit.var).card := Finset.card_le_card hsub
        _ ≤ (dedupLits s.clause).toFinset.card := Finset.card_image_le
        _ ≤ (dedupLits s.clause).length := List.toFinset_card_le _
        _ = clauseWidth s.clause := rfl
    have hcw_le : clauseWidth s.clause ≤ π.width := clauseWidth_le_dagStepsWidth hs_mem
    have hexpS := hexp.2 S hSle
    calc cNum * (r / 2 + 1) ≤ cNum * S.card := Nat.mul_le_mul_left cNum hS_ge
      _ ≤ cDen * (clauseBoundary cnf S).card := hexpS
      _ ≤ cDen * clauseWidth s.clause := Nat.mul_le_mul_left cDen hbd_le
      _ ≤ cDen * π.width := Nat.mul_le_mul_left cDen hcw_le
  refine ⟨hdag, fun ⟨π₀⟩ => ?_⟩
  have hex : ∃ w : Nat, ∃ π : DAGResProof cnf, π.width = w := ⟨π₀.width, π₀, rfl⟩
  dsimp only [minDAGResWidth]
  simp only [hex, ↓reduceDIte]
  obtain ⟨πStar, hπStar⟩ := Nat.find_spec hex
  rw [← hπStar]
  exact Nat.div_le_of_le_mul (hdag πStar)

/-- **Boundary-Expander `k`-CNF Clause-Space Lower Bound
(`bsg_boundary_expander_clause_space_lb`):**
if `cnf : CNF n` has initial clause width `cnfWidth cnf ≤ k` and satisfies
`IsBSGBoundaryExpander cnf r cNum cDen` (`1 ≤ cNum`, `1 ≤ cDen`, `2 ≤ r`), then every
Resolution refutation of `cnf` obeys `(cNum * (r / 2 + 1)) / cDen - k ≤ resClauseSpace π`
(and `≤ π.clauseSpace + 1` in `ABSRWResProof` and `ResConfigProof`) via Atserias–Dalmau. -/
theorem bsg_boundary_expander_clause_space_lb {n k r cNum cDen : Nat} {cnf : CNF n}
    (hk : cnfWidth cnf ≤ k) (hcNum : 1 ≤ cNum) (hcDen : 1 ≤ cDen) (hr2 : 2 ≤ r)
    (hexp : IsBSGBoundaryExpander cnf r cNum cDen) :
    let w := (cNum * (r / 2 + 1)) / cDen
    (∀ π : ResSpaceProof cnf, w - k ≤ resClauseSpace π) ∧
    (∀ π : ABSRWResProof cnf, w - k ≤ π.clauseSpace + 1) ∧
    (∀ π : ResConfigProof cnf, w - k ≤ π.clauseSpace + 1) := by
  intro w
  have hw : ∀ π_dag : DAGResProof cnf, w ≤ π_dag.width := fun π_dag =>
    Nat.div_le_of_le_mul ((bsg_boundary_expander_dagRes_width_lb hcNum hcDen hr2 hexp).1 π_dag)
  have hres : ∀ π : ResSpaceProof cnf, w - k ≤ resClauseSpace π :=
    resClauseSpace_ge_width_minus_cnfWidth k w hk hw
  refine ⟨hres, fun π => ?_, fun π => ?_⟩
  · let sim := absrwRes_to_resSpace π
    exact le_trans (hres sim.1) sim.2
  · let sim := absrwRes_to_resSpace (resConfig_to_absrwRes π)
    have hpres := (resConfig_to_absrwRes_preserves π).1
    have h1 := hres sim.1
    have h2 := sim.2
    omega

/-! ## Section 3: Explicit Constant-Width Expanders & Atserias–Dalmau Wide-Clause Contrast -/

private def ctPrefixClause (n k : Nat) (a : Assignment n) : Clause n :=
  ((List.finRange n).take k).map (fun v => ⟨v, !(a v)⟩)

private theorem ctPrefixClause_zero (n : Nat) (a : Assignment n) :
    ctPrefixClause n 0 a = [] := by
  simp [ctPrefixClause]

private theorem ctPrefixClause_full (n : Nat) (a : Assignment n) :
    ctPrefixClause n n a = ctClause a := by
  dsimp only [ctPrefixClause, ctClause]
  rw [List.take_of_length_le (by simp)]

private theorem clauseWidth_ctPrefixClause_le (n k : Nat) (a : Assignment n) :
    clauseWidth (ctPrefixClause n k a) ≤ k := by
  dsimp only [clauseWidth, ctPrefixClause]
  calc (dedupLits (((List.finRange n).take k).map (fun v => (⟨v, !(a v)⟩ : Lit n)))).length
      ≤ (((List.finRange n).take k).map (fun v => (⟨v, !(a v)⟩ : Lit n))).length :=
        length_dedupLits_le _
    _ = ((List.finRange n).take k).length := List.length_map _
    _ ≤ k := List.length_take_le k (List.finRange n)

private theorem finRange_take_succ {n k : Nat} (hk : k < n) :
    (List.finRange n).take (k + 1) = (List.finRange n).take k ++ [⟨k, hk⟩] := by
  have hlt : k < (List.finRange n).length := by simpa using hk
  rw [List.take_add_one, List.getElem?_eq_getElem hlt]
  simp

private noncomputable def ctPrefixTree (n : Nat) :
    ∀ (d k : Nat), k + d = n → (a : Assignment n) →
      { t : TreeResTree n //
        t.isValid (ctCNF n) = true ∧
        t.rootClause = ctPrefixClause n k a ∧
        treeResWidth t ≤ n }
  | 0, k, hkd, a => by
      have hkn : k = n := by omega
      refine ⟨.leaf (ctClause a), ?_, ?_, ?_⟩
      · simp only [TreeResTree.isValid, decide_eq_true_eq]
        exact List.mem_map.mpr ⟨a, mem_allAssignments a, rfl⟩
      · rw [hkn, ← ctPrefixClause_full n a]; rfl
      · simpa [treeResWidth, ctPrefixClause_full] using clauseWidth_ctPrefixClause_le n n a
  | d + 1, k, hkd, a => by
      have hk : k < n := by omega
      let v : Fin n := ⟨k, hk⟩
      let aF : Assignment n := fun w => if w = v then false else a w
      let aT : Assignment n := fun w => if w = v then true else a w
      have hkd' : k + 1 + d = n := by omega
      let tL := ctPrefixTree n d (k + 1) hkd' aF
      let tR := ctPrefixTree n d (k + 1) hkd' aT
      let c := ctPrefixClause n k a
      have hv_nin : ∀ w ∈ (List.finRange n).take k, w ≠ v := by
        intro w hw heq
        let tk := (List.finRange n).take k
        obtain ⟨i, hi_take, hi_val⟩ := List.mem_iff_getElem.mp (hw : w ∈ tk)
        have hik : i < k := by
          have : i < tk.length := hi_take
          dsimp only [tk] at this
          rw [List.length_take, List.length_finRange] at this
          exact (Nat.lt_min.mp this).1
        have hget : tk[i]'hi_take = ⟨i, by omega⟩ := by
          dsimp only [tk]
          apply Fin.ext
          simp
        rw [hget] at hi_val
        have h1 : i = k := congrArg Fin.val (hi_val.trans heq)
        omega
      have htakeL : ctPrefixClause n (k + 1) aF = c ++ [⟨v, true⟩] := by
        dsimp only [ctPrefixClause, c]
        rw [finRange_take_succ hk, List.map_append, List.map_singleton]
        congr 1
        · refine List.map_congr_left fun w hw => ?_
          simp [aF, hv_nin w hw]
        · simp [aF, v]
      have htakeR : ctPrefixClause n (k + 1) aT = c ++ [⟨v, false⟩] := by
        dsimp only [ctPrefixClause, c]
        rw [finRange_take_succ hk, List.map_append, List.map_singleton]
        congr 1
        · refine List.map_congr_left fun w hw => ?_
          simp [aT, hv_nin w hw]
        · simp [aT, v]
      have hL_eq : tL.1.rootClause = c ++ [⟨v, true⟩] := tL.2.2.1.trans htakeL
      have hR_eq : tR.1.rootClause = c ++ [⟨v, false⟩] := tR.2.2.1.trans htakeR
      refine ⟨.resolve v c tL.1 tR.1, ?_, rfl, ?_⟩
      · simp only [TreeResTree.isValid, Bool.and_eq_true, decide_eq_true_eq,
          List.all_eq_true, Bool.or_eq_true]
        refine ⟨⟨⟨⟨⟨tL.2.1, tR.2.1⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩
        · rw [hL_eq]; exact List.mem_append_right _ List.mem_cons_self
        · rw [hR_eq]; exact List.mem_append_right _ List.mem_cons_self
        · rw [hL_eq]
          intro lt hlt
          rcases List.mem_append.mp hlt with h1 | h2
          · exact Or.inr h1
          · exact Or.inl (List.mem_singleton.mp h2)
        · rw [hR_eq]
          intro lt hlt
          rcases List.mem_append.mp hlt with h1 | h2
          · exact Or.inr h1
          · exact Or.inl (List.mem_singleton.mp h2)
      · dsimp only [treeResWidth]
        have hwc : clauseWidth c ≤ n := le_trans (clauseWidth_ctPrefixClause_le n k a) (by omega)
        exact max_le hwc (max_le tL.2.2.2 tR.2.2.2)

/-- **Narrow Width-`n` `TreeRes` Refutation of `CT_n` (`ctCNF_treeRes_width_le`):**
for every `n : Nat`, `ctCNF n` admits a `TreeResProof` of width `≤ n`, hence
`minDAGResWidth (ctCNF n) ≤ n` (while `cnfWidth (ctCNF n) = n` for `1 ≤ n`). -/
theorem ctCNF_treeRes_width_le (n : Nat) :
    (∃ t : TreeResProof (ctCNF n), treeResWidth t.tree ≤ n) ∧
    minDAGResWidth (ctCNF n) ≤ n ∧
    (1 ≤ n → cnfWidth (ctCNF n) = n) := by
  let p := ctPrefixTree n n 0 (Nat.zero_add n) (fun _ => false)
  let t : TreeResProof (ctCNF n) :=
    { tree := p.1
      valid := p.2.1
      root_nil := by rw [p.2.2.1, ctPrefixClause_zero] }
  have ht_w : treeResWidth t.tree ≤ n := p.2.2.2
  obtain ⟨π_dag, _, hπ_w⟩ := treeRes_embeds_in_dagRes t
  have hmin : minDAGResWidth (ctCNF n) ≤ n := by
    rw [← hπ_w] at ht_w
    exact le_trans (minDAGResWidth_le π_dag) ht_w
  refine ⟨⟨t, ht_w⟩, hmin, fun hn => ?_⟩
  have hle : cnfWidth (ctCNF n) ≤ n := by
    apply cnfWidth_le_of_all
    intro c hc
    obtain ⟨a, _, rfl⟩ := List.mem_map.mp hc
    simpa [ctPrefixClause_full] using clauseWidth_ctPrefixClause_le n n a
  have hge : n ≤ cnfWidth (ctCNF n) := by
    let a0 : Assignment n := fun _ => false
    have hc_mem : ctClause a0 ∈ ctCNF n := List.mem_map.mpr ⟨a0, mem_allAssignments a0, rfl⟩
    have hcw : clauseWidth (ctClause a0) ≤ cnfWidth (ctCNF n) := clauseWidth_le_cnfWidth hc_mem
    have hnd : (ctClause a0).Nodup := by
      dsimp only [ctClause]
      rw [List.nodup_map_iff_inj_on (List.nodup_finRange n)]
      intro x _ y _ heq
      exact congrArg Lit.var heq
    have hdedup : (dedupLits (ctClause a0)).length = (ctClause a0).length := by
      classical
      apply Nat.le_antisymm (length_dedupLits_le _)
      rw [← List.toFinset_card_of_nodup hnd]
      have hsub : (ctClause a0).toFinset ⊆ (dedupLits (ctClause a0)).toFinset := fun x hx =>
        List.mem_toFinset.mpr (mem_dedupLits.mpr (List.mem_toFinset.mp hx))
      exact le_trans (Finset.card_le_card hsub) (List.toFinset_card_le _)
    have hlen : (ctClause a0).length = n := by simp [ctClause]
    dsimp only [clauseWidth] at hcw
    omega
  omega

/-- **BSG Matching-Game vs. Atserias–Dalmau Wide-Clause Contrast
(`bsg_vs_atserias_dalmau_wide_clause_contrast`):**
1. On `ctCNF n` (`1 ≤ n`), `minDAGResWidth (ctCNF n) - cnfWidth (ctCNF n) = 0` (the width-difference
   term of Atserias–Dalmau yields zero lower bound), whereas `n + 1 ≤ π.clauseSpace` holds in
   `ABSRWResProof`, `ResConfigProof`, and `ResSpaceProof`.
2. For any arbitrary-width `cnf : CNF n` satisfying `IsBSGExpander cnf r (cDen + p) cDen` (`1 ≤ p`,
   `1 ≤ cDen`), the BSG matching game unconditionally yields `(p * (r / 2)) / cDen + 1 ≤ π.clauseSpace`
   with zero dependence on `cnfWidth cnf`. -/
theorem bsg_vs_atserias_dalmau_wide_clause_contrast :
    (∀ n : Nat, 1 ≤ n →
      minDAGResWidth (ctCNF n) - cnfWidth (ctCNF n) = 0 ∧
      (∀ π : ABSRWResProof (ctCNF n), n + 1 ≤ π.clauseSpace) ∧
      (∀ π : ResConfigProof (ctCNF n), n + 1 ≤ π.clauseSpace) ∧
      (∀ π : ResSpaceProof (ctCNF n), n + 1 ≤ resClauseSpace π)) ∧
    (∀ {n r p cDen : Nat} {cnf : CNF n},
      1 ≤ p → 1 ≤ cDen → IsBSGExpander cnf r (cDen + p) cDen →
      (∀ π : ABSRWResProof cnf, (p * (r / 2)) / cDen + 1 ≤ π.clauseSpace) ∧
      (∀ π : ResConfigProof cnf, (p * (r / 2)) / cDen + 1 ≤ π.clauseSpace) ∧
      (∀ π : ResSpaceProof cnf, (p * (r / 2)) / cDen + 1 ≤ resClauseSpace π)) := by
  refine ⟨fun n hn => ?_, fun hp hcDen hexp => bsg_expander_clause_space_lb hp hcDen hexp⟩
  obtain ⟨_, hmin, hcw⟩ := ctCNF_treeRes_width_le n
  have hex := absrw_ctCNF_exact_clauseSpace n
  refine ⟨by rw [hcw hn]; omega, hex.2.2.2.1, hex.2.2.2.2.1, hex.2.2.2.2.2⟩

/-- **Explicit Constant-Width Expander Clause-Space Lower Bounds vs. Universal `n + 1` Ceiling
(`bsg_explicit_expander_const_width_space_bounds`):**
packages the explicit `10`-CNF expander `graphPHPCNF` (`Ω(n)` clause space) and explicit `3`-CNF
expander `expanderTseitin3CNF` (`Ω(m)` clause space) alongside the universal linear upper bound
`absrwRes_universal_clauseSpace_ub` (`≤ numVars + 1`). -/
theorem bsg_explicit_expander_const_width_space_bounds :
    (∀ {n : Nat}, 320000 ≤ n →
      let G := explicitExpanderBipartiteGraph n
      (graphPHPCNF G).Unsatisfiable ∧
      cnfWidth (graphPHPCNF G) ≤ 10 ∧
      (∃ π : ABSRWResProof (graphPHPCNF G), π.clauseSpace ≤ G.edges.length + 1) ∧
      (∀ π : ABSRWResProof (graphPHPCNF G), (n / 320000) / 2 < π.clauseSpace + 7) ∧
      (∀ π : ResConfigProof (graphPHPCNF G), (n / 320000) / 2 < π.clauseSpace + 7)) ∧
    (∀ (m : Nat) (hm : 1208 ≤ m),
      let A := explicitExpanderMat m
      let hwt := explicitExpanderMat_exactRowWeight m (by omega)
      ∃ b : Fin (2 * m) → Bool,
        (expanderTseitin3CNF A hwt b).Unsatisfiable ∧
        cnfWidth (expanderTseitin3CNF A hwt b) ≤ 3 ∧
        (∃ π : ABSRWResProof (expanderTseitin3CNF A hwt b), π.clauseSpace ≤ 16 * m + 1) ∧
        (∀ π : ABSRWResProof (expanderTseitin3CNF A hwt b), m / 4832 - 4 ≤ π.clauseSpace) ∧
        (∀ π : ResSpaceProof (expanderTseitin3CNF A hwt b), m / 4832 - 3 ≤ resClauseSpace π)) := by
  refine ⟨fun hn => ?_, fun m hm => ?_⟩
  · have h := absrw_explicit_expander_graphPHP_clauseSpace_lb hn
    let ub := absrwRes_universal_clauseSpace_ub h.1
    exact ⟨h.1, h.2.1, ⟨ub.1, ub.2⟩, h.2.2.1, h.2.2.2⟩
  · obtain ⟨b, huns, hw, h1, h2⟩ := absrw_explicit_expander_tseitin_clauseSpace_lb m hm
    let ub := absrwRes_universal_clauseSpace_ub huns
    exact ⟨b, huns, hw, ⟨ub.1, le_trans ub.2 (by omega)⟩, h1, h2⟩

end PNP.BSGExpanderClauseSpaceLB
