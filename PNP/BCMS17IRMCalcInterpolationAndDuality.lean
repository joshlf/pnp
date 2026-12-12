/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.BCMS17QBFResFeasibleInterpolation

/-!
# `IR(M)-calc` Feasible Interpolation, Seven-System Synthesis, and Strategy Duality

Completes the feasible interpolation and strategy-interpolation duality theorems of Beyersdorff,
Chew, Mahajan, and Shukla, *"Feasible Interpolation for QBF Resolution Calculi"*
(LMCS 13(2:7), 2017, `https://doi.org/10.23638/LMCS-13(2:7)2017` ; ICALP 2015,
`https://doi.org/10.1007/978-3-662-47672-7_15` ; arXiv:1611.01328; ECCC TR15-059):

1. **General, Monotone, and `F^b` Feasible Interpolation for `IR(M)-calc` (Theorems 3.4, 3.5, 5.4):**
   - Bottom-up general (`≤ 3 * π.size`, `InterpCircuit`) and monotone (`≤ 2 * π.size`,
     `MonotoneCircuit`) circuit extractors on `IRSplitSpec` using `irmBoolify`, `irmPivot_decomp`,
     and `irmDerivable_instMerge`.
   - Proves Theorems 3.4 & 3.5 for `F` (`irmCalc_feasible_interpolation`,
     `irmCalc_monotone_feasible_interpolation`) and Theorem 5.4(1)–(2) for `F^b`
     (`irmCalc_selector_feasible_interpolation`, `irmCalc_selector_monotone_feasible_interpolation`).

2. **All Seven QBF Resolution Calculi (`qbf_seven_systems_feasible_interpolation`):**
   - Propagates general and monotone feasible interpolation on both `F` and `F^b` across all seven
     calculi (`Q-Res`, `QU-Res`, `LD-Q-Res`, `LQU+-Res`, `∀Exp+Res`, `IR-calc`, `IR(M)-calc`).

3. **BCMS17 Remark 5.1 Strategy-Interpolation Equivalence:**
   - Proves both directions of Remark 5.1: every winning universal countermodel strategy on the
     selector variable `b` in `F^b = ∃ p⃗ ∀ b Q q⃗ Q r⃗. (A ∨ b) ∧ (B ∨ ¬b)` computes an interpolant
     for `F` (`winning_strategy_selector_is_interpolant`), and conversely every interpolant for `F`
     extends to a winning universal countermodel strategy for `F^b`
     (`interpolant_extends_to_selector_winning_strategy`).
-/

namespace PNP.BCMS17IRMCalcInterpolationAndDuality

open PNP.FiniteSearch
open PNP.QBFProofComplexityCore
open PNP.LongDistanceQResCore
open PNP.IRMCalcCore
open PNP.IRMStrategySoundness
open PNP.BCMS17LQUPlusAndSubsumptionCore
open PNP.BoundedDepthFregeAndInterpolation
open PNP.BCMS17QBFResFeasibleInterpolation

/-! ## Section 1: General, Monotone, and `F^b` Feasible Interpolation for `IR(M)-calc` (Thms 3.4, 3.5, 5.4) -/

/-- Drop all shared `p`-literals (`l.var < nP`) from an `IRMClause`. -/
def dropPIRM (nP : Nat) (c : IRMClause) : IRMClause :=
  c.filter fun l => !(decide (l.var < nP))

/-- Single-step general BCMS17 circuit builder for `IR(M)-calc` (adding `≤ 3` gates). -/
def irmInterpStep (S : IRSplitSpec)
    (st : List (InterpGate S.nP) × List (InterpWire S.nP)) (s : IRMStep) :
    List (InterpGate S.nP) × List (InterpWire S.nP) :=
  let gates := st.1
  let wires := st.2
  match s with
  | .axiomClause raw _ =>
      let w := if decide (raw ∈ S.matrixA) then InterpWire.const false else InterpWire.const true
      (gates, wires ++ [w])
  | .inst idx _ _ =>
      (gates, wires ++ [wires.getD idx (.const false)])
  | .merge idx _ _ _ _ _ =>
      (gates, wires ++ [wires.getD idx (.const false)])
  | .resolve v _ _ _ iL iR _ =>
      let wL := wires.getD iL (.const false)
      let wR := wires.getD iR (.const false)
      if hlt : v < S.nP then
        let p : Fin S.nP := ⟨v, hlt⟩
        let k := gates.length
        (gates ++ [.and (.lit p true) wR, .and (.lit p false) wL, .or (.gate k) (.gate (k + 1))],
          wires ++ [.gate (k + 2)])
      else if S.isR v then
        (gates ++ [.and wL wR], wires ++ [.gate gates.length])
      else
        (gates ++ [.or wL wR], wires ++ [.gate gates.length])

/-- Extract a general Boolean interpolant circuit (`size ≤ 3 * π.size`) from an `IRMCalcProof`. -/
def extractIRMSpecInterpolant (S : IRSplitSpec) (π : IRMCalcProof S.toPCNF) :
    InterpCircuit S.nP :=
  let st := π.steps.foldl (irmInterpStep S) ([], [])
  { gates := st.1
    output := st.2.getD (π.steps.length - 1) (.const false) }

/-- Single-step monotone BCMS17 circuit builder for `IR(M)-calc` (adding `≤ 2` monotone gates). -/
def irmMonoStep (S : IRSplitSpec)
    (st : List (MonoGate S.nP) × List (MonoWire S.nP)) (s : IRMStep) :
    List (MonoGate S.nP) × List (MonoWire S.nP) :=
  let gates := st.1
  let wires := st.2
  match s with
  | .axiomClause raw _ =>
      let w := if decide (raw ∈ S.matrixA) then MonoWire.const false else MonoWire.const true
      (gates, wires ++ [w])
  | .inst idx _ _ =>
      (gates, wires ++ [wires.getD idx (.const false)])
  | .merge idx _ _ _ _ _ =>
      (gates, wires ++ [wires.getD idx (.const false)])
  | .resolve v _ _ _ iL iR _ =>
      let wL := wires.getD iL (.const false)
      let wR := wires.getD iR (.const false)
      if hlt : v < S.nP then
        let p : Fin S.nP := ⟨v, hlt⟩
        let k := gates.length
        (gates ++ [.or (.var p) wL, .and (.gate k) wR], wires ++ [.gate (k + 1)])
      else if S.isR v then
        (gates ++ [.and wL wR], wires ++ [.gate gates.length])
      else
        (gates ++ [.or wL wR], wires ++ [.gate gates.length])

/-- Extract a negation-free monotone interpolant circuit (`size ≤ 2 * π.size`) from an `IRMCalcProof`. -/
def extractIRMSpecMonoInterpolant (S : IRSplitSpec) (π : IRMCalcProof S.toPCNF) :
    MonotoneCircuit S.nP :=
  let st := π.steps.foldl (irmMonoStep S) ([], [])
  { gates := st.1
    output := st.2.getD (π.steps.length - 1) (.const false) }

/-- Side-conditioned shared-literal satisfaction predicate for `IR(M)-calc` interpolation. -/
private def irmPSat (nP : Nat) (a : Assignment nP) (mono side : Bool) (c : IRMClause) : Prop :=
  if mono && !side then
    ∃ l ∈ c, ∃ hlt : l.var < nP, l.sign = true ∧ a ⟨l.var, hlt⟩ = true
  else
    ∃ l ∈ c, ∃ hlt : l.var < nP, a ⟨l.var, hlt⟩ = l.sign

/-- Unified inductive soundness predicate for an `IR(M)-calc` clause `c` on side `side` under `a`. -/
private def irmSideValid (S : IRSplitSpec) (a : Assignment S.nP) (mono side : Bool)
    (c : IRMClause) : Prop :=
  irmPSat S.nP a mono side c ∨
  ∃ D : IRMClause,
    IRMDerivable (if side then S.rightPCNF a else S.leftPCNF a) D ∧
    irmClauseWF S.privPrefix D = true ∧
    irmClauseSub S.privPrefix D (dropPIRM S.nP c) ∧
    ∀ l ∈ D, S.isR l.var = side

/-- Extensional inclusion from `irmClauseEq c₁ c₂ = true`. -/
private theorem mem_of_irmClauseEq_left {c₁ c₂ : IRMClause} (heq : irmClauseEq c₁ c₂ = true)
    {l : IRMLit} (hl : l ∈ c₁) : l ∈ c₂ := by
  have h1 := ((Bool.and_eq_true _ _).mp heq).1
  exact of_decide_eq_true (List.all_eq_true.mp h1 l hl)

/-- Symmetric extensional inclusion from `irmClauseEq c₁ c₂ = true`. -/
private theorem mem_of_irmClauseEq_right {c₁ c₂ : IRMClause} (heq : irmClauseEq c₁ c₂ = true)
    {l : IRMLit} (hl : l ∈ c₂) : l ∈ c₁ := by
  have h2 := ((Bool.and_eq_true _ _).mp heq).2
  exact of_decide_eq_true (List.all_eq_true.mp h2 l hl)

/-- `irmInstLit` on `pPrefix nP ++ P` equals `irmInstLit` on `P` for `l.var ≥ nP`. -/
private theorem irmInstLit_pPrefix_ge {nP : Nat} {P : Prefix} (hge : ∀ v ∈ prefixVars P, nP ≤ v)
    (ξ : List (Nat × Bool)) {l : IRMLit} (hl : nP ≤ l.var) :
    irmInstLit (pPrefix nP ++ P) ξ l = irmInstLit P ξ l := by
  dsimp only [irmInstLit, irmInstAnnot]
  rw [irmCanonAnnot_pPrefix_ge hge hl]

/-- `irmInstLitLD` on `pPrefix nP ++ P` equals `irmInstLitLD` on `P` for `l.var ≥ nP`. -/
private theorem irmInstLitLD_pPrefix_ge {nP : Nat} {P : Prefix} (hge : ∀ v ∈ prefixVars P, nP ≤ v)
    (σ : List (Nat × LDPol)) {l : IRMLit} (hl : nP ≤ l.var) :
    irmInstLitLD (pPrefix nP ++ P) σ l = irmInstLitLD P σ l := by
  dsimp only [irmInstLitLD, irmInstAnnotLD]
  rw [irmCanonAnnot_pPrefix_ge hge hl]

/-- `irmMergeAnnot` on `pPrefix nP ++ P` equals `irmMergeAnnot` on `P` for `x ≥ nP`. -/
private theorem irmMergeAnnot_pPrefix_ge {nP : Nat} {P : Prefix} (hge : ∀ v ∈ prefixVars P, nP ≤ v)
    {x : Nat} (hx : nP ≤ x) (τ₁ τ₂ : List (Nat × LDPol)) :
    irmMergeAnnot (pPrefix nP ++ P) x τ₁ τ₂ = irmMergeAnnot P x τ₁ τ₂ := by
  dsimp only [irmMergeAnnot]
  rw [List.filterMap_append]
  rw [List.filterMap_eq_nil_iff.mpr (fun qv hqv => by obtain ⟨i, _, rfl⟩ := List.mem_map.mp hqv; rfl),
      List.nil_append]
  refine List.filterMap_congr fun qv hqv => ?_
  rcases qv with ⟨q, u⟩
  have hu : nP ≤ u := hge u (List.mem_map.mpr ⟨(q, u), hqv, rfl⟩)
  rw [levelOf_pPrefix_ge P hu, levelOf_pPrefix_ge P hx]
  have hiff : (nP + levelOf P u < nP + levelOf P x) ↔ (levelOf P u < levelOf P x) := by omega
  simp [hiff]

/-- Helper: lift a derived clause `D₀` through Boolean `irmBoolify σ` instantiation and `instmerge`
into a target `IRMStep.resolve` resolvent `c` whenever no literal of `D₀` maps to the resolved pivot. -/
private theorem irmInstLift_to_resolvent {S : IRSplitSpec} {a : Assignment S.nP} {side : Bool}
    {D₀ cParent cOut : IRMClause} {pPiv : IRMLit} {ext : List (Nat × LDPol)}
    (hder : IRMDerivable (if side then S.rightPCNF a else S.leftPCNF a) D₀)
    (hwf : irmClauseWF S.privPrefix D₀ = true)
    (f : IRMLit → IRMLit)
    (hf : ∀ l ∈ D₀, f l ∈ dropPIRM S.nP cParent ∧ irmLitSub S.privPrefix l (f l))
    (hsupp : ∀ l ∈ D₀, S.isR l.var = side)
    (hno_piv : ∀ l ∈ D₀, f l ≠ pPiv)
    (himg : ∀ l ∈ cParent.filter (· != pPiv), irmInstLitLD S.toPCNF.qprefix ext l ∈ cOut) :
    ∃ D' : IRMClause,
      IRMDerivable (if side then S.rightPCNF a else S.leftPCNF a) D' ∧
      irmClauseWF S.privPrefix D' = true ∧
      irmClauseSub S.privPrefix D' (dropPIRM S.nP cOut) ∧
      ∀ l ∈ D', S.isR l.var = side := by
  have hPhi_eq : (if side then S.rightPCNF a else S.leftPCNF a).qprefix = S.privPrefix := by
    cases side <;> rfl
  obtain ⟨hder1, hwf1⟩ := irmDerivable_inst hder (by rw [hPhi_eq]; exact hwf) (irmBoolify ext)
  rw [hPhi_eq] at hder1 hwf1
  let D₁ := irmInstClause S.privPrefix (irmBoolify ext) D₀
  let g : IRMLit → IRMLit := fun l =>
    match D₀.find? (fun l₀ => irmInstLit S.privPrefix (irmBoolify ext) l₀ == l) with
    | some l₀ => irmInstLitLD S.privPrefix ext (f l₀)
    | none => l
  have hg : ∀ l ∈ D₁, g l ∈ dropPIRM S.nP cOut ∧ irmLitSub S.privPrefix l (g l) := by
    intro l hl
    obtain ⟨l₀', hl₀', rfl⟩ := List.mem_map.mp hl
    cases hfind : D₀.find? (fun l₀ => irmInstLit S.privPrefix (irmBoolify ext) l₀ ==
        irmInstLit S.privPrefix (irmBoolify ext) l₀') with
    | none =>
        exfalso
        have := List.find?_eq_none.mp hfind l₀' hl₀'
        simp at this
    | some l₀ =>
        have hl₀_mem : l₀ ∈ D₀ := List.mem_of_find?_eq_some hfind
        have hl₀_eq : irmInstLit S.privPrefix (irmBoolify ext) l₀ =
            irmInstLit S.privPrefix (irmBoolify ext) l₀' :=
          beq_iff_eq.mp (by simpa using List.find?_some hfind)
        simp only [g, hfind]
        obtain ⟨hfl_mem, hfl_sub⟩ := hf l₀ hl₀_mem
        obtain ⟨hfl_cP, hfl_ge⟩ := List.mem_filter.mp hfl_mem
        have hfl_nlt : S.nP ≤ (f l₀).var := by
          have hnl : ¬((f l₀).var < S.nP) := by simpa using hfl_ge
          omega
        have hfl_filt : f l₀ ∈ cParent.filter (· != pPiv) :=
          List.mem_filter.mpr ⟨hfl_cP, bne_iff_ne.mpr (hno_piv l₀ hl₀_mem)⟩
        have hin_out : irmInstLitLD S.privPrefix ext (f l₀) ∈ dropPIRM S.nP cOut := by
          have hin := himg (f l₀) hfl_filt
          rw [IRSplitSpec.toPCNF, irmInstLitLD_pPrefix_ge S.priv_ge ext hfl_nlt] at hin
          exact List.mem_filter.mpr ⟨hin, hfl_ge⟩
        refine ⟨hin_out, ?_⟩
        rw [← hl₀_eq]
        obtain ⟨hv, hs, ha⟩ := hfl_sub
        refine ⟨hv, hs, ?_⟩
        dsimp only [irmInstLit, irmInstLitLD, irmInstAnnot]
        rw [← hv]
        exact irmAnnotSub_instLD S.priv_nodup ha (irmLookup_irmBoolify ext)
  obtain ⟨D', hder', hwf', hsub', hsupp'⟩ :=
    irmDerivable_instMerge (Φ := if side then S.rightPCNF a else S.leftPCNF a)
      hder1 (by rw [hPhi_eq]; exact hwf1) g (by rw [hPhi_eq]; exact hg)
  rw [hPhi_eq] at hwf' hsub'
  refine ⟨D', hder', hwf', hsub', fun l hl => ?_⟩
  obtain ⟨l₁, hl₁, hlv, _⟩ := hsupp' l hl
  obtain ⟨l₀, hl₀, rfl⟩ := List.mem_map.mp hl₁
  rw [hlv]; exact hsupp l₀ hl₀

/-- Core single-step preservation of `irmSideValid` across every `IR(M)-calc` inference rule
(unified across general/monotone and `F`/`F^b`). -/
private theorem irmSideValid_step {S : IRSplitSpec} (a : Assignment S.nP) (mono : Bool)
    (hmono : mono = true → S.pPosInA)
    {prev : List IRMClause} {s : IRMStep}
    (hv : s.isValid S.toPCNF prev = true)
    (vals : Nat → Bool)
    (hprev : ∀ (i : Nat) (hi : i < prev.length), irmSideValid S a mono (vals i) (prev[i]'hi))
    (sideOut : Bool)
    (hwire : match s with
      | .axiomClause raw _ => sideOut = !decide (raw ∈ S.matrixA)
      | .inst idx _ _ => sideOut = vals idx
      | .merge idx _ _ _ _ _ => sideOut = vals idx
      | .resolve v _ _ _ iL iR _ =>
          if hlt : v < S.nP then
            if mono then sideOut = ((a ⟨v, hlt⟩ || vals iL) && vals iR)
            else sideOut = ((a ⟨v, hlt⟩ && vals iR) || (!a ⟨v, hlt⟩ && vals iL))
          else if S.isR v then sideOut = (vals iL && vals iR)
          else sideOut = (vals iL || vals iR)) :
    irmSideValid S a mono sideOut s.clause := by
  cases s with
  | axiomClause raw c =>
      dsimp only [IRMStep.isValid] at hv
      cases hξ : univLitsFalsifying S.toPCNF.qprefix raw with
      | none => rw [hξ] at hv; simp at hv
      | some ξ =>
          rw [hξ] at hv
          simp only [Bool.and_eq_true, decide_eq_true_eq] at hv
          obtain ⟨⟨hmem, hwfC⟩, hceq⟩ := hv
          dsimp only [IRMStep.clause]
          by_cases hA : raw ∈ S.matrixA
          · have hs : sideOut = false := by simp [hA] at hwire; exact hwire
            subst hs
            by_cases hsat : raw.any (fun l => if h : l.var < S.nP then a ⟨l.var, h⟩ == l.sign else false) = true
            · left
              obtain ⟨ql, hql, hqlb⟩ := List.any_eq_true.mp hsat
              by_cases hlt : ql.var < S.nP
              · simp only [hlt, ↓reduceDIte, beq_iff_eq] at hqlb
                have hex_ql : isExistVar S.toPCNF.qprefix ql.var = true := by
                  simp [IRSplitSpec.toPCNF, isExistVar, quantOf_pPrefix_lt _ hlt]
                let l₀ : IRMLit := ⟨ql.var, ql.sign, irmCanonAnnot S.toPCNF.qprefix ql.var (irmBoolAnnot ξ)⟩
                have hlit_ax : l₀ ∈ irmAxiomClause S.toPCNF.qprefix raw ξ :=
                  List.mem_map.mpr ⟨ql, List.mem_filter.mpr ⟨hql, hex_ql⟩, rfl⟩
                have hlit_c : l₀ ∈ c := mem_of_irmClauseEq_right hceq hlit_ax
                dsimp only [irmPSat]
                split
                · next hmc =>
                  have hm_t : mono = true := by simpa using hmc
                  have hsgn : ql.sign = true := hmono hm_t raw hA ql hql hlt
                  exact ⟨l₀, hlit_c, hlt, hsgn, by simpa [hsgn] using hqlb⟩
                · exact ⟨l₀, hlit_c, hlt, hqlb⟩
              · simp [hlt] at hqlb
            · right
              let raw' := raw.filter (fun l => !(decide (l.var < S.nP)))
              have hmem_left : raw' ∈ (S.leftPCNF a).matrix := by
                refine List.mem_filterMap.mpr ⟨raw, hA, ?_⟩
                simp [restrictClauseP, Bool.eq_false_of_ne_true hsat, raw']
              have hξ' : univLitsFalsifying (S.leftPCNF a).qprefix raw' = some ξ := by
                dsimp only [IRSplitSpec.leftPCNF, raw']
                rw [← univLitsFalsifying_pPrefix_filter S.priv_ge raw]; exact hξ
              obtain ⟨hder, hwfD⟩ := irmDerivable_axiom hmem_left hξ'
              dsimp only [IRSplitSpec.leftPCNF] at hwfD
              let D := irmAxiomClause S.privPrefix raw' ξ
              refine ⟨D, hder, hwfD, ⟨id, fun l hl => ?_, fun _ _ _ _ h => h⟩, fun l hl => ?_⟩
              · obtain ⟨ql, hql, rfl⟩ := List.mem_map.mp hl
                obtain ⟨hql_raw', hex_ql⟩ := List.mem_filter.mp hql
                obtain ⟨hql_raw, hge⟩ := List.mem_filter.mp hql_raw'
                have hge_ql : S.nP ≤ ql.var := by
                  have hnl : ¬(ql.var < S.nP) := by simpa using hge
                  omega
                have hex_tot : isExistVar S.toPCNF.qprefix ql.var = true := by
                  rw [IRSplitSpec.toPCNF, isExistVar_pPrefix_ge S.privPrefix hge_ql]; exact hex_ql
                have hax_mem : (⟨ql.var, ql.sign, irmCanonAnnot S.privPrefix ql.var (irmBoolAnnot ξ)⟩ : IRMLit) ∈
                    irmAxiomClause S.toPCNF.qprefix raw ξ := by
                  rw [← irmCanonAnnot_pPrefix_ge S.priv_ge hge_ql]
                  exact List.mem_map.mpr ⟨ql, List.mem_filter.mpr ⟨hql_raw, hex_tot⟩, rfl⟩
                have hin_c : (⟨ql.var, ql.sign, irmCanonAnnot S.privPrefix ql.var (irmBoolAnnot ξ)⟩ : IRMLit) ∈
                    dropPIRM S.nP c :=
                  List.mem_filter.mpr ⟨mem_of_irmClauseEq_right hceq hax_mem, hge⟩
                refine ⟨hin_c, rfl, rfl, irmAnnotSub_refl (irmCanonAnnot_idemp S.priv_nodup ql.var _).symm⟩
              · obtain ⟨ql, hql, rfl⟩ := List.mem_map.mp hl
                obtain ⟨hql_raw', hex_ql⟩ := List.mem_filter.mp hql
                obtain ⟨hql_raw, hge⟩ := List.mem_filter.mp hql_raw'
                have hnotlt : ¬(ql.var < S.nP) := by simpa using hge
                rcases S.matrixA_vars raw hA ql hql_raw with hlt | ⟨_, hnr⟩
                · exact absurd hlt hnotlt
                · exact hnr hex_ql
          · have hB : raw ∈ S.matrixB := (List.mem_append.mp hmem).resolve_left hA
            have hs : sideOut = true := by simp [hA] at hwire; exact hwire
            subst hs
            by_cases hsat : raw.any (fun l => if h : l.var < S.nP then a ⟨l.var, h⟩ == l.sign else false) = true
            · left
              obtain ⟨ql, hql, hqlb⟩ := List.any_eq_true.mp hsat
              by_cases hlt : ql.var < S.nP
              · simp only [hlt, ↓reduceDIte, beq_iff_eq] at hqlb
                have hex_ql : isExistVar S.toPCNF.qprefix ql.var = true := by
                  simp [IRSplitSpec.toPCNF, isExistVar, quantOf_pPrefix_lt _ hlt]
                let l₀ : IRMLit := ⟨ql.var, ql.sign, irmCanonAnnot S.toPCNF.qprefix ql.var (irmBoolAnnot ξ)⟩
                have hlit_ax : l₀ ∈ irmAxiomClause S.toPCNF.qprefix raw ξ :=
                  List.mem_map.mpr ⟨ql, List.mem_filter.mpr ⟨hql, hex_ql⟩, rfl⟩
                have hlit_c : l₀ ∈ c := mem_of_irmClauseEq_right hceq hlit_ax
                dsimp only [irmPSat]; simp only [Bool.not_true, Bool.and_false, Bool.false_eq_true, ↓reduceIte]
                exact ⟨l₀, hlit_c, hlt, hqlb⟩
              · simp [hlt] at hqlb
            · right
              let raw' := raw.filter (fun l => !(decide (l.var < S.nP)))
              have hmem_right : raw' ∈ (S.rightPCNF a).matrix := by
                refine List.mem_filterMap.mpr ⟨raw, hB, ?_⟩
                simp [restrictClauseP, Bool.eq_false_of_ne_true hsat, raw']
              have hξ' : univLitsFalsifying (S.rightPCNF a).qprefix raw' = some ξ := by
                dsimp only [IRSplitSpec.rightPCNF, raw']
                rw [← univLitsFalsifying_pPrefix_filter S.priv_ge raw]; exact hξ
              obtain ⟨hder, hwfD⟩ := irmDerivable_axiom hmem_right hξ'
              dsimp only [IRSplitSpec.rightPCNF] at hwfD
              let D := irmAxiomClause S.privPrefix raw' ξ
              refine ⟨D, hder, hwfD, ⟨id, fun l hl => ?_, fun _ _ _ _ h => h⟩, fun l hl => ?_⟩
              · obtain ⟨ql, hql, rfl⟩ := List.mem_map.mp hl
                obtain ⟨hql_raw', hex_ql⟩ := List.mem_filter.mp hql
                obtain ⟨hql_raw, hge⟩ := List.mem_filter.mp hql_raw'
                have hge_ql : S.nP ≤ ql.var := by
                  have hnl : ¬(ql.var < S.nP) := by simpa using hge
                  omega
                have hex_tot : isExistVar S.toPCNF.qprefix ql.var = true := by
                  rw [IRSplitSpec.toPCNF, isExistVar_pPrefix_ge S.privPrefix hge_ql]; exact hex_ql
                have hax_mem : (⟨ql.var, ql.sign, irmCanonAnnot S.privPrefix ql.var (irmBoolAnnot ξ)⟩ : IRMLit) ∈
                    irmAxiomClause S.toPCNF.qprefix raw ξ := by
                  rw [← irmCanonAnnot_pPrefix_ge S.priv_ge hge_ql]
                  exact List.mem_map.mpr ⟨ql, List.mem_filter.mpr ⟨hql_raw, hex_tot⟩, rfl⟩
                have hin_c : (⟨ql.var, ql.sign, irmCanonAnnot S.privPrefix ql.var (irmBoolAnnot ξ)⟩ : IRMLit) ∈
                    dropPIRM S.nP c :=
                  List.mem_filter.mpr ⟨mem_of_irmClauseEq_right hceq hax_mem, hge⟩
                refine ⟨hin_c, rfl, rfl, irmAnnotSub_refl (irmCanonAnnot_idemp S.priv_nodup ql.var _).symm⟩
              · obtain ⟨ql, hql, rfl⟩ := List.mem_map.mp hl
                obtain ⟨hql_raw', hex_ql⟩ := List.mem_filter.mp hql
                obtain ⟨hql_raw, hge⟩ := List.mem_filter.mp hql_raw'
                have hnotlt : ¬(ql.var < S.nP) := by simpa using hge
                rcases S.matrixB_vars raw hB ql hql_raw with hlt | ⟨_, hr⟩
                · exact absurd hlt hnotlt
                · exact hr hex_ql
  | inst idx ξ c =>
      dsimp only [IRMStep.isValid] at hv
      cases hget : prev[idx]? with
      | none => rw [hget] at hv; simp at hv
      | some c₀ =>
          rw [hget] at hv
          obtain ⟨_, hceq⟩ := (Bool.and_eq_true _ _).mp hv
          have hidx_lt : idx < prev.length := by
            by_contra hge
            rw [List.getElem?_eq_none (Nat.le_of_not_lt hge)] at hget; cases hget
          have hc₀_eq : prev[idx]'hidx_lt = c₀ := by
            rw [List.getElem?_eq_getElem hidx_lt] at hget; exact Option.some.inj hget
          subst hwire
          dsimp only [IRMStep.clause]
          rcases hc₀_eq ▸ hprev idx hidx_lt with hpsat | ⟨D₀, hder₀, hwf₀, ⟨f, hf, _⟩, hsupp₀⟩
          · left
            dsimp only [irmPSat] at hpsat ⊢
            split at hpsat
            · next hc =>
              simp only [hc, ↓reduceIte]
              obtain ⟨l, hl, hlt, hsgn, ha⟩ := hpsat
              exact ⟨irmInstLit S.toPCNF.qprefix ξ l,
                mem_of_irmClauseEq_right hceq (List.mem_map_of_mem hl), hlt, hsgn, ha⟩
            · next hc =>
              simp only [hc]
              obtain ⟨l, hl, hlt, ha⟩ := hpsat
              exact ⟨irmInstLit S.toPCNF.qprefix ξ l,
                mem_of_irmClauseEq_right hceq (List.mem_map_of_mem hl), hlt, ha⟩
          · right
            have hPhi_eq : (if vals idx then S.rightPCNF a else S.leftPCNF a).qprefix = S.privPrefix := by
              cases vals idx <;> rfl
            obtain ⟨hder1, hwf1⟩ := irmDerivable_inst hder₀ (by rw [hPhi_eq]; exact hwf₀) ξ
            rw [hPhi_eq] at hder1 hwf1
            let D₁ := irmInstClause S.privPrefix ξ D₀
            let g : IRMLit → IRMLit := fun l =>
              match D₀.find? (fun l₀ => irmInstLit S.privPrefix ξ l₀ == l) with
              | some l₀ => irmInstLit S.privPrefix ξ (f l₀)
              | none => l
            have hg : ∀ l ∈ D₁, g l ∈ dropPIRM S.nP c ∧ irmLitSub S.privPrefix l (g l) := by
              intro l hl
              obtain ⟨l₀', hl₀', rfl⟩ := List.mem_map.mp hl
              cases hfind : D₀.find? (fun l₀ => irmInstLit S.privPrefix ξ l₀ ==
                  irmInstLit S.privPrefix ξ l₀') with
              | none =>
                  exfalso; have := List.find?_eq_none.mp hfind l₀' hl₀'; simp at this
              | some l₀ =>
                  have hl₀_mem : l₀ ∈ D₀ := List.mem_of_find?_eq_some hfind
                  have hl₀_eq : irmInstLit S.privPrefix ξ l₀ = irmInstLit S.privPrefix ξ l₀' :=
                    beq_iff_eq.mp (by simpa using List.find?_some hfind)
                  simp only [g, hfind]
                  obtain ⟨hfl_mem, hv, hs, ha⟩ := hf l₀ hl₀_mem
                  obtain ⟨hfl_c₀, hfl_ge⟩ := List.mem_filter.mp hfl_mem
                  have hge_fl : S.nP ≤ (f l₀).var := by
                    have hnl : ¬((f l₀).var < S.nP) := by simpa using hfl_ge
                    omega
                  have hin_c : irmInstLit S.privPrefix ξ (f l₀) ∈ dropPIRM S.nP c := by
                    have h1 : irmInstLit S.toPCNF.qprefix ξ (f l₀) ∈ c :=
                      mem_of_irmClauseEq_right hceq (List.mem_map_of_mem hfl_c₀)
                    rw [IRSplitSpec.toPCNF, irmInstLit_pPrefix_ge S.priv_ge ξ hge_fl] at h1
                    exact List.mem_filter.mpr ⟨h1, hfl_ge⟩
                  refine ⟨hin_c, ?_⟩
                  rw [← hl₀_eq]
                  refine ⟨hv, hs, ?_⟩
                  dsimp only [irmInstLit]
                  rw [← hv]
                  exact irmAnnotSub_inst S.priv_nodup ha ξ
            obtain ⟨D', hder', hwf', hsub', hsupp'⟩ :=
              irmDerivable_instMerge (Φ := if vals idx then S.rightPCNF a else S.leftPCNF a)
                hder1 (by rw [hPhi_eq]; exact hwf1) g (by rw [hPhi_eq]; exact hg)
            rw [hPhi_eq] at hwf' hsub'
            refine ⟨D', hder', hwf', hsub', fun l hl => ?_⟩
            obtain ⟨l₁, hl₁, hlv, _⟩ := hsupp' l hl
            obtain ⟨l₀, hl₀, rfl⟩ := List.mem_map.mp hl₁
            rw [hlv]; exact hsupp₀ l₀ hl₀
  | merge idx v sgn τ₁ τ₂ c =>
      dsimp only [IRMStep.isValid] at hv
      cases hget : prev[idx]? with
      | none => rw [hget] at hv; simp at hv
      | some c₀ =>
          rw [hget] at hv
          simp only [Bool.and_eq_true, decide_eq_true_eq] at hv
          obtain ⟨⟨⟨hv_ex, hsame⟩, _⟩, ⟨hm1, hm2⟩, hceq⟩ := hv
          have hidx_lt : idx < prev.length := by
            by_contra hge
            rw [List.getElem?_eq_none (Nat.le_of_not_lt hge)] at hget; cases hget
          have hc₀_eq : prev[idx]'hidx_lt = c₀ := by
            rw [List.getElem?_eq_getElem hidx_lt] at hget; exact Option.some.inj hget
          subst hwire
          dsimp only [IRMStep.clause]
          let p₁ : IRMLit := ⟨v, sgn, τ₁⟩
          let p₂ : IRMLit := ⟨v, sgn, τ₂⟩
          let pM : IRMLit := ⟨v, sgn, irmMergeAnnot S.toPCNF.qprefix v τ₁ τ₂⟩
          have hpM_in : pM ∈ c :=
            mem_of_irmClauseEq_right hceq (List.mem_append_right _ List.mem_cons_self)
          rcases hc₀_eq ▸ hprev idx hidx_lt with hpsat | ⟨D₀, hder₀, hwf₀, ⟨f, hf, _⟩, hsupp₀⟩
          · left
            have htransfer : ∀ l ∈ c₀, ∃ l' ∈ c, l'.var = l.var ∧ l'.sign = l.sign := fun l hl => by
              by_cases h1 : l = p₁
              · exact ⟨pM, hpM_in, h1 ▸ rfl, h1 ▸ rfl⟩
              · by_cases h2 : l = p₂
                · exact ⟨pM, hpM_in, h2 ▸ rfl, h2 ▸ rfl⟩
                · refine ⟨l, mem_of_irmClauseEq_right hceq (List.mem_append_left _
                    (List.mem_filter.mpr ⟨hl, by
                      simp only [Bool.and_eq_true, bne_iff_ne]; exact ⟨h1, h2⟩⟩)), rfl, rfl⟩
            dsimp only [irmPSat] at hpsat ⊢
            split at hpsat
            · next hc =>
              simp only [hc, ↓reduceIte]
              obtain ⟨l, hl, hlt, hsgn, ha⟩ := hpsat
              obtain ⟨l', hl', hlv, hls⟩ := htransfer l hl
              exact ⟨l', hl', hlv ▸ hlt, hls.trans hsgn, by simpa [hlv] using ha⟩
            · next hc =>
              simp only [hc]
              obtain ⟨l, hl, hlt, ha⟩ := hpsat
              obtain ⟨l', hl', hlv, hls⟩ := htransfer l hl
              exact ⟨l', hl', hlv ▸ hlt, by simpa [hlv, hls] using ha⟩
          · right
            have hPhi_eq : (if vals idx then S.rightPCNF a else S.leftPCNF a).qprefix = S.privPrefix := by
              cases vals idx <;> rfl
            let g : IRMLit → IRMLit := fun l =>
              if f l == p₁ || f l == p₂ then pM else f l
            have hg : ∀ l ∈ D₀, g l ∈ dropPIRM S.nP c ∧ irmLitSub S.privPrefix l (g l) := by
              intro l hl
              obtain ⟨hfl_mem, hv_l, hs_l, ha_l⟩ := hf l hl
              obtain ⟨hfl_c₀, hfl_ge⟩ := List.mem_filter.mp hfl_mem
              have hge_fl : S.nP ≤ (f l).var := by
                have hnl : ¬((f l).var < S.nP) := by simpa using hfl_ge
                omega
              by_cases h12 : (f l == p₁ || f l == p₂) = true
              · simp only [g, h12, ↓reduceIte]
                have hfl_eq : f l = p₁ ∨ f l = p₂ := by simpa using h12
                have hv_ge : S.nP ≤ v :=
                  hfl_eq.elim
                    (fun h => by have := congrArg IRMLit.var h; dsimp [p₁] at this; omega)
                    (fun h => by have := congrArg IRMLit.var h; dsimp [p₂] at this; omega)
                have hpM_drop : pM ∈ dropPIRM S.nP c :=
                  List.mem_filter.mpr ⟨hpM_in, by
                    simp only [pM, Bool.not_eq_true', decide_eq_false_iff_not]; omega⟩
                have hsame' : τ₁ = irmCanonAnnot S.privPrefix v τ₁ ∧
                    τ₂ = irmCanonAnnot S.privPrefix v τ₂ ∧
                    τ₁.map Prod.fst = τ₂.map Prod.fst := by
                  simp only [irmSameDomain, Bool.and_eq_true, decide_eq_true_eq, IRSplitSpec.toPCNF,
                    irmCanonAnnot_pPrefix_ge S.priv_ge hv_ge] at hsame
                  exact ⟨hsame.1.1, hsame.1.2, hsame.2⟩
                have hdom12 : ∀ u, (irmLookup τ₁ u).isSome ↔ (irmLookup τ₂ u).isSome := by
                  intro u
                  have hmem_fst : ∀ (τ : List (Nat × LDPol)),
                      (irmLookup τ u).isSome = true ↔ u ∈ τ.map Prod.fst := fun τ => by
                    dsimp only [irmLookup]
                    constructor
                    · intro h
                      cases hf' : τ.find? (fun p => p.1 == u) with
                      | none => rw [hf'] at h; simp at h
                      | some pr =>
                          exact List.mem_map.mpr ⟨pr, List.mem_of_find?_eq_some hf',
                            beq_iff_eq.mp (by simpa using List.find?_some hf')⟩
                    · intro hu
                      obtain ⟨pr, hpr, hpr_eq⟩ := List.mem_map.mp hu
                      cases hf' : τ.find? (fun p => p.1 == u) with
                      | none =>
                          exfalso; have := List.find?_eq_none.mp hf' pr hpr
                          simp [hpr_eq] at this
                      | some _ => rfl
                  rw [hmem_fst τ₁, hmem_fst τ₂, hsame'.2.2]
                have hpM_eq : pM.annot = irmMergeAnnot S.privPrefix v τ₁ τ₂ := by
                  dsimp only [pM, IRSplitSpec.toPCNF]
                  exact irmMergeAnnot_pPrefix_ge S.priv_ge hv_ge τ₁ τ₂
                have hsub_M : ∀ (τ : List (Nat × LDPol)), (τ = τ₁ ∨ τ = τ₂) →
                    irmAnnotSub S.privPrefix v τ (irmMergeAnnot S.privPrefix v τ₁ τ₂) := by
                  intro τ hτ
                  refine ⟨hτ.elim (· ▸ hsame'.1) (· ▸ hsame'.2.1),
                    (irmCanonAnnot_irmMergeAnnot S.priv_nodup v τ₁ τ₂).symm, fun u => ?_⟩
                  rw [irmLookup_irmMergeAnnot S.privPrefix S.priv_nodup v u τ₁ τ₂]
                  rcases hτ with rfl | rfl
                  · rw [hsame'.1, irmLookup_irmCanonAnnot S.privPrefix S.priv_nodup v u]
                    by_cases hc :
                        (isUnivVar S.privPrefix u && decide (levelOf S.privPrefix u < levelOf S.privPrefix v)) = true
                    · simp only [hc, ↓reduceIte]
                      cases h1 : irmLookup τ u <;> cases h2 : irmLookup τ₂ u
                      · simp
                      · exfalso; have := (hdom12 u).mpr (by simp [h2]); simp [h1] at this
                      · exfalso; have := (hdom12 u).mp (by simp [h1]); simp [h2] at this
                      · refine ⟨by simp, fun p q hp hq => ?_⟩
                        injection hp with hp'; injection hq with hq'; subst hp' hq'
                        exact ldPolSub_mergeLDPol_left _ _
                    · simp [Bool.eq_false_of_ne_true hc]
                  · rw [hsame'.2.1, irmLookup_irmCanonAnnot S.privPrefix S.priv_nodup v u]
                    by_cases hc :
                        (isUnivVar S.privPrefix u && decide (levelOf S.privPrefix u < levelOf S.privPrefix v)) = true
                    · simp only [hc, ↓reduceIte]
                      cases h1 : irmLookup τ₁ u <;> cases h2 : irmLookup τ u
                      · simp
                      · exfalso; have := (hdom12 u).mpr (by simp [h2]); simp [h1] at this
                      · exfalso; have := (hdom12 u).mp (by simp [h1]); simp [h2] at this
                      · refine ⟨by simp, fun p q hp hq => ?_⟩
                        injection hp with hp'; injection hq with hq'; subst hp' hq'
                        exact ldPolSub_mergeLDPol_right _ _
                    · simp [Bool.eq_false_of_ne_true hc]
                refine ⟨hpM_drop, ?_⟩
                rcases hfl_eq with heq1 | heq2
                · have hlv : l.var = v := hv_l.trans (congrArg IRMLit.var heq1)
                  have hls : l.sign = sgn := hs_l.trans (congrArg IRMLit.sign heq1)
                  refine ⟨hlv, hls, ?_⟩
                  rw [hpM_eq, hlv]
                  exact irmAnnotSub_trans (by rw [← hlv]; simpa [heq1, p₁] using ha_l)
                    (hsub_M τ₁ (Or.inl rfl))
                · have hlv : l.var = v := hv_l.trans (congrArg IRMLit.var heq2)
                  have hls : l.sign = sgn := hs_l.trans (congrArg IRMLit.sign heq2)
                  refine ⟨hlv, hls, ?_⟩
                  rw [hpM_eq, hlv]
                  exact irmAnnotSub_trans (by rw [← hlv]; simpa [heq2, p₂] using ha_l)
                    (hsub_M τ₂ (Or.inr rfl))
              · simp only [g, Bool.eq_false_of_ne_true h12, Bool.false_eq_true, ↓reduceIte]
                have hne1 : f l ≠ p₁ := fun h => h12 (by simp [h])
                have hne2 : f l ≠ p₂ := fun h => h12 (by simp [h])
                have hfl_in_c : f l ∈ c := mem_of_irmClauseEq_right hceq (List.mem_append_left _
                  (List.mem_filter.mpr ⟨hfl_c₀, by
                    simp only [Bool.and_eq_true, bne_iff_ne]; exact ⟨hne1, hne2⟩⟩))
                exact ⟨List.mem_filter.mpr ⟨hfl_in_c, hfl_ge⟩, hv_l, hs_l, ha_l⟩
            obtain ⟨D', hder', hwf', hsub', hsupp'⟩ :=
              irmDerivable_instMerge (Φ := if vals idx then S.rightPCNF a else S.leftPCNF a)
                hder₀ (by rw [hPhi_eq]; exact hwf₀) g (by rw [hPhi_eq]; exact hg)
            rw [hPhi_eq] at hwf' hsub'
            refine ⟨D', hder', hwf', hsub', fun l hl => ?_⟩
            obtain ⟨l₀, hl₀, hlv, _⟩ := hsupp' l hl
            rw [hlv]; exact hsupp₀ l₀ hl₀
  | resolve v τ ξ σ iL iR c =>
      dsimp only [IRMStep.isValid] at hv
      cases hgetL : prev[iL]? with
      | none => rw [hgetL] at hv; simp at hv
      | some cL =>
          cases hgetR : prev[iR]? with
          | none => rw [hgetL, hgetR] at hv; simp at hv
          | some cR =>
              rw [hgetL, hgetR] at hv
              simp only [Bool.and_eq_true, decide_eq_true_eq] at hv
              obtain ⟨⟨⟨hv_ex, hdom⟩, _⟩, ⟨hmemL, hmemR⟩, hceq⟩ := hv
              have hiL_lt : iL < prev.length := by
                by_contra hge
                rw [List.getElem?_eq_none (Nat.le_of_not_lt hge)] at hgetL; cases hgetL
              have hiR_lt : iR < prev.length := by
                by_contra hge
                rw [List.getElem?_eq_none (Nat.le_of_not_lt hge)] at hgetR; cases hgetR
              have hcL_eq : prev[iL]'hiL_lt = cL := by
                rw [List.getElem?_eq_getElem hiL_lt] at hgetL; exact Option.some.inj hgetL
              have hcR_eq : prev[iR]'hiR_lt = cR := by
                rw [List.getElem?_eq_getElem hiR_lt] at hgetR; exact Option.some.inj hgetR
              have hinvL := hcL_eq ▸ hprev iL hiL_lt
              have hinvR := hcR_eq ▸ hprev iR hiR_lt
              dsimp only [IRMStep.clause]
              let τL := irmCanonAnnot S.toPCNF.qprefix v (irmBoolAnnot τ ++ ξ)
              let τR := irmCanonAnnot S.toPCNF.qprefix v (irmBoolAnnot τ ++ σ)
              let pL : IRMLit := ⟨v, true, τL⟩
              let pR : IRMLit := ⟨v, false, τR⟩
              have himgL : ∀ l ∈ cL.filter (· != pL), irmInstLitLD S.toPCNF.qprefix σ l ∈ c := fun l hl =>
                mem_of_irmClauseEq_right hceq (List.mem_append_left _ (List.mem_map_of_mem hl))
              have himgR : ∀ l ∈ cR.filter (· != pR), irmInstLitLD S.toPCNF.qprefix ξ l ∈ c := fun l hl =>
                mem_of_irmClauseEq_right hceq (List.mem_append_right _ (List.mem_map_of_mem hl))
              -- Lift helpers when `pSat` holds and the witnessing literal cannot equal `pL` / `pR`.
              have hPSatL : ∀ (sL : Bool), irmPSat S.nP a mono sL cL →
                  (∀ l ∈ cL, (hlt : l.var < S.nP) →
                    (if mono && !sL then l.sign = true ∧ a ⟨l.var, hlt⟩ = true
                     else a ⟨l.var, hlt⟩ = l.sign) → l ≠ pL) →
                  irmPSat S.nP a mono sL c := fun sL hps hne => by
                dsimp only [irmPSat] at hps ⊢
                split at hps
                · next hc =>
                  simp only [hc, ↓reduceIte]
                  obtain ⟨l, hl, hlt, hsgn, ha⟩ := hps
                  have hnep := hne l hl hlt (by simp [hc, hsgn, ha])
                  exact ⟨irmInstLitLD S.toPCNF.qprefix σ l,
                    himgL l (List.mem_filter.mpr ⟨hl, bne_iff_ne.mpr hnep⟩), hlt, hsgn, ha⟩
                · next hc =>
                  simp only [hc]
                  obtain ⟨l, hl, hlt, ha⟩ := hps
                  have hnep := hne l hl hlt (by simp [hc, ha])
                  exact ⟨irmInstLitLD S.toPCNF.qprefix σ l,
                    himgL l (List.mem_filter.mpr ⟨hl, bne_iff_ne.mpr hnep⟩), hlt, ha⟩
              have hPSatR : ∀ (sR : Bool), irmPSat S.nP a mono sR cR →
                  (∀ l ∈ cR, (hlt : l.var < S.nP) →
                    (if mono && !sR then l.sign = true ∧ a ⟨l.var, hlt⟩ = true
                     else a ⟨l.var, hlt⟩ = l.sign) → l ≠ pR) →
                  irmPSat S.nP a mono sR c := fun sR hps hne => by
                dsimp only [irmPSat] at hps ⊢
                split at hps
                · next hc =>
                  simp only [hc, ↓reduceIte]
                  obtain ⟨l, hl, hlt, hsgn, ha⟩ := hps
                  have hnep := hne l hl hlt (by simp [hc, hsgn, ha])
                  exact ⟨irmInstLitLD S.toPCNF.qprefix ξ l,
                    himgR l (List.mem_filter.mpr ⟨hl, bne_iff_ne.mpr hnep⟩), hlt, hsgn, ha⟩
                · next hc =>
                  simp only [hc]
                  obtain ⟨l, hl, hlt, ha⟩ := hps
                  have hnep := hne l hl hlt (by simp [hc, ha])
                  exact ⟨irmInstLitLD S.toPCNF.qprefix ξ l,
                    himgR l (List.mem_filter.mpr ⟨hl, bne_iff_ne.mpr hnep⟩), hlt, ha⟩
              by_cases hv_p : v < S.nP
              · simp only [hv_p, ↓reduceDIte] at hwire
                have hno_pL : ∀ (f : IRMLit → IRMLit) (D₀ : IRMClause),
                    (∀ l ∈ D₀, f l ∈ dropPIRM S.nP cL ∧ irmLitSub S.privPrefix l (f l)) →
                    ∀ l ∈ D₀, f l ≠ pL := fun f D₀ hf l hl heq => by
                  have hge := (List.mem_filter.mp (hf l hl).1).2
                  rw [heq] at hge; simp [pL, hv_p] at hge
                have hno_pR : ∀ (f : IRMLit → IRMLit) (D₀ : IRMClause),
                    (∀ l ∈ D₀, f l ∈ dropPIRM S.nP cR ∧ irmLitSub S.privPrefix l (f l)) →
                    ∀ l ∈ D₀, f l ≠ pR := fun f D₀ hf l hl heq => by
                  have hge := (List.mem_filter.mp (hf l hl).1).2
                  rw [heq] at hge; simp [pR, hv_p] at hge
                have hkeepL_false : ∀ (sL : Bool), a ⟨v, hv_p⟩ = false →
                    ∀ l ∈ cL, (hlt : l.var < S.nP) →
                      (if mono && !sL then l.sign = true ∧ a ⟨l.var, hlt⟩ = true
                       else a ⟨l.var, hlt⟩ = l.sign) → l ≠ pL := fun sL haF l _ hlt hcond heq => by
                  have h1 : l.var = v := congrArg IRMLit.var heq
                  have h2 : l.sign = true := congrArg IRMLit.sign heq
                  have ha_l : a ⟨l.var, hlt⟩ = false := by
                    have hfin : (⟨l.var, hlt⟩ : Fin S.nP) = ⟨v, hv_p⟩ := Fin.ext h1
                    rw [hfin]; exact haF
                  split at hcond
                  · rw [ha_l] at hcond; cases hcond.2
                  · rw [ha_l, h2] at hcond; cases hcond
                have hkeepR_true : ∀ (sR : Bool), a ⟨v, hv_p⟩ = true →
                    ∀ l ∈ cR, (hlt : l.var < S.nP) →
                      (if mono && !sR then l.sign = true ∧ a ⟨l.var, hlt⟩ = true
                       else a ⟨l.var, hlt⟩ = l.sign) → l ≠ pR := fun sR haT l _ hlt hcond heq => by
                  have h1 : l.var = v := congrArg IRMLit.var heq
                  have h2 : l.sign = false := congrArg IRMLit.sign heq
                  have ha_l : a ⟨l.var, hlt⟩ = true := by
                    have hfin : (⟨l.var, hlt⟩ : Fin S.nP) = ⟨v, hv_p⟩ := Fin.ext h1
                    rw [hfin]; exact haT
                  split at hcond
                  · rw [h2] at hcond; cases hcond.1
                  · rw [ha_l, h2] at hcond; cases hcond
                have hLiftL_p : ∀ (sL : Bool), a ⟨v, hv_p⟩ = false →
                    irmSideValid S a mono sL cL → irmSideValid S a mono sL c := fun sL haF hL =>
                  hL.elim (fun hps => Or.inl (hPSatL sL hps (hkeepL_false sL haF)))
                    (fun ⟨D₀, hder₀, hwf₀, ⟨f, hf, _⟩, hsupp₀⟩ =>
                      Or.inr (irmInstLift_to_resolvent hder₀ hwf₀ f hf hsupp₀ (hno_pL f D₀ hf) himgL))
                have hLiftR_p : ∀ (sR : Bool), a ⟨v, hv_p⟩ = true →
                    irmSideValid S a mono sR cR → irmSideValid S a mono sR c := fun sR haT hR =>
                  hR.elim (fun hps => Or.inl (hPSatR sR hps (hkeepR_true sR haT)))
                    (fun ⟨D₀, hder₀, hwf₀, ⟨f, hf, _⟩, hsupp₀⟩ =>
                      Or.inr (irmInstLift_to_resolvent hder₀ hwf₀ f hf hsupp₀ (hno_pR f D₀ hf) himgR))
                cases mono
                · simp only [Bool.false_eq_true, ↓reduceIte] at hwire
                  cases haP : a ⟨v, hv_p⟩
                  · have hs : sideOut = vals iL := by simp [haP] at hwire; exact hwire
                    rw [hs]; exact hLiftL_p (vals iL) haP hinvL
                  · have hs : sideOut = vals iR := by simp [haP] at hwire; exact hwire
                    rw [hs]; exact hLiftR_p (vals iR) haP hinvR
                · simp only [↓reduceIte] at hwire
                  cases haP : a ⟨v, hv_p⟩
                  · cases hvL : vals iL
                    · have hs : sideOut = false := by simp [haP, hvL] at hwire; exact hwire
                      rw [hs]; rw [hvL] at hinvL
                      exact hLiftL_p false haP hinvL
                    · cases hvR : vals iR
                      · -- Critical monotone Case 4: `a[v] = false, vals iL = true, vals iR = false`!
                        have hs : sideOut = false := by simp [haP, hvL, hvR] at hwire; exact hwire
                        rw [hs]; rw [hvR] at hinvR
                        rcases hinvR with hps | ⟨D₀, hder₀, hwf₀, ⟨f, hf, _⟩, hsupp₀⟩
                        · refine Or.inl (hPSatR false hps fun l _ hlt hcond heq => ?_)
                          have h2 : l.sign = false := congrArg IRMLit.sign heq
                          simp only [Bool.not_false, Bool.and_self, ↓reduceIte] at hcond
                          rw [h2] at hcond; cases hcond.1
                        · exact Or.inr (irmInstLift_to_resolvent hder₀ hwf₀ f hf hsupp₀ (hno_pR f D₀ hf) himgR)
                      · have hs : sideOut = true := by simp [haP, hvL, hvR] at hwire; exact hwire
                        rw [hs]; rw [hvL] at hinvL
                        exact hLiftL_p true haP hinvL
                  · have hs : sideOut = vals iR := by simp [haP] at hwire; exact hwire
                    rw [hs]; exact hLiftR_p (vals iR) haP hinvR
              · simp only [hv_p, ↓reduceDIte] at hwire
                have hv_ge : S.nP ≤ v := Nat.le_of_not_lt hv_p
                have hv_ex_priv : isExistVar S.privPrefix v = true := by
                  rwa [IRSplitSpec.toPCNF, isExistVar_pPrefix_ge S.privPrefix hv_ge] at hv_ex
                have hdom_priv : irmResolveDomainsOK S.privPrefix v τ ξ σ = true := by
                  rwa [IRSplitSpec.toPCNF, irmResolveDomainsOK_pPrefix_ge S.priv_ge hv_ge] at hdom
                have hτL_priv : τL = irmCanonAnnot S.privPrefix v (irmBoolAnnot τ ++ ξ) :=
                  irmCanonAnnot_pPrefix_ge S.priv_ge hv_ge _
                have hτR_priv : τR = irmCanonAnnot S.privPrefix v (irmBoolAnnot τ ++ σ) :=
                  irmCanonAnnot_pPrefix_ge S.priv_ge hv_ge _
                have hkeep_geL : ∀ (sL : Bool), ∀ l ∈ cL, (hlt : l.var < S.nP) →
                    (if mono && !sL then l.sign = true ∧ a ⟨l.var, hlt⟩ = true
                     else a ⟨l.var, hlt⟩ = l.sign) → l ≠ pL := fun _ l _ hlt _ heq => by
                  have h1 : l.var = v := congrArg IRMLit.var heq; omega
                have hkeep_geR : ∀ (sR : Bool), ∀ l ∈ cR, (hlt : l.var < S.nP) →
                    (if mono && !sR then l.sign = true ∧ a ⟨l.var, hlt⟩ = true
                     else a ⟨l.var, hlt⟩ = l.sign) → l ≠ pR := fun _ l _ hlt _ heq => by
                  have h1 : l.var = v := congrArg IRMLit.var heq; omega
                -- Same-side resolution using `irmPivot_decomp`, `irmDerivable_resolve`, `irmDerivable_instMerge`.
                have hResolveSame : ∀ (side : Bool),
                    irmSideValid S a mono side cL → irmSideValid S a mono side cR →
                    irmSideValid S a mono side c := by
                  intro side hL hR
                  rcases hL with hpsL | ⟨DL, hderL, hwfL, ⟨fL, hfL, hinjL⟩, hsuppL⟩
                  · exact Or.inl (hPSatL side hpsL (hkeep_geL side))
                  · rcases hR with hpsR | ⟨DR, hderR, hwfR, ⟨fR, hfR, hinjR⟩, hsuppR⟩
                    · exact Or.inl (hPSatR side hpsR (hkeep_geR side))
                    · by_cases hexL : ∃ qL ∈ DL, fL qL = pL
                      · by_cases hexR : ∃ qR ∈ DR, fR qR = pR
                        · obtain ⟨qL, hqL, hfLqL⟩ := hexL
                          obtain ⟨qR, hqR, hfRqR⟩ := hexR
                          obtain ⟨_, hvqL, hsqL, haqL⟩ := hfL qL hqL
                          obtain ⟨_, hvqR, hsqR, haqR⟩ := hfR qR hqR
                          have hvL_eq : qL.var = v := hvqL.trans (congrArg IRMLit.var hfLqL)
                          have hsL_eq : qL.sign = true := hsqL.trans (congrArg IRMLit.sign hfLqL)
                          have hvR_eq : qR.var = v := hvqR.trans (congrArg IRMLit.var hfRqR)
                          have hsR_eq : qR.sign = false := hsqR.trans (congrArg IRMLit.sign hfRqR)
                          have haL_v : irmAnnotSub S.privPrefix v qL.annot
                              (irmCanonAnnot S.privPrefix v (irmBoolAnnot τ ++ ξ)) := by
                            rw [← hτL_priv, ← hvL_eq]; rw [hfLqL] at haqL; exact haqL
                          have haR_v : irmAnnotSub S.privPrefix v qR.annot
                              (irmCanonAnnot S.privPrefix v (irmBoolAnnot τ ++ σ)) := by
                            rw [← hτR_priv, ← hvR_eq]; rw [hfRqR] at haqR; exact haqR
                          obtain ⟨ξ', hξ'sub, hqLa⟩ :=
                            irmPivot_decomp S.priv_nodup hdom_priv haL_v
                          have hdom_swap : irmResolveDomainsOK S.privPrefix v τ σ ξ = true := by
                            dsimp only [irmResolveDomainsOK] at hdom_priv ⊢
                            simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hdom_priv ⊢
                            obtain ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩ := hdom_priv
                            refine ⟨⟨⟨⟨h1, h3⟩, h2⟩, fun p hp => ?_⟩, fun p hp => ?_⟩
                            · exact ⟨(h4 p hp).2, (h4 p hp).1⟩
                            · cases hlu : irmLookup ξ p.1 with
                              | none => rfl
                              | some r =>
                                  exfalso
                                  have hfind_ξ : ∃ q ∈ ξ, q.1 = p.1 := by
                                    dsimp only [irmLookup] at hlu
                                    cases hf : ξ.find? (fun x => x.1 == p.1) with
                                    | none => rw [hf] at hlu; cases hlu
                                    | some q =>
                                        exact ⟨q, List.mem_of_find?_eq_some hf,
                                          beq_iff_eq.mp (by simpa using List.find?_some hf)⟩
                                  obtain ⟨q, hqξ, hqp⟩ := hfind_ξ
                                  have hnone_σ := h5 q hqξ
                                  rw [hqp] at hnone_σ
                                  dsimp only [irmLookup] at hnone_σ
                                  cases hf : σ.find? (fun x => x.1 == p.1) with
                                  | none =>
                                      have := List.find?_eq_none.mp hf p hp; simp at this
                                  | some _ => rw [hf] at hnone_σ; simp at hnone_σ
                          obtain ⟨σ', hσ'sub, hqRa⟩ :=
                            irmPivot_decomp S.priv_nodup hdom_swap haR_v
                          have hdom' : irmResolveDomainsOK S.privPrefix v τ ξ' σ' = true :=
                            irmResolveDomainsOK_of_annotSub hdom_priv hξ'sub hσ'sub
                          have hPhi_eq : (if side then S.rightPCNF a else S.leftPCNF a).qprefix = S.privPrefix := by
                            cases side <;> rfl
                          have hqL_eq :
                              (⟨v, true, irmCanonAnnot S.privPrefix v (irmBoolAnnot τ ++ ξ')⟩ : IRMLit) = qL := by
                            cases qL; dsimp at hvL_eq hsL_eq hqLa; subst hvL_eq hsL_eq; rw [hqLa]
                          have hqR_eq :
                              (⟨v, false, irmCanonAnnot S.privPrefix v (irmBoolAnnot τ ++ σ')⟩ : IRMLit) = qR := by
                            cases qR; dsimp at hvR_eq hsR_eq hqRa; subst hvR_eq hsR_eq; rw [hqRa]
                          obtain ⟨hderRes, hwfRes⟩ := irmDerivable_resolve hderL
                            (by rw [hPhi_eq]; exact hwfL) hderR (by rw [hPhi_eq]; exact hwfR)
                            (by rw [hPhi_eq]; exact hv_ex_priv) (by rw [hPhi_eq]; exact hdom')
                            (by rw [hPhi_eq, hqL_eq]; exact hqL) (by rw [hPhi_eq, hqR_eq]; exact hqR)
                          rw [hPhi_eq, hqL_eq, hqR_eq] at hderRes hwfRes
                          let dRes := irmInstClauseLD S.privPrefix σ' (DL.filter (· != qL)) ++
                                      irmInstClauseLD S.privPrefix ξ' (DR.filter (· != qR))
                          let g : IRMLit → IRMLit := fun l =>
                            match (DL.filter (· != qL)).find? (fun l₀ => irmInstLitLD S.privPrefix σ' l₀ == l) with
                            | some l₀ => irmInstLitLD S.privPrefix σ (fL l₀)
                            | none =>
                                match (DR.filter (· != qR)).find? (fun l₀ => irmInstLitLD S.privPrefix ξ' l₀ == l) with
                                | some l₀ => irmInstLitLD S.privPrefix ξ (fR l₀)
                                | none => l
                          have hgL_ok : ∀ (l l₀ : IRMLit), l₀ ∈ DL.filter (· != qL) →
                              irmInstLitLD S.privPrefix σ' l₀ = l →
                              irmInstLitLD S.privPrefix σ (fL l₀) ∈ dropPIRM S.nP c ∧
                              irmLitSub S.privPrefix l (irmInstLitLD S.privPrefix σ (fL l₀)) := by
                            intro l l₀ hl₀ hleq
                            obtain ⟨hl₀D, hneqL⟩ := List.mem_filter.mp hl₀
                            obtain ⟨hfl_mem, hv1, hs1, ha1⟩ := hfL l₀ hl₀D
                            obtain ⟨hfl_cL, hfl_ge⟩ := List.mem_filter.mp hfl_mem
                            have hge_fl : S.nP ≤ (fL l₀).var := by
                              have hnl : ¬((fL l₀).var < S.nP) := by simpa using hfl_ge
                              omega
                            have hnepL : fL l₀ ≠ pL := fun h =>
                              (bne_iff_ne.mp hneqL) (hinjL l₀ hl₀D qL hqL (h.trans hfLqL.symm))
                            have hin_c : irmInstLitLD S.privPrefix σ (fL l₀) ∈ dropPIRM S.nP c := by
                              have h1 := himgL (fL l₀) (List.mem_filter.mpr ⟨hfl_cL, bne_iff_ne.mpr hnepL⟩)
                              rw [IRSplitSpec.toPCNF, irmInstLitLD_pPrefix_ge S.priv_ge σ hge_fl] at h1
                              exact List.mem_filter.mpr ⟨h1, hfl_ge⟩
                            refine ⟨hin_c, ?_⟩
                            rw [← hleq]
                            refine ⟨hv1, hs1, ?_⟩
                            dsimp only [irmInstLitLD]
                            rw [← hv1]
                            exact irmAnnotSub_instLD S.priv_nodup ha1 hσ'sub.2.2
                          have hgR_ok : ∀ (l l₀ : IRMLit), l₀ ∈ DR.filter (· != qR) →
                              irmInstLitLD S.privPrefix ξ' l₀ = l →
                              irmInstLitLD S.privPrefix ξ (fR l₀) ∈ dropPIRM S.nP c ∧
                              irmLitSub S.privPrefix l (irmInstLitLD S.privPrefix ξ (fR l₀)) := by
                            intro l l₀ hl₀ hleq
                            obtain ⟨hl₀D, hneqR⟩ := List.mem_filter.mp hl₀
                            obtain ⟨hfr_mem, hv1, hs1, ha1⟩ := hfR l₀ hl₀D
                            obtain ⟨hfr_cR, hfr_ge⟩ := List.mem_filter.mp hfr_mem
                            have hge_fr : S.nP ≤ (fR l₀).var := by
                              have hnl : ¬((fR l₀).var < S.nP) := by simpa using hfr_ge
                              omega
                            have hnepR : fR l₀ ≠ pR := fun h =>
                              (bne_iff_ne.mp hneqR) (hinjR l₀ hl₀D qR hqR (h.trans hfRqR.symm))
                            have hin_c : irmInstLitLD S.privPrefix ξ (fR l₀) ∈ dropPIRM S.nP c := by
                              have h1 := himgR (fR l₀) (List.mem_filter.mpr ⟨hfr_cR, bne_iff_ne.mpr hnepR⟩)
                              rw [IRSplitSpec.toPCNF, irmInstLitLD_pPrefix_ge S.priv_ge ξ hge_fr] at h1
                              exact List.mem_filter.mpr ⟨h1, hfr_ge⟩
                            refine ⟨hin_c, ?_⟩
                            rw [← hleq]
                            refine ⟨hv1, hs1, ?_⟩
                            dsimp only [irmInstLitLD]
                            rw [← hv1]
                            exact irmAnnotSub_instLD S.priv_nodup ha1 hξ'sub.2.2
                          have hg : ∀ l ∈ dRes, g l ∈ dropPIRM S.nP c ∧ irmLitSub S.privPrefix l (g l) := by
                            intro l hl
                            dsimp only [g]
                            cases hf1 :
                                (DL.filter (· != qL)).find? (fun l₀ => irmInstLitLD S.privPrefix σ' l₀ == l) with
                            | some l₀ =>
                                exact hgL_ok l l₀ (List.mem_of_find?_eq_some hf1)
                                  (beq_iff_eq.mp (by simpa using List.find?_some hf1))
                            | none =>
                                cases hf2 :
                                    (DR.filter (· != qR)).find? (fun l₀ => irmInstLitLD S.privPrefix ξ' l₀ == l) with
                                | some l₀ =>
                                    exact hgR_ok l l₀ (List.mem_of_find?_eq_some hf2)
                                      (beq_iff_eq.mp (by simpa using List.find?_some hf2))
                                | none =>
                                    exfalso
                                    rcases List.mem_append.mp hl with h1 | h2
                                    · obtain ⟨l₀, hl₀, rfl⟩ := List.mem_map.mp h1
                                      have := List.find?_eq_none.mp hf1 l₀ hl₀; simp at this
                                    · obtain ⟨l₀, hl₀, rfl⟩ := List.mem_map.mp h2
                                      have := List.find?_eq_none.mp hf2 l₀ hl₀; simp at this
                          obtain ⟨D', hder', hwf', hsub', hsupp'⟩ :=
                            irmDerivable_instMerge (Φ := if side then S.rightPCNF a else S.leftPCNF a)
                              hderRes (by rw [hPhi_eq]; exact hwfRes) g (by rw [hPhi_eq]; exact hg)
                          rw [hPhi_eq] at hwf' hsub'
                          refine Or.inr ⟨D', hder', hwf', hsub', fun l hl => ?_⟩
                          obtain ⟨l₁, hl₁, hlv, _⟩ := hsupp' l hl
                          rcases List.mem_append.mp hl₁ with h1 | h2
                          · obtain ⟨l₀, hl₀, rfl⟩ := List.mem_map.mp h1
                            rw [hlv]; exact hsuppL l₀ (List.mem_filter.mp hl₀).1
                          · obtain ⟨l₀, hl₀, rfl⟩ := List.mem_map.mp h2
                            rw [hlv]; exact hsuppR l₀ (List.mem_filter.mp hl₀).1
                        · have hnoR : ∀ l ∈ DR, fR l ≠ pR := fun l hl h => hexR ⟨l, hl, h⟩
                          exact Or.inr (irmInstLift_to_resolvent hderR hwfR fR hfR hsuppR hnoR himgR)
                      · have hnoL : ∀ l ∈ DL, fL l ≠ pL := fun l hl h => hexL ⟨l, hl, h⟩
                        exact Or.inr (irmInstLift_to_resolvent hderL hwfL fL hfL hsuppL hnoL himgL)
                cases hR_v : S.isR v
                · -- `q`-pivot (`S.isR v = false`): `sideOut = vals iL || vals iR`
                  simp only [hR_v, Bool.false_eq_true, ↓reduceIte] at hwire
                  cases hvL : vals iL
                  · cases hvR : vals iR
                    · have hs : sideOut = false := by simp [hvL, hvR] at hwire; exact hwire
                      rw [hs]; rw [hvL] at hinvL; rw [hvR] at hinvR
                      exact hResolveSame false hinvL hinvR
                    · have hs : sideOut = true := by simp [hvL, hvR] at hwire; exact hwire
                      rw [hs]; rw [hvR] at hinvR
                      rcases hinvR with hps | ⟨D₀, hder₀, hwf₀, ⟨f, hf, _⟩, hsupp₀⟩
                      · exact Or.inl (hPSatR true hps (hkeep_geR true))
                      · refine Or.inr (irmInstLift_to_resolvent hder₀ hwf₀ f hf hsupp₀ ?_ himgR)
                        intro l hl heq
                        have hlv : l.var = v := (hf l hl).2.1.trans (congrArg IRMLit.var heq)
                        have hr1 := hsupp₀ l hl
                        rw [hlv, hR_v] at hr1; cases hr1
                  · have hs : sideOut = true := by simp [hvL] at hwire; exact hwire
                    rw [hs]; rw [hvL] at hinvL
                    rcases hinvL with hps | ⟨D₀, hder₀, hwf₀, ⟨f, hf, _⟩, hsupp₀⟩
                    · exact Or.inl (hPSatL true hps (hkeep_geL true))
                    · refine Or.inr (irmInstLift_to_resolvent hder₀ hwf₀ f hf hsupp₀ ?_ himgL)
                      intro l hl heq
                      have hlv : l.var = v := (hf l hl).2.1.trans (congrArg IRMLit.var heq)
                      have hr1 := hsupp₀ l hl
                      rw [hlv, hR_v] at hr1; cases hr1
                · -- `r`-pivot (`S.isR v = true`): `sideOut = vals iL && vals iR`
                  simp only [hR_v, ↓reduceIte] at hwire
                  cases hvL : vals iL
                  · have hs : sideOut = false := by simp [hvL] at hwire; exact hwire
                    rw [hs]; rw [hvL] at hinvL
                    rcases hinvL with hps | ⟨D₀, hder₀, hwf₀, ⟨f, hf, _⟩, hsupp₀⟩
                    · exact Or.inl (hPSatL false hps (hkeep_geL false))
                    · refine Or.inr (irmInstLift_to_resolvent hder₀ hwf₀ f hf hsupp₀ ?_ himgL)
                      intro l hl heq
                      have hlv : l.var = v := (hf l hl).2.1.trans (congrArg IRMLit.var heq)
                      have hr1 := hsupp₀ l hl
                      rw [hlv, hR_v] at hr1; cases hr1
                  · cases hvR : vals iR
                    · have hs : sideOut = false := by simp [hvL, hvR] at hwire; exact hwire
                      rw [hs]; rw [hvR] at hinvR
                      rcases hinvR with hps | ⟨D₀, hder₀, hwf₀, ⟨f, hf, _⟩, hsupp₀⟩
                      · exact Or.inl (hPSatR false hps (hkeep_geR false))
                      · refine Or.inr (irmInstLift_to_resolvent hder₀ hwf₀ f hf hsupp₀ ?_ himgR)
                        intro l hl heq
                        have hlv : l.var = v := (hf l hl).2.1.trans (congrArg IRMLit.var heq)
                        have hr1 := hsupp₀ l hl
                        rw [hlv, hR_v] at hr1; cases hr1
                    · have hs : sideOut = true := by simp [hvL, hvR] at hwire; exact hwire
                      rw [hs]; rw [hvL] at hinvL; rw [hvR] at hinvR
                      exact hResolveSame true hinvL hinvR

/-- Final root deduction: `irmSideValid S a mono side []` implies the corresponding sub-QBF is false. -/
private theorem evalPCNF_false_of_irmSideValid_nil {S : IRSplitSpec} {a : Assignment S.nP}
    {mono side : Bool} (h : irmSideValid S a mono side []) :
    evalPCNF (if side then S.rightPCNF a else S.leftPCNF a) = false := by
  rcases h with hps | ⟨D, hder, _, hsub, _⟩
  · dsimp only [irmPSat] at hps
    split at hps
    · obtain ⟨_, hm, _⟩ := hps; cases hm
    · obtain ⟨_, hm, _⟩ := hps; cases hm
  · have hD_nil : D = [] := irmClauseSub_nil_iff.mp hsub
    exact evalPCNF_false_of_irmDerivable_nil (hD_nil ▸ hder)

/-- **Unified General Feasible Interpolation for `IR(M)-calc` (`irmSpec_feasible_interpolation`):**
Covers both BCMS17 Theorem 3.4 (`F`) and Theorem 5.4(1) (`F^b`). -/
theorem irmSpec_feasible_interpolation (S : IRSplitSpec) (π : IRMCalcProof S.toPCNF) :
    let C := extractIRMSpecInterpolant S π
    C.WellFormed ∧ C.size ≤ 3 * π.size ∧
    ∀ a : Assignment S.nP,
      (C.eval a = false → evalPCNF (S.leftPCNF a) = false) ∧
      (C.eval a = true → evalPCNF (S.rightPCNF a) = false) := by
  have hfold : ∀ (ss : List IRMStep) (prev : List IRMClause)
      (gs : List (InterpGate S.nP)) (ws : List (InterpWire S.nP)),
      irmStepsValid S.toPCNF prev ss = true →
      ws.length = prev.length →
      (∀ i (hi : i < gs.length), gs[i].valid i = true) →
      (∀ w ∈ ws, w.valid gs.length = true) →
      (∀ (a : Assignment S.nP) (i : Nat) (hi : i < prev.length),
        irmSideValid S a false ((ws.getD i (.const false)).eval a (evalInterpGates a gs [])) (prev[i]'hi)) →
      let st := ss.foldl (irmInterpStep S) (gs, ws)
      st.1.length ≤ gs.length + 3 * ss.length ∧
      st.2.length = prev.length + ss.length ∧
      (∀ i (hi : i < st.1.length), st.1[i].valid i = true) ∧
      (∀ w ∈ st.2, w.valid st.1.length = true) ∧
      (∀ (a : Assignment S.nP) (i : Nat) (hi : i < (prev ++ ss.map IRMStep.clause).length),
        irmSideValid S a false ((st.2.getD i (.const false)).eval a (evalInterpGates a st.1 []))
          (getElem (prev ++ ss.map IRMStep.clause) i hi)) := by
    intro ss
    induction ss with
    | nil =>
        intro prev gs ws _ hlen hwfG hwfW hinv
        refine ⟨by simp, by simp [hlen], hwfG, hwfW, fun a i hi => ?_⟩
        simpa using hinv a i (by simpa using hi)
    | cons s rest ih =>
        intro prev gs ws hv hlen hwfG hwfW hinv
        simp only [irmStepsValid, Bool.and_eq_true] at hv
        obtain ⟨hs_val, hrest_val⟩ := hv
        let st1 := irmInterpStep S (gs, ws) s
        have hstep_props :
            st1.1.length ≤ gs.length + 3 ∧
            (∃ ext : List (InterpGate S.nP), st1.1 = gs ++ ext) ∧
            (∃ wNew : InterpWire S.nP, st1.2 = ws ++ [wNew] ∧ wNew.valid st1.1.length = true ∧
              (∀ i (hi : i < st1.1.length), st1.1[i].valid i = true) ∧
              ∀ a : Assignment S.nP,
                irmSideValid S a false (wNew.eval a (evalInterpGates a st1.1 [])) s.clause) := by
          have hw_val : ∀ k, (ws.getD k (.const false)).valid gs.length = true := fun k => by
            by_cases hk : k < ws.length
            · rw [List.getD_eq_getElem _ _ hk]; exact hwfW _ (List.getElem_mem hk)
            · rw [List.getD_eq_default _ _ (Nat.le_of_not_lt hk)]; rfl
          have hStepEval : ∀ (a : Assignment S.nP) (sideOut : Bool),
              (match s with
                | .axiomClause raw _ => sideOut = !decide (raw ∈ S.matrixA)
                | .inst idx _ _ => sideOut = (ws.getD idx (.const false)).eval a (evalInterpGates a gs [])
                | .merge idx _ _ _ _ _ => sideOut = (ws.getD idx (.const false)).eval a (evalInterpGates a gs [])
                | .resolve v _ _ _ iL iR _ =>
                    if hlt : v < S.nP then
                      sideOut = ((a ⟨v, hlt⟩ && (ws.getD iR (.const false)).eval a (evalInterpGates a gs [])) ||
                        (!a ⟨v, hlt⟩ && (ws.getD iL (.const false)).eval a (evalInterpGates a gs [])))
                    else if S.isR v then
                      sideOut = ((ws.getD iL (.const false)).eval a (evalInterpGates a gs []) &&
                        (ws.getD iR (.const false)).eval a (evalInterpGates a gs []))
                    else
                      sideOut = ((ws.getD iL (.const false)).eval a (evalInterpGates a gs []) ||
                        (ws.getD iR (.const false)).eval a (evalInterpGates a gs []))) →
              irmSideValid S a false sideOut s.clause := fun a sideOut hw =>
            irmSideValid_step a false (fun h => by cases h) hs_val
              (fun i => (ws.getD i (.const false)).eval a (evalInterpGates a gs []))
              (fun i hi => hinv a i hi) sideOut (by cases s <;> simpa using hw)
          cases s with
          | axiomClause raw c =>
              refine ⟨by simp [st1, irmInterpStep], ⟨[], by simp [st1, irmInterpStep]⟩,
                _, ⟨rfl, by split <;> rfl, hwfG, fun a => hStepEval a _ (by
                  by_cases hA : raw ∈ S.matrixA <;> simp [hA, InterpWire.eval])⟩⟩
          | inst idx ξ c =>
              refine ⟨by simp [st1, irmInterpStep], ⟨[], by simp [st1, irmInterpStep]⟩,
                ws.getD idx (.const false), ⟨rfl, hw_val idx, hwfG, fun a => hStepEval a _ rfl⟩⟩
          | merge idx v sgn τ₁ τ₂ c =>
              refine ⟨by simp [st1, irmInterpStep], ⟨[], by simp [st1, irmInterpStep]⟩,
                ws.getD idx (.const false), ⟨rfl, hw_val idx, hwfG, fun a => hStepEval a _ rfl⟩⟩
          | resolve v τ ξ σ iL iR c =>
              let wL := ws.getD iL (.const false)
              let wR := ws.getD iR (.const false)
              have hwL : wL.valid gs.length = true := hw_val iL
              have hwR : wR.valid gs.length = true := hw_val iR
              by_cases hlt : v < S.nP
              · let p : Fin S.nP := ⟨v, hlt⟩
                let k := gs.length
                let g1 : InterpGate S.nP := .and (.lit p true) wR
                let g2 : InterpGate S.nP := .and (.lit p false) wL
                let g3 : InterpGate S.nP := .or (.gate k) (.gate (k + 1))
                have hst1 : st1 = (gs ++ [g1, g2, g3], ws ++ [.gate (k + 2)]) := by
                  simp [st1, irmInterpStep, hlt, p, k, g1, g2, g3, wL, wR]
                refine ⟨by rw [hst1]; simp, ⟨[g1, g2, g3], by rw [hst1]⟩,
                  .gate (k + 2), ⟨by rw [hst1], by rw [hst1]; simp [InterpWire.valid, k], ?_, fun a => ?_⟩⟩
                · suffices hwf' : ∀ i (hi : i < (gs ++ [g1, g2, g3]).length),
                      (getElem (gs ++ [g1, g2, g3]) i hi).valid i = true by
                    simpa [hst1] using hwf'
                  intro i hi
                  by_cases hik : i < gs.length
                  · rw [List.getElem_append_left hik]; exact hwfG i hik
                  · have hcase : i = k ∨ i = k + 1 ∨ i = k + 2 := by simp at hi; omega
                    rcases hcase with rfl | rfl | rfl
                    · rw [List.getElem_append_right (Nat.le_refl _)]
                      simp only [Nat.sub_self, List.getElem_cons_zero, g1, InterpGate.valid, k, hwR]; rfl
                    · rw [List.getElem_append_right (by omega)]
                      have h1 : k + 1 - gs.length = 1 := by omega
                      simp only [h1, List.getElem_cons_succ, List.getElem_cons_zero, g2, InterpGate.valid]
                      simp only [InterpWire.valid, Bool.true_and]
                      exact InterpWire.valid_mono (by omega : gs.length ≤ k + 1) hwL
                    · rw [List.getElem_append_right (by omega)]
                      have h2 : k + 2 - gs.length = 2 := by omega
                      simp only [h2, List.getElem_cons_succ, List.getElem_cons_zero, g3, InterpGate.valid,
                        InterpWire.valid, Bool.and_eq_true, decide_eq_true_eq]
                      omega
                · rw [hst1]; dsimp only
                  refine hStepEval a _ ?_
                  simp only [hlt, ↓reduceDIte]
                  have hg1_e : g1.eval a (evalInterpGates a gs []) =
                      (a p && wR.eval a (evalInterpGates a gs [])) := by simp [g1, InterpGate.eval, InterpWire.eval]
                  have hg2_e : g2.eval a (evalInterpGates a gs [] ++ [g1.eval a (evalInterpGates a gs [])]) =
                      (!a p && wL.eval a (evalInterpGates a gs [])) := by
                    have heq_wL := InterpWire.eval_append a gs [g1] hwL
                    rw [evalInterpGates_append, evalInterpGates_singleton] at heq_wL
                    change ((InterpWire.lit p false).eval a
                        (evalInterpGates a gs [] ++ [g1.eval a (evalInterpGates a gs [])]) &&
                      wL.eval a (evalInterpGates a gs [] ++ [g1.eval a (evalInterpGates a gs [])])) =
                      (!a p && wL.eval a (evalInterpGates a gs []))
                    rw [heq_wL]; dsimp only [InterpWire.eval]; cases a p <;> simp
                  have hg3_e : (InterpWire.gate (k + 2)).eval a (evalInterpGates a (gs ++ [g1, g2, g3]) []) =
                      (g1.eval a (evalInterpGates a gs []) ||
                        g2.eval a (evalInterpGates a gs [] ++ [g1.eval a (evalInterpGates a gs [])])) := by
                    have hsplit : gs ++ [g1, g2, g3] = (gs ++ [g1, g2]) ++ [g3] := by simp
                    have hk2 : (gs ++ [g1, g2]).length = k + 2 := by simp [k]
                    rw [hsplit, show InterpWire.gate (k + 2) = InterpWire.gate (gs ++ [g1, g2]).length by rw [hk2]]
                    dsimp only [InterpWire.eval]
                    rw [evalInterpGates_snoc_getD]
                    change ((evalInterpGates a (gs ++ [g1, g2]) []).getD k false ||
                      (evalInterpGates a (gs ++ [g1, g2]) []).getD (k + 1) false) = _
                    have h1 : (evalInterpGates a (gs ++ [g1, g2]) []).getD k false =
                        g1.eval a (evalInterpGates a gs []) := by
                      have hsp1 : gs ++ [g1, g2] = (gs ++ [g1]) ++ [g2] := by simp
                      rw [hsp1, evalInterpGates_append, List.getD_eq_getElem?_getD,
                        evalInterpGates_getElem?_prefix a [g2] _ k (by simp [evalInterpGates_length, k]),
                        ← List.getD_eq_getElem?_getD]
                      exact evalInterpGates_snoc_getD a gs g1
                    have h2 : (evalInterpGates a (gs ++ [g1, g2]) []).getD (k + 1) false =
                        g2.eval a (evalInterpGates a gs [] ++ [g1.eval a (evalInterpGates a gs [])]) := by
                      have hsp1 : gs ++ [g1, g2] = (gs ++ [g1]) ++ [g2] := by simp
                      have hk1 : (gs ++ [g1]).length = k + 1 := by simp [k]
                      rw [hsp1, ← hk1, evalInterpGates_snoc_getD, evalInterpGates_append, evalInterpGates_singleton]
                    rw [h1, h2]
                  rw [hg3_e, hg2_e, hg1_e]
              · cases hR : S.isR v
                · let g1 : InterpGate S.nP := .or wL wR
                  have hst1 : st1 = (gs ++ [g1], ws ++ [.gate gs.length]) := by
                    simp [st1, irmInterpStep, hlt, hR, g1, wL, wR]
                  refine ⟨by rw [hst1]; simp, ⟨[g1], by rw [hst1]⟩,
                    .gate gs.length, ⟨by rw [hst1], by rw [hst1]; simp [InterpWire.valid], ?_, fun a => ?_⟩⟩
                  · suffices hwf' : ∀ i (hi : i < (gs ++ [g1]).length),
                        (getElem (gs ++ [g1]) i hi).valid i = true by
                      simpa [hst1] using hwf'
                    intro i hi
                    by_cases hik : i < gs.length
                    · rw [List.getElem_append_left hik]; exact hwfG i hik
                    · have heq : i = gs.length := by simp at hi; omega
                      subst heq; rw [List.getElem_append_right (Nat.le_refl _)]
                      simp [g1, InterpGate.valid, hwL, hwR]
                  · rw [hst1]; dsimp only
                    refine hStepEval a _ ?_
                    simp only [hlt, hR, ↓reduceDIte, Bool.false_eq_true, ↓reduceIte]
                    dsimp only [InterpWire.eval]; rw [evalInterpGates_snoc_getD]; rfl
                · let g1 : InterpGate S.nP := .and wL wR
                  have hst1 : st1 = (gs ++ [g1], ws ++ [.gate gs.length]) := by
                    simp [st1, irmInterpStep, hlt, hR, g1, wL, wR]
                  refine ⟨by rw [hst1]; simp, ⟨[g1], by rw [hst1]⟩,
                    .gate gs.length, ⟨by rw [hst1], by rw [hst1]; simp [InterpWire.valid], ?_, fun a => ?_⟩⟩
                  · suffices hwf' : ∀ i (hi : i < (gs ++ [g1]).length),
                        (getElem (gs ++ [g1]) i hi).valid i = true by
                      simpa [hst1] using hwf'
                    intro i hi
                    by_cases hik : i < gs.length
                    · rw [List.getElem_append_left hik]; exact hwfG i hik
                    · have heq : i = gs.length := by simp at hi; omega
                      subst heq; rw [List.getElem_append_right (Nat.le_refl _)]
                      simp [g1, InterpGate.valid, hwL, hwR]
                  · rw [hst1]; dsimp only
                    refine hStepEval a _ ?_
                    simp only [hlt, hR, ↓reduceDIte, ↓reduceIte]
                    dsimp only [InterpWire.eval]; rw [evalInterpGates_snoc_getD]; rfl
        obtain ⟨hlen1, ⟨ext, hext⟩, wNew, hwNew_eq, hwNew_val, hwfG1, hinv_new⟩ := hstep_props
        have hgs_le : gs.length ≤ st1.1.length := by rw [hext]; simp
        have hwfW1 : ∀ w ∈ st1.2, w.valid st1.1.length = true := by
          intro w hw; rw [hwNew_eq] at hw
          rcases List.mem_append.mp hw with hw_old | hsing
          · exact InterpWire.valid_mono hgs_le (hwfW w hw_old)
          · exact (List.mem_singleton.mp hsing) ▸ hwNew_val
        have hlenW1 : st1.2.length = (prev ++ [s.clause]).length := by
          rw [hwNew_eq]; simp [hlen]
        have hinv1 : ∀ (a : Assignment S.nP) (i : Nat) (hi : i < (prev ++ [s.clause]).length),
            irmSideValid S a false ((st1.2.getD i (.const false)).eval a (evalInterpGates a st1.1 []))
              (getElem (prev ++ [s.clause]) i hi) := by
          intro a i hi
          by_cases hip : i < prev.length
          · rw [List.getElem_append_left hip, hwNew_eq,
              List.getD_eq_getElem _ _ (by simp [hlen]; omega),
              List.getElem_append_left (by omega : i < ws.length), hext]
            have hw_i := hwfW (ws[i]'(by omega)) (List.getElem_mem _)
            rw [InterpWire.eval_append a gs ext hw_i]
            have hgetD : ws.getD i (.const false) = ws[i]'(by omega) := List.getD_eq_getElem _ _ (by omega)
            rw [← hgetD]; exact hinv a i hip
          · have heq : i = prev.length := by simp at hi; omega
            subst heq
            have hcl : getElem (prev ++ [s.clause]) prev.length hi = s.clause := by simp
            rw [hcl, hwNew_eq, List.getD_eq_getElem _ _ (by simp [hlen])]
            have hwi : getElem (ws ++ [wNew]) prev.length (by simp [hlen]) = wNew := by
              rw [List.getElem_append_right (by omega)]; simp [hlen]
            rw [hwi]; exact hinv_new a
        have hrec := ih (prev ++ [s.clause]) st1.1 st1.2 hrest_val hlenW1 hwfG1 hwfW1 hinv1
        have hst1_pair : irmInterpStep S (gs, ws) s = (st1.1, st1.2) := rfl
        simp only [List.foldl_cons, hst1_pair]
        refine ⟨by simp only [List.length_cons]; omega,
          by have := hrec.2.1; simp only [List.length_append, List.length_cons, List.length_nil] at this ⊢; omega,
          hrec.2.2.1, hrec.2.2.2.1, fun a i hi => ?_⟩
        have hcongr : prev ++ (s :: rest).map IRMStep.clause =
            (prev ++ [s.clause]) ++ rest.map IRMStep.clause := by simp [List.append_assoc]
        simpa only [hcongr] using hrec.2.2.2.2 a i (by simpa [hcongr] using hi)
  have hrun := hfold π.steps [] [] [] π.valid rfl (fun _ hi => by cases hi) (fun _ hm => by cases hm)
    (fun _ _ hi => by cases hi)
  let st := π.steps.foldl (irmInterpStep S) ([], [])
  have hpos : 0 < π.steps.length := List.length_pos_of_ne_nil π.nonempty
  have hlast_lt : π.steps.length - 1 < st.2.length := by
    have := hrun.2.1; simp only [List.length_nil, Nat.zero_add] at this; dsimp only [st]; omega
  have hwf_out : (st.2.getD (π.steps.length - 1) (.const false)).valid st.1.length = true := by
    rw [List.getD_eq_getElem _ _ hlast_lt]; exact hrun.2.2.2.1 _ (List.getElem_mem hlast_lt)
  refine ⟨⟨hwf_out, hrun.2.2.1⟩,
    by simpa [extractIRMSpecInterpolant, InterpCircuit.size, IRMCalcProof.size] using hrun.1,
    fun a => ?_⟩
  have hlast_len : π.steps.length - 1 < ([] ++ π.steps.map IRMStep.clause).length := by simp; omega
  have hlast_c : getElem ([] ++ π.steps.map IRMStep.clause) (π.steps.length - 1) hlast_len = [] := by
    simp only [List.nil_append, List.getElem_map]
    rw [← List.getLast_eq_getElem π.nonempty]; exact π.concludes_empty
  have hvalid_root := hlast_c ▸ hrun.2.2.2.2 a (π.steps.length - 1) hlast_len
  constructor
  · intro hf
    dsimp only [extractIRMSpecInterpolant, InterpCircuit.eval] at hf
    rw [hf] at hvalid_root
    exact evalPCNF_false_of_irmSideValid_nil hvalid_root
  · intro ht
    dsimp only [extractIRMSpecInterpolant, InterpCircuit.eval] at ht
    rw [ht] at hvalid_root
    exact evalPCNF_false_of_irmSideValid_nil hvalid_root

/-- **Unified Monotone Feasible Interpolation for `IR(M)-calc` (`irmSpec_monotone_feasible_interpolation`):**
Covers both BCMS17 Theorem 3.5 (`F`) and Theorem 5.4(2) (`F^b`). -/
theorem irmSpec_monotone_feasible_interpolation (S : IRSplitSpec) (hpos : S.pPosInA)
    (π : IRMCalcProof S.toPCNF) :
    let C := extractIRMSpecMonoInterpolant S π
    C.WellFormed ∧ C.size ≤ 2 * π.size ∧
    ∀ a : Assignment S.nP,
      (C.eval a = false → evalPCNF (S.leftPCNF a) = false) ∧
      (C.eval a = true → evalPCNF (S.rightPCNF a) = false) := by
  have hfold : ∀ (ss : List IRMStep) (prev : List IRMClause)
      (gs : List (MonoGate S.nP)) (ws : List (MonoWire S.nP)),
      irmStepsValid S.toPCNF prev ss = true →
      ws.length = prev.length →
      (∀ i (hi : i < gs.length), gs[i].valid i = true) →
      (∀ w ∈ ws, w.valid gs.length = true) →
      (∀ (a : Assignment S.nP) (i : Nat) (hi : i < prev.length),
        irmSideValid S a true ((ws.getD i (.const false)).eval a (evalMonoGates a gs [])) (prev[i]'hi)) →
      let st := ss.foldl (irmMonoStep S) (gs, ws)
      st.1.length ≤ gs.length + 2 * ss.length ∧
      st.2.length = prev.length + ss.length ∧
      (∀ i (hi : i < st.1.length), st.1[i].valid i = true) ∧
      (∀ w ∈ st.2, w.valid st.1.length = true) ∧
      (∀ (a : Assignment S.nP) (i : Nat) (hi : i < (prev ++ ss.map IRMStep.clause).length),
        irmSideValid S a true ((st.2.getD i (.const false)).eval a (evalMonoGates a st.1 []))
          (getElem (prev ++ ss.map IRMStep.clause) i hi)) := by
    intro ss
    induction ss with
    | nil =>
        intro prev gs ws _ hlen hwfG hwfW hinv
        refine ⟨by simp, by simp [hlen], hwfG, hwfW, fun a i hi => ?_⟩
        simpa using hinv a i (by simpa using hi)
    | cons s rest ih =>
        intro prev gs ws hv hlen hwfG hwfW hinv
        simp only [irmStepsValid, Bool.and_eq_true] at hv
        obtain ⟨hs_val, hrest_val⟩ := hv
        let st1 := irmMonoStep S (gs, ws) s
        have hstep_props :
            st1.1.length ≤ gs.length + 2 ∧
            (∃ ext : List (MonoGate S.nP), st1.1 = gs ++ ext) ∧
            (∃ wNew : MonoWire S.nP, st1.2 = ws ++ [wNew] ∧ wNew.valid st1.1.length = true ∧
              (∀ i (hi : i < st1.1.length), st1.1[i].valid i = true) ∧
              ∀ a : Assignment S.nP,
                irmSideValid S a true (wNew.eval a (evalMonoGates a st1.1 [])) s.clause) := by
          have hw_val : ∀ k, (ws.getD k (.const false)).valid gs.length = true := fun k => by
            by_cases hk : k < ws.length
            · rw [List.getD_eq_getElem _ _ hk]; exact hwfW _ (List.getElem_mem hk)
            · rw [List.getD_eq_default _ _ (Nat.le_of_not_lt hk)]; rfl
          have hStepEval : ∀ (a : Assignment S.nP) (sideOut : Bool),
              (match s with
                | .axiomClause raw _ => sideOut = !decide (raw ∈ S.matrixA)
                | .inst idx _ _ => sideOut = (ws.getD idx (.const false)).eval a (evalMonoGates a gs [])
                | .merge idx _ _ _ _ _ => sideOut = (ws.getD idx (.const false)).eval a (evalMonoGates a gs [])
                | .resolve v _ _ _ iL iR _ =>
                    if hlt : v < S.nP then
                      sideOut = ((a ⟨v, hlt⟩ || (ws.getD iL (.const false)).eval a (evalMonoGates a gs [])) &&
                        (ws.getD iR (.const false)).eval a (evalMonoGates a gs []))
                    else if S.isR v then
                      sideOut = ((ws.getD iL (.const false)).eval a (evalMonoGates a gs []) &&
                        (ws.getD iR (.const false)).eval a (evalMonoGates a gs []))
                    else
                      sideOut = ((ws.getD iL (.const false)).eval a (evalMonoGates a gs []) ||
                        (ws.getD iR (.const false)).eval a (evalMonoGates a gs []))) →
              irmSideValid S a true sideOut s.clause := fun a sideOut hw =>
            irmSideValid_step a true (fun _ => hpos) hs_val
              (fun i => (ws.getD i (.const false)).eval a (evalMonoGates a gs []))
              (fun i hi => hinv a i hi) sideOut (by cases s <;> simpa using hw)
          cases s with
          | axiomClause raw c =>
              refine ⟨by simp [st1, irmMonoStep], ⟨[], by simp [st1, irmMonoStep]⟩,
                _, ⟨rfl, by split <;> rfl, hwfG, fun a => hStepEval a _ (by
                  by_cases hA : raw ∈ S.matrixA <;> simp [hA, MonoWire.eval])⟩⟩
          | inst idx ξ c =>
              refine ⟨by simp [st1, irmMonoStep], ⟨[], by simp [st1, irmMonoStep]⟩,
                ws.getD idx (.const false), ⟨rfl, hw_val idx, hwfG, fun a => hStepEval a _ rfl⟩⟩
          | merge idx v sgn τ₁ τ₂ c =>
              refine ⟨by simp [st1, irmMonoStep], ⟨[], by simp [st1, irmMonoStep]⟩,
                ws.getD idx (.const false), ⟨rfl, hw_val idx, hwfG, fun a => hStepEval a _ rfl⟩⟩
          | resolve v τ ξ σ iL iR c =>
              let wL := ws.getD iL (.const false)
              let wR := ws.getD iR (.const false)
              have hwL : wL.valid gs.length = true := hw_val iL
              have hwR : wR.valid gs.length = true := hw_val iR
              by_cases hlt : v < S.nP
              · let p : Fin S.nP := ⟨v, hlt⟩
                let k := gs.length
                let g1 : MonoGate S.nP := .or (.var p) wL
                let g2 : MonoGate S.nP := .and (.gate k) wR
                have hst1 : st1 = (gs ++ [g1, g2], ws ++ [.gate (k + 1)]) := by
                  simp [st1, irmMonoStep, hlt, p, k, g1, g2, wL, wR]
                refine ⟨by rw [hst1]; simp, ⟨[g1, g2], by rw [hst1]⟩,
                  .gate (k + 1), ⟨by rw [hst1], by rw [hst1]; simp [MonoWire.valid, k], ?_, fun a => ?_⟩⟩
                · suffices hwf' : ∀ i (hi : i < (gs ++ [g1, g2]).length),
                      (getElem (gs ++ [g1, g2]) i hi).valid i = true by
                    simpa [hst1] using hwf'
                  intro i hi
                  by_cases hik : i < gs.length
                  · rw [List.getElem_append_left hik]; exact hwfG i hik
                  · have hcase : i = k ∨ i = k + 1 := by simp at hi; omega
                    rcases hcase with rfl | rfl
                    · rw [List.getElem_append_right (Nat.le_refl _)]
                      simp only [Nat.sub_self, List.getElem_cons_zero, g1, MonoGate.valid, k, hwL]; rfl
                    · rw [List.getElem_append_right (by omega)]
                      have h1 : k + 1 - gs.length = 1 := by omega
                      simp only [h1, List.getElem_cons_succ, List.getElem_cons_zero, g2, MonoGate.valid, MonoWire.valid]
                      simp only [Bool.and_eq_true, decide_eq_true_eq]
                      exact ⟨by omega, MonoWire.valid_mono (by omega : gs.length ≤ k + 1) hwR⟩
                · rw [hst1]; dsimp only
                  refine hStepEval a _ ?_
                  simp only [hlt, ↓reduceDIte]
                  have hsp : gs ++ [g1, g2] = (gs ++ [g1]) ++ [g2] := by simp
                  have hk1 : (gs ++ [g1]).length = k + 1 := by simp [k]
                  rw [hsp, show MonoWire.gate (k + 1) = MonoWire.gate (gs ++ [g1]).length by rw [hk1]]
                  dsimp only [MonoWire.eval]
                  rw [evalMonoGates_snoc_getD]
                  change ((evalMonoGates a (gs ++ [g1]) []).getD k false &&
                    wR.eval a (evalMonoGates a (gs ++ [g1]) [])) = _
                  rw [evalMonoGates_snoc_getD, MonoWire.eval_append a gs [g1] hwR]
                  rfl
              · cases hR : S.isR v
                · let g1 : MonoGate S.nP := .or wL wR
                  have hst1 : st1 = (gs ++ [g1], ws ++ [.gate gs.length]) := by
                    simp [st1, irmMonoStep, hlt, hR, g1, wL, wR]
                  refine ⟨by rw [hst1]; simp, ⟨[g1], by rw [hst1]⟩,
                    .gate gs.length, ⟨by rw [hst1], by rw [hst1]; simp [MonoWire.valid], ?_, fun a => ?_⟩⟩
                  · suffices hwf' : ∀ i (hi : i < (gs ++ [g1]).length),
                        (getElem (gs ++ [g1]) i hi).valid i = true by
                      simpa [hst1] using hwf'
                    intro i hi
                    by_cases hik : i < gs.length
                    · rw [List.getElem_append_left hik]; exact hwfG i hik
                    · have heq : i = gs.length := by simp at hi; omega
                      subst heq; rw [List.getElem_append_right (Nat.le_refl _)]
                      simp [g1, MonoGate.valid, hwL, hwR]
                  · rw [hst1]; dsimp only
                    refine hStepEval a _ ?_
                    simp only [hlt, hR, ↓reduceDIte, Bool.false_eq_true, ↓reduceIte]
                    dsimp only [MonoWire.eval]; rw [evalMonoGates_snoc_getD]; rfl
                · let g1 : MonoGate S.nP := .and wL wR
                  have hst1 : st1 = (gs ++ [g1], ws ++ [.gate gs.length]) := by
                    simp [st1, irmMonoStep, hlt, hR, g1, wL, wR]
                  refine ⟨by rw [hst1]; simp, ⟨[g1], by rw [hst1]⟩,
                    .gate gs.length, ⟨by rw [hst1], by rw [hst1]; simp [MonoWire.valid], ?_, fun a => ?_⟩⟩
                  · suffices hwf' : ∀ i (hi : i < (gs ++ [g1]).length),
                        (getElem (gs ++ [g1]) i hi).valid i = true by
                      simpa [hst1] using hwf'
                    intro i hi
                    by_cases hik : i < gs.length
                    · rw [List.getElem_append_left hik]; exact hwfG i hik
                    · have heq : i = gs.length := by simp at hi; omega
                      subst heq; rw [List.getElem_append_right (Nat.le_refl _)]
                      simp [g1, MonoGate.valid, hwL, hwR]
                  · rw [hst1]; dsimp only
                    refine hStepEval a _ ?_
                    simp only [hlt, hR, ↓reduceDIte, ↓reduceIte]
                    dsimp only [MonoWire.eval]; rw [evalMonoGates_snoc_getD]; rfl
        obtain ⟨hlen1, ⟨ext, hext⟩, wNew, hwNew_eq, hwNew_val, hwfG1, hinv_new⟩ := hstep_props
        have hgs_le : gs.length ≤ st1.1.length := by rw [hext]; simp
        have hwfW1 : ∀ w ∈ st1.2, w.valid st1.1.length = true := by
          intro w hw; rw [hwNew_eq] at hw
          rcases List.mem_append.mp hw with hw_old | hsing
          · exact MonoWire.valid_mono hgs_le (hwfW w hw_old)
          · exact (List.mem_singleton.mp hsing) ▸ hwNew_val
        have hlenW1 : st1.2.length = (prev ++ [s.clause]).length := by
          rw [hwNew_eq]; simp [hlen]
        have hinv1 : ∀ (a : Assignment S.nP) (i : Nat) (hi : i < (prev ++ [s.clause]).length),
            irmSideValid S a true ((st1.2.getD i (.const false)).eval a (evalMonoGates a st1.1 []))
              (getElem (prev ++ [s.clause]) i hi) := by
          intro a i hi
          by_cases hip : i < prev.length
          · rw [List.getElem_append_left hip, hwNew_eq,
              List.getD_eq_getElem _ _ (by simp [hlen]; omega),
              List.getElem_append_left (by omega : i < ws.length), hext]
            have hw_i := hwfW (ws[i]'(by omega)) (List.getElem_mem _)
            rw [MonoWire.eval_append a gs ext hw_i]
            have hgetD : ws.getD i (.const false) = ws[i]'(by omega) := List.getD_eq_getElem _ _ (by omega)
            rw [← hgetD]; exact hinv a i hip
          · have heq : i = prev.length := by simp at hi; omega
            subst heq
            have hcl : getElem (prev ++ [s.clause]) prev.length hi = s.clause := by simp
            rw [hcl, hwNew_eq, List.getD_eq_getElem _ _ (by simp [hlen])]
            have hwi : getElem (ws ++ [wNew]) prev.length (by simp [hlen]) = wNew := by
              rw [List.getElem_append_right (by omega)]; simp [hlen]
            rw [hwi]; exact hinv_new a
        have hrec := ih (prev ++ [s.clause]) st1.1 st1.2 hrest_val hlenW1 hwfG1 hwfW1 hinv1
        have hst1_pair : irmMonoStep S (gs, ws) s = (st1.1, st1.2) := rfl
        simp only [List.foldl_cons, hst1_pair]
        refine ⟨by simp only [List.length_cons]; omega,
          by have := hrec.2.1; simp only [List.length_append, List.length_cons, List.length_nil] at this ⊢; omega,
          hrec.2.2.1, hrec.2.2.2.1, fun a i hi => ?_⟩
        have hcongr : prev ++ (s :: rest).map IRMStep.clause =
            (prev ++ [s.clause]) ++ rest.map IRMStep.clause := by simp [List.append_assoc]
        simpa only [hcongr] using hrec.2.2.2.2 a i (by simpa [hcongr] using hi)
  have hrun := hfold π.steps [] [] [] π.valid rfl (fun _ hi => by cases hi) (fun _ hm => by cases hm)
    (fun _ _ hi => by cases hi)
  let st := π.steps.foldl (irmMonoStep S) ([], [])
  have hpos : 0 < π.steps.length := List.length_pos_of_ne_nil π.nonempty
  have hlast_lt : π.steps.length - 1 < st.2.length := by
    have := hrun.2.1; simp only [List.length_nil, Nat.zero_add] at this; dsimp only [st]; omega
  have hwf_out : (st.2.getD (π.steps.length - 1) (.const false)).valid st.1.length = true := by
    rw [List.getD_eq_getElem _ _ hlast_lt]; exact hrun.2.2.2.1 _ (List.getElem_mem hlast_lt)
  refine ⟨⟨hwf_out, hrun.2.2.1⟩,
    by simpa [extractIRMSpecMonoInterpolant, MonotoneCircuit.size, IRMCalcProof.size] using hrun.1,
    fun a => ?_⟩
  have hlast_len : π.steps.length - 1 < ([] ++ π.steps.map IRMStep.clause).length := by simp; omega
  have hlast_c : getElem ([] ++ π.steps.map IRMStep.clause) (π.steps.length - 1) hlast_len = [] := by
    simp only [List.nil_append, List.getElem_map]
    rw [← List.getLast_eq_getElem π.nonempty]; exact π.concludes_empty
  have hvalid_root := hlast_c ▸ hrun.2.2.2.2 a (π.steps.length - 1) hlast_len
  constructor
  · intro hf
    dsimp only [extractIRMSpecMonoInterpolant, MonotoneCircuit.eval] at hf
    rw [hf] at hvalid_root
    exact evalPCNF_false_of_irmSideValid_nil hvalid_root
  · intro ht
    dsimp only [extractIRMSpecMonoInterpolant, MonotoneCircuit.eval] at ht
    rw [ht] at hvalid_root
    exact evalPCNF_false_of_irmSideValid_nil hvalid_root

/-- Extract a general Boolean interpolant circuit from an `IR(M)-calc` refutation of `S.toPCNF`. -/
def extractIRMCalcInterpolant (S : SplitPCNF) (π : IRMCalcProof S.toPCNF) : InterpCircuit S.nP :=
  extractIRMSpecInterpolant S.toIRSplitSpec π

/-- Extract a negation-free monotone interpolant circuit from an `IR(M)-calc` refutation of `S.toPCNF`. -/
def extractIRMCalcMonoInterpolant (S : SplitPCNF) (π : IRMCalcProof S.toPCNF) : MonotoneCircuit S.nP :=
  extractIRMSpecMonoInterpolant S.toIRSplitSpec π

/-- **BCMS17 Theorem 3.4 (`irmCalc_feasible_interpolation`):**
Every `IR(M)-calc` refutation `π` of a split QBF `S` yields a well-formed Boolean interpolant
circuit of size `≤ 3 * π.size`. -/
theorem irmCalc_feasible_interpolation (S : SplitPCNF) (π : IRMCalcProof S.toPCNF) :
    let C := extractIRMCalcInterpolant S π
    IsQBFInterpolantCircuit S C ∧ C.size ≤ 3 * π.size := by
  have h := irmSpec_feasible_interpolation S.toIRSplitSpec π
  exact ⟨⟨h.1, h.2.2⟩, h.2.1⟩

/-- **BCMS17 Theorem 3.5 for `IR(M)-calc` (`irmCalc_monotone_feasible_interpolation`):**
When shared variables `p⃗` occur only positively in `A`, every `IR(M)-calc` refutation `π` yields
a well-formed negation-free `MonotoneCircuit` interpolant of size `≤ 2 * π.size`. -/
theorem irmCalc_monotone_feasible_interpolation (S : SplitPCNF) (hpos : S.pPosInA)
    (π : IRMCalcProof S.toPCNF) :
    let C := extractIRMCalcMonoInterpolant S π
    IsQBFMonoInterpolantCircuit S C ∧ C.size ≤ 2 * π.size := by
  have h := irmSpec_monotone_feasible_interpolation S.toIRSplitSpec hpos π
  exact ⟨⟨h.1, h.2.2⟩, h.2.1⟩

/-- **BCMS17 Theorem 5.4(1) (`irmCalc_selector_feasible_interpolation`):**
From any `IR(M)-calc` refutation `π` of `F^b`, extract a well-formed Boolean circuit of size
`≤ 3 * π.size` computing a valid interpolant / winning `b`-strategy. -/
theorem irmCalc_selector_feasible_interpolation (S : SplitPCNF) (bVar : Nat)
    (hb_ge : S.nP ≤ bVar) (hb_fresh : bVar ∉ prefixVars S.privPrefix)
    (π : IRMCalcProof (S.toSelectorPCNF bVar hb_ge hb_fresh)) :
    let C := extractIRMSpecInterpolant (S.toSelectorIRSplitSpec bVar hb_ge hb_fresh) π
    IsQBFInterpolantCircuit S C ∧ C.size ≤ 3 * π.size := by
  have h := irmSpec_feasible_interpolation (S.toSelectorIRSplitSpec bVar hb_ge hb_fresh) π
  refine ⟨⟨h.1, fun a => ?_⟩, h.2.1⟩
  obtain ⟨h0, h1⟩ := h.2.2 a
  exact ⟨fun hf => (S.eval_selectorLeftPCNF_eq bVar hb_ge hb_fresh a) ▸ h0 hf,
    fun ht => (S.eval_selectorRightPCNF_eq bVar hb_ge hb_fresh a) ▸ h1 ht⟩

/-- **BCMS17 Theorem 5.4(2) (`irmCalc_selector_monotone_feasible_interpolation`):**
When shared variables `p⃗` occur only positively in `A`, any `IR(M)-calc` refutation `π` of `F^b`
yields a negation-free `MonotoneCircuit` of size `≤ 2 * π.size` computing the `b`-strategy. -/
theorem irmCalc_selector_monotone_feasible_interpolation (S : SplitPCNF) (hpos : S.pPosInA)
    (bVar : Nat) (hb_ge : S.nP ≤ bVar) (hb_fresh : bVar ∉ prefixVars S.privPrefix)
    (π : IRMCalcProof (S.toSelectorPCNF bVar hb_ge hb_fresh)) :
    let C := extractIRMSpecMonoInterpolant (S.toSelectorIRSplitSpec bVar hb_ge hb_fresh) π
    IsQBFMonoInterpolantCircuit S C ∧ C.size ≤ 2 * π.size := by
  have hpos_sel : (S.toSelectorIRSplitSpec bVar hb_ge hb_fresh).pPosInA := by
    intro c hc l hl hlt
    obtain ⟨raw, hraw, rfl⟩ := List.mem_map.mp hc
    rcases List.mem_cons.mp hl with rfl | hlr
    · dsimp only [SplitPCNF.toSelectorIRSplitSpec] at hlt; omega
    · exact hpos raw hraw l hlr hlt
  have h := irmSpec_monotone_feasible_interpolation
    (S.toSelectorIRSplitSpec bVar hb_ge hb_fresh) hpos_sel π
  refine ⟨⟨h.1, fun a => ?_⟩, h.2.1⟩
  obtain ⟨h0, h1⟩ := h.2.2 a
  exact ⟨fun hf => (S.eval_selectorLeftPCNF_eq bVar hb_ge hb_fresh a) ▸ h0 hf,
    fun ht => (S.eval_selectorRightPCNF_eq bVar hb_ge hb_fresh a) ▸ h1 ht⟩

/-! ## Section 2: General & Monotone Feasible Interpolation Across All 7 QBF Resolution Calculi -/

/-- **BCMS17 Seven-System Feasible Interpolation Synthesis (`qbf_seven_systems_feasible_interpolation`):**
Combines Theorems 3.3–3.5 with exact `p`-simulations across all seven QBF resolution calculi
(`Q-Res`, `QU-Res`, `LD-Q-Res`, `LQU+-Res`, `∀Exp+Res`, `IR-calc`, `IR(M)-calc`). -/
theorem qbf_seven_systems_feasible_interpolation (S : SplitPCNF) :
    -- (1) `Q-Res` general & monotone feasible interpolation (`≤ 3 * π.size` / `≤ 2 * π.size`)
    (∀ π : QResProof S.toPCNF,
      ∃ C : InterpCircuit S.nP, IsQBFInterpolantCircuit S C ∧ C.size ≤ 3 * π.size) ∧
    (S.pPosInA → ∀ π : QResProof S.toPCNF,
      ∃ C : MonotoneCircuit S.nP, IsQBFMonoInterpolantCircuit S C ∧ C.size ≤ 2 * π.size) ∧
    -- (2) `QU-Res` general & monotone feasible interpolation (`≤ 3 * π.size` / `≤ 2 * π.size`)
    (∀ π : QUResProof S.toPCNF,
      ∃ C : InterpCircuit S.nP, IsQBFInterpolantCircuit S C ∧ C.size ≤ 3 * π.size) ∧
    (S.pPosInA → ∀ π : QUResProof S.toPCNF,
      ∃ C : MonotoneCircuit S.nP, IsQBFMonoInterpolantCircuit S C ∧ C.size ≤ 2 * π.size) ∧
    -- (3) `LD-Q-Res` general & monotone feasible interpolation (`≤ 3 * π.size` / `≤ 2 * π.size`)
    (∀ π : LDQResProof S.toPCNF,
      ∃ C : InterpCircuit S.nP, IsQBFInterpolantCircuit S C ∧ C.size ≤ 3 * π.size) ∧
    (S.pPosInA → ∀ π : LDQResProof S.toPCNF,
      ∃ C : MonotoneCircuit S.nP, IsQBFMonoInterpolantCircuit S C ∧ C.size ≤ 2 * π.size) ∧
    -- (4) `LQU+-Res` general & monotone feasible interpolation (`≤ 3 * π.size` / `≤ 2 * π.size`)
    (∀ π : LQUPlusProof S.toPCNF,
      ∃ C : InterpCircuit S.nP, IsQBFInterpolantCircuit S C ∧ C.size ≤ 3 * π.size) ∧
    (S.pPosInA → ∀ π : LQUPlusProof S.toPCNF,
      ∃ C : MonotoneCircuit S.nP, IsQBFMonoInterpolantCircuit S C ∧ C.size ≤ 2 * π.size) ∧
    -- (5) `∀Exp+Res` general & monotone feasible interpolation (`≤ 6 * π.size + 3` / `≤ 4 * π.size + 2`)
    (∀ π : ForallExpResProof S.toPCNF,
      ∃ C : InterpCircuit S.nP, IsQBFInterpolantCircuit S C ∧ C.size ≤ 6 * π.size + 3) ∧
    (S.pPosInA → ∀ π : ForallExpResProof S.toPCNF,
      ∃ C : MonotoneCircuit S.nP, IsQBFMonoInterpolantCircuit S C ∧ C.size ≤ 4 * π.size + 2) ∧
    -- (6) `IR-calc` general & monotone feasible interpolation (`≤ 3 * π.size` / `≤ 2 * π.size`)
    (∀ π : IRCalcProof S.toPCNF,
      ∃ C : InterpCircuit S.nP, IsQBFInterpolantCircuit S C ∧ C.size ≤ 3 * π.size) ∧
    (S.pPosInA → ∀ π : IRCalcProof S.toPCNF,
      ∃ C : MonotoneCircuit S.nP, IsQBFMonoInterpolantCircuit S C ∧ C.size ≤ 2 * π.size) ∧
    -- (7) `IR(M)-calc` general & monotone feasible interpolation (`≤ 3 * π.size` / `≤ 2 * π.size`)
    (∀ π : IRMCalcProof S.toPCNF,
      ∃ C : InterpCircuit S.nP, IsQBFInterpolantCircuit S C ∧ C.size ≤ 3 * π.size) ∧
    (S.pPosInA → ∀ π : IRMCalcProof S.toPCNF,
      ∃ C : MonotoneCircuit S.nP, IsQBFMonoInterpolantCircuit S C ∧ C.size ≤ 2 * π.size) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro π; obtain ⟨π', hsz⟩ := lquPlus_p_simulates_qRes π
    have h := lquPlus_feasible_interpolation S π'
    exact ⟨_, h.1, by omega⟩
  · intro hpos π; obtain ⟨π', hsz⟩ := lquPlus_p_simulates_qRes π
    have h := lquPlus_monotone_feasible_interpolation S hpos π'
    exact ⟨_, h.1, by omega⟩
  · intro π; obtain ⟨π', hsz⟩ := lquPlus_p_simulates_quRes π
    have h := lquPlus_feasible_interpolation S π'
    exact ⟨_, h.1, by omega⟩
  · intro hpos π; obtain ⟨π', hsz⟩ := lquPlus_p_simulates_quRes π
    have h := lquPlus_monotone_feasible_interpolation S hpos π'
    exact ⟨_, h.1, by omega⟩
  · intro π; obtain ⟨π', hsz⟩ := lquPlus_p_simulates_ldQRes π
    have h := lquPlus_feasible_interpolation S π'
    exact ⟨_, h.1, by omega⟩
  · intro hpos π; obtain ⟨π', hsz⟩ := lquPlus_p_simulates_ldQRes π
    have h := lquPlus_monotone_feasible_interpolation S hpos π'
    exact ⟨_, h.1, by omega⟩
  · intro π; have h := lquPlus_feasible_interpolation S π; exact ⟨_, h.1, h.2⟩
  · intro hpos π; have h := lquPlus_monotone_feasible_interpolation S hpos π; exact ⟨_, h.1, h.2⟩
  · intro π
    obtain ⟨p1, hsz1⟩ := irCalc_p_simulates_forallExpRes π
    obtain ⟨p2, hsz2⟩ := irmCalc_p_simulates_irCalc p1
    have h := irmCalc_feasible_interpolation S p2
    exact ⟨_, h.1, by omega⟩
  · intro hpos π
    obtain ⟨p1, hsz1⟩ := irCalc_p_simulates_forallExpRes π
    obtain ⟨p2, hsz2⟩ := irmCalc_p_simulates_irCalc p1
    have h := irmCalc_monotone_feasible_interpolation S hpos p2
    exact ⟨_, h.1, by omega⟩
  · intro π
    obtain ⟨π', hsz⟩ := irmCalc_p_simulates_irCalc π
    have h := irmCalc_feasible_interpolation S π'
    exact ⟨_, h.1, by omega⟩
  · intro hpos π
    obtain ⟨π', hsz⟩ := irmCalc_p_simulates_irCalc π
    have h := irmCalc_monotone_feasible_interpolation S hpos π'
    exact ⟨_, h.1, by omega⟩
  · intro π; have h := irmCalc_feasible_interpolation S π; exact ⟨_, h.1, h.2⟩
  · intro hpos π; have h := irmCalc_monotone_feasible_interpolation S hpos π; exact ⟨_, h.1, h.2⟩

/-! ## Section 3: BCMS17 Remark 5.1 Strategy-Interpolation Equivalence (`F ↔ F^b`) -/

/-- Exact truth characterization of `F^b = S.toSelectorPCNF bVar`:
`F^b` is true iff some shared assignment `a` satisfies both `Q q⃗. A(a, q⃗)` and `Q r⃗. B(a, r⃗)`. -/
theorem evalPCNF_toSelectorPCNF_eq_true_iff (S : SplitPCNF) (bVar : Nat)
    (hb_ge : S.nP ≤ bVar) (hb_fresh : bVar ∉ prefixVars S.privPrefix) :
    evalPCNF (S.toSelectorPCNF bVar hb_ge hb_fresh) = true ↔
      ∃ a : Assignment S.nP,
        evalPCNF (S.leftPCNF a) = true ∧ evalPCNF (S.rightPCNF a) = true := by
  have hge_b : ∀ v ∈ prefixVars ((.univ, bVar) :: S.privPrefix), S.nP ≤ v := fun v hv =>
    (List.mem_cons.mp hv).elim (fun h => h ▸ hb_ge) (S.priv_ge v)
  dsimp only [evalPCNF, SplitPCNF.toSelectorPCNF]
  rw [evalPrefixAux_pPrefix_eq_true_iff S.nP _ _ hge_b]
  refine exists_congr fun a => ?_
  dsimp only [evalPrefixAux]
  rw [Bool.and_eq_true]
  have hev_false :
      evalPrefixAux S.privPrefix (S.matrixA.map (⟨bVar, true⟩ :: ·) ++ S.matrixB.map (⟨bVar, false⟩ :: ·))
        (updateAssign (extendPAssign S.nP a (fun _ => false)) bVar false) =
      evalPCNF (S.leftPCNF a) := by
    have hdropB : ∀ (P : Prefix) (bg : QAssign), bVar ∉ prefixVars P → bg bVar = false →
        evalPrefixAux P (S.matrixA.map (⟨bVar, true⟩ :: ·) ++ S.matrixB.map (⟨bVar, false⟩ :: ·)) bg =
        evalPrefixAux P S.matrixA bg := by
      intro P
      induction P with
      | nil =>
          intro bg _ hbf
          dsimp only [evalPrefixAux, evalMatrix]
          rw [List.all_append]
          have hB : evalMatrix (S.matrixB.map (⟨bVar, false⟩ :: ·)) bg = true := by
            rw [evalMatrix_map_cons_lit, hbf]; rfl
          have hA : evalMatrix (S.matrixA.map (⟨bVar, true⟩ :: ·)) bg = evalMatrix S.matrixA bg := by
            rw [evalMatrix_map_cons_lit, hbf]; rfl
          dsimp only [evalMatrix] at hA hB
          rw [hA, hB, Bool.and_true]
      | cons hd tl ih =>
          intro bg hbf_nin hbf
          rcases hd with ⟨q, v⟩
          have hne : bVar ≠ v := fun h => hbf_nin (by simp [prefixVars, h])
          have htl : bVar ∉ prefixVars tl := fun hm => hbf_nin (List.mem_cons_of_mem _ hm)
          cases q <;>
            simp only [evalPrefixAux,
              ih (updateAssign bg v false) htl (by rw [updateAssign_ne _ hne]; exact hbf),
              ih (updateAssign bg v true) htl (by rw [updateAssign_ne _ hne]; exact hbf)]
    rw [hdropB S.privPrefix _ hb_fresh (updateAssign_self _ _ _)]
    dsimp only [evalPCNF, SplitPCNF.leftPCNF]
    rw [evalPrefixAux_restrictClauseP a S.privPrefix S.priv_ge]
    refine evalPrefixAux_congr S.privPrefix S.matrixA fun c hc l hl _ => ?_
    have hne : l.var ≠ bVar := fun h => by
      subst h
      rcases S.matrixA_vars c hc l hl with hlt | ⟨hm, _⟩
      · omega
      · exact hb_fresh hm
    exact updateAssign_ne _ hne false
  have hev_true :
      evalPrefixAux S.privPrefix (S.matrixA.map (⟨bVar, true⟩ :: ·) ++ S.matrixB.map (⟨bVar, false⟩ :: ·))
        (updateAssign (extendPAssign S.nP a (fun _ => false)) bVar true) =
      evalPCNF (S.rightPCNF a) := by
    have hdropA : ∀ (P : Prefix) (bg : QAssign), bVar ∉ prefixVars P → bg bVar = true →
        evalPrefixAux P (S.matrixA.map (⟨bVar, true⟩ :: ·) ++ S.matrixB.map (⟨bVar, false⟩ :: ·)) bg =
        evalPrefixAux P S.matrixB bg := by
      intro P
      induction P with
      | nil =>
          intro bg _ hbt
          dsimp only [evalPrefixAux, evalMatrix]
          rw [List.all_append]
          have hA : evalMatrix (S.matrixA.map (⟨bVar, true⟩ :: ·)) bg = true := by
            rw [evalMatrix_map_cons_lit, hbt]; rfl
          have hB : evalMatrix (S.matrixB.map (⟨bVar, false⟩ :: ·)) bg = evalMatrix S.matrixB bg := by
            rw [evalMatrix_map_cons_lit, hbt]; rfl
          dsimp only [evalMatrix] at hA hB
          rw [hA, hB, Bool.true_and]
      | cons hd tl ih =>
          intro bg hbt_nin hbt
          rcases hd with ⟨q, v⟩
          have hne : bVar ≠ v := fun h => hbt_nin (by simp [prefixVars, h])
          have htl : bVar ∉ prefixVars tl := fun hm => hbt_nin (List.mem_cons_of_mem _ hm)
          cases q <;>
            simp only [evalPrefixAux,
              ih (updateAssign bg v false) htl (by rw [updateAssign_ne _ hne]; exact hbt),
              ih (updateAssign bg v true) htl (by rw [updateAssign_ne _ hne]; exact hbt)]
    rw [hdropA S.privPrefix _ hb_fresh (updateAssign_self _ _ _)]
    dsimp only [evalPCNF, SplitPCNF.rightPCNF]
    rw [evalPrefixAux_restrictClauseP a S.privPrefix S.priv_ge]
    refine evalPrefixAux_congr S.privPrefix S.matrixB fun c hc l hl _ => ?_
    have hne : l.var ≠ bVar := fun h => by
      subst h
      rcases S.matrixB_vars c hc l hl with hlt | ⟨hm, _⟩
      · omega
      · exact hb_fresh hm
    exact updateAssign_ne _ hne true
  rw [hev_false, hev_true]; rfl

/-- **BCMS17 Remark 5.1 (Forward Direction, `winning_strategy_selector_is_interpolant`):**
For any winning universal countermodel strategy `σ` of `F^b`, its response function
`a ↦ σ.resp bVar (extendPAssign S.nP a (fun _ => false))` on selector variable `b` is a valid
interpolant for `S`. -/
theorem winning_strategy_selector_is_interpolant (S : SplitPCNF) (bVar : Nat)
    (hb_ge : S.nP ≤ bVar) (hb_fresh : bVar ∉ prefixVars S.privPrefix)
    (σ : UnivStrategy (S.toSelectorPCNF bVar hb_ge hb_fresh)) (hfals : σ.falsifies) :
    IsQBFInterpolant S (fun a => σ.resp bVar (extendPAssign S.nP a (fun _ => false))) := by
  let Φb := S.toSelectorPCNF bVar hb_ge hb_fresh
  have hresp_b : ∀ (a : Assignment S.nP) (e : QAssign),
      (∀ (i : Fin S.nP), e i.val = a i) →
      σ.resp bVar e = σ.resp bVar (extendPAssign S.nP a (fun _ => false)) := by
    intro a e he
    have hqu : quantOf Φb.qprefix bVar = some .univ := by
      dsimp only [Φb, SplitPCNF.toSelectorPCNF]
      rw [quantOf_pPrefix_ge _ hb_ge]; simp [quantOf]
    refine σ.respects_prefix bVar hqu e (extendPAssign S.nP a (fun _ => false)) ?_
    intro x hqx hlev
    have hx_lt : x < S.nP := by
      by_contra hge
      have hge' : S.nP ≤ x := Nat.le_of_not_lt hge
      dsimp only [Φb, SplitPCNF.toSelectorPCNF] at hlev
      rw [levelOf_pPrefix_ge _ hge', levelOf_pPrefix_ge _ hb_ge] at hlev
      simp [levelOf] at hlev
    rw [he ⟨x, hx_lt⟩]; simp [extendPAssign, hx_lt]
  -- Induced strategy on `S.leftPCNF a` / `S.rightPCNF a` obtained by fixing `p⃗ = a` and `bVar = σ(a)`.
  have hSubStrat : ∀ (a : Assignment S.nP) (bVal : Bool),
      σ.resp bVar (extendPAssign S.nP a (fun _ => false)) = bVal →
      ∃ τ : UnivStrategy (if bVal then S.rightPCNF a else S.leftPCNF a), τ.falsifies := by
    intro a bVal hbVal
    let Φsub := if bVal then S.rightPCNF a else S.leftPCNF a
    have hq_sub : Φsub.qprefix = S.privPrefix := by cases bVal <;> rfl
    let liftE : QAssign → QAssign := fun e => extendPAssign S.nP a e
    refine ⟨⟨fun u e => σ.resp u (liftE e), fun u hu e₁ e₂ hagree => ?_⟩, fun e => ?_⟩
    · have hu_priv : quantOf S.privPrefix u = some .univ := hq_sub ▸ hu
      have hu_mem : u ∈ prefixVars S.privPrefix := mem_vars_of_quantOf_eq_some hu_priv
      have hu_ge : S.nP ≤ u := S.priv_ge u hu_mem
      have hu_ne : u ≠ bVar := fun h => hb_fresh (h ▸ hu_mem)
      have hu_tot : quantOf Φb.qprefix u = some .univ := by
        dsimp only [Φb, SplitPCNF.toSelectorPCNF]
        rw [quantOf_pPrefix_ge _ hu_ge]; simp [quantOf, hu_ne, hu_priv]
      refine σ.respects_prefix u hu_tot (liftE e₁) (liftE e₂) fun x hqx hlev => ?_
      by_cases hxp : x < S.nP
      · simp [liftE, extendPAssign, hxp]
      · have hx_ge : S.nP ≤ x := Nat.le_of_not_lt hxp
        have hx_ne : x ≠ bVar := by
          intro h; subst h
          dsimp only [Φb, SplitPCNF.toSelectorPCNF] at hqx
          rw [quantOf_pPrefix_ge _ hb_ge] at hqx; simp [quantOf] at hqx
        have hqx_priv : quantOf S.privPrefix x = some .exist := by
          dsimp only [Φb, SplitPCNF.toSelectorPCNF] at hqx
          rw [quantOf_pPrefix_ge _ hx_ge] at hqx; simpa [quantOf, hx_ne] using hqx
        have hlev_priv : levelOf S.privPrefix x < levelOf S.privPrefix u := by
          dsimp only [Φb, SplitPCNF.toSelectorPCNF] at hlev
          rw [levelOf_pPrefix_ge _ hx_ge, levelOf_pPrefix_ge _ hu_ge] at hlev
          simp only [levelOf, hx_ne, hu_ne, ↓reduceIte] at hlev; omega
        simp only [liftE, extendPAssign, hxp, ↓reduceDIte]
        exact hagree x (hq_sub.symm ▸ hqx_priv) (by rw [hq_sub]; exact hlev_priv)
    · have hfalse_tot := hfals (liftE e)
      have hplay_b : σ.playAssign (liftE e) bVar = bVal := by
        dsimp only [UnivStrategy.playAssign]
        have hqu : quantOf (S.toSelectorPCNF bVar hb_ge hb_fresh).qprefix bVar = some .univ := by
          dsimp only [SplitPCNF.toSelectorPCNF]
          rw [quantOf_pPrefix_ge _ hb_ge]; simp [quantOf]
        simp only [hqu, beq_self_eq_true, ↓reduceIte]
        rw [hresp_b a (liftE e) (fun i => by simp [liftE, extendPAssign, i.isLt]), hbVal]
      have hplay_p : ∀ (i : Fin S.nP), σ.playAssign (liftE e) i.val = a i := by
        intro i
        dsimp only [UnivStrategy.playAssign]
        have hqe : quantOf (S.toSelectorPCNF bVar hb_ge hb_fresh).qprefix i.val = some .exist := by
          dsimp only [SplitPCNF.toSelectorPCNF]; exact quantOf_pPrefix_lt _ i.isLt
        rw [hqe]; simp [liftE, extendPAssign, i.isLt]
      have hplay_priv : ∀ v ∈ prefixVars S.privPrefix,
          σ.playAssign (liftE e) v =
          (if quantOf Φsub.qprefix v == some .univ then σ.resp v (liftE e) else e v) := by
        intro v hv
        have hv_ge : S.nP ≤ v := S.priv_ge v hv
        have hv_ne : v ≠ bVar := fun h => hb_fresh (h ▸ hv)
        have hq_eq : quantOf (S.toSelectorPCNF bVar hb_ge hb_fresh).qprefix v = quantOf Φsub.qprefix v := by
          rw [hq_sub]; dsimp only [SplitPCNF.toSelectorPCNF]
          rw [quantOf_pPrefix_ge _ hv_ge]; simp [quantOf, hv_ne]
        dsimp only [UnivStrategy.playAssign]
        rw [hq_eq]
        by_cases hqu : (quantOf Φsub.qprefix v == some .univ) = true
        · simp [hqu]
        · have hnotlt : ¬(v < S.nP) := by omega
          simp [Bool.eq_false_of_ne_true hqu, liftE, extendPAssign, hnotlt]
      have hmat_tot : evalMatrix (S.toSelectorPCNF bVar hb_ge hb_fresh).matrix (σ.playAssign (liftE e)) =
          (evalMatrix (S.matrixA.map (⟨bVar, true⟩ :: ·)) (σ.playAssign (liftE e)) &&
           evalMatrix (S.matrixB.map (⟨bVar, false⟩ :: ·)) (σ.playAssign (liftE e))) := by
        dsimp only [SplitPCNF.toSelectorPCNF, evalMatrix]; exact List.all_append
      rw [hmat_tot] at hfalse_tot
      cases bVal
      · have hB_true : evalMatrix (S.matrixB.map (⟨bVar, false⟩ :: ·)) (σ.playAssign (liftE e)) = true := by
          rw [evalMatrix_map_cons_lit, hplay_b]; rfl
        have hA_false : evalMatrix S.matrixA (σ.playAssign (liftE e)) = false := by
          have hA_eq : evalMatrix (S.matrixA.map (⟨bVar, true⟩ :: ·)) (σ.playAssign (liftE e)) =
              evalMatrix S.matrixA (σ.playAssign (liftE e)) := by
            rw [evalMatrix_map_cons_lit, hplay_b]; rfl
          rw [hB_true, Bool.and_true] at hfalse_tot
          rwa [← hA_eq]
        change evalMatrix (S.leftPCNF a).matrix
          (fun v => if quantOf (S.leftPCNF a).qprefix v == some .univ then σ.resp v (liftE e) else e v) = false
        dsimp only [SplitPCNF.leftPCNF]
        rw [evalMatrix_restrictClauseP]
        rw [← hA_false]
        refine evalMatrix_congr fun c hc l hl => ?_
        by_cases hlt : l.var < S.nP
        · simp only [extendPAssign, hlt, ↓reduceDIte]
          exact (hplay_p ⟨l.var, hlt⟩).symm
        · simp only [extendPAssign, hlt, ↓reduceDIte]
          rcases S.matrixA_vars c hc l hl with hlt' | ⟨hm, _⟩
          · exact absurd hlt' hlt
          · exact (hplay_priv l.var hm).symm
      · have hA_true : evalMatrix (S.matrixA.map (⟨bVar, true⟩ :: ·)) (σ.playAssign (liftE e)) = true := by
          rw [evalMatrix_map_cons_lit, hplay_b]; rfl
        have hB_false : evalMatrix S.matrixB (σ.playAssign (liftE e)) = false := by
          have hB_eq : evalMatrix (S.matrixB.map (⟨bVar, false⟩ :: ·)) (σ.playAssign (liftE e)) =
              evalMatrix S.matrixB (σ.playAssign (liftE e)) := by
            rw [evalMatrix_map_cons_lit, hplay_b]; rfl
          rw [hA_true, Bool.true_and] at hfalse_tot
          rwa [← hB_eq]
        change evalMatrix (S.rightPCNF a).matrix
          (fun v => if quantOf (S.rightPCNF a).qprefix v == some .univ then σ.resp v (liftE e) else e v) = false
        dsimp only [SplitPCNF.rightPCNF]
        rw [evalMatrix_restrictClauseP]
        rw [← hB_false]
        refine evalMatrix_congr fun c hc l hl => ?_
        by_cases hlt : l.var < S.nP
        · simp only [extendPAssign, hlt, ↓reduceDIte]
          exact (hplay_p ⟨l.var, hlt⟩).symm
        · simp only [extendPAssign, hlt, ↓reduceDIte]
          rcases S.matrixB_vars c hc l hl with hlt' | ⟨hm, _⟩
          · exact absurd hlt' hlt
          · exact (hplay_priv l.var hm).symm
  intro a
  constructor
  · intro hf
    obtain ⟨τ, hτ⟩ := hSubStrat a false hf
    exact (evalPCNF_eq_false_iff_exists_strategy (S.leftPCNF a)).mpr ⟨τ, hτ⟩
  · intro ht
    obtain ⟨τ, hτ⟩ := hSubStrat a true ht
    exact (evalPCNF_eq_false_iff_exists_strategy (S.rightPCNF a)).mpr ⟨τ, hτ⟩

/-- **BCMS17 Remark 5.1 (Converse Direction, `interpolant_extends_to_selector_winning_strategy`):**
Every interpolant `f : Assignment S.nP → Bool` for `S` extends to a winning universal countermodel
strategy `σ : UnivStrategy (S.toSelectorPCNF bVar hb_ge hb_fresh)` whose response on selector
variable `bVar` equals `f` on the shared assignment `p⃗`. -/
theorem interpolant_extends_to_selector_winning_strategy (S : SplitPCNF) (bVar : Nat)
    (hb_ge : S.nP ≤ bVar) (hb_fresh : bVar ∉ prefixVars S.privPrefix)
    (f : Assignment S.nP → Bool) (hf : IsQBFInterpolant S f) :
    ∃ σ : UnivStrategy (S.toSelectorPCNF bVar hb_ge hb_fresh),
      σ.falsifies ∧ ∀ e : QAssign, σ.resp bVar e = f (fun i => e i.val) := by
  let Φb := S.toSelectorPCNF bVar hb_ge hb_fresh
  let stratL : (a : Assignment S.nP) → UnivStrategy (S.leftPCNF a) := fun a =>
    if h : evalPCNF (S.leftPCNF a) = false then
      Classical.choose ((evalPCNF_eq_false_iff_exists_strategy (S.leftPCNF a)).mp h)
    else canonicalUnivStrategy (S.leftPCNF a)
  let stratR : (a : Assignment S.nP) → UnivStrategy (S.rightPCNF a) := fun a =>
    if h : evalPCNF (S.rightPCNF a) = false then
      Classical.choose ((evalPCNF_eq_false_iff_exists_strategy (S.rightPCNF a)).mp h)
    else canonicalUnivStrategy (S.rightPCNF a)
  let resp : Nat → QAssign → Bool := fun u e =>
    let a : Assignment S.nP := fun i => e i.val
    if u = bVar then f a
    else if f a then (stratR a).resp u e
    else (stratL a).resp u e
  have hrespects : ∀ u : Nat, quantOf Φb.qprefix u = some .univ →
      ∀ e₁ e₂ : QAssign, AgreeBeforeExist Φb.qprefix u e₁ e₂ → resp u e₁ = resp u e₂ := by
    intro u hu e₁ e₂ hagree
    have hu_ge : S.nP ≤ u := by
      by_contra hlt
      dsimp only [Φb, SplitPCNF.toSelectorPCNF] at hu
      rw [quantOf_pPrefix_lt _ (Nat.lt_of_not_le hlt)] at hu; cases hu
    have ha_eq : (fun i : Fin S.nP => e₁ i.val) = (fun i : Fin S.nP => e₂ i.val) := by
      funext i
      have hqe : quantOf Φb.qprefix i.val = some .exist := by
        dsimp only [Φb, SplitPCNF.toSelectorPCNF]; exact quantOf_pPrefix_lt _ i.isLt
      have hlev : levelOf Φb.qprefix i.val < levelOf Φb.qprefix u := by
        dsimp only [Φb, SplitPCNF.toSelectorPCNF]
        rw [levelOf_pPrefix_lt _ i.isLt, levelOf_pPrefix_ge _ hu_ge]; omega
      exact hagree i.val hqe hlev
    dsimp only [resp]
    by_cases hub : u = bVar
    · simp [hub, ha_eq]
    · simp only [hub, ↓reduceIte, ha_eq]
      let a : Assignment S.nP := fun i => e₂ i.val
      have hu_priv : quantOf S.privPrefix u = some .univ := by
        dsimp only [Φb, SplitPCNF.toSelectorPCNF] at hu
        rw [quantOf_pPrefix_ge _ hu_ge] at hu; simpa [quantOf, hub] using hu
      have hagree_priv : AgreeBeforeExist S.privPrefix u e₁ e₂ := by
        intro x hqx hlev
        have hx_mem : x ∈ prefixVars S.privPrefix := mem_vars_of_quantOf_eq_some hqx
        have hx_ge : S.nP ≤ x := S.priv_ge x hx_mem
        have hx_ne : x ≠ bVar := fun h => hb_fresh (h ▸ hx_mem)
        have hqx_tot : quantOf Φb.qprefix x = some .exist := by
          dsimp only [Φb, SplitPCNF.toSelectorPCNF]
          rw [quantOf_pPrefix_ge _ hx_ge]; simp [quantOf, hx_ne, hqx]
        have hlev_tot : levelOf Φb.qprefix x < levelOf Φb.qprefix u := by
          dsimp only [Φb, SplitPCNF.toSelectorPCNF]
          rw [levelOf_pPrefix_ge _ hx_ge, levelOf_pPrefix_ge _ hu_ge]
          simp only [levelOf, hx_ne, hub, ↓reduceIte]; omega
        exact hagree x hqx_tot hlev_tot
      rw [ha_eq]
      cases hfa : f a
      · exact (stratL a).respects_prefix u hu_priv e₁ e₂ hagree_priv
      · exact (stratR a).respects_prefix u hu_priv e₁ e₂ hagree_priv
  let σ : UnivStrategy Φb := ⟨resp, hrespects⟩
  refine ⟨σ, fun e => ?_, fun e => by simp [σ, resp]⟩
  let a : Assignment S.nP := fun i => e i.val
  have hplay_p : ∀ (i : Fin S.nP), σ.playAssign e i.val = a i := by
    intro i
    dsimp only [σ, UnivStrategy.playAssign]
    have hqe : quantOf Φb.qprefix i.val = some .exist := by
      dsimp only [Φb, SplitPCNF.toSelectorPCNF]; exact quantOf_pPrefix_lt _ i.isLt
    rw [hqe]; rfl
  have hplay_b : σ.playAssign e bVar = f a := by
    dsimp only [σ, UnivStrategy.playAssign]
    have hqu : quantOf Φb.qprefix bVar = some .univ := by
      dsimp only [Φb, SplitPCNF.toSelectorPCNF]
      rw [quantOf_pPrefix_ge _ hb_ge]; simp [quantOf]
    rw [hqu]; simp [resp, a]
  have hmat_eq : evalMatrix Φb.matrix (σ.playAssign e) =
      (evalMatrix (S.matrixA.map (⟨bVar, true⟩ :: ·)) (σ.playAssign e) &&
       evalMatrix (S.matrixB.map (⟨bVar, false⟩ :: ·)) (σ.playAssign e)) := by
    dsimp only [Φb, SplitPCNF.toSelectorPCNF, evalMatrix]; exact List.all_append
  rw [hmat_eq]
  cases hfa : f a
  · have hleft_f : evalPCNF (S.leftPCNF a) = false := (hf a).1 hfa
    have hwin : evalMatrix (S.leftPCNF a).matrix ((stratL a).playAssign e) = false := by
      dsimp only [stratL]; simp only [hleft_f, ↓reduceDIte]
      exact Classical.choose_spec ((evalPCNF_eq_false_iff_exists_strategy (S.leftPCNF a)).mp hleft_f) e
    dsimp only [SplitPCNF.leftPCNF] at hwin
    rw [evalMatrix_restrictClauseP] at hwin
    have hA_eq : evalMatrix (S.matrixA.map (⟨bVar, true⟩ :: ·)) (σ.playAssign e) = false := by
      rw [evalMatrix_map_cons_lit, hplay_b, hfa]
      simp only [beq_iff_eq, Bool.false_eq_true, ↓reduceIte]
      rw [← hwin]
      refine evalMatrix_congr fun c hc l hl => ?_
      by_cases hlt : l.var < S.nP
      · rw [hplay_p ⟨l.var, hlt⟩]; simp [extendPAssign, hlt]
      · simp only [extendPAssign, hlt, ↓reduceDIte]
        rcases S.matrixA_vars c hc l hl with hlt' | ⟨hm, _⟩
        · exact absurd hlt' hlt
        · have hv_ge : S.nP ≤ l.var := S.priv_ge l.var hm
          have hv_ne : l.var ≠ bVar := fun h => hb_fresh (h ▸ hm)
          have hq_eq : quantOf Φb.qprefix l.var = quantOf S.privPrefix l.var := by
            dsimp only [Φb, SplitPCNF.toSelectorPCNF]
            rw [quantOf_pPrefix_ge _ hv_ge]; simp [quantOf, hv_ne]
          dsimp only [σ, UnivStrategy.playAssign, SplitPCNF.leftPCNF]
          rw [hq_eq]
          cases hqu : quantOf S.privPrefix l.var == some .univ
          · simp
          · simp [resp, hv_ne, a, hfa]
    rw [hA_eq, Bool.false_and]
  · have hright_f : evalPCNF (S.rightPCNF a) = false := (hf a).2 hfa
    have hwin : evalMatrix (S.rightPCNF a).matrix ((stratR a).playAssign e) = false := by
      dsimp only [stratR]; simp only [hright_f, ↓reduceDIte]
      exact Classical.choose_spec ((evalPCNF_eq_false_iff_exists_strategy (S.rightPCNF a)).mp hright_f) e
    dsimp only [SplitPCNF.rightPCNF] at hwin
    rw [evalMatrix_restrictClauseP] at hwin
    have hB_eq : evalMatrix (S.matrixB.map (⟨bVar, false⟩ :: ·)) (σ.playAssign e) = false := by
      rw [evalMatrix_map_cons_lit, hplay_b, hfa]
      simp only [beq_iff_eq, Bool.true_eq_false, ↓reduceIte]
      rw [← hwin]
      refine evalMatrix_congr fun c hc l hl => ?_
      by_cases hlt : l.var < S.nP
      · rw [hplay_p ⟨l.var, hlt⟩]; simp [extendPAssign, hlt]
      · simp only [extendPAssign, hlt, ↓reduceDIte]
        rcases S.matrixB_vars c hc l hl with hlt' | ⟨hm, _⟩
        · exact absurd hlt' hlt
        · have hv_ge : S.nP ≤ l.var := S.priv_ge l.var hm
          have hv_ne : l.var ≠ bVar := fun h => hb_fresh (h ▸ hm)
          have hq_eq : quantOf Φb.qprefix l.var = quantOf S.privPrefix l.var := by
            dsimp only [Φb, SplitPCNF.toSelectorPCNF]
            rw [quantOf_pPrefix_ge _ hv_ge]; simp [quantOf, hv_ne]
          dsimp only [σ, UnivStrategy.playAssign, SplitPCNF.rightPCNF]
          rw [hq_eq]
          cases hqu : quantOf S.privPrefix l.var == some .univ
          · simp
          · simp [resp, hv_ne, a, hfa]
    rw [hB_eq, Bool.and_false]

/-- **BCMS17 Remark 5.1 Complete Duality Theorem (`bcms17_remark5_1_strategy_interpolation_duality`):**
A Boolean function `f : Assignment S.nP → Bool` is an interpolant of `S` if and only if it is the
selector-variable response `σ.resp bVar` of some winning universal countermodel strategy `σ` of
`F^b = ∃ p⃗ ∀ b Q q⃗ Q r⃗. (A ∨ b) ∧ (B ∨ ¬b)`. -/
theorem bcms17_remark5_1_strategy_interpolation_duality (S : SplitPCNF) (bVar : Nat)
    (hb_ge : S.nP ≤ bVar) (hb_fresh : bVar ∉ prefixVars S.privPrefix)
    (f : Assignment S.nP → Bool) :
    IsQBFInterpolant S f ↔
      ∃ σ : UnivStrategy (S.toSelectorPCNF bVar hb_ge hb_fresh),
        σ.falsifies ∧ ∀ a : Assignment S.nP,
          σ.resp bVar (extendPAssign S.nP a (fun _ => false)) = f a := by
  constructor
  · intro hf
    obtain ⟨σ, hfals, hresp⟩ := interpolant_extends_to_selector_winning_strategy S bVar hb_ge hb_fresh f hf
    refine ⟨σ, hfals, fun a => ?_⟩
    rw [hresp]
    congr 1; funext i; simp [extendPAssign, i.isLt]
  · rintro ⟨σ, hfals, hresp⟩
    have h := winning_strategy_selector_is_interpolant S bVar hb_ge hb_fresh σ hfals
    intro a; rw [← hresp a]; exact h a

end PNP.BCMS17IRMCalcInterpolationAndDuality
