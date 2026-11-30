/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.AtseriasDalmauWidthDuality
import PNP.BoundedDepthFregeAndInterpolation

/-!
# Canonical Width Saturation vs. Berkholz Hardness of Deciding Narrow Resolution Width

This module formalizes the algorithmic upper bound (`O(2^k · binomLe n k)` canonical width
saturation) and the complementary fixed-width and variable-width hardness reductions of
Christoph Berkholz (*53rd IEEE FOCS* 2012, pp. 351–360 / `arXiv:1204.0775v2`) and
Atserias–Dalmau (*J. Comput. System Sci.* 74(3):323–334, 2008, Section 4):

1. **Canonical Width-`k` Resolution Saturation Algorithm (`Section 1`):**
   - Enumerates the duplicate-free universe `allCanonClausesLe n k` of all canonical
     clauses over `Fin n` of width `≤ k`, bounded by `2 ^ k * binomLe n k`.
   - Defines the explicit saturation step `widthSatStep k F` and fixed-point saturator
     `saturateWidth k F` / Boolean decision procedure `widthSaturationAlg k F`, proving
     exact soundness and completeness (`widthSaturationAlg_iff_hasNarrowWidthRefutation`)
     within `≤ 2 ^ k * binomLe n k` saturation rounds.

2. **Berkholz Fixed-Width `P`-Completeness Reductions (`Section 2`):**
   - Formalizes propositional Horn clauses (`IsHornClause`, `IsHornCNF`) and proves via
     Atserias–Dalmau pebble duality that for every `(k + 1)`-width Horn CNF (`1 ≤ k`,
     in particular `k = 2` for `3`-Horn-SAT), unsatisfiability is equivalent to narrow
     width-`≤ k` refutability and to standard width-`≤ max (k + 1) (cnfWidth F)`
     refutability (`hornCNF_unsat_iff_narrowWidth`, `hornSat_reduces_to_width3_refutability`).
   - Compiles arbitrary well-formed instances `(C, z)` of the `P`-complete Monotone Circuit
     Evaluation Problem (`MonotoneCircuit`, `C.eval z`) in linear size (`≤ 2 * C.size + n + 2`
     clauses over `n + C.size + 2` variables, `cnfWidth ≤ 3`) into a Horn `3`-CNF
     `mcvpToHorn3CNF C z` such that `C.eval z = true ↔ HasNarrowWidthRefutation (mcvpToHorn3CNF C z) 2`
     `↔ ∃ π : DAGResProof (mcvpToHorn3CNF C z), π.width ≤ 3`
     (`monotoneCircuitEval_reduces_to_width_k`).

3. **Berkholz Variable-Width Alternating & Relational Pebble Game Reductions (`Section 3`):**
   - Compiles two-player alternating DAG reachability games (`AlternatingDAGGame`, with both
     `.exist` and `.univ` vertices) in linear size to width-`≤ 3` Resolution
     (`alternatingDAGGame_reduces_to_width3`).
   - Formalizes variable-width `(k + 1)`-pebble alternating constraint games
     (`AltPebbleCSPGame`, `alternatingPebbleGame_reduces_to_width_k`) with exact parameter
     preservation `SpoilerWinsAltCSPGame G (k + 1) ↔ HasNarrowWidthRefutation (altCSPToCNF G) k`,
     together with finite-domain relational homomorphism `p`-pebble games (`RelHomInstance`,
     `RelKConsistency`, `homCNF`, `relPebble_to_narrowWidth_duality`) connecting Kolaitis–Vardi /
     Kolaitis–Panttaja `EXPTIME`-hard existential pebble games directly to narrow Resolution width.

## Prior-Art Context

Constructively complements `cslib-community/cslib-frontier` (`Logics/Propositional/Resolution/ExistentialPebble.lean`,
`Logics/Propositional/Resolution/SpaceWidth.lean`, `Logics/SecondOrder/Horn/PebbleGame.lean`,
`Logics/FirstOrder/FiniteVariable/PebbleGame.lean`, and `Problems/HornSAT.lean`) and
`PierreSenellart/descriptive-complexity`
(`PebbleGames.lean`) by formalizing canonical width-`k` Resolution saturation alongside
Berkholz's `MonotoneCircuitEval` / Horn-SAT to width-`3` reduction and variable-width
alternating/relational pebble reductions.

## References

- Christoph Berkholz (2012), *On the complexity of finding narrow proofs*,
  53rd IEEE FOCS (2012), 351–360 (arXiv:1204.0775v2).
- Albert Atserias and Víctor Dalmau (2008), *A combinatorial characterization of resolution
  width*, J. Comput. System Sci. 74(3), 323–334.
- Phokion G. Kolaitis and Juha Panttaja (2003), *On the complexity of existential pebble
  games*, Inform. and Comput. 187(1), 30–53.
-/

set_option maxHeartbeats 1600000
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

namespace PNP.BerkholzResolutionWidthHardness

open PNP.FiniteSearch
open PNP.PigeonholeTreeResolution hiding Word
open PNP.DAGResolutionWidthSize
open PNP.BoundedDepthFregeAndInterpolation hiding Word
open PNP.ExistentialPebbleConsistencyCore
open PNP.AtseriasDalmauWidthDuality

/-! ## Section 1: Canonical Width-`k` Resolution Saturation Algorithm (`O(2^k · binomLe n k)`) -/

private theorem memBool_true_iff_local {α : Type} [DecidableEq α] {x : α} {xs : List α} :
    memBool x xs = true ↔ x ∈ xs := by
  induction xs with
  | nil => exact Iff.intro (fun h => by cases h) (fun h => by cases h)
  | cons y ys ih =>
      dsimp only [memBool, List.any_cons]
      constructor
      · intro h
        rcases (Bool.or_eq_true _ _).mp h with hxy | hys
        · exact (of_decide_eq_true hxy) ▸ List.mem_cons_self
        · exact List.mem_cons_of_mem y (ih.mp hys)
      · intro h
        rcases List.mem_cons.mp h with rfl | hys
        · exact (Bool.or_eq_true _ _).mpr (Or.inl (decide_eq_true rfl))
        · exact (Bool.or_eq_true _ _).mpr (Or.inr (ih.mpr hys))

/-- Canonical clause falsified by `ρ : PartialAssign n` on its exact domain `assignDom ρ`:
for each `(v ↦ b)` in `ρ`, emits literal `⟨v, !b⟩`. -/
def canonFalsifiedClause {n : Nat} (ρ : PartialAssign n) : Clause n :=
  (assignDom ρ).filterMap fun v => (ρ v).map fun b => ⟨v, !b⟩

/-- Exact literal membership characterization of `canonFalsifiedClause ρ`. -/
theorem mem_canonFalsifiedClause_iff {n : Nat} (ρ : PartialAssign n) (lt : Lit n) :
    lt ∈ canonFalsifiedClause ρ ↔ ρ lt.var = some (!lt.sign) := by
  dsimp only [canonFalsifiedClause]
  rw [List.mem_filterMap]
  constructor
  · rintro ⟨v, _, hmap⟩
    cases hrv : ρ v with
    | none => rw [hrv] at hmap; cases hmap
    | some b =>
        rw [hrv, Option.map_some, Option.some.injEq] at hmap
        subst hmap
        simp only [Bool.not_not, hrv]
  · intro hrv
    refine ⟨lt.var, ?_, ?_⟩
    · rw [mem_assignDom_iff, hrv]; rfl
    · rw [hrv, Option.map_some]
      cases lt with
      | mk v s => simp only [Bool.not_not]

/-- `canonFalsifiedClause ρ` is always falsified by `ρ`. -/
theorem canonFalsifiedClause_falsifiedBy {n : Nat} (ρ : PartialAssign n) :
    (canonFalsifiedClause ρ).falsifiedBy ρ = true := by
  rw [Clause.falsifiedBy_iff]
  intro lt hlt
  exact (mem_canonFalsifiedClause_iff ρ lt).mp hlt

/-- Every clause `D` falsified by `ρ` has all of its literals inside `canonFalsifiedClause ρ`. -/
theorem subset_canonFalsifiedClause_of_falsifiedBy {n : Nat} {ρ : PartialAssign n} {D : Clause n}
    (hf : D.falsifiedBy ρ = true) : ∀ lt ∈ D, lt ∈ canonFalsifiedClause ρ := by
  intro lt hlt
  exact (mem_canonFalsifiedClause_iff ρ lt).mpr ((Clause.falsifiedBy_iff ρ D).mp hf lt hlt)

/-- Width bound `clauseWidth (canonFalsifiedClause ρ) ≤ assignCard ρ`. -/
theorem clauseWidth_canonFalsifiedClause_le {n : Nat} (ρ : PartialAssign n) :
    clauseWidth (canonFalsifiedClause ρ) ≤ assignCard ρ :=
  clauseWidth_le_assignCard_of_falsifiedBy (canonFalsifiedClause_falsifiedBy ρ)

/-- Canonical list of all `≤ 2 ^ k * binomLe n k` canonical clauses of width `≤ k` over `Fin n`,
obtained by mapping `allPartAssignsLe n k` via `canonFalsifiedClause`. -/
def allCanonClausesLe (n k : Nat) : List (Clause n) :=
  (allPartAssignsLe n k).map canonFalsifiedClause

/-- Length bound `(allCanonClausesLe n k).length ≤ 2 ^ k * binomLe n k`. -/
theorem allCanonClausesLe_length_le (n k : Nat) :
    (allCanonClausesLe n k).length ≤ 2 ^ k * binomLe n k := by
  dsimp only [allCanonClausesLe]
  rw [List.length_map]
  exact allPartAssignsLe_length_le n k

/-- Every clause in `allCanonClausesLe n k` has `clauseWidth ≤ k`. -/
theorem clauseWidth_le_of_mem_allCanonClausesLe {n k : Nat} {c : Clause n}
    (hc : c ∈ allCanonClausesLe n k) : clauseWidth c ≤ k := by
  obtain ⟨ρ, hρ, rfl⟩ := List.mem_map.mp hc
  exact Nat.le_trans (clauseWidth_canonFalsifiedClause_le ρ) ((mem_allPartAssignsLe_iff ρ).mp hρ)

/-- For every `ρ : PartialAssign n` with `assignCard ρ ≤ k`, `canonFalsifiedClause ρ ∈ allCanonClausesLe n k`. -/
theorem canonFalsifiedClause_mem_allCanonClausesLe {n k : Nat} {ρ : PartialAssign n}
    (hcard : assignCard ρ ≤ k) : canonFalsifiedClause ρ ∈ allCanonClausesLe n k :=
  List.mem_map.mpr ⟨ρ, (mem_allPartAssignsLe_iff ρ).mpr hcard, rfl⟩

/-- `canonFalsifiedClause (emptyAssign n) = []`. -/
@[simp] theorem canonFalsifiedClause_emptyAssign (n : Nat) :
    canonFalsifiedClause (emptyAssign n) = [] := by
  simp only [canonFalsifiedClause, assignDom_emptyAssign, List.filterMap_nil]

/-- `[]` always belongs to `allCanonClausesLe n k`. -/
theorem nil_mem_allCanonClausesLe (n k : Nat) : ([] : Clause n) ∈ allCanonClausesLe n k := by
  rw [← canonFalsifiedClause_emptyAssign n]
  exact canonFalsifiedClause_mem_allCanonClausesLe (by rw [assignCard_emptyAssign]; exact Nat.zero_le k)

/-- Boolean test checking whether canonical clause `c` (`clauseWidth c ≤ k`) is derivable in
one narrow step from `F` and already-derived clauses `D`:
1. `c` is already in `D`, or
2. `c` weakens an initial clause `A ∈ F` (`A ⊆ c`), or
3. `c` is a width-`≤ k` resolvent on some pivot `x : Fin n` of `cL ∈ F ++ D` and `cR ∈ F ++ D`. -/
def canDeriveCanonStep {n : Nat} (F : CNF n) (D : List (Clause n)) (c : Clause n) : Bool :=
  memBool c D ||
    F.any (fun A => A.all fun lt => memBool lt c) ||
    (List.finRange n).any fun x =>
      let pool := F ++ D
      pool.any fun cL =>
        decide (⟨x, true⟩ ∈ cL) &&
        cL.all (fun lt => decide (lt = ⟨x, true⟩) || memBool lt c) &&
        pool.any fun cR =>
          decide (⟨x, false⟩ ∈ cR) &&
          cR.all (fun lt => decide (lt = ⟨x, false⟩) || memBool lt c)

/-- Single round of canonical width-`k` Resolution saturation (`widthSatStep k F D`). -/
def widthSatStep {n : Nat} (k : Nat) (F : CNF n) (D : List (Clause n)) : List (Clause n) :=
  (allCanonClausesLe n k).filter (canDeriveCanonStep F D)

/-- Iterate `widthSatStep k F` for `r` rounds starting from `[]`. -/
def saturateWidthAt {n : Nat} (k : Nat) (F : CNF n) : Nat → List (Clause n)
  | 0 => []
  | r + 1 => widthSatStep k F (saturateWidthAt k F r)

/-- Canonical width-`k` Resolution saturation `saturateWidth k F`, running for
`(allCanonClausesLe n k).length ≤ 2 ^ k * binomLe n k` rounds. -/
def saturateWidth {n : Nat} (k : Nat) (F : CNF n) : List (Clause n) :=
  saturateWidthAt k F (allCanonClausesLe n k).length

/-- Explicit `O(2^k · binomLe n k)`-round width-`k` saturation decision algorithm
(`widthSaturationAlg k F`). -/
def widthSaturationAlg {n : Nat} (k : Nat) (F : CNF n) : Bool :=
  memBool ([] : Clause n) (saturateWidth k F)

private theorem narrowDerivable_weaken_axiom {n k : Nat} {F : CNF n} {A c : Clause n}
    (hA : A ∈ F) (hsub : ∀ lt ∈ A, lt ∈ c) (hcw : clauseWidth c ≤ k) :
    NarrowDerivableClause F k c := by
  let steps : List (DAGResStep n) := [.axiomClause A, .weaken 0 c]
  refine ⟨steps, List.cons_ne_nil _ _, ?_, rfl⟩
  simp only [steps, narrowStepsValid, dagStepsValid, DAGResStep.isValid, hA, decide_true,
    List.nil_append, DAGResStep.clause, List.getElem?_cons_zero, List.all_cons, List.all_nil,
    isNarrowStep, hcw, Bool.true_and, Bool.and_true]
  exact List.all_eq_true.mpr fun lt hlt => decide_eq_true (hsub lt hlt)

private theorem dagStepsValid_append_sat {n : Nat} {F : CNF n} {s₁ s₂ : List (DAGResStep n)} :
    ∀ {prev : List (Clause n)},
      dagStepsValid F prev (s₁ ++ s₂) =
        (dagStepsValid F prev s₁ && dagStepsValid F (prev ++ s₁.map DAGResStep.clause) s₂) := by
  induction s₁ with
  | nil =>
      intro prev
      simp only [List.nil_append, dagStepsValid, List.map_nil, List.append_nil, Bool.true_and]
  | cons s ss ih =>
      intro prev
      simp only [List.cons_append, dagStepsValid, List.map_cons, ih, List.append_assoc,
        List.singleton_append, Bool.and_assoc]
      rfl

private theorem shiftDAGStep_valid_sat {n : Nat} {F : CNF n} {pref prev : List (Clause n)}
    {s : DAGResStep n} (hv : s.isValid F prev = true) :
    (shiftDAGStep pref.length s).isValid F (pref ++ prev) = true := by
  let p := pref ++ prev
  cases s with
  | axiomClause c => exact hv
  | weaken idx c =>
      dsimp only [DAGResStep.isValid] at hv
      cases hget : prev[idx]? with
      | none => rw [hget] at hv; cases hv
      | some c₀ =>
          rw [hget] at hv
          have hget' : p[pref.length + idx]? = some c₀ := by
            dsimp only [p]
            rw [List.getElem?_append_right (Nat.le_add_right _ _), Nat.add_sub_cancel_left]
            exact hget
          dsimp only [shiftDAGStep, DAGResStep.isValid, p]
          rw [hget']
          exact hv
  | resolve v iL iR c =>
      dsimp only [DAGResStep.isValid] at hv
      cases hL : prev[iL]? with
      | none => rw [hL] at hv; cases hv
      | some cL =>
          cases hR : prev[iR]? with
          | none => rw [hL, hR] at hv; cases hv
          | some cR =>
              rw [hL, hR] at hv
              have hL' : p[pref.length + iL]? = some cL := by
                dsimp only [p]
                rw [List.getElem?_append_right (Nat.le_add_right _ _), Nat.add_sub_cancel_left]
                exact hL
              have hR' : p[pref.length + iR]? = some cR := by
                dsimp only [p]
                rw [List.getElem?_append_right (Nat.le_add_right _ _), Nat.add_sub_cancel_left]
                exact hR
              dsimp only [shiftDAGStep, DAGResStep.isValid, p]
              rw [hL', hR']
              exact hv

private theorem dagStepsValid_shift_sat {n : Nat} {F : CNF n} (pref : List (Clause n))
    (ss : List (DAGResStep n)) :
    ∀ {prev : List (Clause n)}, dagStepsValid F prev ss = true →
      dagStepsValid F (pref ++ prev) (ss.map (shiftDAGStep pref.length)) = true := by
  induction ss with
  | nil => intro _ _; rfl
  | cons s ss ih =>
      intro prev hv
      simp only [dagStepsValid, Bool.and_eq_true] at hv
      simp only [List.map_cons, dagStepsValid, Bool.and_eq_true]
      refine ⟨shiftDAGStep_valid_sat hv.1, ?_⟩
      have h := ih hv.2
      rwa [← List.append_assoc, ← shiftDAGStep_clause] at h

private theorem narrowDerivable_resolve_into {n k : Nat} {F : CNF n} {x : Fin n}
    {cL cR c : Clause n}
    (hdL : NarrowDerivableClause F k cL)
    (hdR : NarrowDerivableClause F k cR)
    (hxL : ⟨x, true⟩ ∈ cL)
    (hxR : ⟨x, false⟩ ∈ cR)
    (hsubL : ∀ lt ∈ cL, lt = ⟨x, true⟩ ∨ lt ∈ c)
    (hsubR : ∀ lt ∈ cR, lt = ⟨x, false⟩ ∨ lt ∈ c)
    (hcw : clauseWidth c ≤ k) :
    NarrowDerivableClause F k c := by
  obtain ⟨sL, hneL, hvL, hlastL⟩ := hdL
  obtain ⟨sR, hneR, hvR, hlastR⟩ := hdR
  simp only [narrowStepsValid, Bool.and_eq_true] at hvL hvR
  let iL := sL.length - 1
  let iR := sL.length + (sR.length - 1)
  let sR_sh := sR.map (shiftDAGStep sL.length)
  let stepRes : DAGResStep n := .resolve x iL iR c
  let steps := sL ++ sR_sh ++ [stepRes]
  have hne : steps ≠ [] :=
    List.append_ne_nil_of_right_ne_nil _ (List.cons_ne_nil _ _)
  refine ⟨steps, hne, ?_, ?_⟩
  · simp only [narrowStepsValid, Bool.and_eq_true]
    refine ⟨?_, ?_⟩
    · rw [dagStepsValid_append_sat, Bool.and_eq_true]
      refine ⟨?_, ?_⟩
      · rw [dagStepsValid_append_sat, Bool.and_eq_true]
        refine ⟨hvL.1, ?_⟩
        rw [List.nil_append]
        have hsh := dagStepsValid_shift_sat (sL.map DAGResStep.clause) sR (prev := []) hvR.1
        rw [List.append_nil, List.length_map] at hsh
        exact hsh
      · dsimp only [dagStepsValid]
        rw [Bool.and_true, List.nil_append]
        let prev := (sL ++ sR_sh).map DAGResStep.clause
        change stepRes.isValid F prev = true
        have hposL : 0 < sL.length := List.length_pos_of_ne_nil hneL
        have hposR : 0 < sR.length := List.length_pos_of_ne_nil hneR
        have hiL_lt : iL < sL.length := Nat.sub_lt hposL Nat.one_pos
        have hiR_sub : sR.length - 1 < sR.length := Nat.sub_lt hposR Nat.one_pos
        have hgetL : prev[iL]? = some cL := by
          dsimp only [prev]
          rw [List.map_append, List.getElem?_append_left (by rw [List.length_map]; exact hiL_lt),
            List.getElem?_map, List.getElem?_eq_getElem hiL_lt, Option.map_some,
            ← List.getLast_eq_getElem hneL, hlastL]
        have hgetR : prev[iR]? = some cR := by
          dsimp only [prev, iR, sR_sh]
          rw [List.map_append,
            List.getElem?_append_right (by rw [List.length_map]; exact Nat.le_add_right _ _),
            List.length_map, Nat.add_sub_cancel_left, List.map_map, List.getElem?_map,
            List.getElem?_eq_getElem hiR_sub, Option.map_some, Function.comp_apply,
            shiftDAGStep_clause, ← List.getLast_eq_getElem hneR, hlastR]
        dsimp only [stepRes, DAGResStep.isValid]
        rw [hgetL, hgetR]
        simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, Bool.or_eq_true]
        exact ⟨⟨⟨hxL, hxR⟩, hsubL⟩, hsubR⟩
    · rw [List.all_append, List.all_append, Bool.and_eq_true, Bool.and_eq_true]
      refine ⟨⟨hvL.2, ?_⟩, ?_⟩
      · rw [List.all_map]
        refine List.all_eq_true.mpr fun s hs => ?_
        rw [Function.comp_apply, shiftDAGStep_isNarrowStep]
        exact List.all_eq_true.mp hvR.2 s hs
      · simp only [List.all_cons, List.all_nil, Bool.and_true, stepRes,
          isNarrowStep, decide_eq_true_eq]
        exact hcw
  · dsimp only [steps]
    rw [List.getLast_append_of_ne_nil _ (List.cons_ne_nil _ _)]
    rfl

private theorem narrowDerivable_of_mem_pool {n k : Nat} {F : CNF n} {D : List (Clause n)}
    (hD : ∀ d ∈ D, NarrowDerivableClause F k d) {c : Clause n} (hc : c ∈ F ++ D) :
    NarrowDerivableClause F k c := by
  rcases List.mem_append.mp hc with hcF | hcD
  · refine ⟨[.axiomClause c], List.cons_ne_nil _ _, ?_, rfl⟩
    simp only [narrowStepsValid, dagStepsValid, DAGResStep.isValid, hcF, decide_true,
      List.all_cons, List.all_nil, isNarrowStep, Bool.and_self]
  · exact hD c hcD

/-- Soundness of `saturateWidthAt`: every clause accumulated in `saturateWidthAt k F r` is
narrow width-`≤ k` derivable (`NarrowDerivableClause F k c`). -/
theorem mem_saturateWidthAt_narrowDerivable {n k : Nat} (F : CNF n) :
    ∀ (r : Nat) {c : Clause n}, c ∈ saturateWidthAt k F r → NarrowDerivableClause F k c
  | 0, _, hc => nomatch hc
  | r + 1, c, hc => by
      dsimp only [saturateWidthAt, widthSatStep] at hc
      obtain ⟨hc_canon, hstep⟩ := List.mem_filter.mp hc
      have hcw : clauseWidth c ≤ k := clauseWidth_le_of_mem_allCanonClausesLe hc_canon
      have ih : ∀ d ∈ saturateWidthAt k F r, NarrowDerivableClause F k d :=
        fun d hd => mem_saturateWidthAt_narrowDerivable F r hd
      dsimp only [canDeriveCanonStep] at hstep
      rcases (Bool.or_eq_true _ _).mp hstep with h12 | hres
      · rcases (Bool.or_eq_true _ _).mp h12 with hmemD | hax
        · exact ih c (memBool_true_iff_local.mp hmemD)
        · obtain ⟨A, hAF, hAsub⟩ := List.any_eq_true.mp hax
          refine narrowDerivable_weaken_axiom hAF (fun lt hlt => ?_) hcw
          exact memBool_true_iff_local.mp (List.all_eq_true.mp hAsub lt hlt)
      · obtain ⟨x, _, hpoolL⟩ := List.any_eq_true.mp hres
        obtain ⟨cL, hcL_in, hL_rest⟩ := List.any_eq_true.mp hpoolL
        obtain ⟨hL12, hpoolR⟩ := (Bool.and_eq_true _ _).mp hL_rest
        obtain ⟨hxL_dec, hsubL_all⟩ := (Bool.and_eq_true _ _).mp hL12
        obtain ⟨cR, hcR_in, hR_rest⟩ := List.any_eq_true.mp hpoolR
        obtain ⟨hxR_dec, hsubR_all⟩ := (Bool.and_eq_true _ _).mp hR_rest
        refine narrowDerivable_resolve_into
          (narrowDerivable_of_mem_pool ih hcL_in)
          (narrowDerivable_of_mem_pool ih hcR_in)
          (of_decide_eq_true hxL_dec)
          (of_decide_eq_true hxR_dec)
          (fun lt hlt => ?_) (fun lt hlt => ?_) hcw
        · rcases (Bool.or_eq_true _ _).mp (List.all_eq_true.mp hsubL_all lt hlt) with heq | hin
          · exact Or.inl (of_decide_eq_true heq)
          · exact Or.inr (memBool_true_iff_local.mp hin)
        · rcases (Bool.or_eq_true _ _).mp (List.all_eq_true.mp hsubR_all lt hlt) with heq | hin
          · exact Or.inl (of_decide_eq_true heq)
          · exact Or.inr (memBool_true_iff_local.mp hin)

private theorem canDeriveCanonStep_mono {n : Nat} (F : CNF n) {D₁ D₂ : List (Clause n)}
    (hsub : ∀ d ∈ D₁, d ∈ D₂) (c : Clause n)
    (h1 : canDeriveCanonStep F D₁ c = true) : canDeriveCanonStep F D₂ c = true := by
  dsimp only [canDeriveCanonStep] at h1 ⊢
  rcases (Bool.or_eq_true _ _).mp h1 with h12 | hres
  · rcases (Bool.or_eq_true _ _).mp h12 with hmem | hax
    · exact (Bool.or_eq_true _ _).mpr (Or.inl ((Bool.or_eq_true _ _).mpr
        (Or.inl (memBool_true_iff_local.mpr (hsub c (memBool_true_iff_local.mp hmem))))))
    · exact (Bool.or_eq_true _ _).mpr (Or.inl ((Bool.or_eq_true _ _).mpr (Or.inr hax)))
  · refine (Bool.or_eq_true _ _).mpr (Or.inr ?_)
    obtain ⟨x, hx, hL⟩ := List.any_eq_true.mp hres
    obtain ⟨cL, hcL1, hL_body⟩ := List.any_eq_true.mp hL
    obtain ⟨hL_left, hR⟩ := (Bool.and_eq_true _ _).mp hL_body
    obtain ⟨cR, hcR1, hR_body⟩ := List.any_eq_true.mp hR
    have hpool_sub : ∀ d ∈ F ++ D₁, d ∈ F ++ D₂ := fun d hd =>
      (List.mem_append.mp hd).elim (List.mem_append_left _)
        (fun hd1 => List.mem_append_right _ (hsub d hd1))
    refine List.any_eq_true.mpr ⟨x, hx, List.any_eq_true.mpr ⟨cL, hpool_sub cL hcL1, ?_⟩⟩
    exact (Bool.and_eq_true _ _).mpr
      ⟨hL_left, List.any_eq_true.mpr ⟨cR, hpool_sub cR hcR1, hR_body⟩⟩

private theorem canDeriveCanonStep_congr {n : Nat} (F : CNF n) {D₁ D₂ : List (Clause n)}
    (heq : ∀ d : Clause n, d ∈ D₁ ↔ d ∈ D₂) (c : Clause n) :
    canDeriveCanonStep F D₁ c = canDeriveCanonStep F D₂ c := by
  cases h1 : canDeriveCanonStep F D₁ c with
  | true =>
      exact (canDeriveCanonStep_mono F (fun d hd => (heq d).mp hd) c h1).symm
  | false =>
      cases h2 : canDeriveCanonStep F D₂ c with
      | false => rfl
      | true =>
          have := canDeriveCanonStep_mono F (fun d hd => (heq d).mpr hd) c h2
          rw [h1] at this; cases this

private theorem saturateWidthAt_subset_succ {n k : Nat} (F : CNF n) :
    ∀ (r : Nat) {c : Clause n}, c ∈ saturateWidthAt k F r → c ∈ saturateWidthAt k F (r + 1)
  | 0, _, hc => nomatch hc
  | r + 1, c, hc => by
      have hc_canon : c ∈ allCanonClausesLe n k :=
        (List.mem_filter.mp hc).1
      dsimp only [saturateWidthAt, widthSatStep]
      refine List.mem_filter.mpr ⟨hc_canon, ?_⟩
      dsimp only [canDeriveCanonStep]
      exact (Bool.or_eq_true _ _).mpr (Or.inl ((Bool.or_eq_true _ _).mpr
        (Or.inl (memBool_true_iff_local.mpr hc))))

private theorem filter_len_le_of_imp_sat {α : Type} :
    ∀ (xs : List α) {p q : α → Bool},
      (∀ x ∈ xs, p x = true → q x = true) →
      (xs.filter p).length ≤ (xs.filter q).length
  | [], _, _, _ => Nat.le_refl 0
  | y :: ys, p, q, himp => by
      have hy := himp y List.mem_cons_self
      have hrest := filter_len_le_of_imp_sat ys fun z hz => himp z (List.mem_cons_of_mem y hz)
      cases hpy : p y with
      | false =>
          rw [List.filter_cons_of_neg (by simp [hpy])]
          cases hqy : q y with
          | false => rw [List.filter_cons_of_neg (by simp [hqy])]; exact hrest
          | true =>
              rw [List.filter_cons_of_pos hqy, List.length_cons]
              exact Nat.le_succ_of_le hrest
      | true =>
          have hqy := hy hpy
          rw [List.filter_cons_of_pos hpy, List.filter_cons_of_pos hqy,
            List.length_cons, List.length_cons]
          exact Nat.succ_le_succ hrest

private theorem filter_len_lt_of_witness_sat {α : Type} :
    ∀ (xs : List α) {p q : α → Bool},
      (∀ x ∈ xs, p x = true → q x = true) →
      (∃ x₀ ∈ xs, p x₀ = false ∧ q x₀ = true) →
      (xs.filter p).length + 1 ≤ (xs.filter q).length
  | [], _, _, _, ⟨_, hx, _⟩ => nomatch hx
  | x :: xs, p, q, himp, ⟨x₀, hx₀, hp₀, hq₀⟩ => by
      have himp_xs : ∀ y ∈ xs, p y = true → q y = true :=
        fun y hy => himp y (List.mem_cons_of_mem x hy)
      rcases List.mem_cons.mp hx₀ with rfl | hmem_xs
      · rw [List.filter_cons_of_neg (by simp [hp₀]), List.filter_cons_of_pos hq₀,
          List.length_cons]
        exact Nat.succ_le_succ (filter_len_le_of_imp_sat xs himp_xs)
      · have ih := filter_len_lt_of_witness_sat xs himp_xs ⟨x₀, hmem_xs, hp₀, hq₀⟩
        cases hpx : p x with
        | false =>
            rw [List.filter_cons_of_neg (by simp [hpx])]
            cases hqx : q x with
            | false => rw [List.filter_cons_of_neg (by simp [hqx])]; exact ih
            | true =>
                rw [List.filter_cons_of_pos hqx, List.length_cons]
                exact Nat.le_succ_of_le ih
        | true =>
            have hqx := himp x List.mem_cons_self hpx
            rw [List.filter_cons_of_pos hpx, List.filter_cons_of_pos hqx,
              List.length_cons, List.length_cons]
            exact Nat.succ_le_succ ih

private def satStabilizedAt {n : Nat} (k : Nat) (F : CNF n) (t : Nat) : Bool :=
  (saturateWidthAt k F (t + 1)).all fun c => memBool c (saturateWidthAt k F t)

private theorem satStabilizedAt_iff {n : Nat} (k : Nat) (F : CNF n) (t : Nat) :
    satStabilizedAt k F t = true ↔
      ∀ c : Clause n, c ∈ saturateWidthAt k F (t + 1) ↔ c ∈ saturateWidthAt k F t := by
  simp only [satStabilizedAt, List.all_eq_true, memBool_true_iff_local]
  exact ⟨fun h c => ⟨h c, fun hc => saturateWidthAt_subset_succ F t hc⟩, fun h c hc => (h c).mp hc⟩

private theorem saturateWidthAt_step_of_stab {n k : Nat} (F : CNF n) (t : Nat)
    (hstab : ∀ c : Clause n, c ∈ saturateWidthAt k F (t + 1) ↔ c ∈ saturateWidthAt k F t) :
    ∀ (d : Nat) (c : Clause n),
      c ∈ saturateWidthAt k F (t + d + 1) ↔ c ∈ saturateWidthAt k F (t + d) := by
  intro d
  induction d with
  | zero => exact hstab
  | succ d ih =>
      intro c
      change c ∈ widthSatStep k F (saturateWidthAt k F (t + d + 1)) ↔
        c ∈ widthSatStep k F (saturateWidthAt k F (t + d))
      dsimp only [widthSatStep]
      rw [List.mem_filter, List.mem_filter, canDeriveCanonStep_congr F ih c]

private theorem saturateWidthAt_eq_of_stab {n k : Nat} (F : CNF n) (t : Nat)
    (hstab : ∀ c : Clause n, c ∈ saturateWidthAt k F (t + 1) ↔ c ∈ saturateWidthAt k F t) :
    ∀ (d : Nat) (c : Clause n),
      c ∈ saturateWidthAt k F (t + d) ↔ c ∈ saturateWidthAt k F t := by
  intro d
  induction d with
  | zero => intro _; exact Iff.rfl
  | succ d ih =>
      intro c
      rw [← Nat.add_assoc, saturateWidthAt_step_of_stab F t hstab d c, ih c]

/-- Fixed-point closure of `saturateWidth k F`: applying one additional `widthSatStep k F`
adds no new clauses (`c ∈ widthSatStep k F (saturateWidth k F) ↔ c ∈ saturateWidth k F`). -/
theorem saturateWidth_fixpoint {n k : Nat} (F : CNF n) (c : Clause n) :
    c ∈ widthSatStep k F (saturateWidth k F) ↔ c ∈ saturateWidth k F := by
  let R := (allCanonClausesLe n k).length
  have hex : ∃ t ≤ R, satStabilizedAt k F t = true := by
    cases hfind : (List.range (R + 1)).find? (satStabilizedAt k F) with
    | some t =>
        exact ⟨t, Nat.le_of_lt_succ (List.mem_range.mp (List.mem_of_find?_eq_some hfind)),
          List.find?_some hfind⟩
    | none =>
        exfalso
        have hnone : ∀ t ≤ R, satStabilizedAt k F t = false := fun t ht =>
          Bool.eq_false_iff.mpr
            (List.find?_eq_none.mp hfind t (List.mem_range.mpr (Nat.lt_succ_of_le ht)))
        -- Note `(saturateWidthAt k F m).length` grows by `≥ 1` at each `0 ≤ m ≤ R`
        have hgrow : ∀ m : Nat, m ≤ R + 1 → m ≤ (saturateWidthAt k F m).length := by
          intro m hm
          induction m with
          | zero => exact Nat.zero_le _
          | succ m ih =>
              have hm_le : m ≤ R := Nat.le_of_succ_le_succ hm
              have ihm := ih (Nat.le_of_lt hm)
              have hfalse := hnone m hm_le
              unfold satStabilizedAt at hfalse
              obtain ⟨c₀, hc₀_next, hc₀_not⟩ := List.all_eq_false.mp hfalse
              simp only [Bool.not_eq_true] at hc₀_not
              cases m with
              | zero =>
                  have hpos := List.length_pos_of_mem hc₀_next
                  omega
              | succ m' =>
                  have hc₀_canon : c₀ ∈ allCanonClausesLe n k := (List.mem_filter.mp hc₀_next).1
                  have hc₀_q : canDeriveCanonStep F (saturateWidthAt k F (m' + 1)) c₀ = true :=
                    (List.mem_filter.mp hc₀_next).2
                  have hc₀_p : canDeriveCanonStep F (saturateWidthAt k F m') c₀ = false := by
                    cases hp : canDeriveCanonStep F (saturateWidthAt k F m') c₀ with
                    | false => rfl
                    | true =>
                        have hmem_prev : c₀ ∈ saturateWidthAt k F (m' + 1) :=
                          List.mem_filter.mpr ⟨hc₀_canon, hp⟩
                        rw [memBool_true_iff_local.mpr hmem_prev] at hc₀_not
                        cases hc₀_not
                  have himp : ∀ x ∈ allCanonClausesLe n k,
                      canDeriveCanonStep F (saturateWidthAt k F m') x = true →
                      canDeriveCanonStep F (saturateWidthAt k F (m' + 1)) x = true :=
                    fun x _ hx => canDeriveCanonStep_mono F
                      (fun d hd => saturateWidthAt_subset_succ F m' hd) x hx
                  have hstep := filter_len_lt_of_witness_sat (allCanonClausesLe n k) himp
                    ⟨c₀, hc₀_canon, hc₀_p, hc₀_q⟩
                  change m' + 1 + 1 ≤ (widthSatStep k F (saturateWidthAt k F (m' + 1))).length
                  dsimp only [widthSatStep]
                  change m' + 1 ≤ (widthSatStep k F (saturateWidthAt k F m')).length at ihm
                  dsimp only [widthSatStep] at ihm
                  omega
        have hbig := hgrow (R + 1) (Nat.le_refl _)
        have hcap : (saturateWidthAt k F (R + 1)).length ≤ R :=
          List.length_filter_le _ _
        omega
  obtain ⟨t, htR, hst_bool⟩ := hex
  have hstab := (satStabilizedAt_iff k F t).mp hst_bool
  have h1 := saturateWidthAt_eq_of_stab F t hstab (R - t) c
  have h2 := saturateWidthAt_eq_of_stab F t hstab (R + 1 - t) c
  have heq1 : t + (R - t) = R := Nat.add_sub_of_le htR
  have heq2 : t + (R + 1 - t) = R + 1 := by omega
  rw [heq1] at h1
  rw [heq2] at h2
  change c ∈ saturateWidthAt k F (R + 1) ↔ c ∈ saturateWidthAt k F R
  exact h2.trans h1.symm

/-- Completeness of `saturateWidth k F`: whenever `[] ∉ saturateWidth k F`, the non-falsifying
partial assignments of cardinality `≤ k + 1` form a valid `KConsistencyFamily F (k + 1)`. -/
def saturateWidthKConsistency {n k : Nat} (F : CNF n)
    (hnil : ([] : Clause n) ∉ saturateWidth k F) : KConsistencyFamily F (k + 1) :=
  let D_fix := saturateWidth k F
  { mem := fun ρ =>
      assignCard ρ ≤ k + 1 ∧ LocallyConsistent F ρ ∧ ∀ c ∈ D_fix, c.falsifiedBy ρ = false
    witness := emptyAssign n
    witness_mem := by
      refine ⟨by rw [assignCard_emptyAssign]; exact Nat.zero_le _, ?_, ?_⟩
      · rw [locallyConsistent_emptyAssign_iff]
        intro hnilF
        apply hnil
        rw [← saturateWidth_fixpoint F []]
        refine List.mem_filter.mpr ⟨nil_mem_allCanonClausesLe n k, ?_⟩
        dsimp only [canDeriveCanonStep]
        refine (Bool.or_eq_true _ _).mpr (Or.inl ((Bool.or_eq_true _ _).mpr (Or.inr ?_)))
        exact List.any_eq_true.mpr ⟨[], hnilF, rfl⟩
      · intro c hc
        cases hf : c.falsifiedBy (emptyAssign n) with
        | false => rfl
        | true =>
            have heq := (Clause.falsifiedBy_emptyAssign_iff c).mp hf
            subst heq
            exact False.elim (hnil hc)
    card_le := fun h => h.1
    locally_consistent := fun h => h.2.1
    downward_closed := by
      rintro ρ' ρ ⟨hcard, hlc, hno⟩ hsub
      refine ⟨Nat.le_trans (assignCard_mono_of_subAssign hsub) hcard,
        locallyConsistent_of_subAssign hsub hlc, fun c hc => ?_⟩
      cases hf' : c.falsifiedBy ρ' with
      | false => rfl
      | true =>
          have hf := Clause.falsifiedBy_of_sub hsub hf'
          rw [hno c hc] at hf; cases hf
    forth := by
      rintro ρ x ⟨hcard_le, hlc, hno⟩ hcard_lt
      have hk : assignCard ρ ≤ k := Nat.le_of_succ_le_succ hcard_lt
      cases hrx : ρ x with
      | some b =>
          refine ⟨b, ?_⟩
          rw [assignSet_eq_self_of_some hrx]
          exact ⟨hcard_le, hlc, hno⟩
      | none =>
          have hpool_no : ∀ d ∈ F ++ D_fix, d.falsifiedBy ρ = false := by
            intro d hd
            rcases List.mem_append.mp hd with hdF | hdD
            · exact (locallyConsistent_iff F ρ).mp hlc d hdF
            · exact hno d hdD
          by_cases hF_ok : LocallyConsistent F (assignSet ρ x false) ∧
              ∀ c ∈ D_fix, c.falsifiedBy (assignSet ρ x false) = false
          · exact ⟨false, Nat.le_trans (assignCard_assignSet_le ρ x false) hcard_lt,
              hF_ok.1, hF_ok.2⟩
          · refine ⟨true, Nat.le_trans (assignCard_assignSet_le ρ x true) hcard_lt, ?_⟩
            by_cases hT_ok : LocallyConsistent F (assignSet ρ x true) ∧
                ∀ c ∈ D_fix, c.falsifiedBy (assignSet ρ x true) = false
            · exact hT_ok
            · exfalso
              have hex_f : ∀ (b : Bool),
                  ¬ (LocallyConsistent F (assignSet ρ x b) ∧
                      ∀ c ∈ D_fix, c.falsifiedBy (assignSet ρ x b) = false) →
                  ∃ d ∈ F ++ D_fix, d.falsifiedBy (assignSet ρ x b) = true := by
                intro b hnot
                cases hlc_b : CNF.hasFalsifiedClause (assignSet ρ x b) F with
                | true =>
                    obtain ⟨d, hdF, hdf⟩ := List.any_eq_true.mp hlc_b
                    exact ⟨d, List.mem_append_left _ hdF, hdf⟩
                | false =>
                    cases hall_b : D_fix.any (fun c => c.falsifiedBy (assignSet ρ x b)) with
                    | true =>
                        obtain ⟨d, hdD, hdf⟩ := List.any_eq_true.mp hall_b
                        exact ⟨d, List.mem_append_right _ hdD, hdf⟩
                    | false =>
                        exfalso
                        apply hnot
                        refine ⟨hlc_b, fun c hc => ?_⟩
                        cases hfc : c.falsifiedBy (assignSet ρ x b) with
                        | false => rfl
                        | true =>
                            have ht := List.any_eq_true.mpr ⟨c, hc, hfc⟩
                            rw [hall_b] at ht; cases ht
              obtain ⟨cL, hcL_in, hfL⟩ := hex_f false hF_ok
              obtain ⟨cR, hcR_in, hfR⟩ := hex_f true hT_ok
              have hx_cL : ⟨x, true⟩ ∈ cL := by
                by_cases hm : (⟨x, true⟩ : Lit n) ∈ cL
                · exact hm
                · exfalso
                  have hf_ρ : cL.falsifiedBy ρ = true := by
                    rw [Clause.falsifiedBy_iff] at hfL ⊢
                    intro lt hlt
                    have h1 := hfL lt hlt
                    by_cases hvx : lt.var = x
                    · exfalso
                      cases lt with
                      | mk lv ls =>
                          dsimp only at hvx h1; subst hvx
                          rw [assignSet_self] at h1
                          cases ls
                          · cases h1
                          · exact hm hlt
                    · rwa [assignSet_ne ρ hvx] at h1
                  rw [hpool_no cL hcL_in] at hf_ρ; cases hf_ρ
              have hx_cR : ⟨x, false⟩ ∈ cR := by
                by_cases hm : (⟨x, false⟩ : Lit n) ∈ cR
                · exact hm
                · exfalso
                  have hf_ρ : cR.falsifiedBy ρ = true := by
                    rw [Clause.falsifiedBy_iff] at hfR ⊢
                    intro lt hlt
                    have h1 := hfR lt hlt
                    by_cases hvx : lt.var = x
                    · exfalso
                      cases lt with
                      | mk lv ls =>
                          dsimp only at hvx h1; subst hvx
                          rw [assignSet_self] at h1
                          cases ls
                          · exact hm hlt
                          · cases h1
                    · rwa [assignSet_ne ρ hvx] at h1
                  rw [hpool_no cR hcR_in] at hf_ρ; cases hf_ρ
              let C_ρ := canonFalsifiedClause ρ
              have hC_canon : C_ρ ∈ allCanonClausesLe n k :=
                canonFalsifiedClause_mem_allCanonClausesLe hk
              have hC_step : canDeriveCanonStep F D_fix C_ρ = true := by
                dsimp only [canDeriveCanonStep]
                refine (Bool.or_eq_true _ _).mpr (Or.inr ?_)
                refine List.any_eq_true.mpr ⟨x, List.mem_finRange x, ?_⟩
                refine List.any_eq_true.mpr ⟨cL, hcL_in, (Bool.and_eq_true _ _).mpr ⟨?_, ?_⟩⟩
                · refine (Bool.and_eq_true _ _).mpr ⟨decide_eq_true hx_cL, List.all_eq_true.mpr ?_⟩
                  intro lt hlt
                  by_cases heq : lt = ⟨x, true⟩
                  · exact (Bool.or_eq_true _ _).mpr (Or.inl (decide_eq_true heq))
                  · refine (Bool.or_eq_true _ _).mpr (Or.inr (memBool_true_iff_local.mpr ?_))
                    rw [mem_canonFalsifiedClause_iff]
                    have h1 := (Clause.falsifiedBy_iff _ cL).mp hfL lt hlt
                    by_cases hvx : lt.var = x
                    · exfalso
                      cases lt with
                      | mk lv ls =>
                          dsimp only at hvx h1; subst hvx
                          rw [assignSet_self] at h1
                          cases ls
                          · cases h1
                          · exact heq rfl
                    · rwa [assignSet_ne ρ hvx] at h1
                · refine List.any_eq_true.mpr ⟨cR, hcR_in, (Bool.and_eq_true _ _).mpr
                    ⟨decide_eq_true hx_cR, List.all_eq_true.mpr ?_⟩⟩
                  intro lt hlt
                  by_cases heq : lt = ⟨x, false⟩
                  · exact (Bool.or_eq_true _ _).mpr (Or.inl (decide_eq_true heq))
                  · refine (Bool.or_eq_true _ _).mpr (Or.inr (memBool_true_iff_local.mpr ?_))
                    rw [mem_canonFalsifiedClause_iff]
                    have h1 := (Clause.falsifiedBy_iff _ cR).mp hfR lt hlt
                    by_cases hvx : lt.var = x
                    · exfalso
                      cases lt with
                      | mk lv ls =>
                          dsimp only at hvx h1; subst hvx
                          rw [assignSet_self] at h1
                          cases ls
                          · exact heq rfl
                          · cases h1
                    · rwa [assignSet_ne ρ hvx] at h1
              have hC_in : C_ρ ∈ D_fix :=
                (saturateWidth_fixpoint F C_ρ).mp (List.mem_filter.mpr ⟨hC_canon, hC_step⟩)
              have hfC := canonFalsifiedClause_falsifiedBy ρ
              rw [hno C_ρ hC_in] at hfC; cases hfC }

/-- **Exact Correctness of Canonical Width Saturation (`widthSaturationAlg_iff_hasNarrowWidthRefutation`):**
`widthSaturationAlg k F = true` iff `HasNarrowWidthRefutation F k` (decided in at most
`(allCanonClausesLe n k).length ≤ 2 ^ k * binomLe n k` saturation rounds). -/
theorem widthSaturationAlg_iff_hasNarrowWidthRefutation {n : Nat} (k : Nat) (F : CNF n) :
    (widthSaturationAlg k F = true ↔ HasNarrowWidthRefutation F k) ∧
    (allCanonClausesLe n k).length ≤ 2 ^ k * binomLe n k := by
  refine ⟨?_, allCanonClausesLe_length_le n k⟩
  dsimp only [widthSaturationAlg]
  rw [memBool_true_iff_local]
  constructor
  · intro hmem
    obtain ⟨steps, hne, hv, hlast⟩ := mem_saturateWidthAt_narrowDerivable F _ hmem
    simp only [narrowStepsValid, Bool.and_eq_true] at hv
    let π : DAGResProof F :=
      { steps := steps
        valid := hv.1
        nonempty := hne
        last_nil := hlast }
    exact ⟨⟨π, (narrowWidth_le_iff_all_isNarrowStep π).mpr hv.2⟩⟩
  · intro href
    by_cases hmem : ([] : Clause n) ∈ saturateWidth k F
    · exact hmem
    · exfalso
      exact kConsistencyFamily_blocks_narrow_refutation (saturateWidthKConsistency F hmem) href

/-! ## Section 2: Berkholz Fixed-Width `P`-Completeness (`Horn-SAT` & `MonotoneCircuitEval`) -/

/-- Test whether clause `c` is a propositional Horn clause (at most `1` positive literal). -/
def IsHornClause {n : Nat} (c : Clause n) : Bool :=
  decide ((c.filter Lit.sign).length ≤ 1)

/-- Test whether every clause in `F : CNF n` is a Horn clause. -/
def IsHornCNF {n : Nat} (F : CNF n) : Bool :=
  F.all IsHornClause

private theorem extend_forcedTrue_in_family {n k : Nat} {F : CNF n}
    (H : KConsistencyFamily F (k + 1))
    (hforced : Fin n → Prop)
    (hforced_spec : ∀ u : Fin n, hforced u → ¬ H.mem (assignSet (emptyAssign n) u false)) :
    ∀ (us : List (Fin n)), us.Nodup →
      ∀ {ρ₀ : PartialAssign n},
        H.mem ρ₀ →
        (∀ u ∈ us, ρ₀ u = none) →
        (∀ u ∈ us, hforced u) →
        assignCard ρ₀ + us.length ≤ k + 1 →
        ∃ ρ_end : PartialAssign n,
          H.mem ρ_end ∧ SubAssign ρ₀ ρ_end ∧ ∀ u ∈ us, ρ_end u = some true
  | [], _, ρ₀, hρ₀, _, _, _ =>
      ⟨ρ₀, hρ₀, SubAssign.refl ρ₀, fun _ h => nomatch h⟩
  | u :: rest, hnd, ρ₀, hρ₀, hnone, hf_all, hbudget => by
      obtain ⟨hu_nin, hrest_nd⟩ := List.nodup_cons.mp hnd
      have hu_none : ρ₀ u = none := hnone u List.mem_cons_self
      have hcard_lt : assignCard ρ₀ + 1 ≤ k + 1 := by
        simp only [List.length_cons] at hbudget; omega
      obtain ⟨b, hb_mem⟩ := H.forth u hρ₀ hcard_lt
      cases b with
      | false =>
          exfalso
          have hsub_single : SubAssign (assignSet (emptyAssign n) u false) (assignSet ρ₀ u false) := by
            intro w bw hw
            by_cases hwu : w = u
            · subst hwu
              rw [assignSet_self] at hw ⊢
              exact hw
            · rw [assignSet_ne _ hwu, emptyAssign] at hw
              cases hw
          exact hforced_spec u (hf_all u List.mem_cons_self) (H.downward_closed hb_mem hsub_single)
      | true =>
          let ρ₁ := assignSet ρ₀ u true
          have hsub₁ : SubAssign ρ₀ ρ₁ := subAssign_assignSet_of_none hu_none true
          have hcard₁ : assignCard ρ₁ = assignCard ρ₀ + 1 :=
            assignCard_assignSet_of_none hu_none true
          have hnone₁ : ∀ w ∈ rest, ρ₁ w = none := by
            intro w hw
            have hne : w ≠ u := fun heq => hu_nin (heq ▸ hw)
            dsimp only [ρ₁]
            rw [assignSet_ne ρ₀ hne]
            exact hnone w (List.mem_cons_of_mem u hw)
          have hbudget₁ : assignCard ρ₁ + rest.length ≤ k + 1 := by
            simp only [List.length_cons] at hbudget; omega
          obtain ⟨ρ_end, hmem_end, hsub_end, hall_end⟩ :=
            extend_forcedTrue_in_family H hforced hforced_spec rest hrest_nd hb_mem
              hnone₁ (fun w hw => hf_all w (List.mem_cons_of_mem u hw)) hbudget₁
          refine ⟨ρ_end, hmem_end, hsub₁.trans hsub_end, fun w hw => ?_⟩
          rcases List.mem_cons.mp hw with rfl | hrest
          · exact hsub_end w true (assignSet_self ρ₀ w true)
          · exact hall_end w hrest

/-- **Horn-CNF Width Completeness via Atserias–Dalmau Pebble Duality (`hornCNF_unsat_iff_narrowWidth`):**
For every Horn CNF `F : CNF n` (`IsHornCNF F = true`) whose clauses each touch at most `k + 1`
distinct variables (`∀ c ∈ F, clauseVarWidth c ≤ k + 1`), `F` is unsatisfiable iff
`HasNarrowWidthRefutation F k`! -/
theorem hornCNF_unsat_iff_narrowWidth {n k : Nat} {F : CNF n}
    (hHorn : IsHornCNF F = true)
    (hVarW : ∀ c ∈ F, clauseVarWidth c ≤ k + 1) :
    F.Unsatisfiable ↔ HasNarrowWidthRefutation F k := by
  constructor
  · intro hunsat
    by_cases href : HasNarrowWidthRefutation F k
    · exact href
    · exfalso
      let R := (allPartAssignsLe n (k + 1)).length
      have hsurv : SpoilerWinsInRounds F (k + 1) R = false := by
        cases hw : SpoilerWinsInRounds F (k + 1) R with
        | false => rfl
        | true =>
            exact False.elim (href ((atserias_dalmau_width_duality F k).1.mpr ⟨R, hw⟩))
      let H := maximalKConsistencyFamily F hsurv
      let a : Assignment n := fun v =>
        spoilerWinPos F (k + 1) R (assignSet (emptyAssign n) v false)
      have ha_true_iff : ∀ v : Fin n,
          a v = true ↔ ¬ H.mem (assignSet (emptyAssign n) v false) := by
        intro v
        dsimp only [a, H, maximalKConsistencyFamily, maximalDuplicatorStrategy,
          DuplicatorWinningStrategy.toKConsistencyFamily]
        have hcard1 : assignCard (assignSet (emptyAssign n) v false) ≤ k + 1 := by
          have h := assignCard_assignSet_le (emptyAssign n) v false
          rw [assignCard_emptyAssign] at h
          omega
        cases hw : spoilerWinPos F (k + 1) R (assignSet (emptyAssign n) v false) with
        | true =>
            exact Iff.intro
              (fun _ hmem => by cases hmem.2)
              (fun _ => rfl)
        | false =>
            exact Iff.intro
              (fun h => by cases h)
              (fun hnot => False.elim (hnot ⟨hcard1, rfl⟩))
      -- Show `F.eval a = true`, contradicting `hunsat a`
      have hsat : F.eval a = true := by
        rw [CNF.eval_eq_true_iff]
        intro c hc
        cases hce : c.eval a with
        | true => rfl
        | false =>
            exfalso
            have hall_false : ∀ lt ∈ c, lt.eval a = false := by
              intro lt hlt
              cases hlt_e : lt.eval a with
              | false => rfl
              | true =>
                  have ht := (Clause.eval_eq_true_iff c a).mpr ⟨lt, hlt, hlt_e⟩
                  rw [hce] at ht; cases ht
            have hc_horn : (c.filter Lit.sign).length ≤ 1 :=
              of_decide_eq_true (List.all_eq_true.mp hHorn c hc)
            let negVars := dedupLits ((c.filter fun lt => !lt.sign).map Lit.var)
            have hneg_nd : negVars.Nodup := nodup_dedupLits _
            have hneg_true : ∀ u ∈ negVars, a u = true := by
              intro u hu
              obtain ⟨lt, hlt_f, rfl⟩ := List.mem_map.mp (mem_dedupLits.mp hu)
              obtain ⟨hlt_c, hlt_s⟩ := List.mem_filter.mp hlt_f
              have hev := hall_false lt hlt_c
              dsimp only [Lit.eval] at hev
              cases hs : lt.sign with
              | false =>
                  rw [hs] at hev
                  cases hav : a lt.var with
                  | true => rfl
                  | false => rw [hav] at hev; cases hev
              | true => rw [hs] at hlt_s; cases hlt_s
            have hneg_in_vars : ∀ u ∈ negVars, u ∈ clauseVars c := by
              intro u hu
              obtain ⟨lt, hlt_f, rfl⟩ := List.mem_map.mp (mem_dedupLits.mp hu)
              exact var_mem_clauseVars_of_mem (List.mem_filter.mp hlt_f).1
            cases hpos_list : c.filter Lit.sign with
            | nil =>
                have hlen : negVars.length ≤ k + 1 :=
                  Nat.le_trans
                    (nodup_length_le_of_subset negVars (clauseVars c) hneg_nd hneg_in_vars)
                    (hVarW c hc)
                obtain ⟨ρ_end, hmem_end, _, hall_end⟩ :=
                  extend_forcedTrue_in_family H (fun u => a u = true)
                    (fun u hu => (ha_true_iff u).mp hu)
                    negVars hneg_nd H.emptyAssign_mem
                    (fun _ _ => rfl) hneg_true
                    (by rw [assignCard_emptyAssign, Nat.zero_add]; exact hlen)
                have hfc : c.falsifiedBy ρ_end = true := by
                  rw [Clause.falsifiedBy_iff]
                  intro lt hlt
                  cases hs : lt.sign with
                  | false =>
                      have hu_in : lt.var ∈ negVars :=
                        mem_dedupLits.mpr (List.mem_map.mpr
                          ⟨lt, List.mem_filter.mpr ⟨hlt, by simp [hs]⟩, rfl⟩)
                      simp only [Bool.not_false]
                      exact hall_end lt.var hu_in
                  | true =>
                      have hmem_pos : lt ∈ c.filter Lit.sign := List.mem_filter.mpr ⟨hlt, hs⟩
                      rw [hpos_list] at hmem_pos; cases hmem_pos
                have hnf := (locallyConsistent_iff F ρ_end).mp (H.locally_consistent hmem_end) c hc
                rw [hnf] at hfc; cases hfc
            | cons l₀ rest_pos =>
                have hrest_nil : rest_pos = [] := by
                  rw [hpos_list, List.length_cons] at hc_horn
                  exact List.eq_nil_of_length_eq_zero (by omega)
                subst hrest_nil
                have hl₀_mem : l₀ ∈ c.filter Lit.sign := by rw [hpos_list]; exact List.mem_cons_self
                obtain ⟨hl₀_c, hl₀_s⟩ := List.mem_filter.mp hl₀_mem
                have hl₀_ev := hall_false l₀ hl₀_c
                dsimp only [Lit.eval] at hl₀_ev
                rw [hl₀_s] at hl₀_ev
                have ha_l₀ : a l₀.var = false := by
                  cases hav : a l₀.var with
                  | false => rfl
                  | true => rw [hav] at hl₀_ev; cases hl₀_ev
                have hmem_l₀ : H.mem (assignSet (emptyAssign n) l₀.var false) := by
                  dsimp only [H, maximalKConsistencyFamily, maximalDuplicatorStrategy,
                    DuplicatorWinningStrategy.toKConsistencyFamily]
                  have hc1 : assignCard (assignSet (emptyAssign n) l₀.var false) ≤ k + 1 := by
                    have h := assignCard_assignSet_le (emptyAssign n) l₀.var false
                    rw [assignCard_emptyAssign] at h; omega
                  exact ⟨hc1, ha_l₀⟩
                have hl₀_nin_neg : l₀.var ∉ negVars := by
                  intro hin
                  have ht := hneg_true l₀.var hin
                  rw [ha_l₀] at ht; cases ht
                have hcomb_nd : (l₀.var :: negVars).Nodup :=
                  List.nodup_cons.mpr ⟨hl₀_nin_neg, hneg_nd⟩
                have hcomb_sub : ∀ u ∈ l₀.var :: negVars, u ∈ clauseVars c := by
                  intro u hu
                  rcases List.mem_cons.mp hu with rfl | hmem
                  · exact var_mem_clauseVars_of_mem hl₀_c
                  · exact hneg_in_vars u hmem
                have hcomb_len : (l₀.var :: negVars).length ≤ k + 1 :=
                  Nat.le_trans
                    (nodup_length_le_of_subset _ (clauseVars c) hcomb_nd hcomb_sub)
                    (hVarW c hc)
                let ρ₀ := assignSet (emptyAssign n) l₀.var false
                have hmem_l₀' : H.mem ρ₀ := hmem_l₀
                have hnone₀ : ∀ u ∈ negVars, ρ₀ u = none := by
                  intro u hu
                  have hne : u ≠ l₀.var := fun heq => hl₀_nin_neg (heq ▸ hu)
                  dsimp only [ρ₀]
                  rw [assignSet_ne _ hne]; rfl
                have hcard₀ : assignCard ρ₀ ≤ 1 := by
                  have h := assignCard_assignSet_le (emptyAssign n) l₀.var false
                  rw [assignCard_emptyAssign] at h; exact h
                obtain ⟨ρ_end, hmem_end, hsub_end, hall_end⟩ :=
                  extend_forcedTrue_in_family H (fun u => a u = true)
                    (fun u hu => (ha_true_iff u).mp hu)
                    negVars hneg_nd hmem_l₀' hnone₀ hneg_true
                    (by simp only [List.length_cons] at hcomb_len; omega)
                have hfc : c.falsifiedBy ρ_end = true := by
                  rw [Clause.falsifiedBy_iff]
                  intro lt hlt
                  cases hs : lt.sign with
                  | false =>
                      have hu_in : lt.var ∈ negVars :=
                        mem_dedupLits.mpr (List.mem_map.mpr
                          ⟨lt, List.mem_filter.mpr ⟨hlt, by simp [hs]⟩, rfl⟩)
                      simp only [Bool.not_false]
                      exact hall_end lt.var hu_in
                  | true =>
                      have hmem_p : lt ∈ c.filter Lit.sign := List.mem_filter.mpr ⟨hlt, hs⟩
                      rw [hpos_list] at hmem_p
                      obtain rfl := List.mem_singleton.mp hmem_p
                      simp only [Bool.not_true]
                      exact hsub_end lt.var false (assignSet_self (emptyAssign n) lt.var false)
                have hnf := (locallyConsistent_iff F ρ_end).mp (H.locally_consistent hmem_end) c hc
                rw [hnf] at hfc; cases hfc
      rw [hunsat a] at hsat; cases hsat
  · rintro ⟨⟨π, _⟩⟩
    exact dagRes_sound π

/-- **Berkholz Fixed-Width `3`-Horn-SAT Equivalence (`hornSat_reduces_to_width3_refutability`):**
Every Horn `3`-CNF `F` (`IsHornCNF F = true`, `cnfWidth F ≤ 3`) is unsatisfiable iff it has a
narrow width-`≤ 2` Resolution refutation (`HasNarrowWidthRefutation F 2`) iff it has a standard
`DAGResProof F` of width `≤ 3`! -/
theorem hornSat_reduces_to_width3_refutability {n : Nat} {F : CNF n}
    (hHorn : IsHornCNF F = true) (hw3 : cnfWidth F ≤ 3) :
    (F.Unsatisfiable ↔ HasNarrowWidthRefutation F 2) ∧
    (F.Unsatisfiable ↔ ∃ π : DAGResProof F, π.width ≤ 3) := by
  have hVarW : ∀ c ∈ F, clauseVarWidth c ≤ 3 := fun c hc =>
    Nat.le_trans (clauseVarWidth_le_clauseWidth c) (Nat.le_trans (clauseWidth_le_cnfWidth hc) hw3)
  have h1 := hornCNF_unsat_iff_narrowWidth (k := 2) hHorn hVarW
  refine ⟨h1, ?_⟩
  constructor
  · intro hunsat
    obtain ⟨⟨π, hn2⟩⟩ := h1.mp hunsat
    refine ⟨π, Nat.le_trans (width_le_max_narrowWidth_cnfWidth π) ?_⟩
    exact Nat.max_le.mpr ⟨Nat.le_trans hn2 (by decide), hw3⟩
  · rintro ⟨π, _⟩
    exact dagRes_sound π

/-- Number of variables `n + C.size + 2` in the Horn `3`-CNF encoding of a `MonotoneCircuit n`. -/
def mcvpVarCount {n : Nat} (C : MonotoneCircuit n) : Nat :=
  n + C.size + 2

/-- Variable index `0` representing constant `true` in `mcvpToHorn3CNF`. -/
def mcvpTrueVar {n : Nat} (C : MonotoneCircuit n) : Fin (mcvpVarCount C) :=
  ⟨0, by dsimp only [mcvpVarCount]; omega⟩

/-- Variable index `1` representing constant `false` in `mcvpToHorn3CNF`. -/
def mcvpFalseVar {n : Nat} (C : MonotoneCircuit n) : Fin (mcvpVarCount C) :=
  ⟨1, by dsimp only [mcvpVarCount]; omega⟩

/-- Variable index `2 + v` representing circuit input `v : Fin n` in `mcvpToHorn3CNF`. -/
def mcvpInputVar {n : Nat} (C : MonotoneCircuit n) (v : Fin n) : Fin (mcvpVarCount C) :=
  ⟨2 + v.val, by dsimp only [mcvpVarCount]; omega⟩

/-- Variable index `2 + n + idx` representing gate `idx` (clamped to `mcvpFalseVar` if out of bounds). -/
def mcvpGateVar {n : Nat} (C : MonotoneCircuit n) (idx : Nat) : Fin (mcvpVarCount C) :=
  if h : idx < C.size then ⟨2 + n + idx, by dsimp only [mcvpVarCount]; omega⟩
  else mcvpFalseVar C

/-- Map a `MonoWire n` to its corresponding propositional variable in `Fin (mcvpVarCount C)`. -/
def mcvpWireVar {n : Nat} (C : MonotoneCircuit n) : MonoWire n → Fin (mcvpVarCount C)
  | .const true => mcvpTrueVar C
  | .const false => mcvpFalseVar C
  | .var v => mcvpInputVar C v
  | .gate idx => mcvpGateVar C idx

/-- Forward Horn clauses encoding gate `idx` of `C : MonotoneCircuit n`:
- `.and l r` emits `[¬w(l), ¬w(r), g_idx]` (width `≤ 3`),
- `.or l r` emits `[¬w(l), g_idx]` and `[¬w(r), g_idx]` (width `≤ 2`). -/
def mcvpGateClauses {n : Nat} (C : MonotoneCircuit n) (idx : Nat) : MonoGate n → CNF (mcvpVarCount C)
  | .and l r =>
      [[⟨mcvpWireVar C l, false⟩, ⟨mcvpWireVar C r, false⟩, ⟨mcvpGateVar C idx, true⟩]]
  | .or l r =>
      [[⟨mcvpWireVar C l, false⟩, ⟨mcvpGateVar C idx, true⟩],
       [⟨mcvpWireVar C r, false⟩, ⟨mcvpGateVar C idx, true⟩]]

/-- Linear-size Horn `3`-CNF compilation `mcvpToHorn3CNF C z` of `MonotoneCircuitEval` (`C.eval z`):
asserts `[w_{true}]`, `[x_v]` for each `v` with `z v = true`, forward gate propagation clauses,
and the negated output goal `[¬w(C.output)]`. -/
def mcvpToHorn3CNF {n : Nat} (C : MonotoneCircuit n) (z : Assignment n) : CNF (mcvpVarCount C) :=
  [[⟨mcvpTrueVar C, true⟩]] ++
    ((List.finRange n).filter (fun v => z v)).map (fun v => [⟨mcvpInputVar C v, true⟩]) ++
    ((List.range C.gates.length).flatMap fun idx =>
      match C.gates[idx]? with
      | none => []
      | some g => mcvpGateClauses C idx g) ++
    [[⟨mcvpWireVar C C.output, false⟩]]

/-- `mcvpToHorn3CNF C z` is a Horn `3`-CNF of linear length `≤ 2 * C.size + n + 2`. -/
theorem mcvpToHorn3CNF_isHorn_and_width3 {n : Nat} (C : MonotoneCircuit n) (z : Assignment n) :
    IsHornCNF (mcvpToHorn3CNF C z) = true ∧
    cnfWidth (mcvpToHorn3CNF C z) ≤ 3 ∧
    (mcvpToHorn3CNF C z).length ≤ 2 * C.size + n + 2 := by
  have hmem_cases : ∀ c ∈ mcvpToHorn3CNF C z,
      IsHornClause c = true ∧ clauseWidth c ≤ 3 := by
    intro c hc
    dsimp only [mcvpToHorn3CNF] at hc
    have hcw_len : clauseWidth c ≤ c.length :=
      nodup_length_le_of_subset _ _ (nodup_dedupLits c) fun _ hx => mem_dedupLits.mp hx
    rcases List.mem_append.mp hc with h123 | hout
    · rcases List.mem_append.mp h123 with h12 | hgates
      · rcases List.mem_append.mp h12 with htrue | hinp
        · obtain rfl := List.mem_singleton.mp htrue
          exact ⟨rfl, Nat.le_trans hcw_len (by simp)⟩
        · obtain ⟨v, _, rfl⟩ := List.mem_map.mp hinp
          exact ⟨rfl, Nat.le_trans hcw_len (by simp)⟩
      · obtain ⟨idx, _, hgc⟩ := List.mem_flatMap.mp hgates
        cases hg : C.gates[idx]? with
        | none => rw [hg] at hgc; cases hgc
        | some g =>
            rw [hg] at hgc
            cases g with
            | and l r =>
                obtain rfl := List.mem_singleton.mp hgc
                exact ⟨rfl, Nat.le_trans hcw_len (by simp [mcvpGateClauses])⟩
            | or l r =>
                rcases List.mem_cons.mp hgc with rfl | h2
                · exact ⟨rfl, Nat.le_trans hcw_len (by simp [mcvpGateClauses])⟩
                · obtain rfl := List.mem_singleton.mp h2
                  exact ⟨rfl, Nat.le_trans hcw_len (by simp [mcvpGateClauses])⟩
    · obtain rfl := List.mem_singleton.mp hout
      exact ⟨rfl, Nat.le_trans hcw_len (by simp)⟩
  refine ⟨List.all_eq_true.mpr (fun c hc => (hmem_cases c hc).1),
    cnfWidth_le_of_all (fun c hc => (hmem_cases c hc).2), ?_⟩
  dsimp only [mcvpToHorn3CNF]
  rw [List.length_append, List.length_append, List.length_append,
    List.length_singleton, List.length_singleton, List.length_map]
  have hfilt : ((List.finRange n).filter (fun v => z v)).length ≤ n := by
    have h := List.length_filter_le (fun v : Fin n => z v) (List.finRange n)
    rwa [List.length_finRange] at h
  have hfl_gates : ∀ (xs : List Nat),
      (xs.flatMap fun idx =>
        match C.gates[idx]? with
        | none => ([] : CNF (mcvpVarCount C))
        | some g => mcvpGateClauses C idx g).length ≤ 2 * xs.length := by
    intro xs
    induction xs with
    | nil => simp only [List.flatMap_nil, List.length_nil, Nat.mul_zero]; exact Nat.le_refl 0
    | cons idx rest ih =>
        rw [List.flatMap_cons, List.length_append, List.length_cons, Nat.mul_succ]
        have hhd : (match C.gates[idx]? with
            | none => ([] : CNF (mcvpVarCount C))
            | some g => mcvpGateClauses C idx g).length ≤ 2 := by
          cases C.gates[idx]? with
          | none => simp
          | some g => cases g <;> simp [mcvpGateClauses]
        omega
  have hg_len := hfl_gates (List.range C.gates.length)
  rw [List.length_range] at hg_len
  dsimp only [MonotoneCircuit.size]
  omega

/-- Canonical truth-value assignment `mcvpModelAssign C z` evaluating each variable of
`mcvpVarCount C` to its actual wire value in `C` on input `z`. -/
def mcvpModelAssign {n : Nat} (C : MonotoneCircuit n) (z : Assignment n) :
    Assignment (mcvpVarCount C) :=
  let vals := evalMonoGates z C.gates []
  fun u =>
    if u.val = 0 then true
    else if u.val = 1 then false
    else if h_in : u.val - 2 < n then z ⟨u.val - 2, h_in⟩
    else vals.getD (u.val - 2 - n) false

private theorem mcvpModelAssign_wire {n : Nat} (C : MonotoneCircuit n) (z : Assignment n)
    {w : MonoWire n} (hw : w.valid C.gates.length = true) :
    mcvpModelAssign C z (mcvpWireVar C w) = w.eval z (evalMonoGates z C.gates []) := by
  cases w with
  | const b =>
      cases b <;> rfl
  | var v =>
      dsimp only [mcvpWireVar, mcvpInputVar, mcvpModelAssign, MonoWire.eval]
      have h0 : 2 + v.val ≠ 0 := by omega
      have h1 : 2 + v.val ≠ 1 := by omega
      have hlt : (2 + v.val) - 2 < n := by omega
      simp only [h0, h1, hlt, ↓reduceIte, ↓reduceDIte]
      congr 1
      ext
      dsimp only
      omega
  | gate idx =>
      have hidx : idx < C.size := of_decide_eq_true hw
      dsimp only [mcvpWireVar, mcvpGateVar]
      simp only [hidx, ↓reduceDIte]
      dsimp only [mcvpModelAssign, MonoWire.eval]
      have h0 : 2 + n + idx ≠ 0 := by omega
      have h1 : 2 + n + idx ≠ 1 := by omega
      have hnlt : ¬ ((2 + n + idx) - 2 < n) := by omega
      have hsub : (2 + n + idx) - 2 - n = idx := by omega
      simp only [h0, h1, hnlt, ↓reduceIte, ↓reduceDIte, hsub]

private theorem evalMonoGates_idx_eq {n : Nat} (z : Assignment n) (gs : List (MonoGate n))
    {idx : Nat} (hidx : idx < gs.length) :
    (evalMonoGates z gs []).getD idx false =
      gs[idx].eval z (evalMonoGates z (gs.take idx) []) := by
  have hsplit : gs = gs.take idx ++ ([gs[idx]] ++ gs.drop (idx + 1)) := by
    rw [List.singleton_append, ← List.drop_eq_getElem_cons hidx, List.take_append_drop]
  have hlen_take : (gs.take idx).length = idx := List.length_take_of_le (Nat.le_of_lt hidx)
  conv_lhs => rw [hsplit, ← List.append_assoc, evalMonoGates_append]
  have hlen_pre : idx < (evalMonoGates z (gs.take idx ++ [gs[idx]]) []).length := by
    rw [evalMonoGates_length, List.length_nil, Nat.zero_add, List.length_append,
      List.length_singleton, hlen_take]
    omega
  rw [List.getD_eq_getElem?_getD, evalMonoGates_getElem?_prefix z (gs.drop (idx + 1)) _ idx hlen_pre,
    ← List.getD_eq_getElem?_getD]
  have hsnoc := evalMonoGates_snoc_getD z (gs.take idx) gs[idx]
  rwa [hlen_take] at hsnoc

private theorem monoWire_eval_take_eq_full {n : Nat} (C : MonotoneCircuit n) (z : Assignment n)
    {idx : Nat} (hidx : idx < C.gates.length) {w : MonoWire n} (hw : w.valid idx = true) :
    w.eval z (evalMonoGates z (C.gates.take idx) []) =
      w.eval z (evalMonoGates z C.gates []) := by
  have hsplit : C.gates = C.gates.take idx ++ C.gates.drop idx := (List.take_append_drop idx C.gates).symm
  have hlen_take : (C.gates.take idx).length = idx := List.length_take_of_le (Nat.le_of_lt hidx)
  conv_rhs => rw [hsplit]
  exact (MonoWire.eval_append z (C.gates.take idx) (C.gates.drop idx) (hlen_take.symm ▸ hw)).symm

/-- Exact semantic reduction `(mcvpToHorn3CNF C z).Unsatisfiable ↔ C.eval z = true` for every
well-formed monotone circuit `C : MonotoneCircuit n`. -/
theorem mcvpToHorn3CNF_unsat_iff_eval_true {n : Nat} {C : MonotoneCircuit n}
    (hwf : C.WellFormed) (z : Assignment n) :
    (mcvpToHorn3CNF C z).Unsatisfiable ↔ C.eval z = true := by
  constructor
  · intro hunsat
    cases hev : C.eval z with
    | true => rfl
    | false =>
        exfalso
        -- `mcvpModelAssign C z` satisfies every clause of `mcvpToHorn3CNF C z`
        let a := mcvpModelAssign C z
        have hsat : (mcvpToHorn3CNF C z).eval a = true := by
          rw [CNF.eval_eq_true_iff]
          intro c hc
          dsimp only [a]
          dsimp only [mcvpToHorn3CNF] at hc
          rcases List.mem_append.mp hc with h123 | hout
          · rcases List.mem_append.mp h123 with h12 | hgates
            · rcases List.mem_append.mp h12 with htrue | hinp
              · obtain rfl := List.mem_singleton.mp htrue
                rfl
              · obtain ⟨v, hv_f, rfl⟩ := List.mem_map.mp hinp
                have hzv : z v = true := (List.mem_filter.mp hv_f).2
                have hwv := mcvpModelAssign_wire C z (w := .var v) rfl
                dsimp only [mcvpWireVar, MonoWire.eval] at hwv
                simp only [Clause.eval, List.any_cons, List.any_nil, Bool.or_false, Lit.eval]
                change (mcvpModelAssign C z (mcvpInputVar C v) == true) = true
                rw [hwv]
                exact beq_iff_eq.mpr hzv
            · obtain ⟨idx, hidx_r, hgc⟩ := List.mem_flatMap.mp hgates
              have hidx : idx < C.gates.length := List.mem_range.mp hidx_r
              rw [List.getElem?_eq_getElem hidx] at hgc
              have hg_wf := hwf.2 idx hidx
              have hg_val : mcvpModelAssign C z (mcvpGateVar C idx) =
                  C.gates[idx].eval z (evalMonoGates z (C.gates.take idx) []) := by
                have hw_g := mcvpModelAssign_wire C z (w := .gate idx) (decide_eq_true hidx)
                dsimp only [mcvpWireVar, MonoWire.eval] at hw_g
                exact hw_g.trans (evalMonoGates_idx_eq z C.gates hidx)
              cases hg_eq : C.gates[idx] with
              | and l r =>
                  simp only [hg_eq, mcvpGateClauses] at hg_wf hg_val hgc
                  obtain ⟨hl_v, hr_v⟩ := (Bool.and_eq_true _ _).mp hg_wf
                  have hl_full := MonoWire.valid_mono (Nat.le_of_lt hidx) hl_v
                  have hr_full := MonoWire.valid_mono (Nat.le_of_lt hidx) hr_v
                  have hl_eq := (mcvpModelAssign_wire C z hl_full).trans
                    (monoWire_eval_take_eq_full C z hidx hl_v).symm
                  have hr_eq := (mcvpModelAssign_wire C z hr_full).trans
                    (monoWire_eval_take_eq_full C z hidx hr_v).symm
                  obtain rfl := List.mem_singleton.mp hgc
                  dsimp only [MonoGate.eval] at hg_val
                  simp only [Clause.eval, List.any_cons, List.any_nil, Bool.or_false, Lit.eval]
                  change ((mcvpModelAssign C z (mcvpWireVar C l) == false) ||
                    ((mcvpModelAssign C z (mcvpWireVar C r) == false) ||
                      (mcvpModelAssign C z (mcvpGateVar C idx) == true))) = true
                  rw [hl_eq, hr_eq, hg_val]
                  cases l.eval z (evalMonoGates z (C.gates.take idx) []) <;>
                    cases r.eval z (evalMonoGates z (C.gates.take idx) []) <;> rfl
              | or l r =>
                  simp only [hg_eq, mcvpGateClauses] at hg_wf hg_val hgc
                  obtain ⟨hl_v, hr_v⟩ := (Bool.and_eq_true _ _).mp hg_wf
                  have hl_full := MonoWire.valid_mono (Nat.le_of_lt hidx) hl_v
                  have hr_full := MonoWire.valid_mono (Nat.le_of_lt hidx) hr_v
                  have hl_eq := (mcvpModelAssign_wire C z hl_full).trans
                    (monoWire_eval_take_eq_full C z hidx hl_v).symm
                  have hr_eq := (mcvpModelAssign_wire C z hr_full).trans
                    (monoWire_eval_take_eq_full C z hidx hr_v).symm
                  dsimp only [MonoGate.eval] at hg_val
                  rcases List.mem_cons.mp hgc with rfl | h2
                  · simp only [Clause.eval, List.any_cons, List.any_nil, Bool.or_false, Lit.eval]
                    change ((mcvpModelAssign C z (mcvpWireVar C l) == false) ||
                      (mcvpModelAssign C z (mcvpGateVar C idx) == true)) = true
                    rw [hl_eq, hg_val]
                    cases l.eval z (evalMonoGates z (C.gates.take idx) []) <;>
                      cases r.eval z (evalMonoGates z (C.gates.take idx) []) <;> rfl
                  · obtain rfl := List.mem_singleton.mp h2
                    simp only [Clause.eval, List.any_cons, List.any_nil, Bool.or_false, Lit.eval]
                    change ((mcvpModelAssign C z (mcvpWireVar C r) == false) ||
                      (mcvpModelAssign C z (mcvpGateVar C idx) == true)) = true
                    rw [hr_eq, hg_val]
                    cases l.eval z (evalMonoGates z (C.gates.take idx) []) <;>
                      cases r.eval z (evalMonoGates z (C.gates.take idx) []) <;> rfl
          · obtain rfl := List.mem_singleton.mp hout
            have hout_eq := mcvpModelAssign_wire C z hwf.1
            simp only [Clause.eval, List.any_cons, List.any_nil, Bool.or_false, Lit.eval]
            change (mcvpModelAssign C z (mcvpWireVar C C.output) == false) = true
            rw [hout_eq]
            exact beq_iff_eq.mpr hev
        rw [hunsat a] at hsat; cases hsat
  · intro hev_true a
    cases hsat : (mcvpToHorn3CNF C z).eval a with
    | false => rfl
    | true =>
        exfalso
        have hall := (CNF.eval_eq_true_iff _ a).mp hsat
        -- Every wire whose circuit value is `true` must evaluate to `true` under `a`
        have htrue_var : a (mcvpTrueVar C) = true := by
          have hc := hall [⟨mcvpTrueVar C, true⟩]
            (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _
              (List.mem_singleton.mpr rfl))))
          simp only [Clause.eval, List.any_cons, List.any_nil, Bool.or_false, Lit.eval] at hc
          exact eq_of_beq hc
        have hinp_var : ∀ v : Fin n, z v = true → a (mcvpInputVar C v) = true := by
          intro v hzv
          have hmem : [⟨mcvpInputVar C v, true⟩] ∈ mcvpToHorn3CNF C z :=
            List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _
              (List.mem_map.mpr ⟨v, List.mem_filter.mpr ⟨List.mem_finRange v, hzv⟩, rfl⟩)))
          have hc := hall _ hmem
          simp only [Clause.eval, List.any_cons, List.any_nil, Bool.or_false, Lit.eval] at hc
          exact eq_of_beq hc
        let vals := evalMonoGates z C.gates []
        have hgate_imp : ∀ (bound : Nat), bound ≤ C.gates.length →
            ∀ idx < bound, vals.getD idx false = true → a (mcvpGateVar C idx) = true := by
          intro bound hbound
          induction bound with
          | zero => intro _ hlt; omega
          | succ b ih =>
              intro idx hlt hv_true
              have hidx_len : idx < C.gates.length := Nat.lt_of_lt_of_le hlt hbound
              have ih_b := ih (Nat.le_of_lt hbound)
              rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hlt) with hlt_b | rfl
              · exact ih_b idx hlt_b hv_true
              · have hwire_imp : ∀ {w : MonoWire n}, w.valid idx = true →
                    w.eval z vals = true → a (mcvpWireVar C w) = true := by
                  intro w hw_val hw_true
                  cases w with
                  | const bconst =>
                      cases bconst
                      · cases hw_true
                      · exact htrue_var
                  | var v => exact hinp_var v hw_true
                  | gate gidx =>
                      exact ih_b gidx (of_decide_eq_true hw_val) hw_true
                have hg_wf := hwf.2 idx hidx_len
                have hg_eval : C.gates[idx].eval z vals = true := by
                  have h1 := (evalMonoGates_idx_eq z C.gates hidx_len).symm.trans hv_true
                  cases hg_eq : C.gates[idx] with
                  | and l r =>
                      simp only [hg_eq] at hg_wf h1 ⊢
                      obtain ⟨hl_v, hr_v⟩ := (Bool.and_eq_true _ _).mp hg_wf
                      dsimp only [MonoGate.eval] at h1 ⊢
                      rwa [monoWire_eval_take_eq_full C z hidx_len hl_v,
                        monoWire_eval_take_eq_full C z hidx_len hr_v] at h1
                  | or l r =>
                      simp only [hg_eq] at hg_wf h1 ⊢
                      obtain ⟨hl_v, hr_v⟩ := (Bool.and_eq_true _ _).mp hg_wf
                      dsimp only [MonoGate.eval] at h1 ⊢
                      rwa [monoWire_eval_take_eq_full C z hidx_len hl_v,
                        monoWire_eval_take_eq_full C z hidx_len hr_v] at h1
                cases hg_eq : C.gates[idx] with
                | and l r =>
                    simp only [hg_eq] at hg_wf hg_eval
                    obtain ⟨hl_v, hr_v⟩ := (Bool.and_eq_true _ _).mp hg_wf
                    obtain ⟨hl_t, hr_t⟩ := (Bool.and_eq_true _ _).mp hg_eval
                    have hal := hwire_imp hl_v hl_t
                    have har := hwire_imp hr_v hr_t
                    let cl : Clause (mcvpVarCount C) :=
                      [⟨mcvpWireVar C l, false⟩, ⟨mcvpWireVar C r, false⟩,
                       ⟨mcvpGateVar C idx, true⟩]
                    have hmem : cl ∈ mcvpToHorn3CNF C z := by
                      refine List.mem_append_left _ (List.mem_append_right _
                        (List.mem_flatMap.mpr ⟨idx, List.mem_range.mpr hidx_len, ?_⟩))
                      rw [List.getElem?_eq_getElem hidx_len, hg_eq]
                      exact List.mem_singleton.mpr rfl
                    have hcl_ev := hall cl hmem
                    dsimp only [cl, Clause.eval, List.any_cons, List.any_nil, Lit.eval] at hcl_ev
                    rw [hal, har] at hcl_ev
                    simpa using hcl_ev
                | or l r =>
                    simp only [hg_eq] at hg_wf hg_eval
                    obtain ⟨hl_v, hr_v⟩ := (Bool.and_eq_true _ _).mp hg_wf
                    rcases (Bool.or_eq_true _ _).mp hg_eval with hl_t | hr_t
                    · have hal := hwire_imp hl_v hl_t
                      let cl : Clause (mcvpVarCount C) :=
                        [⟨mcvpWireVar C l, false⟩, ⟨mcvpGateVar C idx, true⟩]
                      have hmem : cl ∈ mcvpToHorn3CNF C z := by
                        refine List.mem_append_left _ (List.mem_append_right _
                          (List.mem_flatMap.mpr ⟨idx, List.mem_range.mpr hidx_len, ?_⟩))
                        rw [List.getElem?_eq_getElem hidx_len, hg_eq]
                        exact List.mem_cons_self
                      have hcl_ev := hall cl hmem
                      dsimp only [cl, Clause.eval, List.any_cons, List.any_nil, Lit.eval] at hcl_ev
                      rw [hal] at hcl_ev
                      simpa using hcl_ev
                    · have har := hwire_imp hr_v hr_t
                      let cl : Clause (mcvpVarCount C) :=
                        [⟨mcvpWireVar C r, false⟩, ⟨mcvpGateVar C idx, true⟩]
                      have hmem : cl ∈ mcvpToHorn3CNF C z := by
                        refine List.mem_append_left _ (List.mem_append_right _
                          (List.mem_flatMap.mpr ⟨idx, List.mem_range.mpr hidx_len, ?_⟩))
                        rw [List.getElem?_eq_getElem hidx_len, hg_eq]
                        exact List.mem_cons_of_mem _ (List.mem_singleton.mpr rfl)
                      have hcl_ev := hall cl hmem
                      dsimp only [cl, Clause.eval, List.any_cons, List.any_nil, Lit.eval] at hcl_ev
                      rw [har] at hcl_ev
                      simpa using hcl_ev
        have hout_true : a (mcvpWireVar C C.output) = true := by
          dsimp only [MonotoneCircuit.eval] at hev_true
          cases ho : C.output with
          | const b =>
              rw [ho] at hev_true
              cases b
              · cases hev_true
              · exact htrue_var
          | var v =>
              rw [ho] at hev_true
              exact hinp_var v hev_true
          | gate idx =>
              have hwf_out := hwf.1
              rw [ho] at hwf_out hev_true
              exact hgate_imp C.gates.length (Nat.le_refl _) idx (of_decide_eq_true hwf_out) hev_true
        have hgoal := hall [⟨mcvpWireVar C C.output, false⟩]
          (List.mem_append_right _ (List.mem_singleton.mpr rfl))
        dsimp only [Clause.eval, List.any_cons, List.any_nil, Bool.or_false, Lit.eval] at hgoal
        rw [hout_true] at hgoal
        cases hgoal

/-- **Berkholz Fixed-Width `MonotoneCircuitEval` Reduction (`monotoneCircuitEval_reduces_to_width_k`):**
Every well-formed `MonotoneCircuitEval` instance `(C, z)` reduces in linear size
(`≤ 2 * C.size + n + 2` clauses, `n + C.size + 2` variables, `cnfWidth ≤ 3`) to deciding narrow
width-`≤ k` (`k ≥ 2`) or standard width-`≤ w` (`w ≥ 3`) Resolution refutability! -/
theorem monotoneCircuitEval_reduces_to_width_k {n : Nat} {C : MonotoneCircuit n}
    (hwf : C.WellFormed) (z : Assignment n) :
    let F := mcvpToHorn3CNF C z
    cnfWidth F ≤ 3 ∧
    F.length ≤ 2 * C.size + n + 2 ∧
    (C.eval z = true ↔ HasNarrowWidthRefutation F 2) ∧
    (C.eval z = true ↔ ∃ π : DAGResProof F, π.width ≤ 3) ∧
    (∀ k : Nat, 2 ≤ k → (C.eval z = true ↔ HasNarrowWidthRefutation F k)) ∧
    (∀ w : Nat, 3 ≤ w → (C.eval z = true ↔ ∃ π : DAGResProof F, π.width ≤ w)) := by
  intro F
  obtain ⟨hHorn, hw3, hlen⟩ := mcvpToHorn3CNF_isHorn_and_width3 C z
  obtain ⟨hn2, hstd3⟩ := hornSat_reduces_to_width3_refutability hHorn hw3
  have hunsat := (mcvpToHorn3CNF_unsat_iff_eval_true hwf z).symm
  refine ⟨hw3, hlen, hunsat.trans hn2, hunsat.trans hstd3, fun k hk => ?_, fun w hw => ?_⟩
  · constructor
    · intro hev
      obtain ⟨⟨π, hp2⟩⟩ := (hunsat.trans hn2).mp hev
      exact ⟨⟨π, Nat.le_trans hp2 hk⟩⟩
    · rintro ⟨⟨π, _⟩⟩
      exact hunsat.mpr (dagRes_sound π)
  · constructor
    · intro hev
      obtain ⟨π, hp3⟩ := (hunsat.trans hstd3).mp hev
      exact ⟨π, Nat.le_trans hp3 hw⟩
    · rintro ⟨π, _⟩
      exact hunsat.mpr (dagRes_sound π)

/-! ## Section 3: Berkholz Variable-Width Alternating & Relational Pebble Game Reductions -/

/-- Node ownership in a two-player alternating DAG reachability game (`exist` vs. `univ`). -/
inductive AltPlayer where
  | exist
  | univ
  deriving DecidableEq, Repr

/-- Single node in an acyclic two-player alternating DAG game (`AlternatingDAGGame`):
either a terminal node (`terminal won`) or an owned binary branching node `(owner, left, right)`. -/
inductive AltDAGNode where
  | terminal (won : Bool)
  | branch (owner : AltPlayer) (left right : Nat)
  deriving DecidableEq, Repr

/-- Well-formed two-player alternating DAG reachability game (`AlternatingDAGGame`). -/
structure AlternatingDAGGame where
  nodes : List AltDAGNode
  start : Nat

/-- Topological well-formedness of an `AlternatingDAGGame` (all child indices `< i`, `start < nodes.length`). -/
def AlternatingDAGGame.WellFormed (G : AlternatingDAGGame) : Prop :=
  G.start < G.nodes.length ∧
  ∀ (i : Nat) (hi : i < G.nodes.length),
    match G.nodes[i] with
    | .terminal _ => True
    | .branch _ l r => l < i ∧ r < i

/-- Compile an `AlternatingDAGNode` to a `MonoGate 0` (`.exist ↦ .or`, `.univ ↦ .and`,
`.terminal b ↦ .and (.const b) (.const b)`). -/
def altNodeToMonoGate : AltDAGNode → MonoGate 0
  | .terminal b => .and (.const b) (.const b)
  | .branch .exist l r => .or (.gate l) (.gate r)
  | .branch .univ l r => .and (.gate l) (.gate r)

/-- Compile an `AlternatingDAGGame` to an input-free `MonotoneCircuit 0` of size `G.nodes.length`. -/
def altDAGToCircuit (G : AlternatingDAGGame) : MonotoneCircuit 0 where
  gates := G.nodes.map altNodeToMonoGate
  output := .gate G.start

/-- Operational value of an `AlternatingDAGGame` (Player 1 `.exist` wins iff
`(altDAGToCircuit G).eval (fun i => Fin.elim0 i) = true`). -/
def AlternatingDAGGame.player1Wins (G : AlternatingDAGGame) : Bool :=
  (altDAGToCircuit G).eval (fun i => Fin.elim0 i)

/-- Every topologically well-formed `AlternatingDAGGame` compiles to a well-formed `MonotoneCircuit 0`. -/
theorem altDAGToCircuit_wellFormed {G : AlternatingDAGGame} (hwf : G.WellFormed) :
    (altDAGToCircuit G).WellFormed := by
  dsimp only [MonotoneCircuit.WellFormed, altDAGToCircuit]
  refine ⟨decide_eq_true (by rw [List.length_map]; exact hwf.1), fun i hi => ?_⟩
  have hi' : i < G.nodes.length := by rwa [List.length_map] at hi
  rw [List.getElem_map]
  have hni := hwf.2 i hi'
  cases hn : G.nodes[i] with
  | terminal b => rfl
  | branch owner l r =>
      simp only [hn] at hni
      cases owner <;>
        exact (Bool.and_eq_true _ _).mpr ⟨decide_eq_true hni.1, decide_eq_true hni.2⟩

/-- **Alternating DAG Reachability → Width-`3` Resolution (`alternatingDAGGame_reduces_to_width3`):**
Every well-formed `AlternatingDAGGame` `G` reduces in linear size (`≤ 2 * G.nodes.length + 2`
clauses over `G.nodes.length + 2` variables) to narrow width-`≤ 2` and standard width-`≤ 3`
Resolution refutability! -/
theorem alternatingDAGGame_reduces_to_width3 {G : AlternatingDAGGame} (hwf : G.WellFormed) :
    let F := mcvpToHorn3CNF (altDAGToCircuit G) (fun i => Fin.elim0 i)
    cnfWidth F ≤ 3 ∧
    F.length ≤ 2 * G.nodes.length + 2 ∧
    (G.player1Wins = true ↔ HasNarrowWidthRefutation F 2) ∧
    (G.player1Wins = true ↔ ∃ π : DAGResProof F, π.width ≤ 3) := by
  intro F
  have hc_wf := altDAGToCircuit_wellFormed hwf
  obtain ⟨hw3, hlen, hn2, hstd3, _, _⟩ :=
    monotoneCircuitEval_reduces_to_width_k hc_wf (fun i => Fin.elim0 i)
  have hsz : (altDAGToCircuit G).size = G.nodes.length := List.length_map _
  rw [hsz, Nat.add_zero] at hlen
  exact ⟨hw3, hlen, hn2, hstd3⟩

/-- Forbidden local assignment constraint `(vars, forbiddenVal)` in a Boolean alternating
pebble constraint game (`AltPebbleCSPGame n`). -/
structure ForbiddenTuple (n : Nat) where
  vars : List (Fin n)
  forbiddenVal : Fin n → Bool

/-- An **Alternating Pebble Constraint Game (`AltPebbleCSPGame n`)** over `n` Boolean registers:
in each round with pebble budget `p = k + 1`, Existential Spoiler lifts pebbles down to `≤ k`
registers and pebbles any register `v : Fin n`, while Universal Duplicator assigns `b : Bool`
avoiding all forbidden local configurations in `constraints`. -/
structure AltPebbleCSPGame (n : Nat) where
  constraints : List (ForbiddenTuple n)

/-- Test whether partial assignment `ρ` triggers forbidden tuple `t` (all `v ∈ t.vars` are
pebbled to `t.forbiddenVal v`). -/
def ForbiddenTuple.triggeredBy {n : Nat} (t : ForbiddenTuple n) (ρ : PartialAssign n) : Bool :=
  t.vars.all fun v => ρ v == some (t.forbiddenVal v)

/-- Compile a `ForbiddenTuple n` into its single blocking clause `[⟨v, !(t.forbiddenVal v)⟩ | v ∈ t.vars]`. -/
def ForbiddenTuple.toClause {n : Nat} (t : ForbiddenTuple n) : Clause n :=
  t.vars.map fun v => ⟨v, !(t.forbiddenVal v)⟩

/-- Linear-size compilation `altCSPToCNF G : CNF n` (`1` clause per forbidden tuple). -/
def altCSPToCNF {n : Nat} (G : AltPebbleCSPGame n) : CNF n :=
  G.constraints.map ForbiddenTuple.toClause

private theorem list_all_congr_local {α : Type} :
    ∀ (xs : List α) {f g : α → Bool}, (∀ x, f x = g x) → xs.all f = xs.all g
  | [], _, _, _ => rfl
  | x :: xs, f, g, h => by simp only [List.all_cons, h x, list_all_congr_local xs h]

private theorem list_any_congr_local {α : Type} :
    ∀ (xs : List α) {f g : α → Bool}, (∀ x, f x = g x) → xs.any f = xs.any g
  | [], _, _, _ => rfl
  | x :: xs, f, g, h => by simp only [List.any_cons, h x, list_any_congr_local xs h]

private theorem toClause_falsifiedBy_eq_triggeredBy {n : Nat} (t : ForbiddenTuple n)
    (ρ : PartialAssign n) :
    t.toClause.falsifiedBy ρ = t.triggeredBy ρ := by
  dsimp only [ForbiddenTuple.toClause, ForbiddenTuple.triggeredBy, Clause.falsifiedBy]
  rw [List.all_map]
  refine list_all_congr_local t.vars fun v => ?_
  dsimp only [Function.comp_apply, Lit.falsifiedBy]
  rw [Bool.not_not]

/-- Operational `r`-round Spoiler winning predicate for `AltPebbleCSPGame n` with `p` pebbles. -/
def spoilerWinsAltCSPPos {n : Nat} (G : AltPebbleCSPGame n) (p : Nat) :
    Nat → PartialAssign n → Bool
  | 0, ρ => G.constraints.any (fun t => t.triggeredBy ρ)
  | r + 1, ρ =>
      G.constraints.any (fun t => t.triggeredBy ρ) ||
        (subAssignsCardLt n p ρ).any fun ρ' =>
          (List.finRange n).any fun v =>
            spoilerWinsAltCSPPos G p r (assignSet ρ' v false) &&
              spoilerWinsAltCSPPos G p r (assignSet ρ' v true)

/-- Spoiler wins the `(k + 1)`-pebble alternating constraint game `G` from `emptyAssign n`. -/
def SpoilerWinsAltCSPGame {n : Nat} (G : AltPebbleCSPGame n) (p : Nat) : Prop :=
  ∃ r : Nat, spoilerWinsAltCSPPos G p r (emptyAssign n) = true

private theorem spoilerWinsAltCSPPos_eq_spoilerWinPos {n : Nat} (G : AltPebbleCSPGame n)
    (p : Nat) :
    ∀ (r : Nat) (ρ : PartialAssign n),
      spoilerWinsAltCSPPos G p r ρ = spoilerWinPos (altCSPToCNF G) p r ρ := by
  have hbase : ∀ ρ : PartialAssign n,
      G.constraints.any (fun t => t.triggeredBy ρ) =
        CNF.hasFalsifiedClause ρ (altCSPToCNF G) := by
    intro ρ
    dsimp only [CNF.hasFalsifiedClause, altCSPToCNF]
    rw [List.any_map]
    exact list_any_congr_local G.constraints fun t => (toClause_falsifiedBy_eq_triggeredBy t ρ).symm
  intro r
  induction r with
  | zero => intro ρ; exact hbase ρ
  | succ r ih =>
      intro ρ
      dsimp only [spoilerWinsAltCSPPos, spoilerWinPos]
      rw [hbase ρ]
      congr 1
      refine list_any_congr_local _ fun ρ' => list_any_congr_local _ fun v => ?_
      rw [ih (assignSet ρ' v false), ih (assignSet ρ' v true)]

/-- **Variable-Width Alternating `(k + 1)`-Pebble Game → Narrow Width-`k` Resolution
(`alternatingPebbleGame_reduces_to_width_k`):**
For every `AltPebbleCSPGame n` `G` and every width parameter `k : Nat`, `altCSPToCNF G` has
exact length `G.constraints.length` over `n` variables, and deciding `HasNarrowWidthRefutation (altCSPToCNF G) k`
(or running `widthSaturationAlg k (altCSPToCNF G)`) decides `SpoilerWinsAltCSPGame G (k + 1)`
with zero parameter blow-up! -/
theorem alternatingPebbleGame_reduces_to_width_k {n : Nat} (G : AltPebbleCSPGame n) (k : Nat) :
    let F := altCSPToCNF G
    F.length = G.constraints.length ∧
    (SpoilerWinsAltCSPGame G (k + 1) ↔ HasNarrowWidthRefutation F k) ∧
    (SpoilerWinsAltCSPGame G (k + 1) ↔ widthSaturationAlg k F = true) := by
  intro F
  have hgame : SpoilerWinsAltCSPGame G (k + 1) ↔ SpoilerWinsPebbleGame F (k + 1) := by
    dsimp only [SpoilerWinsAltCSPGame, SpoilerWinsPebbleGame, SpoilerWinsInRounds]
    constructor
    · rintro ⟨r, hr⟩
      rw [spoilerWinsAltCSPPos_eq_spoilerWinPos] at hr
      exact ⟨r, hr⟩
    · rintro ⟨r, hr⟩
      rw [← spoilerWinsAltCSPPos_eq_spoilerWinPos] at hr
      exact ⟨r, hr⟩
  have had := (atserias_dalmau_width_duality F k).1.symm
  have hsat := (widthSaturationAlg_iff_hasNarrowWidthRefutation k F).1.symm
  exact ⟨List.length_map _, hgame.trans had, (hgame.trans had).trans hsat⟩

/-- Finite-domain relational homomorphism pebble instance (`RelHomInstance mA mB`):
elements `Fin mA` of source structure `𝔸`, elements `Fin mB` of target structure `𝔹`, and
a list of forbidden partial assignments `(a_1 ↦ b_1, ..., a_r ↦ b_r)` encoding pairs of tuples
`t ∈ R^𝔸` and `u ∉ R^𝔹` (Kolaitis–Vardi 1995; Atserias–Dalmau 2008, Section 4). -/
structure RelHomInstance (mA mB : Nat) where
  forbiddenHomTuples : List (List (Fin mA × Fin mB))

/-- Domain of a partial homomorphism `f : Fin mA → Option (Fin mB)`. -/
def relDom {mA mB : Nat} (f : Fin mA → Option (Fin mB)) : List (Fin mA) :=
  (List.finRange mA).filter fun a => (f a).isSome

/-- Relational local consistency: `f` triggers no forbidden homomorphism tuple in `I`. -/
def RelLocallyConsistent {mA mB : Nat} (I : RelHomInstance mA mB)
    (f : Fin mA → Option (Fin mB)) : Prop :=
  ∀ t ∈ I.forbiddenHomTuples, ¬ (∀ ab ∈ t, f ab.1 = some ab.2)

/-- Relational `p`-consistency family (`RelKConsistency I p`, Duplicator's winning strategy in
the Kolaitis–Vardi / Kolaitis–Panttaja existential `p`-pebble homomorphism game). -/
structure RelKConsistency {mA mB : Nat} (I : RelHomInstance mA mB) (p : Nat) where
  mem : (Fin mA → Option (Fin mB)) → Prop
  witness : Fin mA → Option (Fin mB)
  witness_mem : mem witness
  card_le : ∀ {f}, mem f → (relDom f).length ≤ p
  consistent : ∀ {f}, mem f → RelLocallyConsistent I f
  downward : ∀ {f' f}, mem f → (∀ a b, f' a = some b → f a = some b) → mem f'
  forth : ∀ {f} (a : Fin mA), mem f → (relDom f).length + 1 ≤ p →
    ∃ b : Fin mB, mem (fun x => if x = a then some b else f x)

/-- Encode variable pair `(a : Fin mA, b : Fin mB)` as `Fin (mA * mB)`. -/
def homVar {mA mB : Nat} (a : Fin mA) (b : Fin mB) : Fin (mA * mB) :=
  ⟨a.val * mB + b.val, by
    have ha : a.val + 1 ≤ mA := a.isLt
    have hb : b.val < mB := b.isLt
    calc a.val * mB + b.val < a.val * mB + mB := Nat.add_lt_add_left hb _
      _ = (a.val + 1) * mB := by rw [Nat.add_mul, Nat.one_mul]
      _ ≤ mA * mB := Nat.mul_le_mul_right mB ha⟩

private theorem homVar_inj {mA mB : Nat} {a₁ a₂ : Fin mA} {b₁ b₂ : Fin mB}
    (h : homVar a₁ b₁ = homVar a₂ b₂) : a₁ = a₂ ∧ b₁ = b₂ := by
  have hv : a₁.val * mB + b₁.val = a₂.val * mB + b₂.val := congrArg Fin.val h
  have hmB : 0 < mB := Nat.lt_of_le_of_lt (Nat.zero_le _) b₁.isLt
  have hdiv1 : (a₁.val * mB + b₁.val) / mB = a₁.val := by
    rw [Nat.mul_comm, Nat.mul_add_div hmB, Nat.div_eq_of_lt b₁.isLt, Nat.add_zero]
  have hdiv2 : (a₂.val * mB + b₂.val) / mB = a₂.val := by
    rw [Nat.mul_comm, Nat.mul_add_div hmB, Nat.div_eq_of_lt b₂.isLt, Nat.add_zero]
  have ha_eq : a₁.val = a₂.val := by rw [← hdiv1, hv, hdiv2]
  have hb_eq : b₁.val = b₂.val := by rw [ha_eq] at hv; omega
  exact ⟨Fin.ext ha_eq, Fin.ext hb_eq⟩

/-- Decode `u : Fin (mA * mB)` back to `(Fin mA × Fin mB)` when `0 < mB`. -/
def decodeHomVar {mA mB : Nat} (hmB : 0 < mB) (u : Fin (mA * mB)) : Fin mA × Fin mB :=
  (⟨u.val / mB, Nat.div_lt_of_lt_mul (Nat.mul_comm mA mB ▸ u.isLt)⟩,
   ⟨u.val % mB, Nat.mod_lt u.val hmB⟩)

private theorem homVar_decodeHomVar {mA mB : Nat} (hmB : 0 < mB) (u : Fin (mA * mB)) :
    let ab := decodeHomVar hmB u
    homVar ab.1 ab.2 = u := by
  ext
  dsimp only [decodeHomVar, homVar]
  have h := Nat.div_add_mod u.val mB
  rw [Nat.mul_comm] at h
  exact h

/-- Atserias–Dalmau Section 4 propositional CNF encoding `homCNF I : CNF (mA * mB)` of
`RelHomInstance mA mB`: totality clauses `∨_b x_{a, b}`, pairwise exclusion
`¬x_{a, b₁} ∨ ¬x_{a, b₂}` (`b₁ ≠ b₂`), and forbidden homomorphism clauses `∨_{(a,b) ∈ t} ¬x_{a, b}`. -/
def homCNF {mA mB : Nat} (I : RelHomInstance mA mB) : CNF (mA * mB) :=
  ((List.finRange mA).map fun a =>
    (List.finRange mB).map fun b => ⟨homVar a b, true⟩) ++
  ((List.finRange mA).flatMap fun a =>
    (List.finRange mB).flatMap fun b₁ =>
      ((List.finRange mB).filter fun b₂ => decide (b₁ ≠ b₂)).map fun b₂ =>
        [⟨homVar a b₁, false⟩, ⟨homVar a b₂, false⟩]) ++
  (I.forbiddenHomTuples.map fun t =>
    t.map fun ab => ⟨homVar ab.1 ab.2, false⟩)

/-- **Atserias–Dalmau Theorem 4 Forward Direction (`relKConsistency_gives_homCNF_kConsistency`):**
Whenever `0 < mB`, any relational `(k + 1)`-consistency family `RelKConsistency I (k + 1)`
induces a propositional `KConsistencyFamily (homCNF I) (k + 1)`, hence blocks narrow
width-`≤ k` `DAGRes` refutations of `homCNF I`! -/
def relKConsistency_gives_homCNF_kConsistency {mA mB k : Nat} {I : RelHomInstance mA mB}
    (hmB : 0 < mB) (R : RelKConsistency I (k + 1)) :
    KConsistencyFamily (homCNF I) (k + 1) where
  mem ρ :=
    assignCard ρ ≤ k + 1 ∧
    ∃ f : Fin mA → Option (Fin mB),
      R.mem f ∧
      ∀ (a : Fin mA) (b : Fin mB) (val : Bool),
        ρ (homVar a b) = some val → ∃ b₀ : Fin mB, f a = some b₀ ∧ val = decide (b = b₀)
  witness := emptyAssign (mA * mB)
  witness_mem :=
    ⟨by rw [assignCard_emptyAssign]; exact Nat.zero_le _,
     R.witness, R.witness_mem, fun _ _ _ h => by cases h⟩
  card_le h := h.1
  locally_consistent := by
    rintro ρ ⟨_, f, hf_mem, hcompat⟩
    rw [locallyConsistent_iff]
    intro c hc
    cases hfc : c.falsifiedBy ρ with
    | false => rfl
    | true =>
        exfalso
        have hall := (Clause.falsifiedBy_iff ρ c).mp hfc
        dsimp only [homCNF] at hc
        rcases List.mem_append.mp hc with h12 | hforb
        · rcases List.mem_append.mp h12 with htot | hexcl
          · obtain ⟨a, _, rfl⟩ := List.mem_map.mp htot
            let b_any : Fin mB := ⟨0, hmB⟩
            have hb_false := hall ⟨homVar a b_any, true⟩
              (List.mem_map.mpr ⟨b_any, List.mem_finRange b_any, rfl⟩)
            obtain ⟨b₀, hfa, _⟩ := hcompat a b_any false hb_false
            have hb₀_false := hall ⟨homVar a b₀, true⟩
              (List.mem_map.mpr ⟨b₀, List.mem_finRange b₀, rfl⟩)
            obtain ⟨b₁, hfa₁, hval₁⟩ := hcompat a b₀ false hb₀_false
            rw [hfa] at hfa₁
            have heq := Option.some.inj hfa₁
            subst heq
            simp at hval₁
          · obtain ⟨a, _, hb₁_fl⟩ := List.mem_flatMap.mp hexcl
            obtain ⟨b₁, _, hb₂_map⟩ := List.mem_flatMap.mp hb₁_fl
            obtain ⟨b₂, hb₂_f, rfl⟩ := List.mem_map.mp hb₂_map
            have hne : b₁ ≠ b₂ := of_decide_eq_true (List.mem_filter.mp hb₂_f).2
            have ht1 := hall ⟨homVar a b₁, false⟩ List.mem_cons_self
            have ht2 := hall ⟨homVar a b₂, false⟩
              (List.mem_cons_of_mem _ (List.mem_singleton.mpr rfl))
            obtain ⟨x₁, hfx₁, hv1⟩ := hcompat a b₁ true ht1
            obtain ⟨x₂, hfx₂, hv2⟩ := hcompat a b₂ true ht2
            rw [hfx₁] at hfx₂
            have hx_eq := Option.some.inj hfx₂
            subst hx_eq
            have hb1_eq : b₁ = x₁ := of_decide_eq_true hv1.symm
            have hb2_eq : b₂ = x₁ := of_decide_eq_true hv2.symm
            exact hne (hb1_eq.trans hb2_eq.symm)
        · obtain ⟨t, ht_in, rfl⟩ := List.mem_map.mp hforb
          apply R.consistent hf_mem t ht_in
          intro ab hab
          have htab := hall ⟨homVar ab.1 ab.2, false⟩ (List.mem_map.mpr ⟨ab, hab, rfl⟩)
          obtain ⟨b₀, hfb₀, hv⟩ := hcompat ab.1 ab.2 true htab
          have heq : ab.2 = b₀ := of_decide_eq_true hv.symm
          subst heq
          exact hfb₀
  downward_closed := by
    rintro ρ' ρ ⟨hcard, f, hf_mem, hcompat⟩ hsub
    exact ⟨Nat.le_trans (assignCard_mono_of_subAssign hsub) hcard,
      f, hf_mem, fun a b val h' => hcompat a b val (hsub (homVar a b) val h')⟩
  forth := by
    rintro ρ u ⟨hcard_le, f, hf_mem, hcompat⟩ hcard_lt
    have hk : assignCard ρ ≤ k := Nat.le_of_succ_le_succ hcard_lt
    cases hru : ρ u with
    | some bval =>
        refine ⟨bval, ?_⟩
        rw [assignSet_eq_self_of_some hru]
        exact ⟨hcard_le, f, hf_mem, hcompat⟩
    | none =>
        let ab := decodeHomVar hmB u
        have hu_eq : homVar ab.1 ab.2 = u := homVar_decodeHomVar hmB u
        -- Restrict `f` to `projA := dedupLits ((assignDom ρ).map (fun w => (decodeHomVar hmB w).1))`
        let projA := dedupLits ((assignDom ρ).map fun w => (decodeHomVar hmB w).1)
        let f₀ : Fin mA → Option (Fin mB) := fun a => if memBool a projA then f a else none
        have hf₀_sub : ∀ a b, f₀ a = some b → f a = some b := by
          intro a b h
          dsimp only [f₀] at h
          split_ifs at h
          exact h
        have hf₀_mem : R.mem f₀ := R.downward hf_mem hf₀_sub
        have hf₀_len : (relDom f₀).length ≤ k := by
          have hsub_dom : ∀ a ∈ relDom f₀, a ∈ projA := by
            intro a ha
            dsimp only [relDom] at ha
            have hs := (List.mem_filter.mp ha).2
            dsimp only [f₀] at hs
            cases hm : memBool a projA with
            | false => rw [hm] at hs; cases hs
            | true => exact memBool_true_iff_local.mp hm
          have h1 := nodup_length_le_of_subset (relDom f₀) projA
            ((List.nodup_finRange mA).filter _) hsub_dom
          have h2 := length_dedupLits_le ((assignDom ρ).map fun w => (decodeHomVar hmB w).1)
          rw [List.length_map] at h2
          exact Nat.le_trans h1 (Nat.le_trans h2 hk)
        -- If `f₀ ab.1 = some b*`, keep `f₀`; else extend `f₀` at `ab.1` via `R.forth`
        have hex_ext : ∃ (f₁ : Fin mA → Option (Fin mB)) (b_star : Fin mB),
            R.mem f₁ ∧ f₁ ab.1 = some b_star ∧
            ∀ a b₀, f₀ a = some b₀ → f₁ a = some b₀ := by
          cases hfa : f₀ ab.1 with
          | some b_star =>
              exact ⟨f₀, b_star, hf₀_mem, hfa, fun _ _ h => h⟩
          | none =>
              obtain ⟨b_star, hf₁_mem⟩ := R.forth ab.1 hf₀_mem (Nat.succ_le_succ hf₀_len)
              refine ⟨fun x => if x = ab.1 then some b_star else f₀ x, b_star, hf₁_mem,
                by simp only [↓reduceIte], fun a b₀ ha => ?_⟩
              by_cases heq : a = ab.1
              · subst heq; rw [hfa] at ha; cases ha
              · simp only [heq, ↓reduceIte]; exact ha
        obtain ⟨f₁, b_star, hf₁_mem, hf₁_ab, hf₁_ext⟩ := hex_ext
        let chosenVal : Bool := decide (ab.2 = b_star)
        refine ⟨chosenVal,
          Nat.le_trans (assignCard_assignSet_le ρ u chosenVal) hcard_lt,
          f₁, hf₁_mem, fun a b val hset => ?_⟩
        by_cases huv : homVar a b = u
        · rw [huv, assignSet_self] at hset
          have hval : chosenVal = val := Option.some.inj hset
          rw [← hu_eq] at huv
          obtain ⟨ha_eq, hb_eq⟩ := homVar_inj huv
          subst ha_eq hb_eq hval
          exact ⟨b_star, hf₁_ab, rfl⟩
        · rw [assignSet_ne ρ huv] at hset
          obtain ⟨b₀, hfb₀, hv⟩ := hcompat a b val hset
          have hw_dom : homVar a b ∈ assignDom ρ := by
            rw [mem_assignDom_iff, hset]; rfl
          have ha_proj : a ∈ projA := by
            refine mem_dedupLits.mpr (List.mem_map.mpr ⟨homVar a b, hw_dom, ?_⟩)
            have hdec := homVar_decodeHomVar hmB (homVar a b)
            exact (homVar_inj hdec).1
          have hf₀_a : f₀ a = some b₀ := by
            dsimp only [f₀]
            rw [memBool_true_iff_local.mpr ha_proj]
            exact hfb₀
          exact ⟨b₀, hf₁_ext a b₀ hf₀_a, hv⟩

private theorem pebble_all_b_for_a {mA mB p : Nat} {I : RelHomInstance mA mB}
    (H : KConsistencyFamily (homCNF I) (p * mB)) :
    ∀ (bs : List (Fin mB)), bs.Nodup →
      ∀ (a : Fin mA) {ρ₀ : PartialAssign (mA * mB)},
        H.mem ρ₀ →
        (∀ b ∈ bs, ρ₀ (homVar a b) = none) →
        assignCard ρ₀ + bs.length ≤ p * mB →
        ∃ ρ_end : PartialAssign (mA * mB),
          H.mem ρ_end ∧ SubAssign ρ₀ ρ_end ∧
          ∀ b ∈ bs, (ρ_end (homVar a b)).isSome = true
  | [], _, _, ρ₀, hρ₀, _, _ =>
      ⟨ρ₀, hρ₀, SubAssign.refl ρ₀, fun _ h => nomatch h⟩
  | b :: rest, hnd, a, ρ₀, hρ₀, hnone, hbudget => by
      obtain ⟨hb_nin, hrest_nd⟩ := List.nodup_cons.mp hnd
      have hb_none : ρ₀ (homVar a b) = none := hnone b List.mem_cons_self
      have hlt : assignCard ρ₀ + 1 ≤ p * mB := by
        simp only [List.length_cons] at hbudget; omega
      obtain ⟨vbit, hρ₁⟩ := H.forth (homVar a b) hρ₀ hlt
      let ρ₁ := assignSet ρ₀ (homVar a b) vbit
      have hsub₁ : SubAssign ρ₀ ρ₁ := subAssign_assignSet_of_none hb_none vbit
      have hcard₁ : assignCard ρ₁ = assignCard ρ₀ + 1 :=
        assignCard_assignSet_of_none hb_none vbit
      have hnone₁ : ∀ b' ∈ rest, ρ₁ (homVar a b') = none := by
        intro b' hb'
        have hne_b : b' ≠ b := fun heq => hb_nin (heq ▸ hb')
        have hne_v : homVar a b' ≠ homVar a b := fun heq => hne_b (homVar_inj heq).2
        dsimp only [ρ₁]
        rw [assignSet_ne ρ₀ hne_v]
        exact hnone b' (List.mem_cons_of_mem b hb')
      have hbudget₁ : assignCard ρ₁ + rest.length ≤ p * mB := by
        simp only [List.length_cons] at hbudget; omega
      obtain ⟨ρ_end, hmem_end, hsub_end, hall_end⟩ :=
        pebble_all_b_for_a H rest hrest_nd a hρ₁ hnone₁ hbudget₁
      refine ⟨ρ_end, hmem_end, hsub₁.trans hsub_end, fun b' hb' => ?_⟩
      rcases List.mem_cons.mp hb' with rfl | hmem
      · rw [hsub_end (homVar a b') vbit (assignSet_self ρ₀ (homVar a b') vbit)]; rfl
      · exact hall_end b' hmem

/-- **Atserias–Dalmau Theorem 4 Converse (`homCNF_kConsistency_gives_relKConsistency`):**
Any propositional `(p * mB)`-consistency family on `homCNF I` induces a relational
`p`-consistency family `RelKConsistency I p`! -/
def homCNF_kConsistency_gives_relKConsistency {mA mB p : Nat} {I : RelHomInstance mA mB}
    (H : KConsistencyFamily (homCNF I) (p * mB)) : RelKConsistency I p where
  mem f :=
    (relDom f).length ≤ p ∧
    ∃ ρ : PartialAssign (mA * mB),
      H.mem ρ ∧
      ∀ (a : Fin mA) (b₀ : Fin mB), f a = some b₀ →
        ∀ b : Fin mB, ρ (homVar a b) = some (decide (b = b₀))
  witness := fun _ => none
  witness_mem := by
    have hdom0 : relDom (fun (_ : Fin mA) => (none : Option (Fin mB))) = [] :=
      List.filter_eq_nil_iff.mpr fun _ _ => by simp
    exact ⟨by rw [hdom0]; exact Nat.zero_le p,
      emptyAssign (mA * mB), H.emptyAssign_mem, fun _ _ h => by cases h⟩
  card_le h := h.1
  consistent := by
    rintro f ⟨_, ρ, hρ_mem, henc⟩ t ht_in hall_t
    have hlc := (locallyConsistent_iff (homCNF I) ρ).mp (H.locally_consistent hρ_mem)
    let cl : Clause (mA * mB) := t.map fun ab => ⟨homVar ab.1 ab.2, false⟩
    have hcl_in : cl ∈ homCNF I :=
      List.mem_append_right _ (List.mem_map.mpr ⟨t, ht_in, rfl⟩)
    have hfc : cl.falsifiedBy ρ = true := by
      rw [Clause.falsifiedBy_iff]
      intro lt hlt
      obtain ⟨ab, hab, rfl⟩ := List.mem_map.mp hlt
      simp only [Bool.not_false]
      have htrue := henc ab.1 ab.2 (hall_t ab hab) ab.2
      simpa using htrue
    rw [hlc cl hcl_in] at hfc; cases hfc
  downward := by
    rintro f' f ⟨hlen, ρ, hρ_mem, henc⟩ hsub
    have hdom_sub : ∀ a ∈ relDom f', a ∈ relDom f := by
      intro a ha
      dsimp only [relDom] at ha ⊢
      rw [List.mem_filter] at ha ⊢
      refine ⟨ha.1, ?_⟩
      cases hfa' : f' a with
      | none => rw [hfa'] at ha; cases ha.2
      | some b => rw [hsub a b hfa']; rfl
    have hlen' : (relDom f').length ≤ p :=
      Nat.le_trans
        (nodup_length_le_of_subset _ _ ((List.nodup_finRange mA).filter _) hdom_sub)
        hlen
    exact ⟨hlen', ρ, hρ_mem, fun a b₀ h' => henc a b₀ (hsub a b₀ h')⟩
  forth := by
    rintro f a ⟨hlen, ρ, hρ_mem, henc⟩ hlt
    cases hfa : f a with
    | some b₀ =>
        refine ⟨b₀, ?_⟩
        have heq_f : (fun x => if x = a then some b₀ else f x) = f := by
          funext x
          by_cases hxa : x = a
          · subst hxa; simp only [↓reduceIte, hfa]
          · simp only [hxa, ↓reduceIte]
        rw [heq_f]
        exact ⟨hlen, ρ, hρ_mem, henc⟩
    | none =>
        -- Restrict `ρ` to `S := (relDom f).flatMap (fun x => (List.finRange mB).map (homVar x))`
        let S := (relDom f).flatMap fun x => (List.finRange mB).map (homVar x)
        let ρ₀ := assignRestrict ρ S
        have hρ₀_mem : H.mem ρ₀ := H.downward_closed hρ_mem (assignRestrict_subAssign ρ S)
        have hS_len : S.length ≤ (relDom f).length * mB := by
          dsimp only [S]
          have hfl : ∀ (xs : List (Fin mA)),
              (xs.flatMap fun x => (List.finRange mB).map (homVar x)).length = xs.length * mB := by
            intro xs
            induction xs with
            | nil => simp only [List.flatMap_nil, List.length_nil, Nat.zero_mul]
            | cons x rest ih =>
                rw [List.flatMap_cons, List.length_append, List.length_map, List.length_finRange,
                  ih, List.length_cons, Nat.succ_mul, Nat.add_comm]
          rw [hfl]
        have hcard₀ : assignCard ρ₀ ≤ (relDom f).length * mB :=
          Nat.le_trans (assignCard_assignRestrict_le ρ S) hS_len
        have ha_not_S : ∀ b : Fin mB, homVar a b ∉ S := by
          intro b hmem
          obtain ⟨x, hx_dom, hb_map⟩ := List.mem_flatMap.mp hmem
          obtain ⟨b', _, heq⟩ := List.mem_map.mp hb_map
          obtain ⟨hax, _⟩ := homVar_inj heq
          subst hax
          dsimp only [relDom] at hx_dom
          have hs := (List.mem_filter.mp hx_dom).2
          rw [hfa] at hs; cases hs
        have hnone₀ : ∀ b ∈ List.finRange mB, ρ₀ (homVar a b) = none :=
          fun b _ => assignRestrict_of_not_mem ρ (ha_not_S b)
        have hbudget : assignCard ρ₀ + (List.finRange mB).length ≤ p * mB := by
          rw [List.length_finRange]
          have hmul : ((relDom f).length + 1) * mB ≤ p * mB := Nat.mul_le_mul_right mB hlt
          rw [Nat.add_mul, Nat.one_mul] at hmul
          omega
        obtain ⟨ρ_end, hmem_end, hsub_end, hall_some⟩ :=
          pebble_all_b_for_a H (List.finRange mB) (List.nodup_finRange mB) a
            hρ₀_mem hnone₀ hbudget
        -- Extract unique `b_star : Fin mB` with `ρ_end (homVar a b_star) = some true`
        have hex_true : ∃ b_star : Fin mB, ρ_end (homVar a b_star) = some true := by
          let cl_tot : Clause (mA * mB) := (List.finRange mB).map fun b => ⟨homVar a b, true⟩
          have htot_in : cl_tot ∈ homCNF I :=
            List.mem_append_left _ (List.mem_append_left _
              (List.mem_map.mpr ⟨a, List.mem_finRange a, rfl⟩))
          have hnf := (locallyConsistent_iff (homCNF I) ρ_end).mp
            (H.locally_consistent hmem_end) cl_tot htot_in
          cases hfind : (List.finRange mB).find? (fun b => ρ_end (homVar a b) == some true) with
          | some b_star =>
              exact ⟨b_star, eq_of_beq (List.find?_some (p := fun b => ρ_end (homVar a b) == some true) hfind)⟩
          | none =>
              exfalso
              have hfc : cl_tot.falsifiedBy ρ_end = true := by
                rw [Clause.falsifiedBy_iff]
                intro lt hlt
                obtain ⟨b, hb_in, rfl⟩ := List.mem_map.mp hlt
                have hnot_true := List.find?_eq_none.mp hfind b hb_in
                have hsome := hall_some b hb_in
                cases hrb : ρ_end (homVar a b) with
                | none => rw [hrb] at hsome; cases hsome
                | some val =>
                    cases val
                    · rfl
                    · rw [hrb] at hnot_true; simp at hnot_true
              rw [hnf] at hfc; cases hfc
        obtain ⟨b_star, hb_star⟩ := hex_true
        let f' : Fin mA → Option (Fin mB) := fun x => if x = a then some b_star else f x
        have hdom_sub : ∀ x ∈ relDom f', x ∈ a :: relDom f := by
          intro x hx
          by_cases hxa : x = a
          · subst hxa; exact List.mem_cons_self
          · refine List.mem_cons_of_mem a ?_
            dsimp only [relDom, f'] at hx ⊢
            rw [List.mem_filter] at hx ⊢
            simp only [hxa, ↓reduceIte] at hx
            exact hx
        have hlen' : (relDom f').length ≤ p := by
          have hle := nodup_length_le_of_subset (relDom f') (a :: relDom f)
            ((List.nodup_finRange mA).filter _) hdom_sub
          rw [List.length_cons] at hle
          omega
        refine ⟨b_star, hlen', ρ_end, hmem_end, fun x b₀ hfx b => ?_⟩
        dsimp only [f'] at hfx
        by_cases hxa : x = a
        · subst hxa
          simp only [↓reduceIte, Option.some.injEq] at hfx
          subst hfx
          by_cases hbb : b = b_star
          · subst hbb
            simp only [decide_true]
            exact hb_star
          · simp only [decide_eq_false hbb]
            have hsome := hall_some b (List.mem_finRange b)
            cases hrb : ρ_end (homVar x b) with
            | none => rw [hrb] at hsome; cases hsome
            | some val =>
                cases val with
                | false => rfl
                | true =>
                    exfalso
                    -- Pairwise exclusion clause `[¬x_{x, b_star}, ¬x_{x, b}]` in `homCNF I`
                    let cl_ex : Clause (mA * mB) :=
                      [⟨homVar x b_star, false⟩, ⟨homVar x b, false⟩]
                    have hex_in : cl_ex ∈ homCNF I := by
                      refine List.mem_append_left _ (List.mem_append_right _ ?_)
                      refine List.mem_flatMap.mpr ⟨x, List.mem_finRange x, ?_⟩
                      refine List.mem_flatMap.mpr ⟨b_star, List.mem_finRange b_star, ?_⟩
                      refine List.mem_map.mpr ⟨b, List.mem_filter.mpr
                        ⟨List.mem_finRange b, decide_eq_true (Ne.symm hbb)⟩, rfl⟩
                    have hnf := (locallyConsistent_iff (homCNF I) ρ_end).mp
                      (H.locally_consistent hmem_end) cl_ex hex_in
                    have hfc : cl_ex.falsifiedBy ρ_end = true := by
                      rw [Clause.falsifiedBy_iff]
                      intro lt hlt
                      rcases List.mem_cons.mp hlt with rfl | h2
                      · exact hb_star
                      · obtain rfl := List.mem_singleton.mp h2
                        exact hrb
                    rw [hnf] at hfc; cases hfc
        · simp only [hxa, ↓reduceIte] at hfx
          have hx_dom : x ∈ relDom f := by
            dsimp only [relDom]
            exact List.mem_filter.mpr ⟨List.mem_finRange x, by rw [hfx]; rfl⟩
          have hw_S : homVar x b ∈ S :=
            List.mem_flatMap.mpr ⟨x, hx_dom, List.mem_map.mpr ⟨b, List.mem_finRange b, rfl⟩⟩
          have hρ₀_val : ρ₀ (homVar x b) = some (decide (b = b₀)) := by
            dsimp only [ρ₀]
            rw [assignRestrict_of_mem ρ hw_S]
            exact henc x b₀ hfx b
          exact hsub_end (homVar x b) (decide (b = b₀)) hρ₀_val

/-- **Atserias–Dalmau Theorem 4 / Berkholz Relational Pebble Duality (`relPebble_to_narrowWidth_duality`):**
For any finite relational homomorphism pebble instance `I : RelHomInstance mA mB` (`0 < mB`):
1. `Nonempty (RelKConsistency I (k + 1)) → ¬ HasNarrowWidthRefutation (homCNF I) k`, and
2. for `1 ≤ p`, `¬ HasNarrowWidthRefutation (homCNF I) (p * mB - 1) → Nonempty (RelKConsistency I p)`. -/
theorem relPebble_to_narrowWidth_duality {mA mB : Nat} (I : RelHomInstance mA mB) (hmB : 0 < mB) :
    (∀ k : Nat, Nonempty (RelKConsistency I (k + 1)) → ¬ HasNarrowWidthRefutation (homCNF I) k) ∧
    (∀ p : Nat, 1 ≤ p → ¬ HasNarrowWidthRefutation (homCNF I) (p * mB - 1) →
      Nonempty (RelKConsistency I p)) := by
  refine ⟨fun k ⟨R⟩ => kConsistencyFamily_blocks_narrow_refutation
    (relKConsistency_gives_homCNF_kConsistency hmB R), fun p hp hno => ?_⟩
  have hpos : 1 ≤ p * mB := Nat.mul_pos hp hmB
  have hsucc : (p * mB - 1) + 1 = p * mB := by omega
  obtain ⟨H⟩ := no_width_k_refutation_implies_kConsistencyFamily hno
  rw [hsucc] at H
  exact ⟨homCNF_kConsistency_gives_relKConsistency H⟩

end PNP.BerkholzResolutionWidthHardness
