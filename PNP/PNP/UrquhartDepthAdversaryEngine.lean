/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.ResolutionDepthAndSearchTreeCore
import PNP.BSWWidthSizeAndExpanderRes

/-!
# Urquhart–Pudlák Resolution Depth Adversary Engine & Restriction / Expansion Lifting

Formalizes the adaptive Prover–Delayer adversary engine for propositional Resolution proof depth
(Urquhart 2011; Pudlák–Impagliazzo 2000; Esteban–Torán 2001; Ben-Sasson–Wigderson 2001) strictly
within `[propext, Quot.sound]` (`100%` `Classical.choice`-free):

1. **Adaptive Depth Adversaries & Exact Duality (`Section 1`):**
   - `DepthAdversary cnf d`: an adaptive strategy maintaining a consistent partial-assignment
     invariant across `d` variable queries without falsifying any clause of `cnf`, with ergonomic
     invariant constructors (`DepthAdversary.ofBoundedInvariant`, `DepthAdversary.weakenBudget`,
     `DepthAdversary.ofDelayerStrategy`).
   - **Soundness (`depth_lb_of_adversary`):** any `DepthAdversary cnf d` forces every `SearchDT`,
     `TreeResProof`, and `DAGResProof` of `cnf` to have depth/height strictly exceeding `d`
     (`d + 1 ≤ dagResDepth π`).
   - **Completeness (`adversary_of_no_depth_refutation`) & Exact Duality (`depth_adversary_duality`):**
     absence of a depth-`≤ d` refutation constructively produces a `DepthAdversary cnf d`, giving
     `HasDAGResDepth cnf d ↔ IsEmpty (DepthAdversary cnf d)`.

2. **Bottleneck Restriction, Sub-Formula Monotonicity, & Projection Lifting (`Section 2`):**
   - `restrictClause`, `restrictCNF`, and `restrictDPLLTree`: partial-assignment restriction
     preserves `SearchDT` validity without increasing height (`dagResDepth_restrict_le`).
   - `depthAdversary_lift_restriction`: any `DepthAdversary (restrictCNF ρ cnf) d` lifts
     constructively to a `DepthAdversary cnf d`, formalizing Urquhart's bottleneck restriction
     principle for resolution depth.
   - Sub-formula monotonicity (`dagResDepth_mono_subset`, `depthAdversary_mono_subset`) and
     variable-projection depth lifting (`projectDPLLTree`, `depthAdversary_lift_projection`).

3. **`(k + 1)`-Consistency, Tseitin Expansion, & Boundary-Expander Depth Lifting (`Section 3`):**
   - `depthAdversary_of_kConsistencyFamily`: every Atserias–Dalmau `KConsistencyFamily cnf (k + 1)`
     constructively yields a `DepthAdversary cnf (k + 1)`, directly proving depth `≥ k + 2`.
   - `tseitin_expansion_depth_lb`: balanced-cut edge expansion `≥ E` on a connected odd-charge
     `TseitinGraph` forces `E ≤ dagResDepth π` (and `E + 1 ≤ dagResDepth π` when `maxDeg < E`),
     with an explicit `DepthAdversary (tseitinCNF G charge) (E - 1)`.
   - `boundaryExpander_f2System_depth_lb`: `(r, c)`-boundary-expanding `𝔽₂` linear systems force
     resolution depth `≥ c * (r / 2 + 1)` and exhibit a matching `DepthAdversary`.

## References

- Alasdair Urquhart (2011), *The Depth of Resolution Proofs*, Studia Logica 99(1–3), 349–364,
  `doi:10.1007/s11225-011-9356-9`.
- Pavel Pudlák and Russell Impagliazzo (2000), *A lower bound for DLL algorithms for k-SAT*,
  SODA 2000, 128–136.
- Eli Ben-Sasson and Avi Wigderson (2001), *Short proofs are narrow — resolution made simple*,
  J. ACM 48(2), 149–169.
- Albert Atserias and Víctor Dalmau (2008), *A combinatorial characterization of resolution
  width*, J. Comput. System Sci. 74(3), 323–334.
-/

set_option maxHeartbeats 1600000
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

namespace PNP.UrquhartDepthAdversaryEngine

open PNP.FiniteSearch
open PNP.PigeonholeTreeResolution hiding Word nodup_length_le_of_subset
open PNP.DAGResolutionWidthSize
open PNP.ExistentialPebbleConsistencyCore
open PNP.AtseriasDalmauWidthDuality
open PNP.BSWWidthSizeAndExpanderRes
open PNP.ExtendedFregeTFNPWitnessing hiding Word
open PNP.AC02FregeWRPBarrier hiding Word
open PNP.ABSRWGenerator
open PNP.BoundaryExpanderKCNFCore
open PNP.ResolutionDepthAndSearchTreeCore

/-! ## Section 1: Adaptive Depth Adversaries & Exact Adversary Duality -/

/-- **Adaptive Resolution Depth Adversary (`DepthAdversary cnf d`):**
An adversary strategy that starts from `emptyAssign n` with remaining query budget `≥ d`,
maintains a state invariant `Inv` guaranteeing no clause of `cnf` is falsified by `assignOf s`,
and can answer every adaptive query to an unassigned variable `v` with some Boolean `b` while
decreasing `rem` by at most `1`. -/
structure DepthAdversary {n : Nat} (cnf : CNF n) (d : Nat) where
  -- Internal adversary state type.
  State : Type
  -- Initial state at the root of the search game.
  init : State
  -- Partial assignment exposed to the Prover at each state.
  assignOf : State → PartialAssign n
  -- Remaining query budget from each state.
  rem : State → Nat
  -- Adversary invariant preserved across all adaptive responses.
  Inv : State → Prop
  -- Initial state satisfies `Inv`.
  init_inv : Inv init
  -- Initial partial assignment is `emptyAssign n`.
  init_assign : assignOf init = emptyAssign n
  -- Initial remaining budget is at least `d`.
  init_rem : d ≤ rem init
  -- No valid adversary state falsifies any clause of `cnf`.
  no_falsified : ∀ s, Inv s → CNF.hasFalsifiedClause (assignOf s) cnf = false
  -- Adaptive response step: whenever `0 < rem s` and `v` is unassigned, there is a Boolean
  -- reply `b` advancing to a valid state `s'` with `rem s - 1 ≤ rem s'`.
  respond : ∀ s, Inv s → 0 < rem s → ∀ v : Fin n, assignOf s v = none →
    ∃ (b : Bool) (s' : State),
      Inv s' ∧ assignOf s' = assignSet (assignOf s) v b ∧ rem s - 1 ≤ rem s'

/-- Budget monotonicity: a `DepthAdversary cnf d₂` restricts to any smaller budget `d₁ ≤ d₂`. -/
def DepthAdversary.weakenBudget {n d₁ d₂ : Nat} {cnf : CNF n}
    (hle : d₁ ≤ d₂) (A : DepthAdversary cnf d₂) : DepthAdversary cnf d₁ where
  State := A.State
  init := A.init
  assignOf := A.assignOf
  rem := A.rem
  Inv := A.Inv
  init_inv := A.init_inv
  init_assign := A.init_assign
  init_rem := Nat.le_trans hle A.init_rem
  no_falsified := A.no_falsified
  respond := A.respond

/-- Stateless invariant constructor: any predicate `Inv : PartialAssign n → Prop` holding on
`emptyAssign n`, forbidding falsified clauses whenever `assignCard ρ ≤ d`, and closed under
single-variable adaptive extension when `assignCard ρ < d`, yields a `DepthAdversary cnf d`. -/
def DepthAdversary.ofBoundedInvariant {n : Nat} (cnf : CNF n) (d : Nat)
    (Inv : PartialAssign n → Prop)
    (hinit : Inv (emptyAssign n))
    (hno : ∀ ρ, Inv ρ → assignCard ρ ≤ d → CNF.hasFalsifiedClause ρ cnf = false)
    (hstep : ∀ ρ, Inv ρ → assignCard ρ < d → ∀ v : Fin n, ρ v = none →
      ∃ b : Bool, Inv (assignSet ρ v b)) :
    DepthAdversary cnf d where
  State := PartialAssign n
  init := emptyAssign n
  assignOf := id
  rem ρ := d - assignCard ρ
  Inv ρ := Inv ρ ∧ assignCard ρ ≤ d
  init_inv := ⟨hinit, by simp⟩
  init_assign := rfl
  init_rem := by simp
  no_falsified ρ h := hno ρ h.1 h.2
  respond ρ h hpos v hv := by
    have hv' : ρ v = none := hv
    have hlt : assignCard ρ < d := by omega
    obtain ⟨b, hb⟩ := hstep ρ h.1 hlt v hv'
    have hcard := assignCard_assignSet_of_none hv' b
    exact ⟨b, assignSet ρ v b, ⟨hb, by omega⟩, rfl, by omega⟩

/-- Lifting a Pudlák–Impagliazzo `DelayerStrategy cnf` into a `DepthAdversary cnf d`:
any valid starting state `s₀` with `assignOf s₀ = emptyAssign n` and potential `d < D.pot s₀`
sustains at least `d` adaptive queries without falsifying any clause of `cnf`. -/
def DepthAdversary.ofDelayerStrategy {n d : Nat} {cnf : CNF n}
    (D : DelayerStrategy cnf) (s₀ : D.State)
    (hinv₀ : D.Inv s₀) (hassign₀ : D.assignOf s₀ = emptyAssign n)
    (hpot₀ : d < D.pot s₀) :
    DepthAdversary cnf d where
  State := D.State
  init := s₀
  assignOf := D.assignOf
  rem s := D.pot s - 1
  Inv s := D.Inv s ∧ 0 < D.pot s
  init_inv := ⟨hinv₀, by omega⟩
  init_assign := hassign₀
  init_rem := by omega
  no_falsified s h := D.no_falsified s h.1 h.2
  respond s h hpos v hv := by
    rcases D.move s h.1 h.2 v hv with
      ⟨s₀', hs₀', ha₀', hp₀'⟩ | ⟨s₁', hs₁', ha₁', hp₁'⟩ |
        ⟨s₀', _, hs₀', _, ha₀', _, hp₀', _⟩
    · exact ⟨false, s₀', ⟨hs₀', by omega⟩, ha₀', by omega⟩
    · exact ⟨true, s₁', ⟨hs₁', by omega⟩, ha₁', by omega⟩
    · exact ⟨false, s₀', ⟨hs₀', by omega⟩, ha₀', by omega⟩

/-- Core inductive soundness: from any valid state `s` of `A : DepthAdversary cnf d`, every valid
`DPLLTree` under `A.assignOf s` has height strictly exceeding `A.rem s`. -/
theorem dpllTree_height_gt_of_adversary {n d : Nat} {cnf : CNF n}
    (A : DepthAdversary cnf d) (t : DPLLTree n) (s : A.State)
    (hs : A.Inv s) (hv : t.isValid cnf (A.assignOf s) = true) :
    A.rem s < searchDTHeight t := by
  induction t generalizing s with
  | falsified c =>
      exfalso
      simp only [DPLLTree.isValid, Bool.and_eq_true, decide_eq_true_eq] at hv
      have hfal : CNF.hasFalsifiedClause (A.assignOf s) cnf = true :=
        List.any_eq_true.mpr ⟨c, hv.1, hv.2⟩
      have hno := A.no_falsified s hs
      rw [hfal] at hno; cases hno
  | branch v l r ihL ihR =>
      simp only [DPLLTree.isValid, Bool.and_eq_true, Option.isNone_iff_eq_none] at hv
      obtain ⟨⟨hnone, hlv⟩, hrv⟩ := hv
      cases hr : A.rem s with
      | zero =>
          dsimp only [searchDTHeight]; omega
      | succ k =>
          obtain ⟨b, s', hs', ha', hrem'⟩ := A.respond s hs (by omega) v hnone
          dsimp only [searchDTHeight]
          cases b with
          | false =>
              have ih := ihL s' hs' (ha' ▸ hlv)
              omega
          | true =>
              have ih := ihR s' hs' (ha' ▸ hrv)
              omega

/-- **Adversary Depth Lower Bound (`depth_lb_of_adversary`):**
Any `DepthAdversary cnf d` proves that EVERY `SearchDT`, `TreeResProof`, and `DAGResProof` of
`cnf` has height/depth strictly greater than `d` (`d + 1 ≤ depth`), ruling out `HasDAGResDepth cnf d`
and forcing `d < minDAGResDepth cnf` whenever `cnf` is unsatisfiable. -/
theorem depth_lb_of_adversary {n d : Nat} {cnf : CNF n}
    (A : DepthAdversary cnf d) :
    (∀ T : SearchDT cnf, d < searchDTProofHeight T) ∧
      (∀ p : TreeResProof cnf, d < treeResProofHeight p) ∧
      (∀ π : DAGResProof cnf, d < dagResDepth π) ∧
      ¬ HasDAGResDepth cnf d ∧
      (CNF.Unsatisfiable cnf → d < minDAGResDepth cnf) := by
  have hT : ∀ T : SearchDT cnf, d < searchDTProofHeight T := by
    intro T
    have hgt := dpllTree_height_gt_of_adversary A T.tree A.init A.init_inv
      (A.init_assign.symm ▸ T.valid)
    have hrem := A.init_rem
    dsimp only [searchDTProofHeight]
    omega
  have hp : ∀ p : TreeResProof cnf, d < treeResProofHeight p := by
    intro p
    have h1 := hT p.toDPLL
    have h2 := treeResToSearchDT_height_le p
    omega
  have hπ : ∀ π : DAGResProof cnf, d < dagResDepth π := by
    intro π
    have h1 := hp (dagResToTreeRes π)
    have h2 := (dagResToTreeRes_height_and_width_le π).1
    omega
  refine ⟨hT, hp, hπ, fun ⟨π, hle⟩ => by have := hπ π; omega, fun hunsat => ?_⟩
  obtain ⟨πStar, hStar⟩ :=
    exists_dagResProof_eq_minDAGResDepth ((unsat_iff_refutable_le_n cnf).2.2.1.mp hunsat)
  rw [← hStar]
  exact hπ πStar

/-- **Constructive Adversary Completeness (`adversary_of_no_depth_refutation`):**
Whenever `cnf` has no depth-`≤ d` `DAGResProof`, `hasSearchDTDepthBoolAux` constructively defines
a winning `DepthAdversary cnf d` (`100%` choice-free). -/
def adversary_of_no_depth_refutation {n d : Nat} {cnf : CNF n}
    (hno : ¬ HasDAGResDepth cnf d) : DepthAdversary cnf d where
  State := PartialAssign n × Nat
  init := (emptyAssign n, d)
  assignOf s := s.1
  rem s := s.2
  Inv s := hasSearchDTDepthBoolAux cnf s.1 s.2 = false
  init_inv := by
    cases hb : hasSearchDTDepthBool cnf d with
    | false => exact hb
    | true =>
        exfalso
        have h1 := (hasDAGResDepth_iff_hasTreeResHeight_iff_hasSearchDTHeight cnf d).2.2.mpr hb
        have h2 := (hasDAGResDepth_iff_hasTreeResHeight_iff_hasSearchDTHeight cnf d).2.1.mpr h1
        have h3 := (hasDAGResDepth_iff_hasTreeResHeight_iff_hasSearchDTHeight cnf d).1.mpr h2
        exact hno h3
  init_assign := rfl
  init_rem := Nat.le_refl d
  no_falsified s hs := by
    rcases s with ⟨ρ, r⟩
    cases r with
    | zero => exact hs
    | succ r' =>
        dsimp only [hasSearchDTDepthBoolAux] at hs
        exact (Bool.or_eq_false_iff.mp hs).1
  respond s hs hpos v hv := by
    rcases s with ⟨ρ, r⟩
    cases r with
    | zero => omega
    | succ r' =>
        dsimp only at hs hv ⊢
        dsimp only [hasSearchDTDepthBoolAux] at hs
        have hnone_any := (Bool.or_eq_false_iff.mp hs).2
        have hv_false := List.any_eq_false.mp hnone_any v (List.mem_finRange v)
        have hisNone : (ρ v).isNone = true := by rw [hv]; rfl
        rw [hisNone, Bool.true_and] at hv_false
        cases hf : hasSearchDTDepthBoolAux cnf (assignSet ρ v false) r' with
        | false =>
            exact ⟨false, (assignSet ρ v false, r'), hf, rfl, Nat.le_refl r'⟩
        | true =>
            rw [hf, Bool.true_and] at hv_false
            have htf : hasSearchDTDepthBoolAux cnf (assignSet ρ v true) r' = false := by
              cases ht : hasSearchDTDepthBoolAux cnf (assignSet ρ v true) r' with
              | false => rfl
              | true => exact False.elim (hv_false ht)
            exact ⟨true, (assignSet ρ v true, r'), htf, rfl, Nat.le_refl r'⟩

/-- **Exact Resolution Depth–Adversary Duality (`depth_adversary_duality`):**
For every `cnf : CNF n` and depth bound `d : Nat`, existence of a depth-`≤ d` `DAGResProof`,
`TreeResProof`, or `SearchDT` is constructively equivalent to emptiness of `DepthAdversary cnf d`,
and its negation is equivalent to `Nonempty (DepthAdversary cnf d)`. -/
theorem depth_adversary_duality {n : Nat} (cnf : CNF n) (d : Nat) :
    (HasDAGResDepth cnf d ↔ IsEmpty (DepthAdversary cnf d)) ∧
      (¬ HasDAGResDepth cnf d ↔ Nonempty (DepthAdversary cnf d)) ∧
      (HasTreeResHeight cnf d ↔ IsEmpty (DepthAdversary cnf d)) ∧
      (HasSearchDTHeight cnf d ↔ IsEmpty (DepthAdversary cnf d)) := by
  have h1 : HasDAGResDepth cnf d ↔ IsEmpty (DepthAdversary cnf d) := by
    constructor
    · intro h
      exact ⟨fun A => (depth_lb_of_adversary A).2.2.2.1 h⟩
    · intro hemp
      by_cases h : HasDAGResDepth cnf d
      · exact h
      · exact False.elim (hemp.false (adversary_of_no_depth_refutation h))
  have h2 : ¬ HasDAGResDepth cnf d ↔ Nonempty (DepthAdversary cnf d) :=
    ⟨fun hno => ⟨adversary_of_no_depth_refutation hno⟩,
      fun ⟨A⟩ => (depth_lb_of_adversary A).2.2.2.1⟩
  have h3 := (hasDAGResDepth_iff_hasTreeResHeight_iff_hasSearchDTHeight cnf d).1
  have h4 := (hasDAGResDepth_iff_hasTreeResHeight_iff_hasSearchDTHeight cnf d).2.1
  exact ⟨h1, h2, h3.symm.trans h1, (h3.trans h4).symm.trans h1⟩

/-! ## Section 2: Bottleneck Restriction, Sub-Formula Monotonicity, & Projection Lifting -/

/-- Check whether literal `lt` is satisfied by partial assignment `ρ`. -/
def Lit.satisfiedBy {n : Nat} (ρ : PartialAssign n) (lt : Lit n) : Bool :=
  ρ lt.var == some lt.sign

/-- Restrict clause `c` under partial assignment `ρ`: returns `none` if `ρ` satisfies some
literal of `c`, and otherwise `some` of the surviving (unfalsified) literals of `c`. -/
def restrictClause {n : Nat} (ρ : PartialAssign n) (c : Clause n) : Option (Clause n) :=
  if c.any (Lit.satisfiedBy ρ) then none
  else some (c.filter fun lt => !Lit.falsifiedBy ρ lt)

/-- Restrict a CNF formula `cnf` under partial assignment `ρ`, dropping satisfied clauses and
shrinking remaining clauses by deleting falsified literals. -/
def restrictCNF {n : Nat} (ρ : PartialAssign n) (cnf : CNF n) : CNF n :=
  cnf.filterMap (restrictClause ρ)

/-- Combine two partial assignments, preferring `ρ₁` wherever `ρ₁ v` is assigned and falling back
to `ρ₂ v` otherwise. -/
def mergeAssign {n : Nat} (ρ₁ ρ₂ : PartialAssign n) : PartialAssign n :=
  fun v => match ρ₁ v with | some b => some b | none => ρ₂ v

/-- `mergeAssign ρ (emptyAssign n) = ρ`. -/
@[simp] theorem mergeAssign_empty_right {n : Nat} (ρ : PartialAssign n) :
    mergeAssign ρ (emptyAssign n) = ρ := by
  funext v; dsimp only [mergeAssign, emptyAssign]; cases ρ v <;> rfl

/-- If `ρ v = none`, then `mergeAssign (assignSet ρ v b) σ = assignSet (mergeAssign ρ σ) v b`
provided `σ v = none`. -/
theorem mergeAssign_assignSet_left {n : Nat} (ρ σ : PartialAssign n) {v : Fin n} (b : Bool) :
    mergeAssign (assignSet ρ v b) σ = assignSet (mergeAssign ρ σ) v b := by
  funext u
  by_cases huv : u = v
  · subst huv; simp [mergeAssign, assignSet_self]
  · simp [mergeAssign, assignSet_ne _ huv]

/-- If `ρ v = none`, then `mergeAssign ρ (assignSet σ v b) = assignSet (mergeAssign ρ σ) v b`. -/
theorem mergeAssign_assignSet_right {n : Nat} {ρ σ : PartialAssign n} {v : Fin n}
    (hv : ρ v = none) (b : Bool) :
    mergeAssign ρ (assignSet σ v b) = assignSet (mergeAssign ρ σ) v b := by
  funext u
  by_cases huv : u = v
  · subst huv; simp [mergeAssign, hv, assignSet_self]
  · simp [mergeAssign, assignSet_ne _ huv]

/-- If `c` is falsified by `mergeAssign ρ σ`, then `restrictClause ρ c = some c'` for a clause
`c'` falsified by `σ`. -/
theorem restrictClause_falsified_of_merge {n : Nat} {ρ σ : PartialAssign n} {c : Clause n}
    (hfal : Clause.falsifiedBy (mergeAssign ρ σ) c = true) :
    ∃ c', restrictClause ρ c = some c' ∧ Clause.falsifiedBy σ c' = true := by
  have hall := (Clause.falsifiedBy_iff (mergeAssign ρ σ) c).mp hfal
  have hnosat : c.any (Lit.satisfiedBy ρ) = false := by
    rw [List.any_eq_false]
    intro lt hlt
    have hm := hall lt hlt
    dsimp only [mergeAssign] at hm
    cases hρ : ρ lt.var with
    | none => simp [Lit.satisfiedBy, hρ]
    | some b =>
        rw [hρ] at hm
        have hb : b = !lt.sign := Option.some.inj hm
        simp only [Lit.satisfiedBy, hρ, hb]
        cases lt.sign <;> decide
  refine ⟨c.filter (fun lt => !Lit.falsifiedBy ρ lt), ?_, ?_⟩
  · dsimp only [restrictClause]; rw [hnosat]; rfl
  · rw [Clause.falsifiedBy_iff]
    intro lt hlt
    obtain ⟨hmem, hnf⟩ := List.mem_filter.mp hlt
    have hm := hall lt hmem
    dsimp only [mergeAssign] at hm
    cases hρ : ρ lt.var with
    | none => rw [hρ] at hm; exact hm
    | some b =>
        rw [hρ] at hm
        have hb : b = !lt.sign := Option.some.inj hm
        exfalso
        have hfl : Lit.falsifiedBy ρ lt = true := by
          simp [Lit.falsifiedBy, hρ, hb]
        rw [hfl] at hnf; cases hnf

/-- Restrict a `DPLLTree n` under partial assignment `ρ`: branches on variables already fixed by
`ρ` follow the fixed value without adding a query, and falsified leaves map through `restrictClause`. -/
def restrictDPLLTree {n : Nat} (ρ : PartialAssign n) : DPLLTree n → DPLLTree n
  | .falsified c => .falsified ((restrictClause ρ c).getD [])
  | .branch v l r =>
      match ρ v with
      | some false => restrictDPLLTree ρ l
      | some true => restrictDPLLTree ρ r
      | none => .branch v (restrictDPLLTree ρ l) (restrictDPLLTree ρ r)

/-- Restricting a `DPLLTree` never increases its height. -/
theorem restrictDPLLTree_height_le {n : Nat} (ρ : PartialAssign n) (t : DPLLTree n) :
    searchDTHeight (restrictDPLLTree ρ t) ≤ searchDTHeight t := by
  induction t with
  | falsified _ => exact Nat.le_refl 0
  | branch v l r ihL ihR =>
      dsimp only [restrictDPLLTree, searchDTHeight]
      cases ρ v with
      | none =>
          dsimp only [searchDTHeight]; omega
      | some b =>
          cases b
          · dsimp only; omega
          · dsimp only; omega

/-- Restricting a valid `DPLLTree` under `τ` satisfying `SubAssign τ (mergeAssign ρ σ)` and
matching `σ` outside `Dom(ρ)` yields a valid `DPLLTree` for `restrictCNF ρ cnf` under `σ`. -/
theorem restrictDPLLTree_valid {n : Nat} {cnf : CNF n} (ρ : PartialAssign n) :
    ∀ (t : DPLLTree n) (τ σ : PartialAssign n),
      SubAssign τ (mergeAssign ρ σ) →
      (∀ v, ρ v = none → σ v = τ v) →
      t.isValid cnf τ = true →
      (restrictDPLLTree ρ t).isValid (restrictCNF ρ cnf) σ = true
  | .falsified c, τ, σ, hsub, _, hv => by
      simp only [DPLLTree.isValid, Bool.and_eq_true, decide_eq_true_eq] at hv
      have hfal_m : Clause.falsifiedBy (mergeAssign ρ σ) c = true :=
        Clause.falsifiedBy_of_sub hsub hv.2
      obtain ⟨c', hrc, hfal⟩ := restrictClause_falsified_of_merge hfal_m
      dsimp only [restrictDPLLTree]
      rw [hrc]
      simp only [Option.getD_some, DPLLTree.isValid, Bool.and_eq_true, decide_eq_true_eq]
      exact ⟨List.mem_filterMap.mpr ⟨c, hv.1, hrc⟩, hfal⟩
  | .branch v l r, τ, σ, hsub, hagree, hv => by
      simp only [DPLLTree.isValid, Bool.and_eq_true, Option.isNone_iff_eq_none] at hv
      obtain ⟨⟨hnone, hlv⟩, hrv⟩ := hv
      dsimp only [restrictDPLLTree]
      cases hρ : ρ v with
      | some b =>
          have hsub_b : SubAssign (assignSet τ v b) (mergeAssign ρ σ) := by
            intro u b' hu
            by_cases huv : u = v
            · subst huv
              rw [assignSet_self] at hu
              have hb : b = b' := Option.some.inj hu
              subst hb
              dsimp only [mergeAssign]; rw [hρ]
            · rw [assignSet_ne τ huv] at hu
              exact hsub u b' hu
          have hagree_b : ∀ u, ρ u = none → σ u = assignSet τ v b u := by
            intro u hu
            have huv : u ≠ v := fun heq => by subst heq; rw [hρ] at hu; cases hu
            rw [assignSet_ne τ huv]
            exact hagree u hu
          cases b
          · exact restrictDPLLTree_valid ρ l (assignSet τ v false) σ hsub_b hagree_b hlv
          · exact restrictDPLLTree_valid ρ r (assignSet τ v true) σ hsub_b hagree_b hrv
      | none =>
          have hσnone : σ v = none := by rw [hagree v hρ, hnone]
          have hstep : ∀ (b : Bool),
              SubAssign (assignSet τ v b) (mergeAssign ρ (assignSet σ v b)) ∧
              (∀ u, ρ u = none → assignSet σ v b u = assignSet τ v b u) := by
            intro b
            refine ⟨fun u b' hu => ?_, fun u hu => ?_⟩
            · by_cases huv : u = v
              · subst huv
                rw [assignSet_self] at hu
                have hb : b = b' := Option.some.inj hu
                subst hb
                dsimp only [mergeAssign]; rw [hρ, assignSet_self]
              · rw [assignSet_ne τ huv] at hu
                have hm := hsub u b' hu
                dsimp only [mergeAssign] at hm ⊢
                cases hρu : ρ u with
                | some b₀ => rw [hρu] at hm; exact hm
                | none => rw [hρu] at hm; rw [assignSet_ne σ huv]; exact hm
            · by_cases huv : u = v
              · subst huv; simp [assignSet_self]
              · rw [assignSet_ne σ huv, assignSet_ne τ huv]; exact hagree u hu
          simp only [DPLLTree.isValid, Bool.and_eq_true, Option.isNone_iff_eq_none]
          exact ⟨⟨hσnone,
              restrictDPLLTree_valid ρ l (assignSet τ v false) (assignSet σ v false)
                (hstep false).1 (hstep false).2 hlv⟩,
            restrictDPLLTree_valid ρ r (assignSet τ v true) (assignSet σ v true)
              (hstep true).1 (hstep true).2 hrv⟩

/-- Restricting a `SearchDT cnf` under partial assignment `ρ` preserves validity (for
`restrictCNF ρ cnf`) and never increases height. -/
theorem searchDT_restrict {n : Nat} {cnf : CNF n} (ρ : PartialAssign n) (T : SearchDT cnf) :
    ∃ T' : SearchDT (restrictCNF ρ cnf), searchDTProofHeight T' ≤ searchDTProofHeight T :=
  ⟨⟨restrictDPLLTree ρ T.tree,
      restrictDPLLTree_valid ρ T.tree (emptyAssign n) (emptyAssign n)
        (emptyAssign_subAssign _) (fun _ _ => rfl) T.valid⟩,
    restrictDPLLTree_height_le ρ T.tree⟩

/-- **Restriction Depth Contraction (`dagResDepth_restrict_le`):**
Restricting `cnf` by any partial assignment `ρ` never increases minimum resolution depth. -/
theorem dagResDepth_restrict_le {n d : Nat} {cnf : CNF n} (ρ : PartialAssign n)
    (h : HasDAGResDepth cnf d) : HasDAGResDepth (restrictCNF ρ cnf) d := by
  have hT := (hasDAGResDepth_iff_hasTreeResHeight_iff_hasSearchDTHeight cnf d).2.1.mp
    ((hasDAGResDepth_iff_hasTreeResHeight_iff_hasSearchDTHeight cnf d).1.mp h)
  obtain ⟨T, hTh⟩ := hT
  obtain ⟨T', hT'h⟩ := searchDT_restrict ρ T
  have h1 : HasSearchDTHeight (restrictCNF ρ cnf) d := ⟨T', Nat.le_trans hT'h hTh⟩
  exact (hasDAGResDepth_iff_hasTreeResHeight_iff_hasSearchDTHeight _ d).1.mpr
    ((hasDAGResDepth_iff_hasTreeResHeight_iff_hasSearchDTHeight _ d).2.1.mpr h1)

/-- **Bottleneck Restriction Depth-Lifting (`depthAdversary_lift_restriction`):**
Any `DepthAdversary (restrictCNF ρ cnf) d` lifts constructively to a `DepthAdversary cnf d`,
forcing every `DAGResProof`, `TreeResProof`, and `SearchDT` of `cnf` to have depth `> d`. -/
def depthAdversary_lift_restriction {n d : Nat} {cnf : CNF n} (ρ : PartialAssign n)
    (A : DepthAdversary (restrictCNF ρ cnf) d) : DepthAdversary cnf d :=
  adversary_of_no_depth_refutation fun h =>
    (depth_lb_of_adversary A).2.2.2.1 (dagResDepth_restrict_le ρ h)

/-- Sub-formula monotonicity for `DPLLTree`: if `cnf₁ ⊆ cnf₂`, every valid `DPLLTree` for `cnf₁`
is valid for `cnf₂`. -/
theorem dpllTree_valid_mono {n : Nat} {cnf₁ cnf₂ : CNF n}
    (hsub : ∀ c ∈ cnf₁, c ∈ cnf₂) :
    ∀ (t : DPLLTree n) (ρ : PartialAssign n),
      t.isValid cnf₁ ρ = true → t.isValid cnf₂ ρ = true
  | .falsified c, ρ, hv => by
      simp only [DPLLTree.isValid, Bool.and_eq_true, decide_eq_true_eq] at hv ⊢
      exact ⟨hsub c hv.1, hv.2⟩
  | .branch v l r, ρ, hv => by
      simp only [DPLLTree.isValid, Bool.and_eq_true] at hv ⊢
      exact ⟨⟨hv.1.1, dpllTree_valid_mono hsub l _ hv.1.2⟩,
        dpllTree_valid_mono hsub r _ hv.2⟩

/-- Sub-formula monotonicity for resolution depth: adding clauses never increases minimum depth. -/
theorem dagResDepth_mono_subset {n d : Nat} {cnf₁ cnf₂ : CNF n}
    (hsub : ∀ c ∈ cnf₁, c ∈ cnf₂) (h : HasDAGResDepth cnf₁ d) :
    HasDAGResDepth cnf₂ d := by
  have hT := (hasDAGResDepth_iff_hasTreeResHeight_iff_hasSearchDTHeight cnf₁ d).2.1.mp
    ((hasDAGResDepth_iff_hasTreeResHeight_iff_hasSearchDTHeight cnf₁ d).1.mp h)
  obtain ⟨T, hTh⟩ := hT
  have hT₂ : HasSearchDTHeight cnf₂ d :=
    ⟨⟨T.tree, dpllTree_valid_mono hsub T.tree (emptyAssign n) T.valid⟩, hTh⟩
  exact (hasDAGResDepth_iff_hasTreeResHeight_iff_hasSearchDTHeight cnf₂ d).1.mpr
    ((hasDAGResDepth_iff_hasTreeResHeight_iff_hasSearchDTHeight cnf₂ d).2.1.mpr hT₂)

/-- Sub-formula monotonicity for depth adversaries: a `DepthAdversary cnf₂ d` restricts directly
to any sub-formula `cnf₁ ⊆ cnf₂`. -/
def depthAdversary_mono_subset {n d : Nat} {cnf₁ cnf₂ : CNF n}
    (hsub : ∀ c ∈ cnf₁, c ∈ cnf₂) (A : DepthAdversary cnf₂ d) :
    DepthAdversary cnf₁ d where
  State := A.State
  init := A.init
  assignOf := A.assignOf
  rem := A.rem
  Inv := A.Inv
  init_inv := A.init_inv
  init_assign := A.init_assign
  init_rem := A.init_rem
  no_falsified s hs := by
    cases h : CNF.hasFalsifiedClause (A.assignOf s) cnf₁ with
    | false => rfl
    | true =>
        exfalso
        obtain ⟨c, hc1, hfal⟩ := List.any_eq_true.mp h
        have h2 : CNF.hasFalsifiedClause (A.assignOf s) cnf₂ = true :=
          List.any_eq_true.mpr ⟨c, hsub c hc1, hfal⟩
        have hno := A.no_falsified s hs
        rw [h2] at hno; cases hno
  respond := A.respond

/-- Pullback of a partial assignment `σ : PartialAssign N₂` along a variable-projection map
`varMap : Fin N₁ → Sum Bool (Fin N₂)`. -/
def pullAssign {N₁ N₂ : Nat} (varMap : Fin N₁ → Sum Bool (Fin N₂)) (σ : PartialAssign N₂) :
    PartialAssign N₁ :=
  fun v => match varMap v with | Sum.inl b => some b | Sum.inr u => σ u

/-- Project a `DPLLTree N₁` along `varMap : Fin N₁ → Sum Bool (Fin N₂)` using a clause witness map
`clauseWitness : Clause N₁ → Clause N₂`. -/
def projectDPLLTree {N₁ N₂ : Nat} (varMap : Fin N₁ → Sum Bool (Fin N₂))
    (clauseWitness : Clause N₁ → Clause N₂) : DPLLTree N₁ → PartialAssign N₂ → DPLLTree N₂
  | .falsified c, _ => .falsified (clauseWitness c)
  | .branch v l r, σ =>
      match varMap v with
      | Sum.inl false => projectDPLLTree varMap clauseWitness l σ
      | Sum.inl true => projectDPLLTree varMap clauseWitness r σ
      | Sum.inr u =>
          match σ u with
          | some false => projectDPLLTree varMap clauseWitness l σ
          | some true => projectDPLLTree varMap clauseWitness r σ
          | none =>
              .branch u
                (projectDPLLTree varMap clauseWitness l (assignSet σ u false))
                (projectDPLLTree varMap clauseWitness r (assignSet σ u true))

/-- Variable projection never increases `DPLLTree` height. -/
theorem projectDPLLTree_height_le {N₁ N₂ : Nat} (varMap : Fin N₁ → Sum Bool (Fin N₂))
    (clauseWitness : Clause N₁ → Clause N₂) (t : DPLLTree N₁) (σ : PartialAssign N₂) :
    searchDTHeight (projectDPLLTree varMap clauseWitness t σ) ≤ searchDTHeight t := by
  induction t generalizing σ with
  | falsified _ => exact Nat.le_refl 0
  | branch v l r ihL ihR =>
      dsimp only [projectDPLLTree, searchDTHeight]
      cases hvm : varMap v with
      | inl b =>
          cases b
          · dsimp only; have := ihL σ; omega
          · dsimp only; have := ihR σ; omega
      | inr u =>
          dsimp only
          cases hσ : σ u with
          | none =>
              dsimp only [searchDTHeight]
              have := ihL (assignSet σ u false)
              have := ihR (assignSet σ u true)
              omega
          | some b =>
              cases b
              · dsimp only; have := ihL σ; omega
              · dsimp only; have := ihR σ; omega

/-- Validity of `projectDPLLTree` under any clause-witness projection: if every `c ∈ cnf₁`
falsified by `pullAssign varMap σ` maps to a clause `clauseWitness c ∈ cnf₂` falsified by `σ`,
then any valid `DPLLTree` for `cnf₁` under `τ ⊆ pullAssign varMap σ` projects to a valid
`DPLLTree` for `cnf₂` under `σ`. -/
theorem projectDPLLTree_valid {N₁ N₂ : Nat} {cnf₁ : CNF N₁} {cnf₂ : CNF N₂}
    (varMap : Fin N₁ → Sum Bool (Fin N₂)) (clauseWitness : Clause N₁ → Clause N₂)
    (hwit : ∀ (σ : PartialAssign N₂) (c : Clause N₁), c ∈ cnf₁ →
      Clause.falsifiedBy (pullAssign varMap σ) c = true →
      clauseWitness c ∈ cnf₂ ∧ Clause.falsifiedBy σ (clauseWitness c) = true) :
    ∀ (t : DPLLTree N₁) (τ : PartialAssign N₁) (σ : PartialAssign N₂),
      SubAssign τ (pullAssign varMap σ) →
      t.isValid cnf₁ τ = true →
      (projectDPLLTree varMap clauseWitness t σ).isValid cnf₂ σ = true
  | .falsified c, τ, σ, hsub, hv => by
      simp only [DPLLTree.isValid, Bool.and_eq_true, decide_eq_true_eq] at hv
      have hfal := Clause.falsifiedBy_of_sub hsub hv.2
      obtain ⟨hmem, hfc⟩ := hwit σ c hv.1 hfal
      simp only [projectDPLLTree, DPLLTree.isValid, Bool.and_eq_true, decide_eq_true_eq]
      exact ⟨hmem, hfc⟩
  | .branch v l r, τ, σ, hsub, hv => by
      simp only [DPLLTree.isValid, Bool.and_eq_true, Option.isNone_iff_eq_none] at hv
      obtain ⟨⟨_, hlv⟩, hrv⟩ := hv
      dsimp only [projectDPLLTree]
      cases hvm : varMap v with
      | inl b =>
          have hsub_b : SubAssign (assignSet τ v b) (pullAssign varMap σ) := by
            intro w b' hw
            by_cases hwv : w = v
            · subst hwv
              rw [assignSet_self] at hw
              have hb : b = b' := Option.some.inj hw
              subst hb
              simp [pullAssign, hvm]
            · rw [assignSet_ne τ hwv] at hw
              exact hsub w b' hw
          cases b
          · exact projectDPLLTree_valid varMap clauseWitness hwit l (assignSet τ v false) σ hsub_b hlv
          · exact projectDPLLTree_valid varMap clauseWitness hwit r (assignSet τ v true) σ hsub_b hrv
      | inr u =>
          dsimp only
          cases hσ : σ u with
          | some b =>
              have hsub_b : SubAssign (assignSet τ v b) (pullAssign varMap σ) := by
                intro w b' hw
                by_cases hwv : w = v
                · subst hwv
                  rw [assignSet_self] at hw
                  have hb : b = b' := Option.some.inj hw
                  subst hb
                  simp [pullAssign, hvm, hσ]
                · rw [assignSet_ne τ hwv] at hw
                  exact hsub w b' hw
              cases b
              · exact projectDPLLTree_valid varMap clauseWitness hwit l (assignSet τ v false) σ hsub_b hlv
              · exact projectDPLLTree_valid varMap clauseWitness hwit r (assignSet τ v true) σ hsub_b hrv
          | none =>
              dsimp only
              have hsub_b : ∀ b : Bool,
                  SubAssign (assignSet τ v b) (pullAssign varMap (assignSet σ u b)) := by
                intro b w b' hw
                by_cases hwv : w = v
                · subst hwv
                  rw [assignSet_self] at hw
                  have hb : b = b' := Option.some.inj hw
                  subst hb
                  simp [pullAssign, hvm, assignSet_self]
                · rw [assignSet_ne τ hwv] at hw
                  have hm := hsub w b' hw
                  dsimp only [pullAssign] at hm ⊢
                  cases hmw : varMap w with
                  | inl b₀ => simp only [hmw] at hm ⊢; exact hm
                  | inr u' =>
                      simp only [hmw] at hm ⊢
                      have hu' : u' ≠ u := fun heq => by subst heq; rw [hσ] at hm; cases hm
                      rw [assignSet_ne σ hu']; exact hm
              simp only [DPLLTree.isValid, Bool.and_eq_true, Option.isNone_iff_eq_none]
              exact ⟨⟨hσ, projectDPLLTree_valid varMap clauseWitness hwit l
                  (assignSet τ v false) (assignSet σ u false) (hsub_b false) hlv⟩,
                projectDPLLTree_valid varMap clauseWitness hwit r
                  (assignSet τ v true) (assignSet σ u true) (hsub_b true) hrv⟩

/-- **Projection Depth Contraction (`dagResDepth_project_le`):**
Under any clause-witness variable projection `(varMap, clauseWitness)` from `cnf₁` to `cnf₂`,
`HasDAGResDepth cnf₁ d` implies `HasDAGResDepth cnf₂ d`. -/
theorem dagResDepth_project_le {N₁ N₂ d : Nat} {cnf₁ : CNF N₁} {cnf₂ : CNF N₂}
    (varMap : Fin N₁ → Sum Bool (Fin N₂)) (clauseWitness : Clause N₁ → Clause N₂)
    (hwit : ∀ (σ : PartialAssign N₂) (c : Clause N₁), c ∈ cnf₁ →
      Clause.falsifiedBy (pullAssign varMap σ) c = true →
      clauseWitness c ∈ cnf₂ ∧ Clause.falsifiedBy σ (clauseWitness c) = true)
    (h : HasDAGResDepth cnf₁ d) : HasDAGResDepth cnf₂ d := by
  have hT := (hasDAGResDepth_iff_hasTreeResHeight_iff_hasSearchDTHeight cnf₁ d).2.1.mp
    ((hasDAGResDepth_iff_hasTreeResHeight_iff_hasSearchDTHeight cnf₁ d).1.mp h)
  obtain ⟨T, hTh⟩ := hT
  let T₂ : SearchDT cnf₂ :=
    { tree := projectDPLLTree varMap clauseWitness T.tree (emptyAssign N₂)
      valid := projectDPLLTree_valid varMap clauseWitness hwit T.tree
        (emptyAssign N₁) (emptyAssign N₂) (emptyAssign_subAssign _) T.valid }
  have hT₂ : HasSearchDTHeight cnf₂ d :=
    ⟨T₂, Nat.le_trans (projectDPLLTree_height_le varMap clauseWitness T.tree (emptyAssign N₂)) hTh⟩
  exact (hasDAGResDepth_iff_hasTreeResHeight_iff_hasSearchDTHeight cnf₂ d).1.mpr
    ((hasDAGResDepth_iff_hasTreeResHeight_iff_hasSearchDTHeight cnf₂ d).2.1.mpr hT₂)

/-- **Variable-Projection Depth-Adversary Lifting (`depthAdversary_lift_projection`):**
Any `DepthAdversary cnf₂ d` lifts back along a clause-witness variable projection to a
`DepthAdversary cnf₁ d`. -/
def depthAdversary_lift_projection {N₁ N₂ d : Nat} {cnf₁ : CNF N₁} {cnf₂ : CNF N₂}
    (varMap : Fin N₁ → Sum Bool (Fin N₂)) (clauseWitness : Clause N₁ → Clause N₂)
    (hwit : ∀ (σ : PartialAssign N₂) (c : Clause N₁), c ∈ cnf₁ →
      Clause.falsifiedBy (pullAssign varMap σ) c = true →
      clauseWitness c ∈ cnf₂ ∧ Clause.falsifiedBy σ (clauseWitness c) = true)
    (A : DepthAdversary cnf₂ d) : DepthAdversary cnf₁ d :=
  adversary_of_no_depth_refutation fun h =>
    (depth_lb_of_adversary A).2.2.2.1 (dagResDepth_project_le varMap clauseWitness hwit h)

/-! ## Section 3: `(k + 1)`-Consistency, Tseitin Expansion, & Boundary-Expander Depth Lifting -/

/-- **Atserias–Dalmau `(k + 1)`-Consistency → Depth Adversary (`depthAdversary_of_kConsistencyFamily`):**
Every `KConsistencyFamily cnf (k + 1)` constructively yields a `DepthAdversary cnf (k + 1)`,
directly certifying `k + 2 ≤ dagResDepth π` via the adversary engine. -/
def depthAdversary_of_kConsistencyFamily {n k : Nat} {cnf : CNF n}
    (H : KConsistencyFamily cnf (k + 1)) : DepthAdversary cnf (k + 1) where
  State := PartialAssign n
  init := emptyAssign n
  assignOf := id
  rem ρ := (k + 1) - assignCard ρ
  Inv ρ := H.mem ρ
  init_inv := H.emptyAssign_mem
  init_assign := rfl
  init_rem := by simp
  no_falsified ρ hρ := H.locally_consistent hρ
  respond ρ hρ hpos v hv := by
    have hv' : ρ v = none := hv
    have hle : assignCard ρ + 1 ≤ k + 1 := by omega
    obtain ⟨b, hb⟩ := H.forth v hρ hle
    have hcard := assignCard_assignSet_of_none hv' b
    exact ⟨b, assignSet ρ v b, hb, rfl, by omega⟩

/-- **Tseitin Expansion-to-Depth Lower Bound (`tseitin_expansion_depth_lb`):**
For any connected `TseitinGraph G` (`3 ≤ G.numV`), odd total charge `charge`, and balanced-cut
edge expansion `≥ E`, every `DAGResProof`, `TreeResProof`, and `SearchDT` of `tseitinCNF G charge`
has depth/height `≥ E` (improving to `≥ E + 1` whenever max degree `D < E`), and whenever `1 ≤ E`
there is a constructive `DepthAdversary (tseitinCNF G charge) (E - 1)`. -/
theorem tseitin_expansion_depth_lb (G : TseitinGraph) (charge : Fin G.numV → Bool)
    (hconn : IsConnected G) (hodd : totalCharge G charge = true) (hV : 3 ≤ G.numV)
    (E : Nat)
    (hexp : ∀ S : List (Fin G.numV), S.Nodup → G.numV / 3 < S.length →
      S.length ≤ 2 * G.numV / 3 → E ≤ (cutEdges G S).length) :
    (∀ π : DAGResProof (tseitinCNF G charge), E ≤ dagResDepth π) ∧
      (∀ t : TreeResProof (tseitinCNF G charge), E ≤ treeResProofHeight t) ∧
      (∀ T : SearchDT (tseitinCNF G charge), E ≤ searchDTProofHeight T) ∧
      (1 ≤ E → Nonempty (DepthAdversary (tseitinCNF G charge) (E - 1))) ∧
      (∀ D : Nat, (∀ v : Fin G.numV, (incEdges G v).length ≤ D) → D < E →
        ∀ π : DAGResProof (tseitinCNF G charge), E + 1 ≤ dagResDepth π) := by
  have hw : ∀ π : DAGResProof (tseitinCNF G charge), E ≤ π.width :=
    fun π => tseitin_width_ge_expansion G charge hconn hodd hV E hexp π
  have hdlb := width_lb_implies_depth_lb hw
  refine ⟨hdlb.1.1, hdlb.1.2.1, hdlb.1.2.2, fun hE => ?_, fun D hdeg hDE => ?_⟩
  · refine ⟨adversary_of_no_depth_refutation ?_⟩
    rintro ⟨π, hπ⟩
    have := hdlb.1.1 π
    omega
  · have hcw : cnfWidth (tseitinCNF G charge) ≤ D := tseitinCNF_width_le G charge D hdeg
    exact (hdlb.2 (Nat.lt_of_le_of_lt hcw hDE)).1

/-- **Boundary-Expander `𝔽₂` Linear System Depth Lower Bound (`boundaryExpander_f2System_depth_lb`):**
Any `(r, c)`-boundary-expanding `𝔽₂` linear system `(A, b)` with max row weight `≤ D` and
`2 ≤ r`, `1 ≤ c` forces every `DAGResProof`, `TreeResProof`, and `SearchDT` to have depth/height
at least `c * (r / 2 + 1)`, and constructively admits a matching `DepthAdversary`. -/
theorem boundaryExpander_f2System_depth_lb {m n r c D : Nat}
    (A : F2Matrix m n) (b : Fin m → Bool)
    (hrow : HasBoundedRowWeight A D)
    (hexp : IsBoundaryExpander A r c) (hr : 2 ≤ r) (hc : 1 ≤ c) :
    let W := c * (r / 2 + 1)
    (∀ π : DAGResProof (f2LinearSystemCNF A b), W ≤ dagResDepth π) ∧
      (∀ t : TreeResProof (f2LinearSystemCNF A b), W ≤ treeResProofHeight t) ∧
      (∀ T : SearchDT (f2LinearSystemCNF A b), W ≤ searchDTProofHeight T) ∧
      Nonempty (DepthAdversary (f2LinearSystemCNF A b) (W - 1)) := by
  intro W
  have hw := (absrw_f2LinearSystem_dagRes_exp_lower_bound A b hrow hexp hc hr).1
  have hdlb := width_lb_implies_depth_lb hw
  have hWpos : 1 ≤ W := by
    have : 1 ≤ r / 2 + 1 := Nat.succ_pos _
    exact Nat.le_trans (Nat.mul_le_mul_left 1 this) (Nat.mul_le_mul_right _ hc)
  refine ⟨hdlb.1.1, hdlb.1.2.1, hdlb.1.2.2, ⟨adversary_of_no_depth_refutation ?_⟩⟩
  rintro ⟨π, hπ⟩
  have := hdlb.1.1 π
  omega

end PNP.UrquhartDepthAdversaryEngine
