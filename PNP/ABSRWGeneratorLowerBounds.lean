/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.ABSRWAC02UpperBounds
import PNP.ABSRWAC0PHPLowerBounds
import PNP.RegularResAndROBP

/-!
# Unconditional Proof-Complexity Generator Lower Bounds, Dichotomy, and Iterated Stretch

Establishes unconditional exponential lower bounds for DAG Resolution (`DAGRes`), Regular
Resolution (`RegularRes`), and Tree-Like Resolution (`TreeRes`) on the `τ`-formulas of explicit
Nisan–Wigderson boundary-expander generators, discharging `ProofComplexityGenerators.HardFor`
unconditionally with zero unproved premises; pairs them with the `Res(⊕)` / depth-`6`
`AC⁰[2]`-Frege upper bounds from `PNP.ABSRWAC02UpperBounds` to prove the linear-versus-nonlinear
algebraic phase transition (`absrw_linear_vs_nonlinear_dichotomy`); establishes unconditional
`2 ^ Ω(n / k)` exponential `DAGRes` lower bounds on the `k`-round iterated game formulas
`ProofComplexityGenerators.iterTauCNF`; and combines all results (including the `PHP`-gadget
`AC⁰`-Frege lower bound from `PNP.ABSRWAC0PHPLowerBounds`) into the final synthesis.

Prior-art acknowledgement: formalizes Alekhnovich–Ben-Sasson–Razborov–Wigderson (*FOCS 2000* /
*SICOMP 2002*, *Pseudorandom Generators in Propositional Proof Complexity*), Krajíček
(*J. Symbolic Logic 2004* / *Forcing with Random Variables and Proof Complexity 2011*), and
Razborov (*FOCS 2015*); builds on `PNP.ABSRWGeneratorCore`, `PNP.ABSRWBoundaryExpansion`,
`PNP.ABSRWAC02UpperBounds`, `PNP.ABSRWAC0PHPLowerBounds`, `PNP.ProofComplexityGenerators`,
`PNP.DAGResolutionWidthSize`, `PNP.RegularResAndROBP`, `PNP.AC02FregeWRPBarrier`, and
`PNP.AC0FregePHPLowerBound`, complementing `cslib-frontier`
(`Logics/Propositional/Resolution/TseitinExpander.lean`, `Foundations/Combinatorics/Expander/*`).

## Main Components

1. **Section 1 — ABSRW Boundary-Expansion Width Engine & Unconditional `HardFor`:**
   - Generic row-decomposed boundary-expander width engine (`RowBlockSystem`,
     `rowBlockSystem_dagRes_width_lb`): via Ben-Sasson–Wigderson's subadditive implication measure
     `μ`, proves that any `DAGResProof` of a row-block CNF backed by an `(r, c)`-boundary expander
     with row-blame fan-in `≤ D` requires clause width `≥ (c * (r / 2 + 1)) / D`.
   - Instantiates the engine on `f2LinearSystemCNF`, general `tauCNF (nwXorCircuit ℓ A) b`, and
     general `tauCNF (nwNonlinearCircuit ℓ A k hk) b`, yielding `2 ^ Ω(n)` exponential `DAGRes`,
     `RegularRes`, and `TreeRes` lower bounds via `bsw_dag_width_to_size` and
     `bsw_tree_width_to_size`.
   - Proves unconditionally `unconditional_hardFor_dagRes : HardFor dagResSystem explicitABSRWGen`,
     `unconditional_hardFor_regularRes`, `unconditional_hardFor_treeRes`, and
     `unconditional_nonlinear_hardFor_dagRes : HardFor dagResSystem nonlinearABSRWGen` (`0`
     unproved hypotheses).

2. **Section 2 — Linear-vs-Nonlinear Algebraic Phase Transition:**
   - Combines `unconditional_hardFor_dagRes`, `explicitABSRWGen_polyBoundedOn_ac02Frege`,
     `explicitABSRWGen_not_hardFor_ac02Frege`, `unconditional_nonlinear_hardFor_dagRes`, and
     `nonlinearABSRWGen_no_f2_linear_witness` into `absrw_linear_vs_nonlinear_dichotomy`.

3. **Section 3 — Unconditional `ProofComplexityGenerators` Consequences & Iterated Stretch:**
   - Proves monotonicity (`dagResSystem_monotone`, `regularResSystem_monotone`,
     `treeResSystem_monotone`) alongside `dagRes_pSimulates_regularRes` and
     `regularRes_pSimulates_treeRes`.
   - Instantiates `RowBlockSystem` with the telescoping `(r, 1)`-boundary expander `iterMat A k`
     to establish an unconditional `2 ^ Ω(n / k)` exponential `DAGRes` lower bound on
     `ProofComplexityGenerators.iterTauCNF (explicitABSRWGen.circ n) (n + 8) b k` for every
     `k ≥ 1` and every `b` outside `range(iterMap ...)`
     (`unconditional_absrw_iterated_stretch_amplification`).
   - Feeds unconditional hardness into `ProofComplexityGenerators` consequences
     (`hard_generator_implies_not_poly_bounded`, `hardFor_of_pSimulates`,
     `pcGen_compose_preserves_hardness`, `tau_dWPHPGen_iff_avoid`) in
     `unconditional_absrw_kpt_and_dwphp_corollaries` and `absrw_generator_lower_bounds_synthesis`.
-/

set_option maxHeartbeats 400000
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

namespace PNP.ABSRWGenerator

open PNP.FiniteSearch
open PNP.PigeonholeTreeResolution hiding Word nodup_length_le_of_subset
open PNP.DAGResolutionWidthSize
open PNP.BoundedDepthFregeAndInterpolation hiding Word
open PNP.RegularResAndROBP
open PNP.ExtendedFregeTFNPWitnessing hiding Word
open PNP.AC02FregeWRPBarrier hiding Word
open PNP.ParisWilkieAC0FregeIndependence hiding Word
open PNP.AC0FregePHPLowerBound
open PNP.RangeAvoidanceAndNktAsymmetry hiding Word
open PNP.NearMaxCircuitAndLinearBounds (lookup_eq_getElem)
open PNP.ProofComplexityGenerators
open PNP.HardnessVsRandomnessNW (finsetElems restrictBit nwGen finVecToWord wordToFinVec
  lookup_finVecToWord finVecToWord_length finVecToWord_wordToFinVec wordToFinVec_finVecToWord)
open PNP.ConstructiveKarpLipton (emptyOracle evalPure)
open PNP.OracleCircuit (lookup evalGates)

/-! ## Section 1: Generic Row-Block Boundary-Expansion Width Engine & Unconditional `HardFor` -/

/-! ### 1A. Deduplication, CNF Width, and Subadditive Implication Measure `μ` -/

private theorem mem_dedupLits_iff {N : Nat} {c : Clause N} {l : Lit N} :
    l ∈ dedupLits c ↔ l ∈ c := by
  induction c with
  | nil => simp [dedupLits]
  | cons x xs ih =>
      dsimp only [dedupLits]
      cases hm : memBool x xs with
      | true =>
          have hxin : x ∈ xs := by
            have := (List.any_eq_true (p := fun y => decide (x = y)) (l := xs)).mp hm
            obtain ⟨y, hy, hxy⟩ := this
            exact (of_decide_eq_true hxy) ▸ hy
          simp only [↓reduceIte, ih, List.mem_cons]
          exact ⟨fun h => Or.inr h, fun h => h.elim (fun h1 => h1 ▸ hxin) id⟩
      | false =>
          simp only [Bool.false_eq_true, ↓reduceIte, List.mem_cons, ih]

private theorem clauseWidth_le_len {N : Nat} (c : Clause N) : clauseWidth c ≤ c.length := by
  dsimp only [clauseWidth]
  induction c with
  | nil => exact Nat.le_refl 0
  | cons x xs ih =>
      dsimp only [dedupLits]
      cases memBool x xs <;> simp <;> omega

private theorem clause_diff_var_in_dedup {N : Nat} {c : Clause N} {a a' : Assignment N}
    (hf : Clause.eval c a = false) (ht : Clause.eval c a' = true) :
    ∃ l ∈ dedupLits c, a l.var ≠ a' l.var := by
  obtain ⟨l, hl, hlt⟩ := (Clause.eval_eq_true_iff c a').mp ht
  refine ⟨l, mem_dedupLits_iff.mpr hl, fun heq => ?_⟩
  have hla : l.eval a = true := by
    dsimp only [Lit.eval] at hlt ⊢
    rw [heq]; exact hlt
  have hct : Clause.eval c a = true := (Clause.eval_eq_true_iff c a).mpr ⟨l, hl, hla⟩
  rw [hct] at hf; cases hf

private theorem flatMap_length_le_mul {α β : Type} (l : List α) (f : α → List β) (D : Nat)
    (hD : ∀ x ∈ l, (f x).length ≤ D) : (l.flatMap f).length ≤ D * l.length := by
  induction l with
  | nil => simp
  | cons x xs ih =>
      rw [List.flatMap_cons, List.length_append, List.length_cons, Nat.mul_succ]
      have h1 := hD x List.mem_cons_self
      have h2 := ih fun y hy => hD y (List.mem_cons_of_mem x hy)
      omega

private theorem cnfWidth_le_of_all {N : Nat} {cnf : CNF N} {w : Nat}
    (h : ∀ c ∈ cnf, c.length ≤ w) : cnfWidth cnf ≤ w := by
  have hcw : ∀ c ∈ cnf, clauseWidth c ≤ w := fun c hc =>
    Nat.le_trans (clauseWidth_le_len c) (h c hc)
  suffices hgen : ∀ (cs : CNF N) (init : Nat), init ≤ w → (∀ c ∈ cs, clauseWidth c ≤ w) →
      cs.foldl (fun m d => max m (clauseWidth d)) init ≤ w from
    hgen cnf 0 (Nat.zero_le w) hcw
  intro cs
  induction cs with
  | nil => intro init hi _; exact hi
  | cons d ds ih =>
      intro init hi hds
      exact ih (max init (clauseWidth d)) (Nat.max_le.mpr ⟨hi, hds d List.mem_cons_self⟩)
        fun x hx => hds x (List.mem_cons_of_mem d hx)

private def dedupList {α : Type} [DecidableEq α] : List α → List α
  | [] => []
  | x :: xs => if memBool x xs then dedupList xs else x :: dedupList xs

private theorem mem_dedupList_iff {α : Type} [DecidableEq α] (l : List α) (y : α) :
    y ∈ dedupList l ↔ y ∈ l := by
  induction l with
  | nil => simp [dedupList]
  | cons x xs ih =>
      dsimp only [dedupList]
      cases hm : memBool x xs with
      | true =>
          have hxin : x ∈ xs := by
            have := (List.any_eq_true (p := fun z => decide (x = z)) (l := xs)).mp hm
            obtain ⟨z, hz, hxz⟩ := this
            exact (of_decide_eq_true hxz) ▸ hz
          simp only [↓reduceIte, ih, List.mem_cons]
          exact ⟨fun h => Or.inr h, fun h => h.elim (fun h1 => h1 ▸ hxin) id⟩
      | false =>
          simp only [Bool.false_eq_true, ↓reduceIte, List.mem_cons, ih]

private theorem dedupList_nodup {α : Type} [DecidableEq α] (l : List α) : (dedupList l).Nodup := by
  induction l with
  | nil => exact List.nodup_nil
  | cons x xs ih =>
      dsimp only [dedupList]
      cases hm : memBool x xs with
      | true => simp only [↓reduceIte]; exact ih
      | false =>
          simp only [Bool.false_eq_true, ↓reduceIte]
          refine List.nodup_cons.mpr ⟨fun hmem => ?_, ih⟩
          have hxin : x ∈ xs := (mem_dedupList_iff xs x).mp hmem
          have htrue : memBool x xs = true :=
            (List.any_eq_true (p := fun z => decide (x = z)) (l := xs)).mpr
              ⟨x, hxin, decide_eq_true rfl⟩
          rw [htrue] at hm; cases hm

private theorem dedupList_length_le {α : Type} [DecidableEq α] (l : List α) :
    (dedupList l).length ≤ l.length := by
  induction l with
  | nil => exact Nat.le_refl 0
  | cons x xs ih =>
      dsimp only [dedupList]
      cases memBool x xs <;> simp <;> omega

/-- Semantic implication from a row subset `I` of a row-constraint family `RowSat` to a clause `c`:
every assignment satisfying all rows in `I` satisfies `c`. -/
def ImpliesRows {N m : Nat} (RowSat : Fin m → Assignment N → Prop) (I : List (Fin m))
    (c : Clause N) : Prop :=
  ∀ a : Assignment N, (∀ i ∈ I, RowSat i a) → Clause.eval c a = true

private theorem impliesRows_subset {N m : Nat} {RowSat : Fin m → Assignment N → Prop}
    {I J : List (Fin m)} {c : Clause N} (hsub : ∀ i ∈ I, i ∈ J)
    (hI : ImpliesRows RowSat I c) : ImpliesRows RowSat J c :=
  fun a ha => hI a fun i hi => ha i (hsub i hi)

private theorem impliesRows_weaken {N m : Nat} {RowSat : Fin m → Assignment N → Prop}
    {I : List (Fin m)} {c₀ c : Clause N} (hsub : ∀ l ∈ c₀, l ∈ c)
    (hI : ImpliesRows RowSat I c₀) : ImpliesRows RowSat I c := by
  intro a ha
  obtain ⟨l, hl, hle⟩ := (Clause.eval_eq_true_iff c₀ a).mp (hI a ha)
  exact (Clause.eval_eq_true_iff c a).mpr ⟨l, hsub l hl, hle⟩

private theorem impliesRows_resolve {N m : Nat} {RowSat : Fin m → Assignment N → Prop}
    {I₁ I₂ : List (Fin m)} {v : Fin N} {cL cR c : Clause N}
    (hsubL : ∀ l ∈ cL, l = ⟨v, true⟩ ∨ l ∈ c)
    (hsubR : ∀ l ∈ cR, l = ⟨v, false⟩ ∨ l ∈ c)
    (hL : ImpliesRows RowSat I₁ cL) (hR : ImpliesRows RowSat I₂ cR) :
    ImpliesRows RowSat (I₁ ++ I₂) c := by
  intro a ha
  have haL := hL a fun i hi => ha i (List.mem_append_left I₂ hi)
  have haR := hR a fun i hi => ha i (List.mem_append_right I₁ hi)
  cases hav : a v with
  | false =>
      obtain ⟨l, hl, hle⟩ := (Clause.eval_eq_true_iff cL a).mp haL
      rcases hsubL l hl with rfl | hinc
      · simp only [Lit.eval, hav] at hle; cases hle
      · exact (Clause.eval_eq_true_iff c a).mpr ⟨l, hinc, hle⟩
  | true =>
      obtain ⟨l, hl, hle⟩ := (Clause.eval_eq_true_iff cR a).mp haR
      rcases hsubR l hl with rfl | hinc
      · simp only [Lit.eval, hav] at hle; cases hle
      · exact (Clause.eval_eq_true_iff c a).mpr ⟨l, hinc, hle⟩

/-- **Abstract Row-Block Boundary-Expander System (`RowBlockSystem`):**
packages a CNF over `N` variables whose clauses decompose into `m` row constraints `RowSat i`
backed by an `(r, c)`-unique-neighbor boundary expander `A : F2Matrix m colCount`, together with
a variable-to-column blame map `blameCols` of fan-in at most `D` witnessing that flipping any
unique-neighbor column `j` of a row subset `I` repairs its unique row `i₀ ∈ I` while leaving all
other rows in `I` intact and touching only variables whose `blameCols` list contains `j`. -/
structure RowBlockSystem (N m colCount : Nat) (cnf : CNF N) where
  RowSat : Fin m → Assignment N → Prop
  mat : F2Matrix m colCount
  r : Nat
  cExp : Nat
  blameDeg : Nat
  blameCols : Fin N → List (Fin colCount)
  blameDeg_le : ∀ v : Fin N, (blameCols v).length ≤ blameDeg
  boundary_exp : IsBoundaryExpander mat r cExp
  axiom_covered : ∀ c ∈ cnf, ∃ i : Fin m, ImpliesRows RowSat [i] c
  local_sat : ∀ I : List (Fin m), I.Nodup → I.length ≤ r → ∃ a : Assignment N, ∀ i ∈ I, RowSat i a
  unique_flip_repair :
    ∀ (I : List (Fin m)) (j : Fin colCount) (i₀ : Fin m),
      i₀ ∈ I → mat i₀ j = true → (∀ i ∈ I, i ≠ i₀ → mat i j = false) →
      ∀ a : Assignment N, (∀ i ∈ I, i ≠ i₀ → RowSat i a) →
        ∃ a' : Assignment N,
          (∀ i ∈ I, RowSat i a') ∧
          ∀ v : Fin N, a v ≠ a' v → j ∈ blameCols v

private theorem exists_nodup_implies {N m : Nat} {RowSat : Fin m → Assignment N → Prop}
    {I : List (Fin m)} {c : Clause N} (hI : ImpliesRows RowSat I c) :
    ∃ I' : List (Fin m), I'.Nodup ∧ I'.length ≤ I.length ∧ ImpliesRows RowSat I' c :=
  ⟨dedupList I, dedupList_nodup I, dedupList_length_le I,
    impliesRows_subset (fun i hi => (mem_dedupList_iff I i).mpr hi) hI⟩

/-- **Minimum Row-Support Implication Size (`rowBlockMu`):**
the smallest `k` for which some duplicate-free row subset `I` of size `k` implies `c`.
Returns `m + 1` if no subset implies `c`. -/
noncomputable def rowBlockMu {N m colCount : Nat} {cnf : CNF N}
    (S : RowBlockSystem N m colCount cnf) (c : Clause N) : Nat := by
  classical
  exact if h : ∃ k : Nat, ∃ I : List (Fin m), I.Nodup ∧ I.length = k ∧ ImpliesRows S.RowSat I c
    then Nat.find h else m + 1

private theorem rowBlockMu_le_of_implies {N m colCount : Nat} {cnf : CNF N}
    (S : RowBlockSystem N m colCount cnf) {I : List (Fin m)} {c : Clause N}
    (hI : ImpliesRows S.RowSat I c) : rowBlockMu S c ≤ I.length := by
  classical
  obtain ⟨I', hnd, hlen, hI'⟩ := exists_nodup_implies hI
  have hex : ∃ k : Nat, ∃ J : List (Fin m), J.Nodup ∧ J.length = k ∧ ImpliesRows S.RowSat J c :=
    ⟨I'.length, I', hnd, rfl, hI'⟩
  dsimp only [rowBlockMu]
  simp only [hex, ↓reduceDIte]
  exact Nat.le_trans (Nat.find_min' hex ⟨I', hnd, rfl, hI'⟩) hlen

private theorem rowBlockMu_spec {N m colCount : Nat} {cnf : CNF N}
    (S : RowBlockSystem N m colCount cnf) {c : Clause N}
    (hex : ∃ I : List (Fin m), ImpliesRows S.RowSat I c) :
    ∃ I : List (Fin m), I.Nodup ∧ I.length = rowBlockMu S c ∧ ImpliesRows S.RowSat I c ∧
      ∀ i₀ ∈ I, ¬ ImpliesRows S.RowSat (I.filter fun i => decide (i ≠ i₀)) c := by
  classical
  obtain ⟨I₀, hI₀⟩ := hex
  obtain ⟨I₁, hnd₁, _, hI₁⟩ := exists_nodup_implies hI₀
  have hexk : ∃ k : Nat, ∃ J : List (Fin m), J.Nodup ∧ J.length = k ∧ ImpliesRows S.RowSat J c :=
    ⟨I₁.length, I₁, hnd₁, rfl, hI₁⟩
  have hmu : rowBlockMu S c = Nat.find hexk := by
    dsimp only [rowBlockMu]; simp only [hexk, ↓reduceDIte]
  obtain ⟨I, hnd, hlen, himp⟩ := Nat.find_spec hexk
  refine ⟨I, hnd, by rw [hlen, hmu], himp, fun i₀ hi₀ hfilt => ?_⟩
  let I' := I.filter fun i => decide (i ≠ i₀)
  have hnd' : I'.Nodup := hnd.filter _
  have hlt : I'.length < I.length := by
    have hsub : I'.Sublist I := List.filter_sublist
    have hle := hsub.length_le
    have hne : I'.length ≠ I.length := by
      intro heq
      have hIeq : I' = I := hsub.eq_of_length heq
      have hm : i₀ ∈ I' := hIeq ▸ hi₀
      have hne0 := (List.mem_filter.mp hm).2
      simp at hne0
    omega
  have hmin := Nat.find_min hexk (by rw [← hlen]; exact hlt)
  exact hmin ⟨I', hnd', rfl, hfilt⟩

/-- **Unique-Neighbor Width Bound on Minimal Implicating Subsets:**
if `I` is a minimal implicating row subset for `c` in `S`, then every unique neighbor `j ∈ ∂₁(I)`
is blamed by some literal in `dedupLits c`, hence `|(uniqueNeighbors S.mat I)| ≤ D * clauseWidth c`. -/
theorem rowBlockSystem_uniqueNeighbors_le_width {N m colCount : Nat} {cnf : CNF N}
    (S : RowBlockSystem N m colCount cnf) {I : List (Fin m)} {c : Clause N}
    (himp : ImpliesRows S.RowSat I c)
    (hmin : ∀ i₀ ∈ I, ¬ ImpliesRows S.RowSat (I.filter fun i => decide (i ≠ i₀)) c) :
    (uniqueNeighbors S.mat I).length ≤ S.blameDeg * clauseWidth c := by
  let blamed := (dedupLits c).flatMap fun l => S.blameCols l.var
  have hsub : ∀ j ∈ uniqueNeighbors S.mat I, j ∈ blamed := by
    intro j hj
    obtain ⟨i₀, hi₀, hA0, huniq, _⟩ := uniqueNeighbor_unique_row S.mat hj
    have hnot := hmin i₀ hi₀
    dsimp only [ImpliesRows] at hnot
    have hex_bad : ∃ a : Assignment N,
        (∀ i ∈ I.filter (fun i => decide (i ≠ i₀)), S.RowSat i a) ∧ Clause.eval c a = false := by
      by_contra hno
      apply hnot
      intro a ha
      cases hc : Clause.eval c a with
      | true => rfl
      | false => exact False.elim (hno ⟨a, ha, hc⟩)
    obtain ⟨a, ha_sat, ha_false⟩ := hex_bad
    have ha_other : ∀ i ∈ I, i ≠ i₀ → S.RowSat i a := fun i hi hne =>
      ha_sat i (List.mem_filter.mpr ⟨hi, decide_eq_true hne⟩)
    obtain ⟨a', ha'_sat, hdiff⟩ := S.unique_flip_repair I j i₀ hi₀ hA0 huniq a ha_other
    have ha'_true : Clause.eval c a' = true := himp a' ha'_sat
    obtain ⟨l, hl_dedup, hne_val⟩ := clause_diff_var_in_dedup ha_false ha'_true
    exact List.mem_flatMap.mpr ⟨l, hl_dedup, hdiff l.var hne_val⟩
  have hnd_u : (uniqueNeighbors S.mat I).Nodup := uniqueNeighbors_nodup S.mat I
  have h1 := PNP.PigeonholeTreeResolution.nodup_length_le_of_subset _ _ hnd_u hsub
  have h2 := flatMap_length_le_mul (dedupLits c) (fun l => S.blameCols l.var) S.blameDeg
    (fun l _ => S.blameDeg_le l.var)
  exact Nat.le_trans h1 h2

/-- **Generic ABSRW Row-Block DAG-Resolution Width Lower Bound (`rowBlockSystem_dagRes_width_lb`):**
for any `RowBlockSystem S` with `2 ≤ S.r` and any `π : DAGResProof cnf`, some clause in `π` has
`S.r / 2 < rowBlockMu S c ≤ S.r`, forcing `S.cExp * (S.r / 2 + 1) ≤ S.blameDeg * π.width`. -/
theorem rowBlockSystem_dagRes_width_lb {N m colCount : Nat} {cnf : CNF N}
    (S : RowBlockSystem N m colCount cnf) (hr : 2 ≤ S.r) (π : DAGResProof cnf) :
    S.cExp * (S.r / 2 + 1) ≤ S.blameDeg * π.width := by
  have hunsat : cnf.Unsatisfiable := dagRes_sound π
  have hnil_imp : ImpliesRows S.RowSat (List.finRange m) ([] : Clause N) := by
    intro a ha
    exfalso
    have hcnf_true : CNF.eval cnf a = true := by
      rw [CNF.eval_eq_true_iff]
      intro c hc
      obtain ⟨i, hi⟩ := S.axiom_covered c hc
      exact hi a fun j hj => by
        obtain rfl := List.mem_singleton.mp hj
        exact ha j (List.mem_finRange j)
    have hf := hunsat a
    rw [hcnf_true] at hf; cases hf
  have hnil_gt : S.r < rowBlockMu S ([] : Clause N) := by
    by_contra hle
    have hle' : rowBlockMu S ([] : Clause N) ≤ S.r := by omega
    obtain ⟨I, hnd, hlen, himp, _⟩ := rowBlockMu_spec S ⟨List.finRange m, hnil_imp⟩
    obtain ⟨a, ha⟩ := S.local_sat I hnd (by rw [hlen]; exact hle')
    have hfalse := himp a ha
    cases hfalse
  have hstep_sub : ∀ (prev : List (Clause N)) (s : DAGResStep N),
      s.isValid cnf prev = true →
      (∀ c ∈ prev, ∃ I, ImpliesRows S.RowSat I c) →
      (∃ I, ImpliesRows S.RowSat I s.clause) ∧
      (rowBlockMu S s.clause ≤ 1 ∨
        ∃ c₀ ∈ prev, rowBlockMu S s.clause ≤ rowBlockMu S c₀ ∨
        ∃ c₁ ∈ prev, ∃ c₂ ∈ prev, rowBlockMu S s.clause ≤ rowBlockMu S c₁ + rowBlockMu S c₂) := by
    intro prev s hv hprev
    cases s with
    | axiomClause c =>
        have hc : c ∈ cnf := of_decide_eq_true hv
        obtain ⟨i, hi⟩ := S.axiom_covered c hc
        exact ⟨⟨[i], hi⟩, Or.inl (rowBlockMu_le_of_implies S hi)⟩
    | weaken idx c =>
        dsimp only [DAGResStep.isValid] at hv
        rcases hget : prev[idx]? with _ | c₀
        · rw [hget] at hv; cases hv
        · rw [hget] at hv
          have hc₀_mem : c₀ ∈ prev := List.mem_of_getElem? hget
          have hsub : ∀ l ∈ c₀, l ∈ c := fun l hl =>
            of_decide_eq_true (List.all_eq_true.mp hv l hl)
          obtain ⟨I₀, _, hlen₀, himp₀, _⟩ := rowBlockMu_spec S (hprev c₀ hc₀_mem)
          have himp : ImpliesRows S.RowSat I₀ c := impliesRows_weaken hsub himp₀
          have hle : rowBlockMu S c ≤ rowBlockMu S c₀ := by
            rw [← hlen₀]; exact rowBlockMu_le_of_implies S himp
          exact ⟨⟨I₀, himp⟩, Or.inr ⟨c₀, hc₀_mem, Or.inl hle⟩⟩
    | resolve v iL iR c =>
        dsimp only [DAGResStep.isValid] at hv
        rcases hL : prev[iL]? with _ | cL
        · rw [hL] at hv; cases hv
        · rcases hR : prev[iR]? with _ | cR
          · rw [hL, hR] at hv; cases hv
          · rw [hL, hR] at hv
            simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, Bool.or_eq_true] at hv
            obtain ⟨⟨⟨_, _⟩, hsubL⟩, hsubR⟩ := hv
            have hcL_mem : cL ∈ prev := List.mem_of_getElem? hL
            have hcR_mem : cR ∈ prev := List.mem_of_getElem? hR
            obtain ⟨IL, _, hlenL, himpL, _⟩ := rowBlockMu_spec S (hprev cL hcL_mem)
            obtain ⟨IR, _, hlenR, himpR, _⟩ := rowBlockMu_spec S (hprev cR hcR_mem)
            have himp := impliesRows_resolve hsubL hsubR himpL himpR
            have hle : rowBlockMu S c ≤ rowBlockMu S cL + rowBlockMu S cR := by
              have h1 := rowBlockMu_le_of_implies S himp
              rw [List.length_append, hlenL, hlenR] at h1
              exact h1
            exact ⟨⟨IL ++ IR, himp⟩, Or.inr ⟨cL, hcL_mem, Or.inr ⟨cL, hcL_mem, cR, hcR_mem, hle⟩⟩⟩
  have hwalk : ∀ (ss : List (DAGResStep N)) (prev : List (Clause N)),
      dagStepsValid cnf prev ss = true →
      (∀ c ∈ prev, (∃ I, ImpliesRows S.RowSat I c) ∧ rowBlockMu S c ≤ S.r / 2) →
      (∃ s ∈ ss, S.r / 2 < rowBlockMu S s.clause) →
      ∃ s ∈ ss, (∃ I, ImpliesRows S.RowSat I s.clause) ∧
        S.r / 2 < rowBlockMu S s.clause ∧ rowBlockMu S s.clause ≤ S.r := by
    intro ss
    induction ss with
    | nil => intro _ _ _ ⟨_, h, _⟩; cases h
    | cons s rest ih =>
        intro prev hv hprev hbig
        simp only [dagStepsValid, Bool.and_eq_true] at hv
        obtain ⟨hex_s, hsub_s⟩ := hstep_sub prev s hv.1 (fun c hc => (hprev c hc).1)
        by_cases hgt : S.r / 2 < rowBlockMu S s.clause
        · refine ⟨s, List.mem_cons_self, hex_s, hgt, ?_⟩
          rcases hsub_s with h1 | ⟨c₀, hc₀, hle0 | ⟨c₁, hc₁, c₂, hc₂, hle12⟩⟩
          · omega
          · have := (hprev c₀ hc₀).2; omega
          · have h1 := (hprev c₁ hc₁).2
            have h2 := (hprev c₂ hc₂).2
            omega
        · have hle_s : rowBlockMu S s.clause ≤ S.r / 2 := by omega
          have hbig_rest : ∃ s' ∈ rest, S.r / 2 < rowBlockMu S s'.clause := by
            obtain ⟨s', hs', hgt'⟩ := hbig
            rcases List.mem_cons.mp hs' with rfl | hrest
            · exact False.elim (hgt hgt')
            · exact ⟨s', hrest, hgt'⟩
          have hprev' : ∀ c ∈ prev ++ [s.clause],
              (∃ I, ImpliesRows S.RowSat I c) ∧ rowBlockMu S c ≤ S.r / 2 := by
            intro c hc
            rcases List.mem_append.mp hc with h1 | h2
            · exact hprev c h1
            · obtain rfl := List.mem_singleton.mp h2
              exact ⟨hex_s, hle_s⟩
          obtain ⟨s', hs', hex', hgt', hle'⟩ := ih (prev ++ [s.clause]) hv.2 hprev' hbig_rest
          exact ⟨s', List.mem_cons_of_mem s hs', hex', hgt', hle'⟩
  have hbig_last : ∃ s ∈ π.steps, S.r / 2 < rowBlockMu S s.clause := by
    refine ⟨π.steps.getLast π.nonempty, List.getLast_mem π.nonempty, ?_⟩
    rw [π.last_nil]; omega
  obtain ⟨sStar, hsStar_mem, hexStar, hgtStar, hleStar⟩ :=
    hwalk π.steps [] π.valid (fun _ h => by cases h) hbig_last
  obtain ⟨IStar, hndStar, hlenStar, himpStar, hminStar⟩ := rowBlockMu_spec S hexStar
  have hI_le : IStar.length ≤ S.r := by rw [hlenStar]; exact hleStar
  have hexp := S.boundary_exp IStar hndStar hI_le
  have hw_s := rowBlockSystem_uniqueNeighbors_le_width S himpStar hminStar
  have hw_pi : clauseWidth sStar.clause ≤ π.width := clauseWidth_le_dagStepsWidth hsStar_mem
  have hmul_le : S.cExp * (S.r / 2 + 1) ≤ S.cExp * IStar.length :=
    Nat.mul_le_mul_left S.cExp (by omega)
  have hw_mul : S.blameDeg * clauseWidth sStar.clause ≤ S.blameDeg * π.width :=
    Nat.mul_le_mul_left S.blameDeg hw_pi
  exact Nat.le_trans hmul_le (Nat.le_trans hexp (Nat.le_trans hw_s hw_mul))

/-! ### 1B. Instantiation 1: Direct `f2LinearSystemCNF A b` -/

private theorem xorList_rowSupport_eq_f2Dot_lb {m n : Nat} (A : F2Matrix m n) (i : Fin m)
    (a : Assignment n) : xorList a (rowSupport A i) = f2Dot (A i) a := by
  rw [f2Dot_eq_xorList]
  dsimp only [rowSupport]
  have hgo : ∀ l : List (Fin n),
      xorList a (l.filter fun j => A i j) = xorList (fun j => A i j && a j) l := by
    intro l
    induction l with
    | nil => rfl
    | cons j js ih =>
        rw [List.filter_cons]
        cases hA : A i j <;> simp [xorList, hA, ih]
  exact hgo (List.finRange n)

/-- **ABSRW Width & Exponential `DAGRes` Lower Bound on `f2LinearSystemCNF A b`:**
for any `(r, c)`-boundary expander `A : F2Matrix m n` (`1 ≤ c`, `2 ≤ r`) of row weight `≤ D`
and any target `b : Fin m → Bool`, every `DAGResProof (f2LinearSystemCNF A b)` has width
`≥ c * (r / 2 + 1)` and size `≥ 2 ^ ((c * (r / 2 + 1) - D) ^ 2 / (8 * n))`. -/
theorem absrw_f2LinearSystem_dagRes_exp_lower_bound {m n r c D : Nat}
    (A : F2Matrix m n) (b : Fin m → Bool)
    (hwt : HasBoundedRowWeight A D) (hexp : IsBoundaryExpander A r c)
    (hc : 1 ≤ c) (hr : 2 ≤ r) :
    (∀ π : DAGResProof (f2LinearSystemCNF A b), c * (r / 2 + 1) ≤ π.width) ∧
    (∀ π : DAGResProof (f2LinearSystemCNF A b),
      2 ^ ((c * (r / 2 + 1) - D) ^ 2 / (8 * n)) ≤ π.size) := by
  let S : RowBlockSystem n m n (f2LinearSystemCNF A b) :=
    { RowSat := fun i a => f2Dot (A i) a = b i
      mat := A
      r := r
      cExp := c
      blameDeg := 1
      blameCols := fun v => [v]
      blameDeg_le := fun _ => Nat.le_refl 1
      boundary_exp := hexp
      axiom_covered := fun cl hcl => by
        dsimp only [f2LinearSystemCNF] at hcl
        obtain ⟨i, _, hci⟩ := List.mem_flatMap.mp hcl
        refine ⟨i, fun a ha => ?_⟩
        have hi : f2Dot (A i) a = b i := ha i List.mem_cons_self
        have hev : (parityClausesAux (rowSupport A i) (b i)).eval a = true := by
          rw [parityClausesAux_eval, xorList_rowSupport_eq_f2Dot_lb, hi]
          exact beq_self_eq_true _
        exact (CNF.eval_eq_true_iff _ a).mp hev cl hci
      local_sat := fun I hnd hlen => boundaryExpander_subsys_sat A hexp hc b I hnd hlen
      unique_flip_repair := fun I j i₀ hi₀ hA0 huniq a ha_other => by
        by_cases hsat0 : f2Dot (A i₀) a = b i₀
        · refine ⟨a, fun i hi => ?_, fun _ hne => False.elim (hne rfl)⟩
          by_cases heq : i = i₀
          · exact heq ▸ hsat0
          · exact ha_other i hi heq
        · refine ⟨flipBit a j, fun i hi => ?_, fun v hv => ?_⟩
          · by_cases heq : i = i₀
            · subst heq
              rw [f2Dot_flipBit, hA0]
              cases h1 : f2Dot (A i) a <;> cases h2 : b i <;> simp_all
            · rw [f2Dot_flipBit, huniq i hi heq]
              simpa using ha_other i hi heq
          · by_cases hvj : v = j
            · subst hvj; exact List.mem_cons_self
            · exact False.elim (hv (by dsimp only [flipBit]; simp [hvj])) }
  have hw_all : ∀ π : DAGResProof (f2LinearSystemCNF A b), c * (r / 2 + 1) ≤ π.width := fun π => by
    have h := rowBlockSystem_dagRes_width_lb S hr π
    simpa only [S, Nat.one_mul] using h
  have hcnf_w : cnfWidth (f2LinearSystemCNF A b) ≤ D := by
    refine cnfWidth_le_of_all fun cl hcl => ?_
    dsimp only [f2LinearSystemCNF] at hcl
    obtain ⟨i, _, hci⟩ := List.mem_flatMap.mp hcl
    exact Nat.le_trans (parityClausesAux_len_le _ _ cl hci) (hwt i)
  refine ⟨hw_all, fun π => ?_⟩
  have hbsw := bsw_dag_width_to_size hw_all π
  refine Nat.le_trans (Nat.pow_le_pow_right (by omega) ?_) hbsw
  have hsub : c * (r / 2 + 1) - D ≤ c * (r / 2 + 1) - cnfWidth (f2LinearSystemCNF A b) := by omega
  exact Nat.div_le_div_right (Nat.pow_le_pow_left hsub 2)

/-! ### 1C. Row-Block Decomposition of `tauCNF (nwCircuit ℓ S C) b` -/

/-- Extract the `d`-bit seed from a `tauCNF (nwCircuit ℓ S C) b` assignment. -/
def nwSeedOf {m d : Nat} {ℓ : Nat} {S : Fin m → Finset (Fin d)} {C : OracleCircuit.Circuit}
    (a : Assignment (nwTauVars ℓ S C)) : Fin d → Bool :=
  fun j => a ⟨j.val, Nat.lt_of_lt_of_le j.isLt (Nat.le_add_right _ _)⟩

/-- Semantic satisfaction of copy `i` of `nwCircuit ℓ S C` on assignment `a` against target bit
`b i`: every gate variable in block `i` agrees with `evalGates` of `C` on the restricted seed
extracted from `a`, and the output gate of block `i` equals `b i`. -/
def NWRowSat {m d : Nat} (ℓ : Nat) (S : Fin m → Finset (Fin d)) (C : OracleCircuit.Circuit)
    (b : Fin m → Bool) (i : Fin m) (a : Assignment (nwTauVars ℓ S C)) : Prop :=
  let vals := evalGates emptyOracle (nwRestrict ℓ S (nwSeedOf a) i.val) C.gates []
  (∀ (o : Nat) (ho : o < C.gates.length), a (nwGateVar ℓ S C i o ho) = lookup vals o) ∧
  lookup vals C.output = b i

private theorem gateSem_relocGate_eq {m d : Nat} (ℓ : Nat) (S : Fin m → Finset (Fin d))
    (C : OracleCircuit.Circuit) (hwf : C.WellFormed) (hpure : IsPureCircuit C)
    (b : Word) (a : Assignment (nwTauVars ℓ S C)) (i : Fin m) (o : Nat) (ho : o < C.gates.length)
    (hblock : ∀ (t : Nat) (ht : t < C.gates.length),
      a (nwGateVar ℓ S C i t ht) =
      lookup (evalGates emptyOracle (nwRestrict ℓ S (nwSeedOf a) i.val) C.gates []) t) :
    let G := nwCircuit ℓ S C
    let N := nwTauVars ℓ S C
    let vals := evalGates emptyOracle (nwRestrict ℓ S (nwSeedOf a) i.val) C.gates []
    gateSem (fun t => varVal a (genInIdx N G (constStudent b) 0 t))
      (fun t => decide (t < i.val * C.gates.length + o) &&
        varVal a (genIdx G (constStudent b) 0 t))
      (relocGate (nwInputMap ℓ S i.val) (i.val * C.gates.length) (C.gates[o]'ho)) =
    lookup vals o := by
  intro G N vals
  have hcons := evalGates_consistent_acc (nwRestrict ℓ S (nwSeedOf a) i.val) C.gates [] o ho
  rw [List.length_nil, Nat.zero_add] at hcons
  rw [hcons]
  have hgv := hwf.2 ⟨o, ho⟩
  have hgp := hpure (C.gates[o]'ho) (List.getElem_mem ho)
  have hin_eq : ∀ idx : Nat,
      varVal a (genInIdx N G (constStudent b) 0 (nwInputMap ℓ S i.val idx)) =
      lookup (nwRestrict ℓ S (nwSeedOf a) i.val) idx := by
    intro idx
    rw [← lookup_nwInputMap ℓ S (nwSeedOf a) i.isLt idx]
    by_cases hlt : nwInputMap ℓ S i.val idx < d
    · dsimp only [genInIdx, G, nwCircuit]
      simp only [hlt, ↓reduceIte, Nat.zero_mul, Nat.zero_add]
      have hltN : nwInputMap ℓ S i.val idx < nwTauVars ℓ S C :=
        Nat.lt_of_lt_of_le hlt (Nat.le_add_right _ _)
      dsimp only [varVal]
      simp only [hltN, ↓reduceDIte]
      exact (lookup_finVecToWord (nwSeedOf a) ⟨nwInputMap ℓ S i.val idx, hlt⟩).symm
    · dsimp only [genInIdx, G, nwCircuit, N]
      simp only [hlt, ↓reduceIte, varVal_self]
      have hge : (finVecToWord (nwSeedOf a)).length ≤ nwInputMap ℓ S i.val idx := by
        rw [finVecToWord_length]; omega
      exact (lookup_of_le hge).symm
  have href_eq : ∀ t : Nat, t < o →
      (decide (i.val * C.gates.length + t < i.val * C.gates.length + o) &&
        varVal a (genIdx G (constStudent b) 0 (i.val * C.gates.length + t))) =
      (decide (t < o) && lookup vals t) := by
    intro t ht
    have hlt_o : i.val * C.gates.length + t < i.val * C.gates.length + o := by omega
    have ht_len : t < C.gates.length := Nat.lt_trans ht ho
    have hidx_lt : d + (i.val * C.gates.length + t) < nwTauVars ℓ S C := by
      rw [nwTauVars_eq]
      have := ProofComplexityGenerators.block_lt i.isLt ht_len; omega
    simp only [hlt_o, ht, decide_true, Bool.true_and, genIdx, constStudent, List.length_nil,
      Nat.zero_mul, Nat.zero_add, Nat.add_zero]
    change varVal a (d + (i.val * C.gates.length + t)) = lookup vals t
    dsimp only [varVal]
    simp only [hidx_lt, ↓reduceDIte]
    exact hblock t ht_len
  revert hgv hgp
  cases C.gates[o]'ho with
  | falsum => intro _ _; rfl
  | verum => intro _ _; rfl
  | input idx =>
      intro _ _
      dsimp only [relocGate, gateSem]
      exact hin_eq idx
  | neg u =>
      intro hgv _
      dsimp only [OracleCircuit.Gate.valid] at hgv
      have hu : u < o := of_decide_eq_true hgv
      dsimp only [relocGate, gateSem]
      rw [href_eq u hu]
  | conj u v =>
      intro hgv _
      simp only [OracleCircuit.Gate.valid, Bool.and_eq_true, decide_eq_true_eq] at hgv
      dsimp only [relocGate, gateSem]
      rw [href_eq u hgv.1, href_eq v hgv.2]
  | oracle _ =>
      intro _ hgp; cases hgp

/-- Every clause of `tauCNF (nwCircuit ℓ S C) (finVecToWord b)` is implied by `NWRowSat ℓ S C b i`
for a single row `i : Fin m`. -/
theorem nwRowSat_covers_tauCNF {m d : Nat} (ℓ : Nat) (S : Fin m → Finset (Fin d))
    (C : OracleCircuit.Circuit) (hwf : C.WellFormed) (hpure : IsPureCircuit C)
    (b : Fin m → Bool) :
    ∀ cl ∈ tauCNF (nwCircuit ℓ S C) (finVecToWord b),
      ∃ i : Fin m, ImpliesRows (NWRowSat ℓ S C b) [i] cl := by
  let G := nwCircuit ℓ S C
  have hCpos : 0 < C.gates.length := Nat.lt_of_le_of_lt (Nat.zero_le _) hwf.1
  intro cl hcl
  have hsplit : tauCNF G (finVecToWord b) =
      gatesCNF (nwTauVars ℓ S C)
          (genInIdx (nwTauVars ℓ S C) G (constStudent (finVecToWord b)) 0)
          (genIdx G (constStudent (finVecToWord b)) 0) 0 G.gates ++
        outClauses (nwTauVars ℓ S C) G (constStudent (finVecToWord b)) 0 0 G.outputs := rfl
  rw [hsplit] at hcl
  rcases List.mem_append.mp hcl with hg_mem | ho_mem
  · obtain ⟨q, hq, hcl_q⟩ := gatesCNF_mem_split _ _ G.gates 0 hg_mem
    rw [Nat.zero_add] at hcl_q
    have hq_lt : q < m * C.gates.length := by
      rwa [(nwGen_circuit_size_poly ℓ S C).2.2] at hq
    let iVal := q / C.gates.length
    let oVal := q % C.gates.length
    have hi_lt : iVal < m := Nat.div_lt_of_lt_mul (Nat.lt_of_lt_of_eq hq_lt (Nat.mul_comm _ _))
    have ho_lt : oVal < C.gates.length := Nat.mod_lt q hCpos
    have hq_eq : iVal * C.gates.length + oVal = q := by
      dsimp only [iVal, oVal]; rw [Nat.mul_comm]; exact Nat.div_add_mod q C.gates.length
    refine ⟨⟨iVal, hi_lt⟩, fun a ha => ?_⟩
    obtain ⟨hblock, _⟩ := ha ⟨iVal, hi_lt⟩ List.mem_cons_self
    have hsat_gc : (gateClauses (nwTauVars ℓ S C)
        (genInIdx (nwTauVars ℓ S C) G (constStudent (finVecToWord b)) 0)
        (genIdx G (constStudent (finVecToWord b)) 0) q (G.gates[q]'hq)).eval a = true := by
      rw [gateClauses_eval, beq_iff_eq]
      have hgate_eq : G.gates[q]'hq =
          relocGate (nwInputMap ℓ S iVal) (iVal * C.gates.length) (C.gates[oVal]'ho_lt) := by
        have h1 := nwGates_getElem ℓ S C m (Nat.le_refl m) iVal oVal hi_lt ho_lt
        dsimp only at h1
        let gs := nwGates ℓ S C m
        have hq_gs : q < gs.length := by dsimp only [gs]; rw [nwGates_length]; exact hq_lt
        have hb_gs : iVal * C.gates.length + oVal < gs.length := by
          dsimp only [gs]; rw [nwGates_length]; exact ProofComplexityGenerators.block_lt hi_lt ho_lt
        have h2 : gs[q]'hq_gs = gs[iVal * C.gates.length + oVal]'hb_gs := by
          congr 1; exact hq_eq.symm
        exact h2.trans h1
      rw [hgate_eq]
      have hsem := gateSem_relocGate_eq ℓ S C hwf hpure (finVecToWord b) a ⟨iVal, hi_lt⟩
        oVal ho_lt hblock
      have hq_ltN : d + q < nwTauVars ℓ S C := by rw [nwTauVars_eq]; omega
      have hvar_eq : varVal a (genIdx G (constStudent (finVecToWord b)) 0 q) =
          a ⟨d + q, hq_ltN⟩ := by
        dsimp only [genIdx, constStudent, G, nwCircuit]
        simp only [List.length_nil, Nat.zero_mul, Nat.zero_add, Nat.add_zero]
        dsimp only [varVal]
        simp only [hq_ltN, ↓reduceDIte]
      rw [hvar_eq]
      have hblk_o := hblock oVal ho_lt
      have hfin_eq : (⟨d + q, hq_ltN⟩ : Fin (nwTauVars ℓ S C)) =
          nwGateVar ℓ S C ⟨iVal, hi_lt⟩ oVal ho_lt := Fin.ext (by dsimp [nwGateVar]; omega)
      rw [hfin_eq, hblk_o]
      simpa only [hq_eq] using hsem.symm
    exact (CNF.eval_eq_true_iff _ a).mp hsat_gc cl hcl_q
  · obtain ⟨t, ht, hcl_t⟩ := outClauses_mem_split G (constStudent (finVecToWord b)) 0 G.outputs 0 ho_mem
    have ht_lt : t < m := by rwa [(nwGen_circuit_size_poly ℓ S C).2.1] at ht
    refine ⟨⟨t, ht_lt⟩, fun a ha => ?_⟩
    obtain ⟨hblock, hout_eq⟩ := ha ⟨t, ht_lt⟩ List.mem_cons_self
    have hGt_eq : G.outputs[t]'ht = t * C.gates.length + C.output := by
      let os := (List.range m).map (fun j => j * C.gates.length + C.output)
      have hos : t < os.length := by dsimp only [os]; simp [ht_lt]
      change os[t]'hos = t * C.gates.length + C.output
      dsimp only [os]
      rw [List.getElem_map, List.getElem_range]
    have hGt_lt : t * C.gates.length + C.output < G.gates.length := by
      rw [(nwGen_circuit_size_poly ℓ S C).2.2]
      exact ProofComplexityGenerators.block_lt ht_lt hwf.1
    have hidx_ltN : d + (t * C.gates.length + C.output) < nwTauVars ℓ S C := by
      rw [nwTauVars_eq]; have := ProofComplexityGenerators.block_lt ht_lt hwf.1; omega
    have href_val : (refTerm (nwTauVars ℓ S C)
        (genIdx G (constStudent (finVecToWord b)) 0) G.gates.length (G.outputs[t]'ht) false).eval a =
        (b ⟨t, ht_lt⟩ == false) ∧
      (refTerm (nwTauVars ℓ S C)
        (genIdx G (constStudent (finVecToWord b)) 0) G.gates.length (G.outputs[t]'ht) true).eval a =
        (b ⟨t, ht_lt⟩ == true) := by
      rw [refTerm_eval, refTerm_eval, hGt_eq]
      simp only [hGt_lt, decide_true, Bool.true_and, genIdx, constStudent, List.length_nil,
        Nat.zero_mul, Nat.zero_add, Nat.add_zero]
      change (varVal a (d + (t * C.gates.length + C.output)) == false) = (b ⟨t, ht_lt⟩ == false) ∧
        (varVal a (d + (t * C.gates.length + C.output)) == true) = (b ⟨t, ht_lt⟩ == true)
      have hvv : varVal a (d + (t * C.gates.length + C.output)) =
          a (nwGateVar ℓ S C ⟨t, ht_lt⟩ C.output hwf.1) := by
        dsimp only [varVal, nwGateVar]
        simp only [hidx_ltN, ↓reduceDIte]
      rw [hvv, hblock C.output hwf.1, hout_eq]
      exact ⟨rfl, rfl⟩
    have hwire_val : ∀ s : Bool,
        (wireTerm (nwTauVars ℓ S C) G (constStudent (finVecToWord b)) 0
          ((constStudent (finVecToWord b)).move 0 (0 + t)) s).eval a =
        (b ⟨t, ht_lt⟩ == s) := by
      intro s
      rw [Nat.zero_add]
      dsimp only [constStudent, wireTerm, TseitinTerm.eval]
      rw [lookup_finVecToWord b ⟨t, ht_lt⟩]
    rcases hcl_t with h1 | h2
    · have hev : (termsToClauses [refTerm (nwTauVars ℓ S C)
          (genIdx G (constStudent (finVecToWord b)) 0) G.gates.length (G.outputs[t]'ht) false,
          wireTerm (nwTauVars ℓ S C) G (constStudent (finVecToWord b)) 0
            ((constStudent (finVecToWord b)).move 0 (0 + t)) true]).eval a = true := by
        rw [termsToClauses_eval]
        simp only [List.any_cons, List.any_nil, Bool.or_false, href_val.1, hwire_val true]
        cases b ⟨t, ht_lt⟩ <;> rfl
      exact (CNF.eval_eq_true_iff _ a).mp hev cl h1
    · have hev : (termsToClauses [refTerm (nwTauVars ℓ S C)
          (genIdx G (constStudent (finVecToWord b)) 0) G.gates.length (G.outputs[t]'ht) true,
          wireTerm (nwTauVars ℓ S C) G (constStudent (finVecToWord b)) 0
            ((constStudent (finVecToWord b)).move 0 (0 + t)) false]).eval a = true := by
        rw [termsToClauses_eval]
        simp only [List.any_cons, List.any_nil, Bool.or_false, href_val.2, hwire_val false]
        cases b ⟨t, ht_lt⟩ <;> rfl
      exact (CNF.eval_eq_true_iff _ a).mp hev cl h2

/-- Extend a seed `z : Fin d → Bool` to the canonical total assignment on `nwTauVars ℓ S C`
variables satisfying every gate of every copy of `nwCircuit ℓ S C`. -/
def nwCanonicalAssign {m d : Nat} (ℓ : Nat) (S : Fin m → Finset (Fin d))
    (C : OracleCircuit.Circuit) (z : Fin d → Bool) : Assignment (nwTauVars ℓ S C) :=
  fun v =>
    if hv : v.val < d then z ⟨v.val, hv⟩
    else
      let q := v.val - d
      let i := q / C.gates.length
      let o := q % C.gates.length
      lookup (evalGates emptyOracle (nwRestrict ℓ S z i) C.gates []) o

/-- Recompute ONLY the seed bit `seedPos` (when `doFlip = true`) and ONLY the private gate block
of row `i₀` in an existing assignment `a : Assignment (nwTauVars ℓ S C)`. -/
def nwRepairAssign {m d : Nat} (ℓ : Nat) (S : Fin m → Finset (Fin d))
    (C : OracleCircuit.Circuit) (a : Assignment (nwTauVars ℓ S C))
    (i₀ : Fin m) (seedPos : Fin d) (doFlip : Bool) : Assignment (nwTauVars ℓ S C) :=
  let z' : Fin d → Bool := fun j =>
    let orig := nwSeedOf a j
    if doFlip && decide (j = seedPos) then !orig else orig
  let vals₀ := evalGates emptyOracle (nwRestrict ℓ S z' i₀.val) C.gates []
  fun v =>
    if hv : v.val < d then z' ⟨v.val, hv⟩
    else if (v.val - d) / C.gates.length = i₀.val then lookup vals₀ ((v.val - d) % C.gates.length)
    else a v

private theorem nwRepairAssign_seed {m d : Nat} (ℓ : Nat) (S : Fin m → Finset (Fin d))
    (C : OracleCircuit.Circuit) (a : Assignment (nwTauVars ℓ S C))
    (i₀ : Fin m) (seedPos : Fin d) (doFlip : Bool) :
    nwSeedOf (nwRepairAssign ℓ S C a i₀ seedPos doFlip) =
      if doFlip then flipBit (nwSeedOf a) seedPos else nwSeedOf a := by
  funext j
  dsimp only [nwSeedOf, nwRepairAssign]
  simp only [j.isLt, ↓reduceDIte]
  cases doFlip <;> simp [flipBit, nwSeedOf]

private theorem nwRepairAssign_block_self {m d : Nat} (ℓ : Nat) (S : Fin m → Finset (Fin d))
    (C : OracleCircuit.Circuit) (a : Assignment (nwTauVars ℓ S C))
    (i₀ : Fin m) (seedPos : Fin d) (doFlip : Bool) (o : Nat) (ho : o < C.gates.length) :
    let a' := nwRepairAssign ℓ S C a i₀ seedPos doFlip
    a' (nwGateVar ℓ S C i₀ o ho) =
      lookup (evalGates emptyOracle (nwRestrict ℓ S (nwSeedOf a') i₀.val) C.gates []) o := by
  intro a'
  have hz' : nwSeedOf a' = fun j : Fin d =>
      let orig := nwSeedOf a j
      if doFlip && decide (j = seedPos) then !orig else orig := by
    funext j
    dsimp only [nwSeedOf, a', nwRepairAssign]
    simp only [j.isLt, ↓reduceDIte]
  rw [hz']
  dsimp only [a', nwRepairAssign, nwGateVar]
  have hge : ¬ d + (i₀.val * C.gates.length + o) < d := by omega
  have hdiv : (d + (i₀.val * C.gates.length + o) - d) / C.gates.length = i₀.val := by
    rw [Nat.add_sub_cancel_left]
    exact ProofComplexityGenerators.block_div ho
  have hmod : (d + (i₀.val * C.gates.length + o) - d) % C.gates.length = o := by
    rw [Nat.add_sub_cancel_left]
    exact ProofComplexityGenerators.block_mod ho
  simp only [hge, ↓reduceDIte, hdiv, ↓reduceIte, hmod]

private theorem nwRepairAssign_preserves_other_row {m d : Nat} (ℓ : Nat)
    (S : Fin m → Finset (Fin d)) (C : OracleCircuit.Circuit) (b : Fin m → Bool)
    (a : Assignment (nwTauVars ℓ S C)) (i₀ i : Fin m) (seedPos : Fin d) (doFlip : Bool)
    (hne : i ≠ i₀) (hnotmem : seedPos ∉ S i) (hsat : NWRowSat ℓ S C b i a) :
    NWRowSat ℓ S C b i (nwRepairAssign ℓ S C a i₀ seedPos doFlip) := by
  let a' := nwRepairAssign ℓ S C a i₀ seedPos doFlip
  have hrestr : nwRestrict ℓ S (nwSeedOf a') i.val = nwRestrict ℓ S (nwSeedOf a) i.val := by
    dsimp only [nwRestrict]
    simp only [i.isLt, ↓reduceDIte]
    congr 1
    funext idx
    dsimp only [restrictBit]
    let el := finsetElems (S i)
    change (match el[idx.val]? with | some p => nwSeedOf a' p | none => false) =
      match el[idx.val]? with | some p => nwSeedOf a p | none => false
    cases hget : el[idx.val]? with
    | none => rfl
    | some p =>
        have hp_in : p ∈ S i := PNP.HardnessVsRandomnessNW.mem_finsetElems.mp
          (List.mem_of_getElem? hget)
        have hp_ne : p ≠ seedPos := fun heq => hnotmem (heq ▸ hp_in)
        dsimp only [nwSeedOf, a', nwRepairAssign]
        simp only [p.isLt, ↓reduceDIte, decide_eq_false hp_ne, Bool.and_false, Bool.false_eq_true,
          ↓reduceIte]
  obtain ⟨hblock, hout⟩ := hsat
  refine ⟨fun o ho => ?_, by rw [hrestr]; exact hout⟩
  rw [hrestr]
  dsimp only [a', nwRepairAssign, nwGateVar]
  have hge : ¬ d + (i.val * C.gates.length + o) < d := by omega
  have hdiv : (d + (i.val * C.gates.length + o) - d) / C.gates.length = i.val := by
    rw [Nat.add_sub_cancel_left]
    exact ProofComplexityGenerators.block_div ho
  have hne_val : i.val ≠ i₀.val := fun h => hne (Fin.ext h)
  simp only [hge, ↓reduceDIte, hdiv, hne_val, ↓reduceIte]
  exact hblock o ho

private theorem nwRepairAssign_diff {m d : Nat} (ℓ : Nat) (S : Fin m → Finset (Fin d))
    (C : OracleCircuit.Circuit) (a : Assignment (nwTauVars ℓ S C))
    (i₀ : Fin m) (seedPos : Fin d) (doFlip : Bool) (v : Fin (nwTauVars ℓ S C))
    (hdiff : a v ≠ nwRepairAssign ℓ S C a i₀ seedPos doFlip v) :
    v.val = seedPos.val ∨ (d ≤ v.val ∧ (v.val - d) / C.gates.length = i₀.val) := by
  dsimp only [nwRepairAssign] at hdiff
  by_cases hv : v.val < d
  · simp only [hv, ↓reduceDIte] at hdiff
    by_cases hvp : (⟨v.val, hv⟩ : Fin d) = seedPos
    · exact Or.inl (congrArg Fin.val hvp)
    · simp only [decide_eq_false hvp, Bool.and_false, Bool.false_eq_true, ↓reduceIte] at hdiff
      exact False.elim (hdiff rfl)
  · simp only [hv, ↓reduceDIte] at hdiff
    by_cases hdiv : (v.val - d) / C.gates.length = i₀.val
    · exact Or.inr ⟨by omega, hdiv⟩
    · simp only [hdiv, ↓reduceIte] at hdiff
      exact False.elim (hdiff rfl)

/-! ### 1D. Instantiation 2 & 3: Parametric `nwXorCircuit` & `nwNonlinearCircuit` Lower Bounds -/

/-- **Theorem 1A — Parametric ABSRW Exponential `DAGRes` & `TreeRes` Lower Bound on `τ(NW_{A, ⊕})`:**
for any `(r, c)`-boundary expander `A : F2Matrix m n` (`1 ≤ c`, `2 ≤ r`) with exact row weight
`ℓ ≥ 1` and any target `b : Fin m → Bool`, letting `G := nwXorCircuit ℓ A`,
`N := n + m * (xorCircuit ℓ).gates.length`, and `W := (c * (r / 2 + 1)) / ℓ`:
1. Every `π : DAGResProof (tauCNF G (finVecToWord b))` has width `≥ W` and
   size `≥ 2 ^ ((W - 3) ^ 2 / (8 * N))`.
2. Every `t : TreeResProof (tauCNF G (finVecToWord b))` has size `≥ 2 ^ (W - 3)`. -/
theorem absrw_nw_generator_dagRes_exp_lower_bound {m n ℓ r c : Nat}
    (A : F2Matrix m n) (b : Fin m → Bool)
    (hℓ : 1 ≤ ℓ) (hwt : HasExactRowWeight A ℓ) (hexp : IsBoundaryExpander A r c)
    (hc : 1 ≤ c) (hr : 2 ≤ r) :
    let G := nwXorCircuit ℓ A
    let N := n + m * (xorCircuit ℓ).gates.length
    let W := (c * (r / 2 + 1)) / ℓ
    (∀ π : DAGResProof (tauCNF G (finVecToWord b)), W ≤ π.width) ∧
    (∀ π : DAGResProof (tauCNF G (finVecToWord b)), 2 ^ ((W - 3) ^ 2 / (8 * N)) ≤ π.size) ∧
    (∀ t : TreeResProof (tauCNF G (finVecToWord b)), 2 ^ (W - 3) ≤ t.tree.size) := by
  intro G N W
  have hwt_le : HasBoundedRowWeight A ℓ := fun i => by rw [hwt i]
  have hN_eq : nwTauVars ℓ (matrixSetSystem A) (xorCircuit ℓ) = N :=
    nwTauVars_eq ℓ (matrixSetSystem A) (xorCircuit ℓ)
  have hCwf := xorCircuit_wf ℓ
  have hCpure := xorCircuit_pure ℓ
  have hout_eval : ∀ (z : Fin n → Bool) (i : Fin m),
      lookup (evalGates emptyOracle (nwRestrict ℓ (matrixSetSystem A) z i.val)
        (xorCircuit ℓ).gates []) (xorCircuit ℓ).output = f2Dot (A i) z := by
    intro z i
    have h1 := nwXorCircuit_eval ℓ A hwt_le z
    have h2 := congrArg (fun w => lookup w i.val) h1
    rw [lookup_finVecToWord (f2MatVec A z) i] at h2
    dsimp only [f2MatVec] at h2
    rw [← h2]
    let resW := evalMulti (nwXorCircuit ℓ A) (finVecToWord z)
    have hi_out : i.val < resW.length := by
      dsimp only [resW]; rw [evalMulti_length, (nwXorCircuit_size ℓ A).2.1]; exact i.isLt
    change _ = lookup resW i.val
    rw [lookup_eq_getElem hi_out]
    have hev_i : resW[i.val]'hi_out =
        evalPureAt (nwGates ℓ (matrixSetSystem A) (xorCircuit ℓ) m) (finVecToWord z)
          (i.val * (xorCircuit ℓ).gates.length + (xorCircuit ℓ).output) := by
      let ev := (List.range m).map (fun j =>
        evalPureAt (nwGates ℓ (matrixSetSystem A) (xorCircuit ℓ) m) (finVecToWord z)
          (j * (xorCircuit ℓ).gates.length + (xorCircuit ℓ).output))
      have hev_eq : resW = ev := by
        dsimp only [resW, evalMulti, nwXorCircuit, nwCircuit, ev]
        rw [List.map_map]; rfl
      have hi_ev : i.val < ev.length := by dsimp only [ev]; simp [i.isLt]
      calc resW[i.val]'hi_out
          = ev[i.val]'hi_ev := by congr 1
        _ = _ := by dsimp only [ev]; rw [List.getElem_map, List.getElem_range]
    rw [hev_i]
    dsimp only [evalPureAt]
    rw [lookup_nwGates ℓ (matrixSetSystem A) (xorCircuit ℓ) z m (Nat.le_refl m) i.val i.isLt
      (xorCircuit ℓ).output hCwf.1]
  let S : RowBlockSystem (nwTauVars ℓ (matrixSetSystem A) (xorCircuit ℓ)) m n
      (tauCNF G (finVecToWord b)) :=
    { RowSat := NWRowSat ℓ (matrixSetSystem A) (xorCircuit ℓ) b
      mat := A
      r := r
      cExp := c
      blameDeg := ℓ
      blameCols := fun v =>
        if hv : v.val < n then [⟨v.val, hv⟩]
        else
          let idx := (v.val - n) / (xorCircuit ℓ).gates.length
          if hi : idx < m then rowSupport A ⟨idx, hi⟩ else []
      blameDeg_le := fun v => by
        dsimp only
        split
        · exact hℓ
        · split
          · rw [hwt _]
          · exact Nat.zero_le ℓ
      boundary_exp := hexp
      axiom_covered := nwRowSat_covers_tauCNF ℓ (matrixSetSystem A) (xorCircuit ℓ) hCwf hCpure b
      local_sat := fun I hnd hlen => by
        obtain ⟨z, hz⟩ := boundaryExpander_subsys_sat A hexp hc b I hnd hlen
        let a := nwCanonicalAssign ℓ (matrixSetSystem A) (xorCircuit ℓ) z
        have hz_eq : nwSeedOf a = z := by
          funext j; dsimp only [nwSeedOf, a, nwCanonicalAssign]; simp [j.isLt]
        refine ⟨a, fun i hi => ⟨fun o ho => ?_, ?_⟩⟩
        · rw [hz_eq]
          dsimp only [a, nwCanonicalAssign, nwGateVar]
          have hge : ¬ n + (i.val * (xorCircuit ℓ).gates.length + o) < n := by omega
          simp only [hge, ↓reduceDIte, Nat.add_sub_cancel_left,
            ProofComplexityGenerators.block_div ho, ProofComplexityGenerators.block_mod ho]
        · rw [hz_eq, hout_eval z i]; exact hz i hi
      unique_flip_repair := fun I j i₀ hi₀ hA0 huniq a ha_other => by
        let z := nwSeedOf a
        let doFlip : Bool := decide (f2Dot (A i₀) z ≠ b i₀)
        let a' := nwRepairAssign ℓ (matrixSetSystem A) (xorCircuit ℓ) a i₀ j doFlip
        refine ⟨a', fun i hi => ?_, fun v hv => ?_⟩
        · by_cases heq : i = i₀
          · subst heq
            refine ⟨nwRepairAssign_block_self ℓ (matrixSetSystem A) (xorCircuit ℓ) a i j doFlip,
              ?_⟩
            rw [nwRepairAssign_seed]
            cases hdf : doFlip with
            | false =>
                simp only [Bool.false_eq_true, ↓reduceIte, hout_eval (nwSeedOf a) i]
                dsimp only [doFlip, z] at hdf
                by_contra hne
                exact of_decide_eq_false hdf hne
            | true =>
                simp only [↓reduceIte, hout_eval (flipBit (nwSeedOf a) j) i]
                dsimp only [doFlip, z] at hdf
                have hne := of_decide_eq_true hdf
                rw [f2Dot_flipBit, hA0]
                cases h1 : f2Dot (A i) (nwSeedOf a) <;> cases h2 : b i <;> simp_all
          · have hnm : j ∉ matrixSetSystem A i := by
              intro hm
              have hmem_rs : j ∈ rowSupport A i := by
                rw [← finsetElems_matrixSetSystem A i]
                exact PNP.HardnessVsRandomnessNW.mem_finsetElems.mpr hm
              have hAij : A i j = true := (List.mem_filter.mp hmem_rs).2
              rw [huniq i hi heq] at hAij; cases hAij
            exact nwRepairAssign_preserves_other_row ℓ (matrixSetSystem A) (xorCircuit ℓ) b
              a i₀ i j doFlip heq hnm (ha_other i hi heq)
        · rcases nwRepairAssign_diff ℓ (matrixSetSystem A) (xorCircuit ℓ) a i₀ j doFlip v hv with
            hvj | ⟨hge, hdiv⟩
          · have hlt : v.val < n := hvj ▸ j.isLt
            dsimp only
            simp only [hlt, ↓reduceDIte, List.mem_singleton]
            exact Fin.ext hvj.symm
          · have hnotlt : ¬ v.val < n := by omega
            dsimp only
            simp only [hnotlt, ↓reduceDIte, hdiv, i₀.isLt]
            exact List.mem_filter.mpr ⟨List.mem_finRange j, hA0⟩ }
  have hw_all : ∀ π : DAGResProof (tauCNF G (finVecToWord b)), W ≤ π.width := fun π => by
    have h := rowBlockSystem_dagRes_width_lb S hr π
    have h' : c * (r / 2 + 1) ≤ ℓ * π.width := h
    dsimp only [W]
    exact Nat.div_le_of_le_mul h'
  have hcnf_w : cnfWidth (tauCNF G (finVecToWord b)) ≤ 3 :=
    cnfWidth_le_of_all (tauCNF_width_le G (finVecToWord b))
  refine ⟨hw_all, fun π => ?_, fun t => ?_⟩
  · have hbsw := bsw_dag_width_to_size hw_all π
    have hden_eq : (G.inLen + G.gates.length) = N := hN_eq
    have hbsw' : 2 ^ ((W - cnfWidth (tauCNF G (finVecToWord b))) ^ 2 / (8 * N)) ≤ π.size := by
      simpa only [hden_eq] using hbsw
    refine Nat.le_trans (Nat.pow_le_pow_right (by omega) ?_) hbsw'
    have hsub : W - 3 ≤ W - cnfWidth (tauCNF G (finVecToWord b)) := by omega
    exact Nat.div_le_div_right (Nat.pow_le_pow_left hsub 2)
  · have htree_w : ∀ t' : TreeResProof (tauCNF G (finVecToWord b)), W ≤ treeResWidth t'.tree :=
      fun t' => by
        obtain ⟨π', _, hweq⟩ := treeRes_embeds_in_dagRes t'
        rw [← hweq]; exact hw_all π'
    have hbsw := (bsw_tree_width_to_size htree_w t).2.1
    exact Nat.le_trans (Nat.pow_le_pow_right (by omega) (by omega)) hbsw

/-- **Theorem 1B — Parametric ABSRW Exponential `DAGRes` Lower Bound on Nonlinear `τ(NW_{A, ⊕∧})`:**
for any `(r, c)`-boundary expander `A : F2Matrix m n` (`1 ≤ c`, `2 ≤ r`) with exact row weight
`ℓ ≥ 1` and auxiliary quadratic seed length `k` satisfying `2 * m ≤ k * (k - 1)`, setting
`G := nwNonlinearCircuit ℓ A k hk`, `N := (n + k) + m * (xorAndCircuit ℓ).gates.length`, and
`W := (c * (r / 2 + 1)) / ℓ`: every `DAGResProof (tauCNF G (finVecToWord b))` has width `≥ W`
and size `≥ 2 ^ ((W - 3) ^ 2 / (8 * N))`. -/
theorem absrw_nonlinear_nw_dagRes_exp_lower_bound {m n ℓ k r c : Nat}
    (A : F2Matrix m n) (hk : 2 * m ≤ k * (k - 1)) (b : Fin m → Bool)
    (hℓ : 1 ≤ ℓ) (hwt : HasExactRowWeight A ℓ) (hexp : IsBoundaryExpander A r c)
    (hc : 1 ≤ c) (hr : 2 ≤ r) :
    let G := nwNonlinearCircuit ℓ A k hk
    let N := (n + k) + m * (xorAndCircuit ℓ).gates.length
    let W := (c * (r / 2 + 1)) / ℓ
    (∀ π : DAGResProof (tauCNF G (finVecToWord b)), W ≤ π.width) ∧
    (∀ π : DAGResProof (tauCNF G (finVecToWord b)), 2 ^ ((W - 3) ^ 2 / (8 * N)) ≤ π.size) := by
  intro G N W
  have hN_eq : nwTauVars (ℓ + 2) (nonlinearSetSystem A k hk) (xorAndCircuit ℓ) = N :=
    nwTauVars_eq (ℓ + 2) (nonlinearSetSystem A k hk) (xorAndCircuit ℓ)
  have hCwf := xorAndCircuit_wf ℓ
  have hCpure := xorAndCircuit_pure ℓ
  have hout_eval : ∀ (z : Fin (n + k) → Bool) (i : Fin m),
      lookup (evalGates emptyOracle (nwRestrict (ℓ + 2) (nonlinearSetSystem A k hk) z i.val)
        (xorAndCircuit ℓ).gates []) (xorAndCircuit ℓ).output = nwNonlinearFn A k hk z i := by
    intro z i
    have h1 := nwNonlinearCircuit_eval ℓ A k hk hwt z
    have h2 := congrArg (fun w => lookup w i.val) h1
    rw [lookup_finVecToWord (nwNonlinearFn A k hk z) i] at h2
    rw [← h2]
    let resW := evalMulti G (finVecToWord z)
    have hi_out : i.val < resW.length := by
      dsimp only [resW]; rw [evalMulti_length, (nwNonlinearCircuit_size ℓ A k hk).2.1]; exact i.isLt
    change _ = lookup resW i.val
    rw [lookup_eq_getElem hi_out]
    have hev_i : resW[i.val]'hi_out =
        evalPureAt (nwGates (ℓ + 2) (nonlinearSetSystem A k hk) (xorAndCircuit ℓ) m)
          (finVecToWord z) (i.val * (xorAndCircuit ℓ).gates.length + (xorAndCircuit ℓ).output) := by
      let ev := (List.range m).map (fun j =>
        evalPureAt (nwGates (ℓ + 2) (nonlinearSetSystem A k hk) (xorAndCircuit ℓ) m)
          (finVecToWord z) (j * (xorAndCircuit ℓ).gates.length + (xorAndCircuit ℓ).output))
      have hev_eq : resW = ev := by
        dsimp only [resW, evalMulti, G, nwNonlinearCircuit, nwCircuit, ev]
        rw [List.map_map]; rfl
      have hi_ev : i.val < ev.length := by dsimp only [ev]; simp [i.isLt]
      calc resW[i.val]'hi_out
          = ev[i.val]'hi_ev := by congr 1
        _ = _ := by dsimp only [ev]; rw [List.getElem_map, List.getElem_range]
    rw [hev_i]
    dsimp only [evalPureAt]
    rw [lookup_nwGates (ℓ + 2) (nonlinearSetSystem A k hk) (xorAndCircuit ℓ) z m (Nat.le_refl m)
      i.val i.isLt (xorAndCircuit ℓ).output hCwf.1]
  let S : RowBlockSystem (nwTauVars (ℓ + 2) (nonlinearSetSystem A k hk) (xorAndCircuit ℓ)) m n
      (tauCNF G (finVecToWord b)) :=
    { RowSat := NWRowSat (ℓ + 2) (nonlinearSetSystem A k hk) (xorAndCircuit ℓ) b
      mat := A
      r := r
      cExp := c
      blameDeg := ℓ
      blameCols := fun v =>
        if hv : v.val < n then [⟨v.val, hv⟩]
        else if v.val < n + k then []
        else
          let idx := (v.val - (n + k)) / (xorAndCircuit ℓ).gates.length
          if hi : idx < m then rowSupport A ⟨idx, hi⟩ else []
      blameDeg_le := fun v => by
        dsimp only
        split
        · exact hℓ
        · split
          · exact Nat.zero_le ℓ
          · split
            · rw [hwt _]
            · exact Nat.zero_le ℓ
      boundary_exp := hexp
      axiom_covered :=
        nwRowSat_covers_tauCNF (ℓ + 2) (nonlinearSetSystem A k hk) (xorAndCircuit ℓ) hCwf hCpure b
      local_sat := fun I hnd hlen => by
        obtain ⟨x, hx⟩ := boundaryExpander_subsys_sat A hexp hc b I hnd hlen
        let z : Fin (n + k) → Bool := fun p => if hp : p.val < n then x ⟨p.val, hp⟩ else false
        let a := nwCanonicalAssign (ℓ + 2) (nonlinearSetSystem A k hk) (xorAndCircuit ℓ) z
        have hz_eq : nwSeedOf a = z := by
          funext p; dsimp only [nwSeedOf, a, nwCanonicalAssign]; simp [p.isLt]
        refine ⟨a, fun i hi => ⟨fun o ho => ?_, ?_⟩⟩
        · rw [hz_eq]
          dsimp only [a, nwCanonicalAssign, nwGateVar]
          have hge : ¬ (n + k) + (i.val * (xorAndCircuit ℓ).gates.length + o) < n + k := by omega
          simp only [hge, ↓reduceDIte, Nat.add_sub_cancel_left,
            ProofComplexityGenerators.block_div ho, ProofComplexityGenerators.block_mod ho]
        · rw [hz_eq, hout_eval z i]
          dsimp only [nwNonlinearFn]
          have hi_lt := i.isLt
          have hp2 : (triPair i.val).2 < k :=
            triPair_snd_lt (k := i.val) (B := k) (Nat.lt_of_lt_of_le (by omega) hk)
          have hp1 : (triPair i.val).1 < (triPair i.val).2 := (triPair_spec i.val).1
          have haux : z ⟨n + (triPair i.val).1, by omega⟩ = false := by
            dsimp only [z]; simp
          rw [haux, Bool.false_and, Bool.xor_false]
          have hlin : (fun j : Fin n => z ⟨j.val, by omega⟩) = x := by
            funext j; dsimp only [z]; simp [j.isLt]
          rw [hlin]; exact hx i hi
      unique_flip_repair := fun I j i₀ hi₀ hA0 huniq a ha_other => by
        let z := nwSeedOf a
        let seedPos : Fin (n + k) := ⟨j.val, Nat.lt_of_lt_of_le j.isLt (Nat.le_add_right _ _)⟩
        let doFlip : Bool := decide (nwNonlinearFn A k hk z i₀ ≠ b i₀)
        let a' := nwRepairAssign (ℓ + 2) (nonlinearSetSystem A k hk) (xorAndCircuit ℓ)
          a i₀ seedPos doFlip
        refine ⟨a', fun i hi => ?_, fun v hv => ?_⟩
        · by_cases heq : i = i₀
          · subst heq
            refine ⟨nwRepairAssign_block_self (ℓ + 2) (nonlinearSetSystem A k hk)
              (xorAndCircuit ℓ) a i seedPos doFlip, ?_⟩
            rw [nwRepairAssign_seed]
            cases hdf : doFlip with
            | false =>
                simp only [Bool.false_eq_true, ↓reduceIte, hout_eval (nwSeedOf a) i]
                dsimp only [doFlip, z] at hdf
                by_contra hne
                exact of_decide_eq_false hdf hne
            | true =>
                simp only [↓reduceIte, hout_eval (flipBit (nwSeedOf a) seedPos) i]
                dsimp only [doFlip, z] at hdf
                have hne := of_decide_eq_true hdf
                have hflip_eval : nwNonlinearFn A k hk (flipBit (nwSeedOf a) seedPos) i =
                    !(nwNonlinearFn A k hk (nwSeedOf a) i) := by
                  have hi_lt := i.isLt
                  have hp2 : (triPair i.val).2 < k :=
                    triPair_snd_lt (k := i.val) (B := k) (Nat.lt_of_lt_of_le (by omega) hk)
                  have hp1 : (triPair i.val).1 < (triPair i.val).2 := (triPair_spec i.val).1
                  dsimp only [nwNonlinearFn, f2MatVec]
                  have hx_eq :
                      (fun col : Fin n => flipBit (nwSeedOf a) seedPos ⟨col.val, by omega⟩) =
                      flipBit (fun col : Fin n => nwSeedOf a ⟨col.val, by omega⟩) j := by
                    funext col
                    dsimp only [flipBit, seedPos]
                    by_cases hcj : col = j
                    · subst hcj; simp
                    · have hne_f : (⟨col.val, by omega⟩ : Fin (n + k)) ≠ ⟨j.val, by omega⟩ :=
                        fun h => hcj (Fin.ext (congrArg (fun x : Fin (n + k) => x.val) h))
                      simp [hcj, hne_f]
                  have hy1 : flipBit (nwSeedOf a) seedPos ⟨n + (triPair i.val).1, by omega⟩ =
                      nwSeedOf a ⟨n + (triPair i.val).1, by omega⟩ := by
                    dsimp only [flipBit, seedPos]
                    have hne1 : (⟨n + (triPair i.val).1, by omega⟩ : Fin (n + k)) ≠
                        ⟨j.val, by omega⟩ := fun h => by
                          have hv1 := congrArg (fun x : Fin (n + k) => x.val) h
                          dsimp only at hv1
                          have hjlt := j.isLt
                          omega
                    simp [hne1]
                  have hy2 : flipBit (nwSeedOf a) seedPos ⟨n + (triPair i.val).2, by omega⟩ =
                      nwSeedOf a ⟨n + (triPair i.val).2, by omega⟩ := by
                    dsimp only [flipBit, seedPos]
                    have hne2 : (⟨n + (triPair i.val).2, by omega⟩ : Fin (n + k)) ≠
                        ⟨j.val, by omega⟩ := fun h => by
                          have hv2 := congrArg (fun x : Fin (n + k) => x.val) h
                          dsimp only at hv2
                          have hjlt := j.isLt
                          omega
                    simp [hne2]
                  rw [hx_eq, hy1, hy2, f2Dot_flipBit, hA0]
                  cases f2Dot (A i) (fun col : Fin n => nwSeedOf a ⟨col.val, by omega⟩) <;>
                    cases nwSeedOf a ⟨n + (triPair i.val).1, by omega⟩ <;>
                    cases nwSeedOf a ⟨n + (triPair i.val).2, by omega⟩ <;> rfl
                rw [hflip_eval]
                cases h1 : nwNonlinearFn A k hk (nwSeedOf a) i <;> cases h2 : b i <;> simp_all
          · have hnm : seedPos ∉ nonlinearSetSystem A k hk i := by
              intro hm
              have hm_el := PNP.HardnessVsRandomnessNW.mem_finsetElems.mpr hm
              rw [finsetElems_nonlinearSetSystem] at hm_el
              dsimp only [nonlinearRowList] at hm_el
              rcases List.mem_append.mp hm_el with hlin | hpair
              · obtain ⟨col, hcol, hceq⟩ := List.mem_map.mp hlin
                have hcj : col = j := Fin.ext (congrArg (fun x : Fin (n + k) => x.val) hceq)
                subst hcj
                have hAij : A i col = true := (List.mem_filter.mp hcol).2
                rw [huniq i hi heq] at hAij; cases hAij
              · simp only [List.mem_cons, List.not_mem_nil, or_false] at hpair
                rcases hpair with hp1 | hp2
                · have hv1 := congrArg (fun x : Fin (n + k) => x.val) hp1
                  dsimp only [seedPos] at hv1
                  have hjlt := j.isLt; omega
                · have hv2 := congrArg (fun x : Fin (n + k) => x.val) hp2
                  dsimp only [seedPos] at hv2
                  have hjlt := j.isLt; omega
            exact nwRepairAssign_preserves_other_row (ℓ + 2) (nonlinearSetSystem A k hk)
              (xorAndCircuit ℓ) b a i₀ i seedPos doFlip heq hnm (ha_other i hi heq)
        · rcases nwRepairAssign_diff (ℓ + 2) (nonlinearSetSystem A k hk) (xorAndCircuit ℓ)
            a i₀ seedPos doFlip v hv with hvj | ⟨hge, hdiv⟩
          · have hlt : v.val < n := hvj ▸ j.isLt
            dsimp only
            simp only [hlt, ↓reduceDIte, List.mem_singleton]
            exact Fin.ext hvj.symm
          · have hnotlt1 : ¬ v.val < n := by omega
            have hnotlt2 : ¬ v.val < n + k := by omega
            dsimp only
            simp only [hnotlt1, hnotlt2, ↓reduceDIte, ↓reduceIte, hdiv, i₀.isLt]
            exact List.mem_filter.mpr ⟨List.mem_finRange j, hA0⟩ }
  have hw_all : ∀ π : DAGResProof (tauCNF G (finVecToWord b)), W ≤ π.width := fun π => by
    have h := rowBlockSystem_dagRes_width_lb S hr π
    have h' : c * (r / 2 + 1) ≤ ℓ * π.width := h
    dsimp only [W]
    exact Nat.div_le_of_le_mul h'
  have hcnf_w : cnfWidth (tauCNF G (finVecToWord b)) ≤ 3 :=
    cnfWidth_le_of_all (tauCNF_width_le G (finVecToWord b))
  refine ⟨hw_all, fun π => ?_⟩
  have hbsw := bsw_dag_width_to_size hw_all π
  have hden_eq : (G.inLen + G.gates.length) = N := hN_eq
  have hbsw' : 2 ^ ((W - cnfWidth (tauCNF G (finVecToWord b))) ^ 2 / (8 * N)) ≤ π.size := by
    simpa only [hden_eq] using hbsw
  refine Nat.le_trans (Nat.pow_le_pow_right (by omega) ?_) hbsw'
  have hsub : W - 3 ≤ W - cnfWidth (tauCNF G (finVecToWord b)) := by omega
  exact Nat.div_le_div_right (Nat.pow_le_pow_left hsub 2)

/-! ### 1E. Exponential-vs-Polynomial Dominance & Unconditional `HardFor` Discharges -/

private theorem succ_le_two_pow : ∀ u : Nat, u + 1 ≤ 2 ^ u
  | 0 => by decide
  | 1 => by decide
  | u + 2 => by
      have ih := succ_le_two_pow (u + 1)
      rw [Nat.pow_succ]
      omega

private theorem cube_succ_le_two_pow (r : Nat) (hr : 24 ≤ r) :
    (r + 1) ^ 3 ≤ 2 ^ r := by
  let u := r / 4
  have hu6 : 6 ≤ u := by omega
  have hr_le : r + 1 ≤ 4 * (u + 1) := by omega
  have hu_pow : u + 1 ≤ 2 ^ u := succ_le_two_pow u
  have h4 : 4 * (u + 1) ≤ 2 ^ (u + 2) := by
    have h2 : 2 ^ (u + 2) = 4 * 2 ^ u := by rw [Nat.pow_add]; ring
    rw [h2]; exact Nat.mul_le_mul_left 4 hu_pow
  have hcube : (r + 1) ^ 3 ≤ (2 ^ (u + 2)) ^ 3 :=
    Nat.pow_le_pow_left (Nat.le_trans hr_le h4) 3
  have hexp : (2 ^ (u + 2)) ^ 3 = 2 ^ (3 * u + 6) := by
    rw [← Nat.pow_mul]; congr 1; omega
  rw [hexp] at hcube
  have hle : 3 * u + 6 ≤ r := by omega
  exact Nat.le_trans hcube (Nat.pow_le_pow_right (by omega) hle)

/-- Elementary exponential-versus-polynomial dominance: for any polynomial `c * (A * n + B) ^ d`
and any linear divisor `K ≥ 1`, there exists `n₀` such that `c * (A * n + B) ^ d < 2 ^ (n / K)`
for all `n ≥ n₀`. -/
theorem poly_lt_two_pow_div (c d A B K : Nat) (hK : 1 ≤ K) :
    ∃ n₀ : Nat, ∀ n, n₀ ≤ n → c * (A * n + B) ^ d < 2 ^ (n / K) := by
  let M := c + A + B + 2
  let E := d + 1
  let Q := K * (E + 1)
  have hQ_pos : 0 < Q := Nat.mul_pos hK (by omega)
  refine ⟨(24 + M * Q) * Q, fun n hn => ?_⟩
  let r := n / Q
  have hr_ge : 24 + M * Q ≤ r := (Nat.le_div_iff_mul_le hQ_pos).mpr hn
  have hr24 : 24 ≤ r := by omega
  have hMQ_le : M * Q ≤ r := by omega
  have hM_le : M ≤ r := Nat.le_trans (Nat.le_mul_of_pos_right M hQ_pos) hMQ_le
  have hQ_le : Q ≤ r := Nat.le_trans (Nat.le_mul_of_pos_left Q (by omega)) hMQ_le
  have hn_lt : n + 1 ≤ Q * (r + 1) := by
    have hdiv : n < r * Q + Q := Nat.lt_div_mul_add hQ_pos
    have hq_mul : r * Q + Q = Q * (r + 1) := by ring
    omega
  have hn_sq : n + 1 ≤ (r + 1) ^ 2 := by
    calc n + 1 ≤ Q * (r + 1) := hn_lt
      _ ≤ (r + 1) * (r + 1) := Nat.mul_le_mul_right (r + 1) (by omega)
      _ = (r + 1) ^ 2 := (Nat.pow_two (r + 1)).symm
  have hMn_le : M * (n + 1) ≤ 2 ^ r := by
    calc M * (n + 1) ≤ (r + 1) * (r + 1) ^ 2 := Nat.mul_le_mul (by omega) hn_sq
      _ = (r + 1) ^ 3 := by ring
      _ ≤ 2 ^ r := cube_succ_le_two_pow r hr24
  have hpoly_le : c * (A * n + B) ^ d ≤ (M * (n + 1)) ^ E := by
    have hbase : A * n + B ≤ M * (n + 1) := by
      dsimp only [M]; rw [Nat.mul_add, Nat.mul_one]
      have hAn : A * n ≤ (c + A + B + 2) * n := Nat.mul_le_mul_right n (by omega)
      omega
    have hpow : (A * n + B) ^ d ≤ (M * (n + 1)) ^ d := Nat.pow_le_pow_left hbase d
    have hc_le : c ≤ M * (n + 1) := by
      have h1 : M ≤ M * (n + 1) := Nat.le_mul_of_pos_right M (Nat.succ_pos n)
      dsimp only [M] at h1 ⊢; omega
    calc c * (A * n + B) ^ d ≤ (M * (n + 1)) * (M * (n + 1)) ^ d := Nat.mul_le_mul hc_le hpow
      _ = (M * (n + 1)) ^ E := by dsimp only [E]; rw [Nat.pow_succ, Nat.mul_comm]
  have hpow_E : (M * (n + 1)) ^ E ≤ 2 ^ (r * E) := by
    calc (M * (n + 1)) ^ E ≤ (2 ^ r) ^ E := Nat.pow_le_pow_left hMn_le E
      _ = 2 ^ (r * E) := (Nat.pow_mul 2 r E).symm
  have hrE_lt : r * E < n / K := by
    have hK_mul : K * (r * (E + 1)) ≤ n := by
      have h1 : K * (r * (E + 1)) = Q * r := by dsimp only [Q]; ring
      rw [h1]
      exact Nat.mul_div_le n Q
    have hle_div : r * (E + 1) ≤ n / K :=
      (Nat.le_div_iff_mul_le hK).mpr (by rw [Nat.mul_comm]; exact hK_mul)
    have hr_pos : 0 < r := by omega
    rw [Nat.mul_succ] at hle_div
    omega
  exact Nat.lt_of_le_of_lt (Nat.le_trans hpoly_le hpow_E) (two_pow_lt_two_pow hrE_lt)

private theorem dagRes_cast_word {G : MultiOutputCircuit} {b₁ b₂ : Word} (h : b₁ = b₂)
    (π : DAGResProof (tauCNF G b₂)) :
    ∃ π' : DAGResProof (tauCNF G b₁), π'.width = π.width ∧ π'.size = π.size := by
  subst h; exact ⟨π, rfl, rfl⟩

/-- **Theorem 1C — Unconditional Exponential `DAGRes` Lower Bound on `explicitABSRWGen`:**
for every `n ≥ 40000`, every `b` avoiding `explicitABSRWGen.circ n`, and every
`π : DAGResProof (tauCNF (explicitABSRWGen.circ n) b)`:
1. `π.width ≥ ((n + 8) / 604) / 8` (linear width `Ω(n)`).
2. `π.size ≥ 2 ^ ((n + 8) / 100000000000)` (exponential size `2 ^ Ω(n)`). -/
theorem explicitABSRWGen_dagRes_exp_lower_bound (n : Nat) (hn : 40000 ≤ n)
    (b : Word) (hb : IsAvoidSolution (explicitABSRWGen.circ n) b)
    (π : DAGResProof (tauCNF (explicitABSRWGen.circ n) b)) :
    ((n + 8) / 604) / 8 ≤ π.width ∧ 2 ^ ((n + 8) / 100000000000) ≤ π.size := by
  let m0 := n + 8
  let A := explicitExpanderMat m0
  have hblen : b.length = 2 * m0 := by
    have := hb.1; rw [explicitABSRWGen_outLen] at this; exact this
  let bv : Fin (2 * m0) → Bool := wordToFinVec (2 * m0) b
  have hbeq : finVecToWord bv = b := finVecToWord_wordToFinVec hblen
  have hwt : HasExactRowWeight A 8 := explicitExpanderMat_exactRowWeight m0 (by omega)
  have hexp : IsBoundaryExpander A (m0 / 604) 2 := explicitExpanderMat_boundary_expander m0 (by omega)
  have hr : 2 ≤ m0 / 604 := by dsimp only [m0]; omega
  have hlb := absrw_nw_generator_dagRes_exp_lower_bound A bv (by omega) hwt hexp (by omega) hr
  obtain ⟨π', hw_eq, hs_eq⟩ := dagRes_cast_word (G := nwXorCircuit 8 A) hbeq π
  have hw : (2 * ((m0 / 604) / 2 + 1)) / 8 ≤ π.width := hw_eq ▸ hlb.1 π'
  have hs : 2 ^ (((2 * ((m0 / 604) / 2 + 1)) / 8 - 3) ^ 2 /
      (8 * (m0 + 2 * m0 * (xorCircuit 8).gates.length))) ≤ π.size := hs_eq ▸ hlb.2.1 π'
  let W := (2 * ((m0 / 604) / 2 + 1)) / 8
  have hW_ge : (m0 / 604) / 8 ≤ W := by
    dsimp only [W]
    exact Nat.div_le_div_right (by omega)
  refine ⟨Nat.le_trans hW_ge hw, ?_⟩
  have hN_eq : m0 + 2 * m0 * (xorCircuit 8).gates.length = 115 * m0 := by
    have hg : (xorCircuit 8).gates.length = 57 := by decide
    rw [hg]; ring
  rw [hN_eq] at hs
  have hW3 : m0 / 10000 ≤ W - 3 := by
    dsimp only [W]
    have hm0 : 40008 ≤ m0 := by dsimp only [m0]; omega
    omega
  have hexp_ge : m0 / 100000000000 ≤ (W - 3) ^ 2 / (8 * (115 * m0)) := by
    by_cases hq0 : m0 / 100000000000 = 0
    · rw [hq0]; exact Nat.zero_le _
    · have hm0_big : 100000000000 ≤ m0 := by omega
      have hm0_pos : 0 < 8 * (115 * m0) := by omega
      refine (Nat.le_div_iff_mul_le hm0_pos).mpr ?_
      have hsq : (m0 / 10000) * (m0 / 10000) ≤ (W - 3) ^ 2 := by
        rw [Nat.pow_two]; exact Nat.mul_le_mul hW3 hW3
      have hmul : (m0 / 100000000000) * (8 * (115 * m0)) ≤ (m0 / 10000) * (m0 / 10000) := by
        have h1 : 10000 * (m0 / 10000) + 9999 ≥ m0 := by omega
        have h2 : 100000000000 * (m0 / 100000000000) ≤ m0 := Nat.mul_div_le m0 100000000000
        nlinarith
      exact Nat.le_trans hmul hsq
  exact Nat.le_trans (Nat.pow_le_pow_right (by omega) hexp_ge) hs

/-- **Theorem 1D — Unconditional Discharge of `ProofComplexityGenerators.HardFor` for `DAGRes`:**
`explicitABSRWGen` is unconditionally hard for `dagResSystem` (`0` unproved premises!). -/
theorem unconditional_hardFor_dagRes : HardFor dagResSystem explicitABSRWGen := by
  intro c d
  obtain ⟨n₁, hn₁⟩ := poly_lt_two_pow_div c d 117 937 100000000000 (by omega)
  refine ⟨max 40000 n₁, fun n hn b hb π => ?_⟩
  have hlb :=
    (explicitABSRWGen_dagRes_exp_lower_bound n (Nat.le_trans (Nat.le_max_left _ _) hn) b hb π).2
  have hpoly := hn₁ n (Nat.le_trans (Nat.le_max_right _ _) hn)
  have hts : explicitABSRWGen.tauSize n + 1 = 117 * n + 937 := by
    rw [explicitABSRWGen_tauSize]; omega
  rw [hts]
  have hdiv : n / 100000000000 ≤ (n + 8) / 100000000000 := Nat.div_le_div_right (by omega)
  exact Nat.lt_of_lt_of_le hpoly (Nat.le_trans (Nat.pow_le_pow_right (by omega) hdiv) hlb)

/-- **`DAGRes` polynomially simulates `RegularRes`** (exact identity embedding, size overhead `1`). -/
theorem dagRes_pSimulates_regularRes : PSimulates dagResSystem regularResSystem :=
  ⟨1, 1, fun _ _ (π : RegularResProof _) => ⟨regularRes_to_dagRes π, by
    change (regularRes_to_dagRes π).size ≤ 1 * (π.size + 1) ^ 1
    rw [regularRes_to_dagRes_size, Nat.pow_one]; omega⟩⟩

/-- **`RegularRes` polynomially simulates `TreeRes`** (factor-`2` embedding via `DPLL` & `SearchROBP`). -/
theorem regularRes_pSimulates_treeRes : PSimulates regularResSystem treeResSystem :=
  ⟨2, 1, fun _ _ t => by
    obtain ⟨π, _, hsz⟩ := treeRes_to_regularRes t
    refine ⟨π, ?_⟩
    show π.size ≤ 2 * (t.tree.size + 1) ^ 1
    rw [Nat.pow_one]; omega⟩

/-- **Unconditional Discharge of `ProofComplexityGenerators.HardFor` for `RegularRes`:**
derived directly from `unconditional_hardFor_dagRes` via `hardFor_of_pSimulates`. -/
theorem unconditional_hardFor_regularRes : HardFor regularResSystem explicitABSRWGen :=
  hardFor_of_pSimulates dagRes_pSimulates_regularRes unconditional_hardFor_dagRes

/-- **Unconditional Discharge of `ProofComplexityGenerators.HardFor` for `TreeRes`:**
derived directly from `unconditional_hardFor_regularRes` via `hardFor_of_pSimulates`. -/
theorem unconditional_hardFor_treeRes : HardFor treeResSystem explicitABSRWGen :=
  hardFor_of_pSimulates regularRes_pSimulates_treeRes unconditional_hardFor_regularRes

/-- **Theorem 1E — Unconditional Exponential `DAGRes` Lower Bound & `HardFor` on `nonlinearABSRWGen`:**
the degree-`2` nonlinear ABSRW generator is unconditionally hard for `dagResSystem` (`0` unproved
premises), with `2 ^ Ω(n)` exponential `DAGRes` proof-size lower bounds on every non-image `b`. -/
theorem unconditional_nonlinear_hardFor_dagRes : HardFor dagResSystem nonlinearABSRWGen := by
  intro c d
  obtain ⟨n₁, hn₁⟩ := poly_lt_two_pow_div c d 138 8833 120000000000 (by omega)
  refine ⟨max 40000 n₁, fun n hn b hb π => ?_⟩
  let m0 := n + 64
  let A := explicitExpanderMat m0
  let k := nonlinearAuxLen n
  have hk := nonlinearAuxLen_pairs_ok n
  have hk_lt := nonlinearAuxLen_lt n
  have hblen : b.length = 2 * m0 := by
    have h1 := hb.1
    have h2 := (nwNonlinearCircuit_size 8 A k hk).2.1
    change b.length = (nwNonlinearCircuit 8 A k hk).outputs.length at h1
    rw [h1, h2]
  let bv : Fin (2 * m0) → Bool := wordToFinVec (2 * m0) b
  have hbeq : finVecToWord bv = b := finVecToWord_wordToFinVec hblen
  have hwt : HasExactRowWeight A 8 := explicitExpanderMat_exactRowWeight m0 (by omega)
  have hexp : IsBoundaryExpander A (m0 / 604) 2 := explicitExpanderMat_boundary_expander m0 (by omega)
  have hr : 2 ≤ m0 / 604 := by dsimp only [m0]; omega
  have hlb := absrw_nonlinear_nw_dagRes_exp_lower_bound A hk bv (by omega) hwt hexp (by omega) hr
  obtain ⟨π', _, hs_eq⟩ := dagRes_cast_word (G := nwNonlinearCircuit 8 A k hk) hbeq π
  have hs : 2 ^ (((2 * ((m0 / 604) / 2 + 1)) / 8 - 3) ^ 2 /
      (8 * ((m0 + k) + 2 * m0 * (xorAndCircuit 8).gates.length))) ≤ π.size := hs_eq ▸ hlb.2 π'
  let W := (2 * ((m0 / 604) / 2 + 1)) / 8
  have hN_le : (m0 + k) + 2 * m0 * (xorAndCircuit 8).gates.length ≤ 136 * m0 := by
    have hg : (xorAndCircuit 8).gates.length = 67 := by decide
    rw [hg]; omega
  have hW3 : m0 / 10000 ≤ W - 3 := by
    dsimp only [W]
    have hm0 : 40064 ≤ m0 := by dsimp only [m0]; omega
    omega
  have hexp_ge :
      m0 / 120000000000 ≤
        (W - 3) ^ 2 / (8 * ((m0 + k) + 2 * m0 * (xorAndCircuit 8).gates.length)) := by
    by_cases hq0 : m0 / 120000000000 = 0
    · rw [hq0]; exact Nat.zero_le _
    · have hm0_big : 120000000000 ≤ m0 := by omega
      have hden_pos : 0 < 8 * ((m0 + k) + 2 * m0 * (xorAndCircuit 8).gates.length) := by omega
      refine (Nat.le_div_iff_mul_le hden_pos).mpr ?_
      have hsq : (m0 / 10000) * (m0 / 10000) ≤ (W - 3) ^ 2 := by
        rw [Nat.pow_two]; exact Nat.mul_le_mul hW3 hW3
      have h4 : 8 * ((m0 + k) + 2 * m0 * (xorAndCircuit 8).gates.length) ≤ 1088 * m0 := by omega
      have h5 : (m0 / 120000000000) * (8 * ((m0 + k) + 2 * m0 * (xorAndCircuit 8).gates.length)) ≤
          (m0 / 120000000000) * (1088 * m0) := Nat.mul_le_mul_left _ h4
      have hmul : (m0 / 120000000000) * (1088 * m0) ≤ (m0 / 10000) * (m0 / 10000) := by
        have h1 : 10000 * (m0 / 10000) + 9999 ≥ m0 := by omega
        have h2 : 120000000000 * (m0 / 120000000000) ≤ m0 := Nat.mul_div_le m0 120000000000
        nlinarith
      exact Nat.le_trans (Nat.le_trans h5 hmul) hsq
  have hts_le : nonlinearABSRWGen.tauSize n + 1 ≤ 138 * n + 8833 := by
    have h := nonlinearABSRWGen_tauSize_le n
    omega
  have hpoly_le : c * (nonlinearABSRWGen.tauSize n + 1) ^ d ≤ c * (138 * n + 8833) ^ d :=
    Nat.mul_le_mul_left c (Nat.pow_le_pow_left hts_le d)
  have hpoly := hn₁ n (Nat.le_trans (Nat.le_max_right _ _) hn)
  have hdiv : n / 120000000000 ≤ m0 / 120000000000 := Nat.div_le_div_right (by dsimp only [m0]; omega)
  exact Nat.lt_of_le_of_lt hpoly_le
    (Nat.lt_of_lt_of_le hpoly
      (Nat.le_trans (Nat.pow_le_pow_right (by omega) (Nat.le_trans hdiv hexp_ge)) hs))


/-! ## Section 2: Linear-vs-Nonlinear Phase Transition & `AC⁰`-Frege `PHP`-Gadget Lift -/

/-! ### 2A. Linear-vs-Nonlinear Algebraic Phase Transition (`Res(⊕)` / `AC⁰[2]`-Frege vs `DAGRes`) -/

/-- **Theorem 2A — ABSRW Linear-vs-Nonlinear Algebraic Phase Transition
(`absrw_linear_vs_nonlinear_dichotomy`):**
juxtaposes the two explicit stretching boundary-expander Nisan–Wigderson generators
`explicitABSRWGen` (pure `𝔽₂`-linear `XOR₈` gadget) and `nonlinearABSRWGen` (quadratic
`XOR₈ ⊕ (y ∧ z)` gadget):
1. `explicitABSRWGen` is unconditionally hard for `DAGRes`, `RegularRes`, and `TreeRes`.
2. `explicitABSRWGen` is nevertheless broken in quadratic size by depth-`6` `AC⁰[2]`-Frege
   (`PolyBoundedOn` and `¬ HardFor`), and its linear-system CNF is broken in linear size by
   `Res(⊕)` and cubic size by depth-`6` `AC⁰[2]`-Frege.
3. `nonlinearABSRWGen` remains unconditionally hard for `DAGRes`, while no nonzero `𝔽₂`-linear
   combination of its outputs is affine in its inputs (`nonlinearABSRWGen_no_f2_linear_witness`),
   eliminating linear `Res(⊕)` dual certificates. -/
theorem absrw_linear_vs_nonlinear_dichotomy :
    HardFor dagResSystem explicitABSRWGen ∧
    HardFor regularResSystem explicitABSRWGen ∧
    HardFor treeResSystem explicitABSRWGen ∧
    PolyBoundedOn (ac02FregeSystem 6) explicitABSRWGen ∧
    ¬ HardFor (ac02FregeSystem 6) explicitABSRWGen ∧
    (∀ (n : Nat) (b : Fin (2 * (n + 8)) → Bool),
      (∀ x : Fin (n + 8) → Bool, f2MatVec (explicitExpanderMat (n + 8)) x ≠ b) →
      (∃ π : ParityExtendedResProof (f2LinearSystemCNF (explicitExpanderMat (n + 8)) b),
        π.size ≤ 4 * (n + 8) + 1) ∧
      (∃ π : AC02BoundedProof (f2LinearSystemCNF (explicitExpanderMat (n + 8)) b) 6,
        π.proof.stepCount ≤ 3000000 * (n + 8) ^ 2 ∧
        π.proof.symbolSize ≤ 400000000 * (n + 8) ^ 3)) ∧
    HardFor dagResSystem nonlinearABSRWGen ∧
    (∀ (n : Nat) (u : Fin (2 * (n + 64)) → Bool), (∃ i₀, u i₀ = true) →
      ∀ (c : Bool) (w : Fin ((n + 64) + nonlinearAuxLen n) → Bool),
        (fun z => f2Dot u (nwNonlinearFn (explicitExpanderMat (n + 64))
          (nonlinearAuxLen n) (nonlinearAuxLen_pairs_ok n) z)) ≠
        (fun z => xor c (f2Dot w z))) :=
  ⟨unconditional_hardFor_dagRes,
    unconditional_hardFor_regularRes,
    unconditional_hardFor_treeRes,
    explicitABSRWGen_polyBoundedOn_ac02Frege,
    explicitABSRWGen_not_hardFor_ac02Frege,
    explicitExpanderMat_broken_by_resXor_and_ac02,
    unconditional_nonlinear_hardFor_dagRes,
    nonlinearABSRWGen_no_f2_linear_witness⟩


/-! ## Section 3: Monotonicity, Iterated Stretch Amplification, and Grand Synthesis -/

/-! ### 3A. Monotonicity of `DAGRes`, `RegularRes`, and `TreeRes` -/

private theorem dagStepsValid_mono {N : Nat} {c₁ c₂ : CNF N}
    (hsub : ∀ c ∈ c₁, c ∈ c₂) :
    ∀ (steps : List (DAGResStep N)) (prev : List (Clause N)),
      dagStepsValid c₁ prev steps = true → dagStepsValid c₂ prev steps = true
  | [], _, _ => rfl
  | s :: ss, prev, hv => by
      simp only [dagStepsValid, Bool.and_eq_true] at hv ⊢
      refine ⟨?_, dagStepsValid_mono hsub ss (prev ++ [s.clause]) hv.2⟩
      cases s with
      | axiomClause c =>
          dsimp only [DAGResStep.isValid] at hv ⊢
          exact decide_eq_true (hsub c (of_decide_eq_true hv.1))
      | weaken _ _ | resolve _ _ _ _ => exact hv.1

/-- `DAGRes` is monotone: adding clauses preserves validity without changing proof size. -/
theorem dagResSystem_monotone : MonotoneSystem dagResSystem := by
  intro N c₁ c₂ hsub π
  exact ⟨⟨π.steps, dagStepsValid_mono hsub π.steps [] π.valid, π.nonempty, π.last_nil⟩,
    Nat.le_refl _⟩

/-- `RegularRes` is monotone: adding clauses preserves validity and regularity without size loss. -/
theorem regularResSystem_monotone : MonotoneSystem regularResSystem := by
  intro N c₁ c₂ hsub π
  exact ⟨⟨⟨π.steps, dagStepsValid_mono hsub π.steps [] π.valid, π.nonempty, π.last_nil⟩,
    π.regular⟩, Nat.le_refl _⟩

private theorem treeRes_isValid_mono {N : Nat} {c₁ c₂ : CNF N}
    (hsub : ∀ c ∈ c₁, c ∈ c₂) :
    ∀ (t : TreeResTree N), t.isValid c₁ = true → t.isValid c₂ = true
  | .leaf c, hv => decide_eq_true (hsub c (of_decide_eq_true hv))
  | .resolve v c l r, hv => by
      simp only [TreeResTree.isValid, Bool.and_eq_true] at hv ⊢
      exact ⟨⟨⟨⟨⟨treeRes_isValid_mono hsub l hv.1.1.1.1.1,
        treeRes_isValid_mono hsub r hv.1.1.1.1.2⟩,
        hv.1.1.1.2⟩, hv.1.1.2⟩, hv.1.2⟩, hv.2⟩

/-- `TreeRes` is monotone: adding clauses preserves validity without changing tree size. -/
theorem treeResSystem_monotone : MonotoneSystem treeResSystem := by
  intro N c₁ c₂ hsub t
  exact ⟨⟨t.tree, treeRes_isValid_mono hsub t.tree t.valid, t.root_nil⟩, Nat.le_refl _⟩

/-! ### 3B. Unconditional `2 ^ Ω(n / k)` Exponential `DAGRes` Lower Bound on `iterTauCNF` -/

private theorem xorList_append_local {α : Type} (f : α → Bool) :
    ∀ (l₁ l₂ : List α), xorList f (l₁ ++ l₂) = xor (xorList f l₁) (xorList f l₂)
  | [], _ => by simp [xorList]
  | x :: xs, l₂ => by
      simp only [List.cons_append, xorList, xorList_append_local f xs l₂, Bool.xor_assoc]

private theorem xorList_map_local {α β : Type} (f : β → Bool) (g : α → β) :
    ∀ l : List α, xorList f (l.map g) = xorList (fun x => f (g x)) l
  | [] => rfl
  | x :: xs => by simp only [List.map_cons, xorList, xorList_map_local f g xs]

private theorem xorList_flatMap_local {α β : Type} (f : β → Bool) (g : α → List β) :
    ∀ l : List α, xorList f (l.flatMap g) = xorList (fun x => xorList f (g x)) l
  | [] => rfl
  | x :: xs => by
      rw [List.flatMap_cons, xorList_append_local, xorList, xorList_flatMap_local f g xs]

private theorem xorList_congr_local {α : Type} {f g : α → Bool} :
    ∀ {l : List α}, (∀ x ∈ l, f x = g x) → xorList f l = xorList g l
  | [], _ => rfl
  | x :: xs, h => by
      rw [xorList, xorList, h x List.mem_cons_self,
        xorList_congr_local (fun y hy => h y (List.mem_cons_of_mem x hy))]

private theorem xorList_all_false_local {α : Type} {f : α → Bool} :
    ∀ {l : List α}, (∀ x ∈ l, f x = false) → xorList f l = false
  | [], _ => rfl
  | x :: xs, h => by
      rw [xorList, h x List.mem_cons_self,
        xorList_all_false_local (fun y hy => h y (List.mem_cons_of_mem x hy))]
      rfl

private theorem xorList_single_local {α : Type} [DecidableEq α] (f : α → Bool) :
    ∀ {l : List α} (a : α), l.Nodup → a ∈ l →
      (∀ x ∈ l, x ≠ a → f x = false) → xorList f l = f a
  | [], _, _, ha, _ => absurd ha List.not_mem_nil
  | x :: xs, a, hnd, ha, hzero => by
      obtain ⟨hx_nin, hxs_nd⟩ := List.nodup_cons.mp hnd
      rcases List.mem_cons.mp ha with rfl | htail
      · rw [xorList, xorList_all_false_local (fun y hy =>
          hzero y (List.mem_cons_of_mem a hy) (fun heq => hx_nin (heq ▸ hy)))]
        cases f a <;> rfl
      · have hne : x ≠ a := fun heq => hx_nin (heq ▸ htail)
        rw [xorList, hzero x List.mem_cons_self hne, Bool.false_xor]
        exact xorList_single_local f a hxs_nd htail
          (fun y hy hne' => hzero y (List.mem_cons_of_mem x hy) hne')

private theorem xorList_pair_local {α : Type} [DecidableEq α] (f : α → Bool) :
    ∀ {l : List α} (a b : α), l.Nodup → a ≠ b → a ∈ l → b ∈ l →
      (∀ x ∈ l, x ≠ a → x ≠ b → f x = false) → xorList f l = xor (f a) (f b)
  | [], _, _, _, _, ha, _, _ => absurd ha List.not_mem_nil
  | x :: xs, a, b, hnd, hab, ha, hb, hzero => by
      obtain ⟨hx_nin, hxs_nd⟩ := List.nodup_cons.mp hnd
      rcases List.mem_cons.mp ha with rfl | ha_t
      · have hb_t : b ∈ xs := (List.mem_cons.mp hb).resolve_left (Ne.symm hab)
        rw [xorList, xorList_single_local f b hxs_nd hb_t (fun y hy hne_b =>
          hzero y (List.mem_cons_of_mem a hy) (fun heq => hx_nin (heq ▸ hy)) hne_b)]
      · rcases List.mem_cons.mp hb with rfl | hb_t
        · rw [xorList, xorList_single_local f a hxs_nd ha_t (fun y hy hne_a =>
            hzero y (List.mem_cons_of_mem b hy) hne_a (fun heq => hx_nin (heq ▸ hy))),
            Bool.xor_comm]
        · have hxa : x ≠ a := fun heq => hx_nin (heq ▸ ha_t)
          have hxb : x ≠ b := fun heq => hx_nin (heq ▸ hb_t)
          rw [xorList, hzero x List.mem_cons_self hxa hxb, Bool.false_xor]
          exact xorList_pair_local f a b hxs_nd hab ha_t hb_t
            (fun y hy h1 h2 => hzero y (List.mem_cons_of_mem x hy) h1 h2)

private theorem finRange_mul_eq_flatMap (k s : Nat) :
    List.finRange (k * s) =
      (List.finRange k).flatMap fun t =>
        (List.finRange s).map fun q =>
          (⟨t.val * s + q.val, ProofComplexityGenerators.block_lt t.isLt q.isLt⟩ : Fin (k * s)) := by
  have hlen_rhs : ((List.finRange k).flatMap fun t =>
      (List.finRange s).map fun q =>
        (⟨t.val * s + q.val, ProofComplexityGenerators.block_lt t.isLt q.isLt⟩ : Fin (k * s))).length =
      k * s := by
    rw [List.length_flatMap]
    have hconst : ∀ l : List (Fin k),
        (l.map fun t => ((List.finRange s).map fun q =>
          (⟨t.val * s + q.val, ProofComplexityGenerators.block_lt t.isLt q.isLt⟩ : Fin (k * s))).length).sum =
        l.length * s := by
      intro l
      induction l with
      | nil => simp
      | cons x xs ih => simp [ih, Nat.succ_mul]; omega
    rw [hconst, List.length_finRange]
  refine List.ext_getElem (by rw [List.length_finRange, hlen_rhs]) fun idx h1 h2 => ?_
  have hidx : idx < k * s := by rw [List.length_finRange] at h1; exact h1
  have hs_pos : 0 < s := by
    rcases Nat.eq_zero_or_pos s with rfl | hpos
    · simp at hidx
    · exact hpos
  have hflat_get : ∀ (m : Nat) (f : Fin m → List (Fin (k * s)))
      (hf : ∀ t, (f t).length = s) (j : Nat) (hj : j < m * s),
        let flat := (List.finRange m).flatMap f
        let fj := f ⟨j / s, (Nat.div_lt_iff_lt_mul hs_pos).mpr hj⟩
        flat[j]'(by
          dsimp only [flat]; rw [List.length_flatMap]
          have hc : ∀ l : List (Fin m), (l.map fun t => (f t).length).sum = l.length * s := by
            intro l; induction l with
            | nil => simp
            | cons x xs ih => simp [ih, hf, Nat.succ_mul]; omega
          rw [hc, List.length_finRange]; exact hj) =
        fj[j % s]'(by dsimp only [fj]; rw [hf]; exact Nat.mod_lt j hs_pos) := by
    intro m
    induction m with
    | zero => intro _ _ _ hj; simp at hj
    | succ m ih =>
        intro f hf j hj
        dsimp only
        have hstep : List.finRange (m + 1) =
            (List.finRange m).map Fin.castSucc ++ [Fin.last m] := List.finRange_succ_last
        let flatS := (List.finRange (m + 1)).flatMap f
        let flatL := ((List.finRange m).map Fin.castSucc).flatMap f
        let flatR := [Fin.last m].flatMap f
        have hfl_len : flatL.length = m * s := by
          dsimp only [flatL]; rw [List.length_flatMap]
          have hc : ∀ l : List (Fin (m + 1)), (l.map fun t => (f t).length).sum = l.length * s := by
            intro l; induction l with
            | nil => simp
            | cons x xs ihx => simp [ihx, hf, Nat.succ_mul]; omega
          rw [hc, List.length_map, List.length_finRange]
        have hms : (m + 1) * s = m * s + s := Nat.succ_mul m s
        let flatLR := flatL ++ flatR
        by_cases hjlt : j < m * s
        · have hleft : flatLR[j]'(by
              dsimp only [flatLR]; rw [List.length_append, hfl_len]
              dsimp only [flatR]; simp [hf]; omega) =
              flatL[j]'(by rw [hfl_len]; exact hjlt) :=
            List.getElem_append_left (by rw [hfl_len]; exact hjlt)
          have hmap : flatL = (List.finRange m).flatMap (fun t => f t.castSucc) :=
            List.flatMap_map Fin.castSucc f (List.finRange m)
          have hrec := ih (fun t => f t.castSucc) (fun t => hf t.castSucc) j hjlt
          have hfin : (Fin.castSucc ⟨j / s, (Nat.div_lt_iff_lt_mul hs_pos).mpr hjlt⟩ : Fin (m + 1)) =
              ⟨j / s, (Nat.div_lt_iff_lt_mul hs_pos).mpr hj⟩ := Fin.ext rfl
          have heq : flatS[j]'(by
              dsimp only [flatS]; rw [hstep, List.flatMap_append, List.length_append]
              change flatL.length + flatR.length > j
              rw [hfl_len]; dsimp only [flatR]; simp [hf]; omega) =
              flatL[j]'(by rw [hfl_len]; exact hjlt) := by
            simpa only [flatS, flatLR, flatL, flatR, hstep, List.flatMap_append] using hleft
          change flatS[j]'_ = _
          rw [heq]
          simpa only [hmap, hfin] using hrec
        · have hge : flatL.length ≤ j := by rw [hfl_len]; omega
          have hright : flatLR[j]'(by
              dsimp only [flatLR]; rw [List.length_append, hfl_len]
              dsimp only [flatR]; simp [hf]; omega) =
              flatR[j - flatL.length]'(by
                rw [hfl_len]; dsimp only [flatR]; simp [hf]; omega) :=
            List.getElem_append_right hge
          have hdiv : j / s = m := by
            have h1 : m ≤ j / s := (Nat.le_div_iff_mul_le hs_pos).mpr (by omega)
            have h2 : j / s < m + 1 := (Nat.div_lt_iff_lt_mul hs_pos).mpr hj
            omega
          have hmod : j % s = j - m * s := by
            have hdm := Nat.div_add_mod j s
            rw [hdiv, Nat.mul_comm] at hdm; omega
          have hfin : (⟨j / s, (Nat.div_lt_iff_lt_mul hs_pos).mpr hj⟩ : Fin (m + 1)) =
              Fin.last m := Fin.ext hdiv
          have heq : flatS[j]'(by
              dsimp only [flatS]; rw [hstep, List.flatMap_append, List.length_append]
              change flatL.length + flatR.length > j
              rw [hfl_len]; dsimp only [flatR]; simp [hf]; omega) =
              flatR[j - m * s]'(by dsimp only [flatR]; simp [hf]; omega) := by
            have hr' := hright
            simpa only [flatS, flatLR, flatL, flatR, hstep, List.flatMap_append, hfl_len] using hr'
          change flatS[j]'_ = _
          rw [heq]
          simp only [flatR, List.flatMap_cons, List.flatMap_nil, List.append_nil, hfin, hmod]
  have hfget := hflat_get k (fun t => (List.finRange s).map fun q =>
    (⟨t.val * s + q.val, ProofComplexityGenerators.block_lt t.isLt q.isLt⟩ : Fin (k * s)))
    (fun _ => by simp) idx hidx
  rw [hfget]
  simp only [List.getElem_finRange, List.getElem_map]
  apply Fin.ext
  dsimp only
  have hdm := Nat.div_add_mod idx s
  rw [Nat.mul_comm] at hdm
  exact hdm.symm

private theorem f2Dot_iterMat_eq {s k : Nat} (A : F2Matrix (2 * s) s) (hs : 0 < s)
    (row : Fin (k * (2 * s))) (x : Fin (k * s) → Bool) :
    let t := row.val / (2 * s)
    let p := row.val % (2 * s)
    let ht : t < k := (Nat.div_lt_iff_lt_mul (by omega : 0 < 2 * s)).mpr row.isLt
    let hp : p < 2 * s := Nat.mod_lt _ (by omega)
    let xt : Fin s → Bool := fun q => x ⟨t * s + q.val, ProofComplexityGenerators.block_lt ht q.isLt⟩
    f2Dot (iterMat A k row) x =
      if hp_ge : t > 0 ∧ p ≥ s then
        xor (f2Dot (A ⟨p, hp⟩) xt)
          (x ⟨(t - 1) * s + (p - s), ProofComplexityGenerators.block_lt (by omega) (by omega)⟩)
      else f2Dot (A ⟨p, hp⟩) xt := by
  intro t p ht hp xt
  have hs_ne : s ≠ 0 := by omega
  rw [f2Dot_eq_xorList, finRange_mul_eq_flatMap, xorList_flatMap_local]
  let g : Fin k → Bool := fun u =>
    xorList (fun col : Fin (k * s) => iterMat A k row col && x col)
      ((List.finRange s).map fun q =>
        ⟨u.val * s + q.val, ProofComplexityGenerators.block_lt u.isLt q.isLt⟩)
  change xorList g (List.finRange k) = _
  have hg_eval : ∀ u : Fin k,
      g u = xorList (fun q : Fin s =>
        (if t = u.val then A ⟨p, hp⟩ q
         else if t = u.val + 1 ∧ p = s + q.val then true else false) &&
        x ⟨u.val * s + q.val, ProofComplexityGenerators.block_lt u.isLt q.isLt⟩) (List.finRange s) := by
    intro u
    dsimp only [g]
    rw [xorList_map_local]
    refine xorList_congr_local fun q _ => ?_
    have hdiv : (u.val * s + q.val) / s = u.val := ProofComplexityGenerators.block_div q.isLt
    have hmod : (u.val * s + q.val) % s = q.val := ProofComplexityGenerators.block_mod q.isLt
    dsimp only [iterMat]
    simp only [hs_ne, ↓reduceDIte, hdiv, hmod]
    rfl
  have hg_same : g ⟨t, ht⟩ = f2Dot (A ⟨p, hp⟩) xt := by
    rw [hg_eval ⟨t, ht⟩, f2Dot_eq_xorList]
    refine xorList_congr_local fun q _ => ?_
    simp only [↓reduceIte, xt]
  by_cases hprev : t > 0 ∧ p ≥ s
  · rw [dite_eq_left hprev]
    have hne_tu : (⟨t, ht⟩ : Fin k) ≠ ⟨t - 1, by omega⟩ := fun h => by
      have := congrArg Fin.val h; dsimp only at this; omega
    have hg_prev : g ⟨t - 1, by omega⟩ =
        x ⟨(t - 1) * s + (p - s), ProofComplexityGenerators.block_lt (by omega) (by omega)⟩ := by
      rw [hg_eval ⟨t - 1, by omega⟩]
      have htne : t ≠ t - 1 := by omega
      have htsucc : t = t - 1 + 1 := by omega
      have hq0 : p - s < s := by omega
      rw [xorList_single_local _ ⟨p - s, hq0⟩ (List.nodup_finRange s) (List.mem_finRange _)]
      · have hpeq : p = s + (p - s) := by omega
        dsimp only
        rw [ite_eq_right htne, ite_eq_left ⟨htsucc, hpeq⟩, Bool.true_and]
      · intro q _ hqne
        have hpne : ¬(t = t - 1 + 1 ∧ p = s + q.val) := fun ⟨_, heq⟩ =>
          hqne (Fin.ext (by dsimp only; omega))
        simp only [htne, ↓reduceIte, hpne, Bool.false_and]
    rw [xorList_pair_local g ⟨t, ht⟩ ⟨t - 1, by omega⟩ (List.nodup_finRange k) hne_tu
      (List.mem_finRange _) (List.mem_finRange _)]
    · rw [hg_same, hg_prev]
    · intro u _ hne1 hne2
      rw [hg_eval u]
      refine xorList_all_false_local fun q _ => ?_
      have hu1 : t ≠ u.val := fun h => hne1 (Fin.ext h.symm)
      have hu2 : ¬(t = u.val + 1 ∧ p = s + q.val) := fun ⟨h1, _⟩ =>
        hne2 (Fin.ext (by dsimp only; omega))
      simp only [hu1, ↓reduceIte, hu2, Bool.false_and]
  · rw [dite_eq_right hprev]
    rw [xorList_single_local g ⟨t, ht⟩ (List.nodup_finRange k) (List.mem_finRange _)]
    · exact hg_same
    · intro u _ hne
      rw [hg_eval u]
      refine xorList_all_false_local fun q _ => ?_
      have hu1 : t ≠ u.val := fun h => hne (Fin.ext h.symm)
      have hu2 : ¬(t = u.val + 1 ∧ p = s + q.val) := fun ⟨h1, h2⟩ => hprev ⟨by omega, by omega⟩
      simp only [hu1, ↓reduceIte, hu2, Bool.false_and]

private theorem gameCNF_mem_split {N : Nat} (G : MultiOutputCircuit) (St : Student) :
    ∀ (k : Nat) {c : Clause N}, c ∈ gameCNF N G St k →
      ∃ t : Nat, t < k ∧ c ∈ roundCNF N G St t
  | 0, _, hc => absurd hc List.not_mem_nil
  | k + 1, c, hc => by
      rw [gameCNF] at hc
      rcases List.mem_append.mp hc with h1 | h2
      · obtain ⟨t, ht, hct⟩ := gameCNF_mem_split G St k h1
        exact ⟨t, Nat.lt_succ_of_lt ht, hct⟩
      · exact ⟨k, Nat.lt_succ_self k, h2⟩

/-- Right-hand side bit of row `(t, p)` in the `k`-round iterated linear system for target `b`. -/
def iterRhs (s k : Nat) (b : Word) (row : Fin (k * (2 * s))) : Bool :=
  let t := row.val / (2 * s)
  let p := row.val % (2 * s)
  if p < s then lookup b ((k - 1 - t) * s + p)
  else if t = 0 then lookup b (k * s + (p - s))
  else false

/-- Semantic satisfaction of row `row = (t, p)` in `iterTauCNF (nwXorCircuit 8 A) s b k`:
every gate variable of copy `p` in round `t` evaluates `xorCircuit 8` on the restricted round-`t`
seed, and the round-`t` output `f2Dot (A p) x_t` matches the projection Student's candidate bit. -/
def IterRowSat {s : Nat} (A : F2Matrix (2 * s) s) (b : Word) (k : Nat) (hs : 0 < s)
    (row : Fin (k * (2 * s)))
    (a : Assignment (k * blockWidth (nwXorCircuit 8 A)
      (iterStudent (nwXorCircuit 8 A).inLen s b k))) : Prop :=
  let G := nwXorCircuit 8 A
  let St := iterStudent G.inLen s b k
  let C := xorCircuit 8
  let t := row.val / (2 * s)
  let p := row.val % (2 * s)
  have ht : t < k := (Nat.div_lt_iff_lt_mul (by omega : 0 < 2 * s)).mpr row.isLt
  have hp : p < 2 * s := Nat.mod_lt _ (by omega)
  let xt : Fin s → Bool := fun q => varVal a (t * blockWidth G St + q.val)
  let vals := evalGates emptyOracle (nwRestrict 8 (matrixSetSystem A) xt p) C.gates []
  (∀ (o : Nat) (_ho : o < C.gates.length),
    varVal a (genIdx G St t (p * C.gates.length + o)) = lookup vals o) ∧
  f2Dot (A ⟨p, hp⟩) xt =
    if p < s then lookup b ((k - 1 - t) * s + p)
    else if t = 0 then lookup b (k * s + (p - s))
    else varVal a ((t - 1) * blockWidth G St + (p - s))

/-- **Parametric `RowBlockSystem` Exponential `DAGRes` Lower Bound on `iterTauCNF`:**
for any `(r, 2)`-boundary expander `A : F2Matrix (2 * s) s` (`1 ≤ s`, `2 ≤ r`) with exact row
weight `8`, any iteration count `k ≥ 1`, and any target word `b`, setting `G := nwXorCircuit 8 A`,
`N := k * blockWidth G (iterStudent s s b k)` (`= k * 115 * s`), and `W := (r / 2 + 1) / 9`:
1. Every `π : DAGResProof (iterTauCNF G s b k)` has width `≥ W` and
   size `≥ 2 ^ ((W - 3) ^ 2 / (8 * N))`.
2. Every `t : TreeResProof (iterTauCNF G s b k)` has size `≥ 2 ^ (W - 3)`. -/
theorem absrw_iterTau_dagRes_exp_lower_bound {s r : Nat} (A : F2Matrix (2 * s) s) (b : Word)
    (k : Nat) (hs : 1 ≤ s) (_hk : 1 ≤ k) (hwt : HasExactRowWeight A 8)
    (hexp : IsBoundaryExpander A r 2) (hr : 2 ≤ r) :
    let G := nwXorCircuit 8 A
    let N := k * blockWidth G (iterStudent G.inLen s b k)
    let W := (r / 2 + 1) / 9
    (∀ π : DAGResProof (iterTauCNF G s b k), W ≤ π.width) ∧
    (∀ π : DAGResProof (iterTauCNF G s b k), 2 ^ ((W - 3) ^ 2 / (8 * N)) ≤ π.size) ∧
    (∀ t : TreeResProof (iterTauCNF G s b k), 2 ^ (W - 3) ≤ t.tree.size) := by
  intro G N W
  let St := iterStudent G.inLen s b k
  let C := xorCircuit 8
  let CL := C.gates.length
  let S := matrixSetSystem A
  have hs_pos : 0 < s := by omega
  have hwt_le : HasBoundedRowWeight A 8 := fun i => by rw [hwt i]
  have hCL_pos : 0 < CL := by decide
  have hCwf := xorCircuit_wf 8
  have hCpure := xorCircuit_pure 8
  have hgin : G.inLen = s := rfl
  have hSt_gates : St.gates.length = 0 := rfl
  have hgl : G.gates.length = 2 * s * CL := (nwXorCircuit_size 8 A).2.2
  have houtl : G.outputs.length = 2 * s := (nwXorCircuit_size 8 A).2.1
  have hWblk : blockWidth G St = s + 2 * s * CL := by
    unfold blockWidth; rw [hgin, hSt_gates, hgl]; omega
  have hWblk_pos : 0 < blockWidth G St := by omega
  have hN_eq : N = k * blockWidth G St := rfl
  have hIterExp : IsBoundaryExpander (iterMat A k) r 1 := iterMat_boundary_expander A k hexp
  have hIterWt : HasBoundedRowWeight (iterMat A k) 9 := iterMat_rowWeight_le A k hwt_le
  have hgenIdx : ∀ t q, genIdx G St t q = t * blockWidth G St + s + q := by
    intro t q; dsimp only [genIdx]; rw [hgin, hSt_gates]; omega
  have hseedOf_varVal : ∀ (a : Assignment N) (t : Fin k) (q : Fin s),
      varVal a (t.val * blockWidth G St + q.val) =
      a ⟨t.val * blockWidth G St + q.val,
        ProofComplexityGenerators.block_lt t.isLt (by omega)⟩ := by
    intro a t q
    have hlt : t.val * blockWidth G St + q.val < N :=
      ProofComplexityGenerators.block_lt t.isLt (by omega)
    simp only [varVal, hlt, ↓reduceDIte]
  have hout_eval : ∀ (z : Fin s → Bool) (p : Fin (2 * s)),
      lookup (evalGates emptyOracle (nwRestrict 8 S z p.val) C.gates []) C.output =
        f2Dot (A p) z := by
    intro z p
    have h1 := nwXorCircuit_eval 8 A hwt_le z
    have h2 := congrArg (fun w => lookup w p.val) h1
    rw [lookup_finVecToWord (f2MatVec A z) p] at h2
    dsimp only [f2MatVec] at h2
    rw [← h2]
    let resW := evalMulti G (finVecToWord z)
    have hp_out : p.val < resW.length := by
      dsimp only [resW]; rw [evalMulti_length, houtl]; exact p.isLt
    change _ = lookup resW p.val
    rw [lookup_eq_getElem hp_out]
    have hev_p : resW[p.val]'hp_out =
        evalPureAt (nwGates 8 S C (2 * s)) (finVecToWord z) (p.val * CL + C.output) := by
      simp only [resW, evalMulti, G, nwXorCircuit, nwCircuit, List.getElem_map, List.getElem_range]
      rfl
    rw [hev_p]
    exact (lookup_nwGates 8 S C z (2 * s) (Nat.le_refl _) p.val p.isLt C.output hCwf.1).symm
  have hIterRowSat_iff_dot : ∀ (row : Fin (k * (2 * s))) (a : Assignment N),
      let t := row.val / (2 * s)
      let p := row.val % (2 * s)
      let xAll : Fin (k * s) → Bool := fun col =>
        varVal a ((col.val / s) * blockWidth G St + col.val % s)
      (f2Dot (iterMat A k row) xAll = iterRhs s k b row) ↔
      (f2Dot (A ⟨p, Nat.mod_lt _ (by omega)⟩)
        (fun q : Fin s => varVal a (t * blockWidth G St + q.val)) =
        if p < s then lookup b ((k - 1 - t) * s + p)
        else if t = 0 then lookup b (k * s + (p - s))
        else varVal a ((t - 1) * blockWidth G St + (p - s))) := by
    intro row a t p xAll
    have ht : t < k := (Nat.div_lt_iff_lt_mul (by omega : 0 < 2 * s)).mpr row.isLt
    have hp : p < 2 * s := Nat.mod_lt _ (by omega)
    have hxt : (fun q : Fin s => xAll ⟨t * s + q.val, ProofComplexityGenerators.block_lt ht q.isLt⟩) =
        fun q : Fin s => varVal a (t * blockWidth G St + q.val) := by
      funext q
      dsimp only [xAll]
      rw [ProofComplexityGenerators.block_div q.isLt, ProofComplexityGenerators.block_mod q.isLt]
    rw [f2Dot_iterMat_eq A hs_pos row xAll, hxt]
    dsimp only [iterRhs]
    change (if hp_ge : t > 0 ∧ p ≥ s then
        xor (f2Dot (A ⟨p, hp⟩) (fun q : Fin s => varVal a (t * blockWidth G St + q.val)))
          (xAll ⟨(t - 1) * s + (p - s),
            ProofComplexityGenerators.block_lt (by omega) (by omega)⟩)
      else f2Dot (A ⟨p, hp⟩) (fun q : Fin s => varVal a (t * blockWidth G St + q.val))) =
      (if p < s then lookup b ((k - 1 - t) * s + p)
       else if t = 0 then lookup b (k * s + (p - s)) else false) ↔ _
    by_cases hps : p < s
    · have hnot : ¬(t > 0 ∧ p ≥ s) := by omega
      rw [dite_eq_right hnot, ite_eq_left hps, ite_eq_left hps]
    · by_cases ht0 : t = 0
      · have hnot : ¬(t > 0 ∧ p ≥ s) := by omega
        rw [dite_eq_right hnot, ite_eq_right hps, ite_eq_left ht0, ite_eq_right hps, ite_eq_left ht0]
      · have hcond : t > 0 ∧ p ≥ s := ⟨Nat.pos_of_ne_zero ht0, Nat.le_of_not_lt hps⟩
        rw [dite_eq_left hcond, ite_eq_right hps, ite_eq_right ht0, ite_eq_right hps,
          ite_eq_right ht0]
        have hprev : xAll ⟨(t - 1) * s + (p - s),
            ProofComplexityGenerators.block_lt (by omega) (by omega)⟩ =
            varVal a ((t - 1) * blockWidth G St + (p - s)) := by
          dsimp only [xAll]
          rw [ProofComplexityGenerators.block_div (by omega : p - s < s),
            ProofComplexityGenerators.block_mod (by omega : p - s < s)]
        rw [hprev]
        cases f2Dot (A ⟨p, hp⟩) (fun q : Fin s => varVal a (t * blockWidth G St + q.val)) <;>
          cases varVal a ((t - 1) * blockWidth G St + (p - s)) <;> decide
  -- Blame map: seed var -> [col]; gate var in block (t, p) -> rowSupport (iterMat A k) (t, p)
  let blameCols : Fin N → List (Fin (k * s)) := fun v =>
    let t := v.val / blockWidth G St
    let off := v.val % blockWidth G St
    have ht : t < k := (Nat.div_lt_iff_lt_mul hWblk_pos).mpr v.isLt
    if hoff : off < s then
      [⟨t * s + off, ProofComplexityGenerators.block_lt ht hoff⟩]
    else
      let p := (off - s) / CL
      if hp : p < 2 * s then
        rowSupport (iterMat A k) ⟨t * (2 * s) + p, ProofComplexityGenerators.block_lt ht hp⟩
      else []
  have hblame_le : ∀ v : Fin N, (blameCols v).length ≤ 9 := by
    intro v
    dsimp only [blameCols]
    split_ifs with hoff hp
    · simp
    · exact hIterWt _
    · simp
  -- Axiom coverage: every clause of iterTauCNF is implied by its owning row (t, p)
  have hax_cov : ∀ cl ∈ iterTauCNF G s b k,
      ∃ row : Fin (k * (2 * s)), ImpliesRows (IterRowSat A b k hs_pos) [row] cl := by
    intro cl hcl
    obtain ⟨t, ht, hcl_r⟩ := gameCNF_mem_split G St k hcl
    dsimp only [roundCNF] at hcl_r
    have hst_nil : gatesCNF N (stuInIdx N G St t) (stuIdx G St t) 0 St.gates = [] := rfl
    rw [hst_nil, List.nil_append] at hcl_r
    rcases List.mem_append.mp hcl_r with hg_mem | ho_mem
    · obtain ⟨q, hq, hcl_q⟩ := gatesCNF_mem_split _ _ G.gates 0 hg_mem
      rw [Nat.zero_add] at hcl_q
      let p := q / CL
      let o := q % CL
      have hp : p < 2 * s := by
        rw [hgl] at hq
        exact (Nat.div_lt_iff_lt_mul hCL_pos).mpr hq
      have ho : o < CL := Nat.mod_lt q hCL_pos
      have hq_eq : q = p * CL + o := by
        dsimp only [p, o]; rw [Nat.mul_comm]; exact (Nat.div_add_mod q CL).symm
      let row : Fin (k * (2 * s)) := ⟨t * (2 * s) + p, ProofComplexityGenerators.block_lt ht hp⟩
      refine ⟨row, fun a ha => ?_⟩
      have hsat_row := ha row List.mem_cons_self
      have hr_div : row.val / (2 * s) = t := ProofComplexityGenerators.block_div hp
      have hr_mod : row.val % (2 * s) = p := ProofComplexityGenerators.block_mod hp
      dsimp only [IterRowSat] at hsat_row
      simp only [hr_div, hr_mod] at hsat_row
      obtain ⟨hblock, _⟩ := hsat_row
      let xt : Fin s → Bool := fun j => varVal a (t * blockWidth G St + j.val)
      have hgate_eq : G.gates[q]'hq = relocGate (nwInputMap 8 S p) (p * CL) (C.gates[o]'ho) := by
        have h1 := nwGates_getElem 8 S C (2 * s) (Nat.le_refl _) p o hp ho
        simpa only [← hq_eq, G, nwXorCircuit, nwCircuit, S, C, CL] using h1
      have hsat_gc : (gateClauses N (genInIdx N G St t) (genIdx G St t) q (G.gates[q]'hq)).eval a =
          true := by
        rw [gateClauses_eval, beq_iff_eq, hgate_eq]
        have hcons := evalGates_consistent_acc (nwRestrict 8 S xt p) C.gates [] o ho
        rw [List.length_nil, Nat.zero_add] at hcons
        have hgv := hCwf.2 ⟨o, ho⟩
        have hgp := hCpure (C.gates[o]'ho) (List.getElem_mem ho)
        have hvar_q : varVal a (genIdx G St t q) =
            lookup (evalGates emptyOracle (nwRestrict 8 S xt p) C.gates []) o := by
          rw [hq_eq]; exact hblock o ho
        rw [hvar_q, hcons]
        have hin_eq : ∀ idx : Nat,
            varVal a (genInIdx N G St t (nwInputMap 8 S p idx)) =
            lookup (nwRestrict 8 S xt p) idx := by
          intro idx
          rw [← lookup_nwInputMap 8 S xt hp idx]
          by_cases hlt : nwInputMap 8 S p idx < s
          · have hlt' : nwInputMap 8 S p idx < G.inLen := by rw [hgin]; exact hlt
            dsimp only [genInIdx]; rw [ite_eq_left hlt']
            exact (lookup_finVecToWord xt ⟨nwInputMap 8 S p idx, hlt⟩).symm
          · have hge' : ¬nwInputMap 8 S p idx < G.inLen := by rw [hgin]; exact hlt
            dsimp only [genInIdx]; rw [ite_eq_right hge', varVal_self]
            exact (lookup_of_le (i := nwInputMap 8 S p idx) (by rw [finVecToWord_length]; omega)).symm
        cases hg_c : C.gates[o]'ho with
        | falsum => rfl
        | verum => rfl
        | input idx => exact (hin_eq idx).symm
        | neg i₁ =>
            rw [hg_c] at hgv
            have hi₁ : i₁ < o := of_decide_eq_true hgv
            have hi₁_lt : i₁ < CL := Nat.lt_trans hi₁ ho
            have hlt_q : p * CL + i₁ < q := by omega
            dsimp only [relocGate, gateSem]
            simp only [hlt_q, hi₁, decide_true, Bool.true_and]
            rw [hblock i₁ hi₁_lt]
        | conj i₁ i₂ =>
            rw [hg_c] at hgv
            simp only [OracleCircuit.Gate.valid, Bool.and_eq_true, decide_eq_true_eq] at hgv
            have hi₁ : i₁ < o := hgv.1
            have hi₂ : i₂ < o := hgv.2
            have hlt1 : p * CL + i₁ < q := by omega
            have hlt2 : p * CL + i₂ < q := by omega
            dsimp only [relocGate, gateSem]
            simp only [hlt1, hlt2, hi₁, hi₂, decide_true, Bool.true_and]
            rw [hblock i₁ (Nat.lt_trans hi₁ ho), hblock i₂ (Nat.lt_trans hi₂ ho)]
        | oracle _ => rw [hg_c] at hgp; cases hgp
      exact (CNF.eval_eq_true_iff _ a).mp hsat_gc cl hcl_q
    · obtain ⟨p, hp_out, hcl_p⟩ := outClauses_mem_split G St t G.outputs 0 ho_mem
      have hp : p < 2 * s := by rwa [houtl] at hp_out
      let row : Fin (k * (2 * s)) := ⟨t * (2 * s) + p, ProofComplexityGenerators.block_lt ht hp⟩
      refine ⟨row, fun a ha => ?_⟩
      have hsat_row := ha row List.mem_cons_self
      have hr_div : row.val / (2 * s) = t := ProofComplexityGenerators.block_div hp
      have hr_mod : row.val % (2 * s) = p := ProofComplexityGenerators.block_mod hp
      dsimp only [IterRowSat] at hsat_row
      simp only [hr_div, hr_mod] at hsat_row
      obtain ⟨hblock, hout_eq⟩ := hsat_row
      let xt : Fin s → Bool := fun j => varVal a (t * blockWidth G St + j.val)
      have hGp_eq : G.outputs[p]'hp_out = p * CL + C.output := by
        simp only [G, nwXorCircuit, nwCircuit, List.getElem_map, List.getElem_range]
        rfl
      have hGp_lt : p * CL + C.output < G.gates.length := by
        rw [hgl]; exact ProofComplexityGenerators.block_lt hp hCwf.1
      have hLHS : (decide (G.outputs[p]'hp_out < G.gates.length) &&
          varVal a (genIdx G St t (G.outputs[p]'hp_out))) = f2Dot (A ⟨p, hp⟩) xt := by
        rw [hGp_eq]; simp only [hGp_lt, decide_true, Bool.true_and]
        rw [hblock C.output hCwf.1, hout_eval xt ⟨p, hp⟩]
      have hRHS : wireRead a G St t (St.move t (0 + p)) = f2Dot (A ⟨p, hp⟩) xt := by
        rw [Nat.zero_add, hout_eq]
        dsimp only [St, iterStudent]
        split_ifs with hps ht0
        · rfl
        · rfl
        · dsimp only [wireRead, stuInIdx]
          have hlt_in : (t - 1) * s + (p - s) < t * s :=
            ProofComplexityGenerators.block_lt (by omega) (by omega)
          rw [hgin]
          simp only [hlt_in, ↓reduceIte,
            ProofComplexityGenerators.block_div (by omega : p - s < s),
            ProofComplexityGenerators.block_mod (by omega : p - s < s)]
          rfl
      rcases hcl_p with h1 | h2
      · have hev : (termsToClauses [refTerm N (genIdx G St t) G.gates.length (G.outputs[p]'hp_out) false,
            wireTerm N G St t (St.move t (0 + p)) true]).eval a = true := by
          rw [termsToClauses_eval]
          simp only [List.any_cons, List.any_nil, Bool.or_false, refTerm_eval, wireTerm_eval,
            hLHS, hRHS]
          cases f2Dot (A ⟨p, hp⟩) xt <;> rfl
        exact (CNF.eval_eq_true_iff _ a).mp hev cl h1
      · have hev : (termsToClauses [refTerm N (genIdx G St t) G.gates.length (G.outputs[p]'hp_out) true,
            wireTerm N G St t (St.move t (0 + p)) false]).eval a = true := by
          rw [termsToClauses_eval]
          simp only [List.any_cons, List.any_nil, Bool.or_false, refTerm_eval, wireTerm_eval,
            hLHS, hRHS]
          cases f2Dot (A ⟨p, hp⟩) xt <;> rfl
        exact (CNF.eval_eq_true_iff _ a).mp hev cl h2
  -- Local satisfiability via boundaryExpander_subsys_sat + gameAssign
  have hloc_sat : ∀ I : List (Fin (k * (2 * s))), I.Nodup → I.length ≤ r →
      ∃ a : Assignment N, ∀ row ∈ I, IterRowSat A b k hs_pos row a := by
    intro I hI_nd hI_len
    obtain ⟨xAll, hxAll⟩ :=
      boundaryExpander_subsys_sat (iterMat A k) hIterExp (by omega) (iterRhs s k b) I hI_nd hI_len
    let xs : List Word := (List.finRange k).map fun t =>
      finVecToWord (fun q : Fin s => xAll ⟨t.val * s + q.val, ProofComplexityGenerators.block_lt t.isLt q.isLt⟩)
    let a := gameAssign N G St xs
    have hxs_getD : ∀ (t : Nat) (ht : t < k),
        xs.getD t [] =
          finVecToWord (fun q : Fin s => xAll ⟨t * s + q.val, ProofComplexityGenerators.block_lt ht q.isLt⟩) := by
      intro t ht
      dsimp only [xs]
      rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem (by simp [ht]),
        Option.map_some, Option.getD_some, List.getElem_finRange]
      rfl
    have ha_seed : ∀ (t : Nat) (ht : t < k) (q : Fin s),
        varVal a (t * blockWidth G St + q.val) =
          xAll ⟨t * s + q.val, ProofComplexityGenerators.block_lt ht q.isLt⟩ := by
      intro t ht q
      dsimp only [a]
      rw [varVal_gameAssign_ans G St xs hN_eq ht (by rw [hgin]; exact q.isLt), hxs_getD t ht,
        lookup_finVecToWord]
    have ha_xAll : ∀ col : Fin (k * s),
        varVal a ((col.val / s) * blockWidth G St + col.val % s) = xAll col := by
      intro col
      have ht : col.val / s < k := (Nat.div_lt_iff_lt_mul hs_pos).mpr col.isLt
      have hq : col.val % s < s := Nat.mod_lt _ hs_pos
      rw [ha_seed (col.val / s) ht ⟨col.val % s, hq⟩]
      congr 1; apply Fin.ext; dsimp only
      have hdm := Nat.div_add_mod col.val s; rw [Nat.mul_comm] at hdm; exact hdm
    refine ⟨a, fun row hrow => ?_⟩
    let t := row.val / (2 * s)
    let p := row.val % (2 * s)
    have ht : t < k := (Nat.div_lt_iff_lt_mul (by omega : 0 < 2 * s)).mpr row.isLt
    have hp : p < 2 * s := Nat.mod_lt _ (by omega)
    dsimp only [IterRowSat]
    refine ⟨fun o ho => ?_, ?_⟩
    · have hq_lt : p * CL + o < G.gates.length := by
        rw [hgl]; exact ProofComplexityGenerators.block_lt hp ho
      dsimp only [a]
      rw [varVal_gameAssign_gen G St xs hN_eq ht hq_lt, hxs_getD t ht]
      have hxt_eq : (fun q : Fin s => varVal (gameAssign N G St xs) (t * blockWidth G St + q.val)) =
          fun q : Fin s => xAll ⟨t * s + q.val, ProofComplexityGenerators.block_lt ht q.isLt⟩ :=
        funext fun q => ha_seed t ht q
      rw [hxt_eq]
      exact lookup_nwGates 8 S C _ (2 * s) (Nat.le_refl _) p hp o ho
    · have hdot := hxAll row hrow
      have hfn : (fun col : Fin (k * s) => varVal a ((col.val / s) * blockWidth G St + col.val % s)) =
          xAll := funext ha_xAll
      have hiff := hIterRowSat_iff_dot row a
      rw [hfn] at hiff
      exact hiff.mp hdot
  -- Unique-neighbor flip-and-repair
  have hrepair : ∀ (I : List (Fin (k * (2 * s)))) (j : Fin (k * s)) (i₀ : Fin (k * (2 * s))),
      i₀ ∈ I → iterMat A k i₀ j = true →
      (∀ i ∈ I, i ≠ i₀ → iterMat A k i j = false) →
      ∀ a : Assignment N, (∀ i ∈ I, i ≠ i₀ → IterRowSat A b k hs_pos i a) →
        ∃ a' : Assignment N,
          (∀ i ∈ I, IterRowSat A b k hs_pos i a') ∧
          ∀ v : Fin N, a v ≠ a' v → j ∈ blameCols v := by
    intro I j i₀ hi₀ hM0 hMuniq a ha
    let t₀ := j.val / s
    let q₀ := j.val % s
    have ht₀ : t₀ < k := (Nat.div_lt_iff_lt_mul hs_pos).mpr j.isLt
    have hq₀ : q₀ < s := Nat.mod_lt _ hs_pos
    let ti := i₀.val / (2 * s)
    let pi := i₀.val % (2 * s)
    have hti : ti < k := (Nat.div_lt_iff_lt_mul (by omega : 0 < 2 * s)).mpr i₀.isLt
    have hpi : pi < 2 * s := Nat.mod_lt _ (by omega)
    let xAll_a : Fin (k * s) → Bool := fun col =>
      varVal a ((col.val / s) * blockWidth G St + col.val % s)
    let doFlip : Bool := decide (f2Dot (iterMat A k i₀) xAll_a ≠ iterRhs s k b i₀)
    let xti' : Fin s → Bool := fun q =>
      if doFlip && decide (t₀ = ti ∧ q.val = q₀) then !(varVal a (ti * blockWidth G St + q.val))
      else varVal a (ti * blockWidth G St + q.val)
    let a' : Assignment N := fun v =>
      let tv := v.val / blockWidth G St
      let off := v.val % blockWidth G St
      if off < s then
        if doFlip && decide (tv = t₀ ∧ off = q₀) then !(a v) else a v
      else
        let p := (off - s) / CL
        let o := (off - s) % CL
        if tv = ti ∧ p = pi then
          lookup (evalGates emptyOracle (nwRestrict 8 S xti' pi) C.gates []) o
        else a v
    have ha'_seed : ∀ (t : Nat) (ht : t < k) (q : Fin s),
        varVal a' (t * blockWidth G St + q.val) =
        if doFlip && decide (t = t₀ ∧ q.val = q₀) then !(varVal a (t * blockWidth G St + q.val))
        else varVal a (t * blockWidth G St + q.val) := by
      intro t ht q
      have hlt : t * blockWidth G St + q.val < N :=
        ProofComplexityGenerators.block_lt ht (by omega)
      have hdiv := ProofComplexityGenerators.block_div (by omega : q.val < blockWidth G St) (i := t)
      have hmod := ProofComplexityGenerators.block_mod (by omega : q.val < blockWidth G St) (i := t)
      simp only [varVal, hlt, ↓reduceDIte, a', hdiv, hmod, q.isLt, ↓reduceIte]
    have hxAll_a' : (fun col : Fin (k * s) =>
        varVal a' ((col.val / s) * blockWidth G St + col.val % s)) =
        if doFlip then flipBit xAll_a j else xAll_a := by
      funext col
      have htc : col.val / s < k := (Nat.div_lt_iff_lt_mul hs_pos).mpr col.isLt
      have hqc : col.val % s < s := Nat.mod_lt _ hs_pos
      rw [ha'_seed (col.val / s) htc ⟨col.val % s, hqc⟩]
      have heq_iff : (col.val / s = t₀ ∧ col.val % s = q₀) ↔ col = j := by
        constructor
        · rintro ⟨h1, h2⟩
          apply Fin.ext
          have d1 := Nat.div_add_mod col.val s
          have d2 := Nat.div_add_mod j.val s
          dsimp only [t₀, q₀] at h1 h2
          rw [h1, h2] at d1; omega
        · rintro rfl; exact ⟨rfl, rfl⟩
      cases hdf : doFlip with
      | false => simp [xAll_a]
      | true =>
          simp only [Bool.true_and, ↓reduceIte, flipBit, xAll_a]
          by_cases hcj : col = j
          · have hdt : decide (col.val / s = t₀ ∧ col.val % s = q₀) = true :=
              decide_eq_true (heq_iff.mpr hcj)
            rw [ite_eq_left hcj, hdt]; rfl
          · have hdf' : decide (col.val / s = t₀ ∧ col.val % s = q₀) = false :=
              decide_eq_false (fun h => hcj (heq_iff.mp h))
            rw [ite_eq_right hcj, hdf']; rfl
    have hxti_eq : (fun q : Fin s => varVal a' (ti * blockWidth G St + q.val)) = xti' := by
      funext q
      rw [ha'_seed ti hti q]
      dsimp only [xti']
      by_cases h1 : ti = t₀ ∧ q.val = q₀
      · have hd1 : decide (ti = t₀ ∧ q.val = q₀) = true := decide_eq_true h1
        have hd2 : decide (t₀ = ti ∧ q.val = q₀) = true := decide_eq_true ⟨h1.1.symm, h1.2⟩
        rw [hd1, hd2]
      · have hd1 : decide (ti = t₀ ∧ q.val = q₀) = false := decide_eq_false h1
        have hd2 : decide (t₀ = ti ∧ q.val = q₀) = false :=
          decide_eq_false (fun ⟨ha1, ha2⟩ => h1 ⟨ha1.symm, ha2⟩)
        rw [hd1, hd2]
    refine ⟨a', fun row hrow => ?_, fun v hv => ?_⟩
    · by_cases heq0 : row = i₀
      · rcases heq0.symm with rfl
        have hdot0 : f2Dot (iterMat A k i₀)
            (fun col : Fin (k * s) => varVal a' ((col.val / s) * blockWidth G St + col.val % s)) =
            iterRhs s k b i₀ := by
          rw [hxAll_a']
          cases hdf : doFlip with
          | false =>
              simp only [Bool.false_eq_true, ↓reduceIte]
              have h := of_decide_eq_false (by simpa only [doFlip] using hdf)
              exact Classical.byContradiction h
          | true =>
              simp only [↓reduceIte, f2Dot_flipBit, hM0]
              have hne : f2Dot (iterMat A k i₀) xAll_a ≠ iterRhs s k b i₀ :=
                of_decide_eq_true (by simpa only [doFlip] using hdf)
              cases h1 : f2Dot (iterMat A k i₀) xAll_a <;> cases h2 : iterRhs s k b i₀
              · rw [h1, h2] at hne; exact absurd rfl hne
              · rfl
              · rfl
              · rw [h1, h2] at hne; exact absurd rfl hne
        dsimp only [IterRowSat]
        refine ⟨fun o ho => ?_, (hIterRowSat_iff_dot i₀ a').mp hdot0⟩
        have ho' : o < CL := ho
        change varVal a' (genIdx G St ti (pi * CL + o)) =
          lookup (evalGates emptyOracle
            (nwRestrict 8 S (fun q : Fin s => varVal a' (ti * blockWidth G St + q.val)) pi)
            C.gates []) o
        rw [hxti_eq, hgenIdx]
        have hoff_lt : s + (pi * CL + o) < blockWidth G St := by
          have := ProofComplexityGenerators.block_lt hpi ho'; omega
        have hlt : ti * blockWidth G St + (s + (pi * CL + o)) < N :=
          ProofComplexityGenerators.block_lt hti hoff_lt
        have hidx_eq : ti * blockWidth G St + s + (pi * CL + o) =
            ti * blockWidth G St + (s + (pi * CL + o)) := by omega
        have hdiv := ProofComplexityGenerators.block_div hoff_lt (i := ti)
        have hmod := ProofComplexityGenerators.block_mod hoff_lt (i := ti)
        have hnot_s : ¬(s + (pi * CL + o) < s) := by omega
        have hp_div : (pi * CL + o) / CL = pi := ProofComplexityGenerators.block_div ho'
        have ho_mod : (pi * CL + o) % CL = o := ProofComplexityGenerators.block_mod ho'
        rw [hidx_eq]
        simp only [varVal, hlt, ↓reduceDIte, a', hdiv, hmod, hnot_s, ↓reduceIte,
          Nat.add_sub_cancel_left, hp_div, ho_mod, and_self]
      · have hM_false : iterMat A k row j = false := hMuniq row hrow heq0
        have hsat_old := ha row hrow heq0
        let tr := row.val / (2 * s)
        let pr := row.val % (2 * s)
        have htr : tr < k := (Nat.div_lt_iff_lt_mul (by omega : 0 < 2 * s)).mpr row.isLt
        have hpr : pr < 2 * s := Nat.mod_lt _ (by omega)
        have hdot_old : f2Dot (iterMat A k row) xAll_a = iterRhs s k b row :=
          (hIterRowSat_iff_dot row a).mpr hsat_old.2
        have hdot_new : f2Dot (iterMat A k row)
            (fun col : Fin (k * s) => varVal a' ((col.val / s) * blockWidth G St + col.val % s)) =
            iterRhs s k b row := by
          rw [hxAll_a']
          cases doFlip with
          | false => exact hdot_old
          | true => simp only [↓reduceIte, f2Dot_flipBit, hM_false, Bool.xor_false]; exact hdot_old
        have hrestr_eq : nwRestrict 8 S
            (fun q : Fin s => varVal a' (tr * blockWidth G St + q.val)) pr =
            nwRestrict 8 S (fun q : Fin s => varVal a (tr * blockWidth G St + q.val)) pr := by
          dsimp only [nwRestrict]
          simp only [hpr, ↓reduceDIte]
          congr 1; funext idx
          dsimp only [restrictBit]
          let el := finsetElems (S ⟨pr, hpr⟩)
          change (match el[idx.val]? with | some q => _ | none => false) =
            match el[idx.val]? with | some q => _ | none => false
          cases hget : el[idx.val]? with
          | none => rfl
          | some q =>
              have hq_in : q ∈ S ⟨pr, hpr⟩ :=
                PNP.HardnessVsRandomnessNW.mem_finsetElems.mp (List.mem_of_getElem? hget)
              have hAq : A ⟨pr, hpr⟩ q = true :=
                (mem_rowSupport_iff A ⟨pr, hpr⟩ q).mp
                  (HardnessVsRandomnessNW.mem_finsetOfNodupList.mp hq_in)
              dsimp only
              rw [ha'_seed tr htr q]
              have hnot_eq : ¬(tr = t₀ ∧ q.val = q₀) := by
                rintro ⟨ht_eq, hq_eq⟩
                have hs_ne : s ≠ 0 := by omega
                dsimp only [iterMat] at hM_false
                simp only [hs_ne, ↓reduceDIte] at hM_false
                have htr_e : row.val / (2 * s) = j.val / s := ht_eq
                simp only [htr_e, ↓reduceIte] at hM_false
                have hq_fin : (⟨j.val % s, Nat.mod_lt _ hs_pos⟩ : Fin s) = q := Fin.ext hq_eq.symm
                rw [hq_fin] at hM_false
                rw [hAq] at hM_false; cases hM_false
              simp [hnot_eq]
        have hblock_ne : ¬(tr = ti ∧ pr = pi) := by
          rintro ⟨h1, h2⟩
          apply heq0; apply Fin.ext
          have d1 := Nat.div_add_mod row.val (2 * s)
          have d2 := Nat.div_add_mod i₀.val (2 * s)
          dsimp only [tr, pr, ti, pi] at h1 h2
          rw [h1, h2] at d1; omega
        dsimp only [IterRowSat]
        refine ⟨fun o ho => ?_, (hIterRowSat_iff_dot row a').mp hdot_new⟩
        have ho' : o < CL := ho
        change varVal a' (genIdx G St tr (pr * CL + o)) =
          lookup (evalGates emptyOracle
            (nwRestrict 8 S (fun q : Fin s => varVal a' (tr * blockWidth G St + q.val)) pr)
            C.gates []) o
        rw [hrestr_eq]
        have hold_o : varVal a (genIdx G St tr (pr * CL + o)) =
            lookup (evalGates emptyOracle
              (nwRestrict 8 S (fun q : Fin s => varVal a (tr * blockWidth G St + q.val)) pr)
              C.gates []) o := hsat_old.1 o ho
        rw [hgenIdx] at hold_o ⊢
        have hoff_lt : s + (pr * CL + o) < blockWidth G St := by
          have := ProofComplexityGenerators.block_lt hpr ho'; omega
        have hlt : tr * blockWidth G St + (s + (pr * CL + o)) < N :=
          ProofComplexityGenerators.block_lt htr hoff_lt
        have hidx_eq : tr * blockWidth G St + s + (pr * CL + o) =
            tr * blockWidth G St + (s + (pr * CL + o)) := by omega
        have hdiv := ProofComplexityGenerators.block_div hoff_lt (i := tr)
        have hmod := ProofComplexityGenerators.block_mod hoff_lt (i := tr)
        have hnot_s : ¬(s + (pr * CL + o) < s) := by omega
        have hp_div : (pr * CL + o) / CL = pr := ProofComplexityGenerators.block_div ho'
        rw [hidx_eq] at hold_o ⊢
        simp only [varVal, hlt, ↓reduceDIte, a', hdiv, hmod, hnot_s, ↓reduceIte,
          Nat.add_sub_cancel_left, hp_div, hblock_ne]
        simpa only [varVal, hlt, ↓reduceDIte] using hold_o
    · -- Blame condition: a v ≠ a' v → j ∈ blameCols v
      dsimp only [a'] at hv
      dsimp only [blameCols]
      by_cases hoff : v.val % blockWidth G St < s
      · simp only [hoff, ↓reduceIte] at hv
        simp only [hoff, ↓reduceDIte, List.mem_singleton]
        by_cases hcond : doFlip = true ∧ v.val / blockWidth G St = t₀ ∧ v.val % blockWidth G St = q₀
        · apply Fin.ext; dsimp only
          rw [hcond.2.1, hcond.2.2]
          have hdm := Nat.div_add_mod j.val s; rw [Nat.mul_comm] at hdm; exact hdm.symm
        · have hfalse : (doFlip && decide (v.val / blockWidth G St = t₀ ∧
              v.val % blockWidth G St = q₀)) = false := by
            cases hd : doFlip with
            | false => rfl
            | true =>
                simp only [Bool.true_and, decide_eq_false_iff_not]
                intro h; exact hcond ⟨hd, h.1, h.2⟩
          simp only [hfalse, Bool.false_eq_true, ↓reduceIte] at hv
          exact False.elim (hv rfl)
      · simp only [hoff, ↓reduceIte] at hv
        simp only [hoff, ↓reduceDIte]
        by_cases hblk : v.val / blockWidth G St = ti ∧ (v.val % blockWidth G St - s) / CL = pi
        · have hp_lt : (v.val % blockWidth G St - s) / CL < 2 * s := by rw [hblk.2]; exact hpi
          simp only [hp_lt, ↓reduceDIte]
          rw [mem_rowSupport_iff]
          have hrow_eq : (⟨v.val / blockWidth G St * (2 * s) +
              (v.val % blockWidth G St - s) / CL,
              ProofComplexityGenerators.block_lt ((Nat.div_lt_iff_lt_mul hWblk_pos).mpr v.isLt)
                hp_lt⟩ : Fin (k * (2 * s))) = i₀ := by
            apply Fin.ext; dsimp only; rw [hblk.1, hblk.2]
            have hdm := Nat.div_add_mod i₀.val (2 * s); rw [Nat.mul_comm] at hdm; exact hdm
          rw [hrow_eq]; exact hM0
        · simp only [hblk, ↓reduceIte] at hv
          exact False.elim (hv rfl)
  -- Assemble RowBlockSystem and apply rowBlockSystem_dagRes_width_lb + BSW width-to-size!
  let sys : RowBlockSystem N (k * (2 * s)) (k * s) (iterTauCNF G s b k) :=
    { RowSat := IterRowSat A b k hs_pos
      mat := iterMat A k
      r := r
      cExp := 1
      blameDeg := 9
      blameCols := blameCols
      blameDeg_le := hblame_le
      boundary_exp := hIterExp
      axiom_covered := hax_cov
      local_sat := hloc_sat
      unique_flip_repair := hrepair }
  have hcw : cnfWidth (iterTauCNF G s b k) ≤ 3 :=
    cnfWidth_le_of_all (gameCNF_width_le N G St k)
  have hwidth : ∀ π : DAGResProof (iterTauCNF G s b k), W ≤ π.width := by
    intro π
    have hw := rowBlockSystem_dagRes_width_lb sys hr π
    have hw' : r / 2 + 1 ≤ 9 * π.width := by simpa only [sys, Nat.one_mul] using hw
    dsimp only [W]
    exact Nat.div_le_of_le_mul hw'
  refine ⟨hwidth, fun π => ?_, fun t => ?_⟩
  · have hsz := bsw_dag_width_to_size hwidth π
    refine Nat.le_trans (Nat.pow_le_pow_right (by omega) ?_) hsz
    have hdiff : W - 3 ≤ W - cnfWidth (iterTauCNF G s b k) := by omega
    exact Nat.div_le_div_right (Nat.pow_le_pow_left hdiff 2)
  · have htree_w : ∀ t' : TreeResProof (iterTauCNF G s b k), W ≤ treeResWidth t'.tree :=
      fun t' => by
        obtain ⟨π', _, hweq⟩ := treeRes_embeds_in_dagRes t'
        rw [← hweq]; exact hwidth π'
    have hsz := (bsw_tree_width_to_size htree_w t).2.1
    exact Nat.le_trans (Nat.pow_le_pow_right (by omega) (by omega)) hsz

/-- **Theorem 3A — Unconditional `2 ^ Ω(n / k)` Exponential `DAGRes` Lower Bound & Stretch
Amplification on `iterTauCNF` (`unconditional_absrw_iterated_stretch_amplification`):**
for EVERY iteration count `k ≥ 1`, the `k`-round iterated game formulas
`ProofComplexityGenerators.iterTauCNF (explicitABSRWGen.circ n) (n + 8) b k` (stretching `n + 8`
seed bits to `(k + 1) * (n + 8)` bits) unconditionally require:
1. Explicit exponential `DAGRes`, `RegularRes`, and `TreeRes` size
   `≥ 2 ^ ((n + 8) / (400000000000 * k))` for every `n ≥ 100000` and every `b`; and
2. Superpolynomial dominance over `c * (explicitABSRWGen.tauSize n + 1) ^ d` for every fixed
   `c, d : Nat` (discharging the conclusion of `iterated_generator_hardness_amplification`
   unconditionally for `DAGRes`, with zero unproved premises). -/
theorem unconditional_absrw_iterated_stretch_amplification (k : Nat) (hk : 1 ≤ k) :
    (∀ (n : Nat), 100000 ≤ n → ∀ (b : Word),
      (∀ π : DAGResProof (iterTauCNF (explicitABSRWGen.circ n) (n + 8) b k),
        2 ^ ((n + 8) / (400000000000 * k)) ≤ π.size) ∧
      (∀ π : RegularResProof (iterTauCNF (explicitABSRWGen.circ n) (n + 8) b k),
        2 ^ ((n + 8) / (400000000000 * k)) ≤ π.size) ∧
      (∀ t : TreeResProof (iterTauCNF (explicitABSRWGen.circ n) (n + 8) b k),
        2 ^ ((n + 8) / 20000) ≤ t.tree.size)) ∧
    (∀ c d : Nat, ∃ n₀ : Nat, ∀ n, n₀ ≤ n → ∀ b : Word,
      b.length = k * (n + 8) + (explicitABSRWGen.circ n).inLen →
      (∀ x : Word, x.length = (explicitABSRWGen.circ n).inLen →
        iterMap (explicitABSRWGen.circ n) (n + 8) k x ≠ b) →
      ∀ π : DAGResProof (iterTauCNF (explicitABSRWGen.circ n) (n + 8) b k),
        c * (explicitABSRWGen.tauSize n + 1) ^ d < π.size) := by
  have hexp_bound : ∀ (n : Nat), 100000 ≤ n → ∀ (b : Word),
      (∀ π : DAGResProof (iterTauCNF (explicitABSRWGen.circ n) (n + 8) b k),
        2 ^ ((n + 8) / (400000000000 * k)) ≤ π.size) ∧
      (∀ π : RegularResProof (iterTauCNF (explicitABSRWGen.circ n) (n + 8) b k),
        2 ^ ((n + 8) / (400000000000 * k)) ≤ π.size) ∧
      (∀ t : TreeResProof (iterTauCNF (explicitABSRWGen.circ n) (n + 8) b k),
        2 ^ ((n + 8) / 20000) ≤ t.tree.size) := by
    intro n hn b
    let m0 := n + 8
    have hr : 2 ≤ m0 / 604 := by dsimp only [m0]; omega
    let W := ((m0 / 604) / 2 + 1) / 9
    have hW3 : m0 / 20000 ≤ W - 3 := by dsimp only [W, m0]; omega
    have hexp_ge : m0 / (400000000000 * k) ≤ (W - 3) ^ 2 / (8 * (k * (115 * m0))) := by
      by_cases hq0 : m0 / (400000000000 * k) = 0
      · rw [hq0]; exact Nat.zero_le _
      · have hm0_big : 400000000000 * k ≤ m0 := by
          by_contra hlt
          have h0 : m0 / (400000000000 * k) = 0 := Nat.div_eq_of_lt (by omega)
          exact hq0 h0
        have hden_pos : 0 < 8 * (k * (115 * m0)) := by
          have : 0 < k * (115 * m0) := Nat.mul_pos hk (by omega)
          omega
        refine (Nat.le_div_iff_mul_le hden_pos).mpr ?_
        have hsq : (m0 / 20000) * (m0 / 20000) ≤ (W - 3) ^ 2 := by
          rw [Nat.pow_two]; exact Nat.mul_le_mul hW3 hW3
        have h1 : 20000 * (m0 / 20000) + 19999 ≥ m0 := by omega
        have h2 : (400000000000 * k) * (m0 / (400000000000 * k)) ≤ m0 :=
          Nat.mul_div_le m0 (400000000000 * k)
        have hm0_ge : 400000000000 ≤ m0 :=
          Nat.le_trans (Nat.le_mul_of_pos_right _ hk) hm0_big
        have hu : m0 ≤ 20500 * (m0 / 20000) := by omega
        have hq : m0 / (400000000000 * k) * k * 400000000000 ≤ m0 := by
          have heq : m0 / (400000000000 * k) * k * 400000000000 =
              (400000000000 * k) * (m0 / (400000000000 * k)) := by ring
          rw [heq]; exact h2
        have hmul : (m0 / (400000000000 * k)) * (8 * (k * (115 * m0))) ≤
            (m0 / 20000) * (m0 / 20000) := by
          refine Nat.le_of_mul_le_mul_left ?_ (by decide : 0 < 420250000)
          calc 420250000 * (m0 / (400000000000 * k) * (8 * (k * (115 * m0))))
              = 386630000000 * (m0 / (400000000000 * k) * k) * m0 := by ring
            _ ≤ 400000000000 * (m0 / (400000000000 * k) * k) * m0 :=
                Nat.mul_le_mul_right m0 (Nat.mul_le_mul_right _ (by decide))
            _ = (m0 / (400000000000 * k) * k * 400000000000) * m0 := by ring
            _ ≤ m0 * m0 := Nat.mul_le_mul_right m0 hq
            _ ≤ (20500 * (m0 / 20000)) * (20500 * (m0 / 20000)) := Nat.mul_le_mul hu hu
            _ = 420250000 * ((m0 / 20000) * (m0 / 20000)) := by ring
        exact Nat.le_trans hmul hsq
    have hstep_gen : ∀ (A : F2Matrix (2 * m0) m0),
        HasExactRowWeight A 8 → IsBoundaryExpander A (m0 / 604) 2 →
        (∀ π : DAGResProof (iterTauCNF (nwXorCircuit 8 A) m0 b k),
          2 ^ (m0 / (400000000000 * k)) ≤ π.size) ∧
        (∀ t : TreeResProof (iterTauCNF (nwXorCircuit 8 A) m0 b k),
          2 ^ (m0 / 20000) ≤ t.tree.size) := by
      intro A hwt hexp
      have hlb := absrw_iterTau_dagRes_exp_lower_bound A b k (by omega) hk hwt hexp hr
      have hN_eq : k * blockWidth (nwXorCircuit 8 A)
          (iterStudent (nwXorCircuit 8 A).inLen m0 b k) = k * (115 * m0) := by
        have hCL : (xorCircuit 8).gates.length = 57 := by decide
        have hgl : (nwXorCircuit 8 A).gates.length = 2 * m0 * 57 := by
          rw [(nwXorCircuit_size 8 A).2.2, hCL]
        unfold blockWidth
        change k * (m0 + 0 + (nwXorCircuit 8 A).gates.length) = k * (115 * m0)
        rw [hgl]; ring
      have hexp_ge' : m0 / (400000000000 * k) ≤
          (W - 3) ^ 2 / (8 * (k * blockWidth (nwXorCircuit 8 A)
            (iterStudent (nwXorCircuit 8 A).inLen m0 b k))) := by
        rw [hN_eq]; exact hexp_ge
      refine ⟨fun π => Nat.le_trans (Nat.pow_le_pow_right (by omega) hexp_ge') (hlb.2.1 π),
        fun t => Nat.le_trans (Nat.pow_le_pow_right (by omega) hW3) (hlb.2.2 t)⟩
    obtain ⟨hdag_raw, htree_raw⟩ := hstep_gen (explicitExpanderMat m0)
      (explicitExpanderMat_exactRowWeight m0 (by omega))
      (explicitExpanderMat_boundary_expander m0 (by omega))
    have hcirc : explicitABSRWGen.circ n = nwXorCircuit 8 (explicitExpanderMat m0) := rfl
    have hdag_cast : ∀ (G' : MultiOutputCircuit),
        G' = nwXorCircuit 8 (explicitExpanderMat m0) →
        (∀ π : DAGResProof (iterTauCNF (nwXorCircuit 8 (explicitExpanderMat m0)) m0 b k),
          2 ^ (m0 / (400000000000 * k)) ≤ π.size) →
        ∀ π : DAGResProof (iterTauCNF G' m0 b k),
          2 ^ (m0 / (400000000000 * k)) ≤ π.size := by
      rintro G' rfl h; exact h
    have htree_cast : ∀ (G' : MultiOutputCircuit),
        G' = nwXorCircuit 8 (explicitExpanderMat m0) →
        (∀ t : TreeResProof (iterTauCNF (nwXorCircuit 8 (explicitExpanderMat m0)) m0 b k),
          2 ^ (m0 / 20000) ≤ t.tree.size) →
        ∀ t : TreeResProof (iterTauCNF G' m0 b k),
          2 ^ (m0 / 20000) ≤ t.tree.size := by
      rintro G' rfl h; exact h
    have hdag := hdag_cast (explicitABSRWGen.circ n) hcirc hdag_raw
    refine ⟨hdag, fun π => ?_, htree_cast (explicitABSRWGen.circ n) hcirc htree_raw⟩
    · have h := hdag (regularRes_to_dagRes π)
      rwa [regularRes_to_dagRes_size] at h
  refine ⟨hexp_bound, fun c d => ?_⟩
  obtain ⟨n₁, hn₁⟩ := poly_lt_two_pow_div c d 117 937 (400000000000 * k) (by omega)
  refine ⟨max 100000 n₁, fun n hn b _ _ π => ?_⟩
  have hlb := (hexp_bound n (Nat.le_trans (Nat.le_max_left _ _) hn) b).1 π
  have hpoly := hn₁ n (Nat.le_trans (Nat.le_max_right _ _) hn)
  have hts : explicitABSRWGen.tauSize n + 1 = 117 * n + 937 := by
    rw [explicitABSRWGen_tauSize]; omega
  rw [hts]
  have hdiv : n / (400000000000 * k) ≤ (n + 8) / (400000000000 * k) :=
    Nat.div_le_div_right (by omega)
  exact Nat.lt_of_lt_of_le hpoly (Nat.le_trans (Nat.pow_le_pow_right (by omega) hdiv) hlb)

/-! ### 3C. Unconditional `ProofComplexityGenerators` Consequences & Grand Synthesis -/

/-- **Theorem 3B — Unconditional `ProofComplexityGenerators` Corollaries
(`unconditional_absrw_kpt_and_dwphp_corollaries`):**
feeds `unconditional_hardFor_dagRes` and `phpPCGen_not_polyBoundedOn_ac0Frege` directly into
the theorems of `PNP.ProofComplexityGenerators`:
1. `dagResSystem`, `regularResSystem`, and `treeResSystem` are unconditionally not polynomially
   bounded (`hard_generator_implies_not_poly_bounded`).
2. `explicitABSRWGen` is unconditionally hard for every proof system `P` polynomially simulated
   by `dagResSystem` (`hardFor_of_pSimulates`).
3. Every stretching prefix truncation `truncGen explicitABSRWGen m' h1 h2` remains unconditionally
   hard for `dagResSystem`, `regularResSystem`, and `treeResSystem`
   (`pcGen_compose_preserves_hardness`).
4. The `τ`-tautologies of `explicitABSRWGen` coincide exactly with `AVOID` / `dWPHP` solutions
   (`tau_dWPHPGen_iff_avoid`).
5. For every depth `d`, `phpPCGen` defeats `ac0PKFregeSystem d`, witnessing
   `¬ PolyBoundedSystem (ac0PKFregeSystem d)`. -/
theorem unconditional_absrw_kpt_and_dwphp_corollaries :
    (¬ PolyBoundedSystem dagResSystem ∧
      ¬ PolyBoundedSystem regularResSystem ∧
      ¬ PolyBoundedSystem treeResSystem) ∧
    (∀ P : CNFProofSystem, PSimulates dagResSystem P → HardFor P explicitABSRWGen) ∧
    (∀ (m' : Nat → Nat) (h1 : ∀ n, (explicitABSRWGen.circ n).inLen < m' n)
      (h2 : ∀ n, m' n ≤ (explicitABSRWGen.circ n).outputs.length),
      HardFor dagResSystem (truncGen explicitABSRWGen m' h1 h2) ∧
      HardFor regularResSystem (truncGen explicitABSRWGen m' h1 h2) ∧
      HardFor treeResSystem (truncGen explicitABSRWGen m' h1 h2)) ∧
    (∀ (n : Nat) (b : Word),
      PNP.AvoidAndIntuitionisticBounds.avoidSearchProblem.rel
          (PNP.AvoidAndIntuitionisticBounds.encodeMultiCircuit (explicitABSRWGen.circ n)) b ↔
        (b.length = 2 * (explicitABSRWGen.circ n).inLen ∧
          FregeTautology (tauFormula (explicitABSRWGen.circ n) b))) ∧
    (∀ d : Nat, ¬ PolyBoundedOn (ac0PKFregeSystem d) phpPCGen ∧
      ¬ PolyBoundedSystem (ac0PKFregeSystem d)) :=
  ⟨⟨hard_generator_implies_not_poly_bounded unconditional_hardFor_dagRes,
    hard_generator_implies_not_poly_bounded unconditional_hardFor_regularRes,
    hard_generator_implies_not_poly_bounded unconditional_hardFor_treeRes⟩,
   fun _ hsim => hardFor_of_pSimulates hsim unconditional_hardFor_dagRes,
   fun m' h1 h2 =>
     ⟨pcGen_compose_preserves_hardness dagResSystem_monotone explicitABSRWGen m' h1 h2
        unconditional_hardFor_dagRes,
      pcGen_compose_preserves_hardness regularResSystem_monotone explicitABSRWGen m' h1 h2
        unconditional_hardFor_regularRes,
      pcGen_compose_preserves_hardness treeResSystem_monotone explicitABSRWGen m' h1 h2
        unconditional_hardFor_treeRes⟩,
   fun n b =>
     tau_dWPHPGen_iff_avoid explicitABSRWGen.circ
       (fun k => by rw [explicitABSRWGen_inLen]; omega)
       (fun k => by rw [explicitABSRWGen_inLen, explicitABSRWGen_outLen])
       n (explicitABSRWGen_wf n) (explicitABSRWGen_pure n) b,
   phpPCGen_not_polyBoundedOn_ac0Frege⟩

/-- **Grand Synthesis — ABSRW Proof-Complexity Generator Lower Bounds & Phase Transitions
(`absrw_generator_lower_bounds_synthesis`):**
bundles all headline results of the five-module Alekhnovich–Ben-Sasson–Razborov–Wigderson
formalization into a single unconditional theorem:
1. Explicit `(n / 604, 2)`-unique-neighbor boundary expander `explicitExpanderMat` (`8`-regular).
2. Unconditional `HardFor` for `DAGRes`, `RegularRes`, and `TreeRes` on `explicitABSRWGen`, and
   for `DAGRes` on the quadratic `nonlinearABSRWGen`.
3. Algebraic phase transition: `explicitABSRWGen` is quadratic-size `PolyBoundedOn` (and
   `¬ HardFor`) depth-`6` `AC⁰[2]`-Frege and linear-size broken in `Res(⊕)`, whereas
   `nonlinearABSRWGen` admits no nonzero `𝔽₂`-linear witness.
4. Exponential constant-depth `AC⁰`-Frege lower bound on `tauCNF (phpGenCircuit n) (phpTargetWord n)`
   and defeat of `ac0PKFregeSystem d` by `phpPCGen`.
5. Unconditional `2 ^ Ω(n / k)` exponential `DAGRes` lower bound & stretch amplification on
   `ProofComplexityGenerators.iterTauCNF` for every `k ≥ 1`.
6. Unconditional `ProofComplexityGenerators` consequences (non-polynomial-boundedness,
   simulation transfer, truncation preservation, and `AVOID`/`dWPHP` equivalence). -/
theorem absrw_generator_lower_bounds_synthesis :
    (∀ n : Nat, 604 ≤ n →
      HasExactRowWeight (explicitExpanderMat n) 8 ∧
      IsBoundaryExpander (explicitExpanderMat n) (n / 604) 2) ∧
    (HardFor dagResSystem explicitABSRWGen ∧
      HardFor regularResSystem explicitABSRWGen ∧
      HardFor treeResSystem explicitABSRWGen ∧
      HardFor dagResSystem nonlinearABSRWGen) ∧
    (PolyBoundedOn (ac02FregeSystem 6) explicitABSRWGen ∧
      ¬ HardFor (ac02FregeSystem 6) explicitABSRWGen ∧
      (∀ (n : Nat) (u : Fin (2 * (n + 64)) → Bool), (∃ i₀, u i₀ = true) →
        ∀ (c : Bool) (w : Fin ((n + 64) + nonlinearAuxLen n) → Bool),
          (fun z => f2Dot u (nwNonlinearFn (explicitExpanderMat (n + 64))
            (nonlinearAuxLen n) (nonlinearAuxLen_pairs_ok n) z)) ≠
          (fun z => xor c (f2Dot w z)))) ∧
    (∀ d : Nat,
      let d' := max (d + 1) 2
      let E := 5 ^ (d' + 2)
      let N₀ := 4 ^ E
      ∀ (n : Nat), N₀ ≤ n →
        ∀ (π : AC0FregeRefutation (tauCNF (phpGenCircuit n) (phpTargetWord n)) d),
          4 ≤ natRoot E n ∧ 2 ^ (natRoot E n) ≤ 40 * (n + 10) ^ 2 * π.symbolSize) ∧
    (∀ d : Nat, ¬ PolyBoundedOn (ac0PKFregeSystem d) phpPCGen ∧
      ¬ PolyBoundedSystem (ac0PKFregeSystem d)) ∧
    (∀ (k : Nat), 1 ≤ k →
      (∀ (n : Nat), 100000 ≤ n → ∀ (b : Word),
        ∀ π : DAGResProof (iterTauCNF (explicitABSRWGen.circ n) (n + 8) b k),
          2 ^ ((n + 8) / (400000000000 * k)) ≤ π.size) ∧
      (∀ c d : Nat, ∃ n₀ : Nat, ∀ n, n₀ ≤ n → ∀ b : Word,
        b.length = k * (n + 8) + (explicitABSRWGen.circ n).inLen →
        (∀ x : Word, x.length = (explicitABSRWGen.circ n).inLen →
          iterMap (explicitABSRWGen.circ n) (n + 8) k x ≠ b) →
        ∀ π : DAGResProof (iterTauCNF (explicitABSRWGen.circ n) (n + 8) b k),
          c * (explicitABSRWGen.tauSize n + 1) ^ d < π.size)) ∧
    (¬ PolyBoundedSystem dagResSystem ∧
      ¬ PolyBoundedSystem regularResSystem ∧
      ¬ PolyBoundedSystem treeResSystem) :=
  ⟨fun n hn =>
     ⟨explicitExpanderMat_exactRowWeight n (by omega),
      explicitExpanderMat_boundary_expander n (by omega)⟩,
   ⟨unconditional_hardFor_dagRes,
    unconditional_hardFor_regularRes,
    unconditional_hardFor_treeRes,
    unconditional_nonlinear_hardFor_dagRes⟩,
   ⟨explicitABSRWGen_polyBoundedOn_ac02Frege,
    explicitABSRWGen_not_hardFor_ac02Frege,
    nonlinearABSRWGen_no_f2_linear_witness⟩,
   php_gadget_generator_ac0_frege_exp_lower_bound,
   phpPCGen_not_polyBoundedOn_ac0Frege,
   fun k hk =>
     let h := unconditional_absrw_iterated_stretch_amplification k hk
     ⟨fun n hn b => (h.1 n hn b).1, h.2⟩,
   unconditional_absrw_kpt_and_dwphp_corollaries.1⟩

end PNP.ABSRWGenerator
