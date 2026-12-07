/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.PerfectMatchingPrincipleCore
import PNP.GraphBijectivePHPExpanderResLB

/-!
# Bounded-Degree Odd Expander Perfect Matching: `Ω(n)` Width and `2^{Ω(n)}` `DAGRes` Size

This module proves unconditional resolution lower bounds for the Perfect Matching Principle
`pmCNF G` on an explicit family of bounded-degree odd-order expander graphs, and uses them to
separate `DAGRes` from the algebraic proof systems through perfect matching formulas.

1. **Proof transfer tooling (`Section 1`, `Section 2`):**
   - `dagResProofMono`: a `DAGResProof cnf` is, step for step, a `DAGResProof cnf'` whenever every
     clause of `cnf` is a clause of `cnf'` (same size, same width).
   - `dagResSubsume`: whenever every clause of `cnf` contains (as a literal set) some clause of
     `cnf'`, every `DAGResProof cnf` of size `S` becomes a `DAGResProof cnf'` of size `2 * S`
     (`dagResSubsume_size`). This is the weakening simulation used by the restriction argument of
     `PNP.RazborovCompletePMResLB`.
2. **Odd bipartite expanders (`Section 3`):** for any `H : BipartitePHPGraph (n + 1) n`, the odd
   graph `bipartiteOddGraph H` (`2n + 1` vertices) has `pmCNF` equal up to clause order to the
   bijective graph pigeonhole formula, so the Ben-Sasson–Wigderson expansion argument for
   `graphBijectivePHPCNF H` transfers verbatim (`bipartiteOddPM_bsw_width_and_dagRes_lb`): a
   staircase spine, maximum degree `Δ`, and `(r, cExp)`-boundary expansion give width
   `≥ cExp * (r / 2 + 1)` and size `≥ 2 ^ ((cExp * (r / 2 + 1) - max Δ 2) ^ 2 / (8 * (Δ * (n + 1))))`.
3. **The explicit family `expanderOddPM n` (`Section 3`):** `pmCNF` on the odd graph of the
   choice-free explicit bipartite expander `explicitExpanderBipartiteGraph n`: `2n + 1` vertices,
   maximum degree `≤ 10`, initial width `≤ 10`, `≤ 10 * (n + 2)` variables, and for `n ≥ 6400000`
   every `DAGRes` refutation has width `≥ 2 * ((n / 160000) / 2 + 1)` and size
   `≥ 2 ^ (n / 150000000000000)` (`expanderOddPM_dagRes_exp_lb`); tree-like refutations inherit
   the same size bound (`expanderOddPM_treeRes_exp_lb`).
4. **Algebraic upper bounds and separations (`Section 4`):** a clause-reordering transfer for
   Nullstellensatz proofs (`nsProof_reorder`) moves the linear-size constant-degree `NS_R`
   certificates of the bijective graph pigeonhole formula onto `expanderOddPM n`, over every
   nontrivial commutative ring `R`; through the existing simulations this gives polynomial-size
   `AlgNS_R`, `PC_R`, and `PCR_R` refutations, and hence
   `¬ PSimulates dagResSystem S` for `S ∈ {NS_F, AlgNS_F, PC_F, PCR_F}` over every field `F`
   (in particular `𝔽₂`), witnessed by perfect matching formulas
   (`dagRes_cannot_p_simulate_algebraic_via_pm`).

Scope note: the polynomial-size `Res(⊕)` and Cutting Planes refutations of perfect matching
formulas are not packaged here; `PNP.PerfectMatchingPrincipleCore` records the underlying
`𝔽₂` and integer certificates as identities.

## References

- Eli Ben-Sasson and Avi Wigderson (2001), *"Short proofs are narrow — resolution made simple"*,
  J. ACM 48(2), 149–169.
- Alexander A. Razborov (2004), *"Resolution lower bounds for perfect matching principles"*,
  J. Comput. Syst. Sci. 69(1), 3–27.
-/

set_option maxHeartbeats 800000

namespace PNP.ExpanderOddMatchingResLB

open PNP.FiniteSearch
open PNP.PigeonholeTreeResolution hiding Word
open PNP.DAGResolutionWidthSize
open PNP.OntoAndBijectivePHPCore
open PNP.GraphBijectivePHPExpanderResLB
open PNP.PerfectMatchingPrincipleCore
open PNP.ABSRWGenerator (IsBoundaryExpander)
open PNP.BoundedDepthFregeAndInterpolation (CNFProofSystem dagResSystem)
open PNP.BussFregePHP (PSimulates cnfSize)
open PNP.AlgebraicProofCore (pcCNFSystem pcrCNFSystem algNSCNFSystem pc_p_simulates_algNS)
open PNP.AlgebraicProofSimulations (ns_to_algNS ns_to_algNS_size_le pcr_p_simulates_algNS)
open PNP.AlekhnovichRazborovExpanderPC (not_pSimulates_of_poly_and_exp)
open PNP.IdealProofSystem (NSProof nsCNFSystem cnfToPolySystem SparsePoly AlgCircuit)

/-! ## Section 1: Clause-Inclusion Monotonicity of `DAGRes` -/

/-- Step validity is monotone in the axiom set: enlarging `cnf` keeps every derivation valid. -/
theorem dagStepsValid_mono {n : Nat} {cnf cnf' : CNF n} (hsub : ∀ c ∈ cnf, c ∈ cnf') :
    ∀ (prev : List (Clause n)) (steps : List (DAGResStep n)),
      dagStepsValid cnf prev steps = true → dagStepsValid cnf' prev steps = true
  | _, [], _ => rfl
  | prev, s :: ss, h => by
      simp only [dagStepsValid, Bool.and_eq_true] at h ⊢
      refine ⟨?_, dagStepsValid_mono hsub _ ss h.2⟩
      cases s with
      | axiomClause c =>
          have h1 := h.1
          simp only [DAGResStep.isValid, decide_eq_true_eq] at h1 ⊢
          exact hsub c h1
      | weaken idx c => exact h.1
      | resolve v iL iR c => exact h.1

/-- A refutation of `cnf` is a refutation of any `cnf'` containing every clause of `cnf`. -/
def dagResProofMono {n : Nat} {cnf cnf' : CNF n} (hsub : ∀ c ∈ cnf, c ∈ cnf')
    (π : DAGResProof cnf) : DAGResProof cnf' where
  steps := π.steps
  valid := dagStepsValid_mono hsub [] π.steps π.valid
  nonempty := π.nonempty
  last_nil := π.last_nil

/-- `dagResProofMono` preserves size exactly. -/
theorem dagResProofMono_size {n : Nat} {cnf cnf' : CNF n} (hsub : ∀ c ∈ cnf, c ∈ cnf')
    (π : DAGResProof cnf) : (dagResProofMono hsub π).size = π.size := rfl

/-- `dagResProofMono` preserves width exactly. -/
theorem dagResProofMono_width {n : Nat} {cnf cnf' : CNF n} (hsub : ∀ c ∈ cnf, c ∈ cnf')
    (π : DAGResProof cnf) : (dagResProofMono hsub π).width = π.width := rfl

/-! ## Section 2: Subsumption Simulation (`dagResSubsume`) -/

/-- Translate one step at old index `i` into two steps: the step itself (with an axiom replaced by a
subsuming axiom of `cnf'`) followed by a weakening back to the original clause. Old index `j` is
new index `2 * j + 1`. -/
def subsumeStep {n : Nat} (cnf' : CNF n) (i : Nat) : DAGResStep n → List (DAGResStep n)
  | .axiomClause c =>
      match cnf'.find? (fun d => d.all fun l => decide (l ∈ c)) with
      | some d => [.axiomClause d, .weaken (2 * i) c]
      | none => [.axiomClause c, .weaken (2 * i) c]
  | .weaken idx c => [.weaken (2 * idx + 1) c, .weaken (2 * i) c]
  | .resolve v iL iR c => [.resolve v (2 * iL + 1) (2 * iR + 1) c, .weaken (2 * i) c]

/-- Translate a step list starting at old index `i`. -/
def subsumeSteps {n : Nat} (cnf' : CNF n) : Nat → List (DAGResStep n) → List (DAGResStep n)
  | _, [] => []
  | i, s :: ss => subsumeStep cnf' i s ++ subsumeSteps cnf' (i + 1) ss

/-- Every translated step is a pair ending in a weakening to the original clause. -/
theorem subsumeStep_eq {n : Nat} (cnf' : CNF n) (i : Nat) (s : DAGResStep n) :
    ∃ s₀, subsumeStep cnf' i s = [s₀, .weaken (2 * i) s.clause] := by
  cases s with
  | axiomClause c =>
      simp only [subsumeStep]
      split
      · exact ⟨_, rfl⟩
      · exact ⟨_, rfl⟩
  | weaken idx c => exact ⟨_, rfl⟩
  | resolve v iL iR c => exact ⟨_, rfl⟩

/-- The translation exactly doubles the number of steps. -/
theorem subsumeSteps_length {n : Nat} (cnf' : CNF n) :
    ∀ (i : Nat) (ss : List (DAGResStep n)), (subsumeSteps cnf' i ss).length = 2 * ss.length
  | _, [] => rfl
  | i, s :: ss => by
      obtain ⟨s₀, hs₀⟩ := subsumeStep_eq cnf' i s
      rw [subsumeSteps, List.length_append, hs₀, subsumeSteps_length cnf' (i + 1) ss,
        List.length_cons, List.length_cons, List.length_cons, List.length_nil]
      omega

/-- Validity of a concatenation of step lists. -/
theorem dagStepsValid_append {n : Nat} (cnf : CNF n) :
    ∀ (prev : List (Clause n)) (xs ys : List (DAGResStep n)),
      dagStepsValid cnf prev (xs ++ ys) =
        (dagStepsValid cnf prev xs && dagStepsValid cnf (prev ++ xs.map DAGResStep.clause) ys)
  | prev, [], ys => by
      simp only [List.nil_append, dagStepsValid, List.map_nil, List.append_nil, Bool.true_and]
  | prev, x :: xs, ys => by
      simp only [List.cons_append, dagStepsValid, List.map_cons]
      rw [dagStepsValid_append cnf (prev ++ [x.clause]) xs ys, List.append_assoc,
        List.singleton_append, Bool.and_assoc]

/-- Correspondence invariant: the new prefix is twice as long, and old clause `j` sits at new
index `2 * j + 1`. -/
def SubsumeInv {n : Nat} (prev newPrev : List (Clause n)) : Prop :=
  newPrev.length = 2 * prev.length ∧ ∀ j (hj : j < prev.length), newPrev[2 * j + 1]? = some prev[j]

/-- The invariant is preserved by appending one old clause and its two translated clauses. -/
theorem SubsumeInv.snoc {n : Nat} {prev newPrev : List (Clause n)}
    (hinv : SubsumeInv prev newPrev) (x c : Clause n) :
    SubsumeInv (prev ++ [c]) (newPrev ++ [x, c]) := by
  refine ⟨by simp only [List.length_append, hinv.1, List.length_cons, List.length_nil]; omega,
    fun j hj => ?_⟩
  rw [List.length_append, List.length_singleton] at hj
  rcases Nat.lt_or_ge j prev.length with hlt | hge
  · rw [List.getElem?_append_left (by rw [hinv.1]; omega), hinv.2 j hlt,
      List.getElem_append_left hlt]
  · have hj' : j = prev.length := by omega
    subst hj'
    rw [List.getElem?_append_right (by rw [hinv.1]; omega), hinv.1,
      List.getElem_append_right (Nat.le_refl _)]
    simp only [Nat.sub_self, List.getElem_cons_zero]
    have h2 : 2 * prev.length + 1 - 2 * prev.length = 1 := by omega
    rw [h2]
    rfl

/-- Lookup through the invariant. -/
theorem SubsumeInv.get {n : Nat} {prev newPrev : List (Clause n)} (hinv : SubsumeInv prev newPrev)
    {idx : Nat} {c₀ : Clause n} (hp : prev[idx]? = some c₀) : newPrev[2 * idx + 1]? = some c₀ := by
  obtain ⟨hlt, heq⟩ := List.getElem?_eq_some_iff.mp hp
  rw [hinv.2 idx hlt, heq]

/-- The freshly appended translated clause sits at new index `2 * prev.length`. -/
theorem SubsumeInv.get_snoc {n : Nat} {prev newPrev : List (Clause n)}
    (hinv : SubsumeInv prev newPrev) (x : Clause n) :
    getElem? (newPrev ++ [x]) (2 * prev.length) = some x := by
  rw [List.getElem?_append_right (by rw [hinv.1]), hinv.1, Nat.sub_self]
  rfl

/-- Every clause weakens to itself. -/
theorem all_mem_self {n : Nat} (c : Clause n) : (c.all fun l => decide (l ∈ c)) = true :=
  List.all_eq_true.mpr fun _ hl => decide_eq_true hl

/-- Introduction rule for a valid weakening step. -/
theorem weaken_isValid_of {n : Nat} {cnf : CNF n} {prev : List (Clause n)} {idx : Nat}
    {c c₀ : Clause n} (hp : prev[idx]? = some c₀) (hsub : ∀ l ∈ c₀, l ∈ c) :
    (DAGResStep.weaken idx c).isValid cnf prev = true := by
  simp only [DAGResStep.isValid, hp]
  exact List.all_eq_true.mpr fun l hl => decide_eq_true (hsub l hl)

/-- Elimination rule for a valid weakening step. -/
theorem weaken_isValid_elim {n : Nat} {cnf : CNF n} {prev : List (Clause n)} {idx : Nat}
    {c : Clause n} (h : (DAGResStep.weaken idx c).isValid cnf prev = true) :
    ∃ c₀, prev[idx]? = some c₀ ∧ ∀ l ∈ c₀, l ∈ c := by
  simp only [DAGResStep.isValid] at h
  cases hp : prev[idx]? with
  | none => simp [hp] at h
  | some c₀ =>
      simp only [hp] at h
      exact ⟨c₀, rfl, fun l hl => of_decide_eq_true (List.all_eq_true.mp h l hl)⟩

/-- Side condition of a resolution step on pivot `v` with premises `cL`, `cR` and resolvent `c`. -/
def resolveCond {n : Nat} (v : Fin n) (cL cR c : Clause n) : Bool :=
  decide (⟨v, true⟩ ∈ cL) && decide (⟨v, false⟩ ∈ cR) &&
    cL.all (fun lt => decide (lt = ⟨v, true⟩) || decide (lt ∈ c)) &&
    cR.all (fun lt => decide (lt = ⟨v, false⟩) || decide (lt ∈ c))

/-- Introduction rule for a valid resolution step. -/
theorem resolve_isValid_of {n : Nat} {cnf : CNF n} {prev : List (Clause n)} {v : Fin n}
    {iL iR : Nat} {c cL cR : Clause n} (hL : prev[iL]? = some cL) (hR : prev[iR]? = some cR)
    (hc : resolveCond v cL cR c = true) : (DAGResStep.resolve v iL iR c).isValid cnf prev = true := by
  simp only [DAGResStep.isValid, hL, hR]
  exact hc

/-- Elimination rule for a valid resolution step. -/
theorem resolve_isValid_elim {n : Nat} {cnf : CNF n} {prev : List (Clause n)} {v : Fin n}
    {iL iR : Nat} {c : Clause n} (h : (DAGResStep.resolve v iL iR c).isValid cnf prev = true) :
    ∃ cL cR, prev[iL]? = some cL ∧ prev[iR]? = some cR ∧ resolveCond v cL cR c = true := by
  simp only [DAGResStep.isValid] at h
  cases hL : prev[iL]? with
  | none => simp [hL] at h
  | some cL =>
      cases hR : prev[iR]? with
      | none => simp [hL, hR] at h
      | some cR =>
          simp only [hL, hR] at h
          exact ⟨cL, cR, rfl, rfl, h⟩

/-- A translated pair `[s₀, weaken (2 * |prev|) c]` is valid when `s₀` is valid and its clause is
contained in `c`. -/
theorem pair_valid {n : Nat} {cnf' : CNF n} {prev newPrev : List (Clause n)}
    (hinv : SubsumeInv prev newPrev) {s₀ : DAGResStep n} {c : Clause n}
    (h0 : s₀.isValid cnf' newPrev = true) (hsub0 : ∀ l ∈ s₀.clause, l ∈ c) :
    dagStepsValid cnf' newPrev [s₀, .weaken (2 * prev.length) c] = true := by
  simp only [dagStepsValid, h0, Bool.true_and, Bool.and_true]
  exact weaken_isValid_of (hinv.get_snoc s₀.clause) hsub0

/-- One translated step pair is valid against the new prefix. -/
theorem subsumeStep_valid {n : Nat} {cnf cnf' : CNF n}
    (hsub : ∀ c ∈ cnf, ∃ d ∈ cnf', ∀ l ∈ d, l ∈ c) {prev newPrev : List (Clause n)}
    (hinv : SubsumeInv prev newPrev) (s : DAGResStep n) (h : s.isValid cnf prev = true) :
    dagStepsValid cnf' newPrev (subsumeStep cnf' prev.length s) = true := by
  cases s with
  | axiomClause c =>
      have hc : c ∈ cnf := of_decide_eq_true h
      obtain ⟨d, hd, hdc⟩ := hsub c hc
      simp only [subsumeStep]
      split
      · rename_i d' hf
        have hd' : d' ∈ cnf' := List.mem_of_find?_eq_some hf
        have hp := (List.find?_eq_some_iff_append.mp hf).1
        refine pair_valid hinv (decide_eq_true hd') fun l hl => ?_
        exact of_decide_eq_true (List.all_eq_true.mp hp l hl)
      · rename_i hf
        exfalso
        have hn := List.find?_eq_none.mp hf d hd
        exact hn (List.all_eq_true.mpr fun l hl => decide_eq_true (hdc l hl))
  | weaken idx c =>
      obtain ⟨c₀, hp, hc₀⟩ := weaken_isValid_elim h
      exact pair_valid hinv (weaken_isValid_of (hinv.get hp) hc₀) fun _ hl => hl
  | resolve v iL iR c =>
      obtain ⟨cL, cR, hL, hR, hc⟩ := resolve_isValid_elim h
      exact pair_valid hinv (resolve_isValid_of (hinv.get hL) (hinv.get hR) hc) fun _ hl => hl

/-- **Validity of the subsumption translation.** -/
theorem subsumeSteps_valid {n : Nat} {cnf cnf' : CNF n}
    (hsub : ∀ c ∈ cnf, ∃ d ∈ cnf', ∀ l ∈ d, l ∈ c) :
    ∀ (ss : List (DAGResStep n)) (prev newPrev : List (Clause n)), SubsumeInv prev newPrev →
      dagStepsValid cnf prev ss = true →
        dagStepsValid cnf' newPrev (subsumeSteps cnf' prev.length ss) = true
  | [], _, _, _, _ => rfl
  | s :: ss, prev, newPrev, hinv, h => by
      simp only [dagStepsValid, Bool.and_eq_true] at h
      rw [subsumeSteps, dagStepsValid_append, subsumeStep_valid hsub hinv s h.1, Bool.true_and]
      obtain ⟨s₀, hs₀⟩ := subsumeStep_eq cnf' prev.length s
      rw [hs₀]
      have ih := subsumeSteps_valid hsub ss (prev ++ [s.clause])
        (newPrev ++ [s₀.clause, s.clause]) (hinv.snoc s₀.clause s.clause) h.2
      rw [List.length_append, List.length_singleton] at ih
      exact ih

/-- The last translated step derives the same clause as the last original step. -/
theorem subsumeSteps_getLast {n : Nat} (cnf' : CNF n) :
    ∀ (i : Nat) (ss : List (DAGResStep n)) (hne : ss ≠ []) (hne' : subsumeSteps cnf' i ss ≠ []),
      ((subsumeSteps cnf' i ss).getLast hne').clause = (ss.getLast hne).clause
  | i, [s], _, hne' => by
      obtain ⟨s₀, hs₀⟩ := subsumeStep_eq cnf' i s
      simp only [subsumeSteps, hs₀, List.append_nil, List.getLast_singleton]
      rfl
  | i, s :: t :: ts, _, hne' => by
      have hne2 : subsumeSteps cnf' (i + 1) (t :: ts) ≠ [] := by
        intro h0
        have := congrArg List.length h0
        rw [subsumeSteps_length] at this
        simp only [List.length_cons, List.length_nil] at this
        omega
      have ih := subsumeSteps_getLast cnf' (i + 1) (t :: ts) (List.cons_ne_nil t ts) hne2
      have hne3 : subsumeStep cnf' i s ++ subsumeSteps cnf' (i + 1) (t :: ts) ≠ [] := hne'
      calc ((subsumeSteps cnf' i (s :: t :: ts)).getLast hne').clause
          = ((subsumeStep cnf' i s ++ subsumeSteps cnf' (i + 1) (t :: ts)).getLast hne3).clause := rfl
        _ = ((subsumeSteps cnf' (i + 1) (t :: ts)).getLast hne2).clause := by
          rw [List.getLast_append_of_ne_nil hne3 hne2]
        _ = ((t :: ts).getLast (List.cons_ne_nil t ts)).clause := ih
        _ = ((s :: t :: ts).getLast (List.cons_ne_nil s (t :: ts))).clause := by
          rw [List.getLast_cons (List.cons_ne_nil t ts)]

/-- **Subsumption simulation (`dagResSubsume`):** if every clause of `cnf` contains some clause of
`cnf'`, every `DAGResProof cnf` translates into a `DAGResProof cnf'`. -/
def dagResSubsume {n : Nat} {cnf cnf' : CNF n} (hsub : ∀ c ∈ cnf, ∃ d ∈ cnf', ∀ l ∈ d, l ∈ c)
    (π : DAGResProof cnf) : DAGResProof cnf' where
  steps := subsumeSteps cnf' 0 π.steps
  valid := subsumeSteps_valid hsub π.steps [] [] ⟨rfl, fun _ h => absurd h (Nat.not_lt_zero _)⟩
    π.valid
  nonempty := by
    intro h0
    have := congrArg List.length h0
    rw [subsumeSteps_length] at this
    have := List.length_pos_of_ne_nil π.nonempty
    simp only [List.length_nil] at *
    omega
  last_nil := by
    rw [subsumeSteps_getLast cnf' 0 π.steps π.nonempty]
    exact π.last_nil

/-- `dagResSubsume` exactly doubles the size. -/
theorem dagResSubsume_size {n : Nat} {cnf cnf' : CNF n}
    (hsub : ∀ c ∈ cnf, ∃ d ∈ cnf', ∀ l ∈ d, l ∈ c) (π : DAGResProof cnf) :
    (dagResSubsume hsub π).size = 2 * π.size :=
  subsumeSteps_length cnf' 0 π.steps

/-- Size lower bounds transfer backwards along subsumption, losing a factor `2`. -/
theorem dagRes_size_lb_of_subsume {n : Nat} {cnf cnf' : CNF n}
    (hsub : ∀ c ∈ cnf, ∃ d ∈ cnf', ∀ l ∈ d, l ∈ c) {B : Nat}
    (hlb : ∀ π' : DAGResProof cnf', B ≤ π'.size) (π : DAGResProof cnf) : B ≤ 2 * π.size := by
  rw [← dagResSubsume_size hsub π]
  exact hlb _

/-! ## Section 3: Odd Bipartite Expanders and the Explicit Family `expanderOddPM n` -/

/-- Every clause of `pmCNF (bipartiteOddGraph H)` is a clause of `graphBijectivePHPCNF H`. -/
theorem pm_sub_graphPHP {L R : Nat} (H : BipartitePHPGraph L R) :
    ∀ c ∈ pmCNF (bipartiteOddGraph H), c ∈ graphBijectivePHPCNF H :=
  fun c hc => (mem_pmCNF_bipartiteOddGraph_iff H c).mp hc

/-- Every clause of `graphBijectivePHPCNF H` is a clause of `pmCNF (bipartiteOddGraph H)`. -/
theorem graphPHP_sub_pm {L R : Nat} (H : BipartitePHPGraph L R) :
    ∀ c ∈ graphBijectivePHPCNF H, c ∈ pmCNF (bipartiteOddGraph H) :=
  fun c hc => (mem_pmCNF_bipartiteOddGraph_iff H c).mpr hc

/-- **Width and size lower bounds for odd bipartite expander perfect matching formulas:** if
`H : BipartitePHPGraph (n + 1) n` has a staircase spine, maximum degree `Δ`, and is an
`(r, cExp)`-boundary expander, then every `DAGRes` refutation of `pmCNF (bipartiteOddGraph H)` has
width `≥ cExp * (r / 2 + 1)` and size
`≥ 2 ^ ((cExp * (r / 2 + 1) - max Δ 2) ^ 2 / (8 * (Δ * (n + 1))))`. -/
theorem bipartiteOddPM_bsw_width_and_dagRes_lb {n r cExp Δ : Nat}
    (H : BipartitePHPGraph (n + 1) n) (hspine : HasStaircaseSpine H)
    (hdeg : H.MaxDegree Δ) (hr2 : 2 ≤ r) (hrn : r ≤ n)
    (hexp : IsBoundaryExpander (bipartiteGraphMat H) r cExp) :
    (∀ π : DAGResProof (pmCNF (bipartiteOddGraph H)), cExp * (r / 2 + 1) ≤ π.width) ∧
    (∀ π : DAGResProof (pmCNF (bipartiteOddGraph H)),
      2 ^ ((cExp * (r / 2 + 1) - max Δ 2) ^ 2 / (8 * (Δ * (n + 1)))) ≤ π.size) := by
  obtain ⟨hw, hs⟩ := graphBijectivePHPCNF_bsw_width_and_dagRes_lb H hspine hdeg hr2 hrn hexp
  exact ⟨fun π => hw (dagResProofMono (pm_sub_graphPHP H) π),
    fun π => hs (dagResProofMono (pm_sub_graphPHP H) π)⟩

/-- The explicit odd-order bounded-degree expander graph on `2n + 1` vertices. -/
def expanderOddGraph (n : Nat) : TseitinGraph :=
  bipartiteOddGraph (explicitExpanderBipartiteGraph n)

/-- **The explicit odd expander perfect matching family `expanderOddPM n`.** -/
def expanderOddPM (n : Nat) : CNF (expanderOddGraph n).numE :=
  pmCNF (expanderOddGraph n)

/-- `expanderOddGraph n` has exactly `2n + 1` vertices. -/
theorem expanderOddGraph_numV (n : Nat) : (expanderOddGraph n).numV = 2 * n + 1 := by
  show n + 1 + n = 2 * n + 1
  omega

/-- `expanderOddPM n` is unsatisfiable for every `n`. -/
theorem expanderOddPM_unsat (n : Nat) : (expanderOddPM n).Unsatisfiable :=
  pmCNF_unsat _ (by rw [expanderOddGraph_numV]; omega)

/-- Every clause of `expanderOddPM n` has length `≤ 10`. -/
theorem expanderOddPM_clause_length_le (n : Nat) : ∀ c ∈ expanderOddPM n, c.length ≤ 10 := by
  intro c hc
  have h := graphBijectivePHPCNF_width_le (explicitExpanderBipartiteGraph_maxDegree n) c
    (pm_sub_graphPHP _ c hc)
  have hmax : max 10 2 = 10 := by decide
  rw [hmax] at h
  exact h

/-- **Bounded degree:** every vertex of `expanderOddGraph n` has degree `≤ 10`. -/
theorem expanderOddGraph_degree_le (n : Nat) (v : Fin (expanderOddGraph n).numV) :
    (incEdges (expanderOddGraph n) v).length ≤ 10 := by
  have h := expanderOddPM_clause_length_le n _ (pmVertexClause_mem _ v)
  rw [pmVertexClause, List.length_map] at h
  exact h

/-- **Constant initial width:** `cnfWidth (expanderOddPM n) ≤ 10`. -/
theorem expanderOddPM_cnfWidth_le (n : Nat) : cnfWidth (expanderOddPM n) ≤ 10 :=
  cnfWidth_le_of_all fun c hc =>
    le_trans (clauseWidth_le_length c) (expanderOddPM_clause_length_le n c hc)

/-- `expanderOddPM n` has at most `10 * (n + 2)` variables. -/
theorem expanderOddGraph_numE_le (n : Nat) : (expanderOddGraph n).numE ≤ 10 * (n + 2) := by
  have h1 := (explicitExpanderBipartiteGraph n).numEdges_le
    (explicitExpanderBipartiteGraph_maxDegree n).1
  show (explicitExpanderBipartiteGraph n).numEdges ≤ 10 * (n + 2)
  omega

/-- **Unconditional `Ω(n)` width and `2^{Ω(n)}` `DAGRes` size lower bounds for `expanderOddPM n`:**
for every `n ≥ 6400000`, every `DAGRes` refutation has width `≥ 2 * ((n / 160000) / 2 + 1)` and size
`≥ 2 ^ (n / 150000000000000)`. -/
theorem expanderOddPM_dagRes_exp_lb {n : Nat} (hn : 6400000 ≤ n) :
    (∀ π : DAGResProof (expanderOddPM n), 2 * ((n / 160000) / 2 + 1) ≤ π.width) ∧
    (∀ π : DAGResProof (expanderOddPM n), 2 ^ (n / expGraphResConst) ≤ π.size) := by
  obtain ⟨hw, hs⟩ := explicitExpanderGraphPHP_dagRes_exp_lb hn
  exact ⟨fun π => hw (dagResProofMono (pm_sub_graphPHP _) π),
    fun π => hs (dagResProofMono (pm_sub_graphPHP _) π)⟩

/-- Tree-like refutations of `expanderOddPM n` inherit the `2^{Ω(n)}` size lower bound. -/
theorem expanderOddPM_treeRes_exp_lb {n : Nat} (hn : 6400000 ≤ n)
    (t : TreeResProof (expanderOddPM n)) : 2 ^ (n / expGraphResConst) ≤ t.tree.size := by
  obtain ⟨π, hπ, _⟩ := treeRes_embeds_in_dagRes t
  exact le_trans ((expanderOddPM_dagRes_exp_lb hn).2 π) hπ

/-! ## Section 4: Nullstellensatz Clause Reordering and `DAGRes` Separations via `PM` -/

/-- `cnfSize` is the sum of `(|c| + 1)` over clauses. -/
theorem cnfSize_eq_sum {n : Nat} : ∀ cnf : CNF n, cnfSize cnf = (cnf.map fun c => c.length + 1).sum
  | [] => rfl
  | c :: cs => by
      simp only [cnfSize, List.map_cons, List.sum_cons, cnfSize_eq_sum cs]

/-- `cnfSize` is invariant under clause permutation. -/
theorem cnfSize_perm {n : Nat} {cnf cnf' : CNF n} (h : cnf.Perm cnf') : cnfSize cnf = cnfSize cnf' := by
  rw [cnfSize_eq_sum, cnfSize_eq_sum]
  exact (h.map _).sum_eq

/-- The number of clauses is at most `cnfSize`. -/
theorem length_le_cnfSize {n : Nat} : ∀ cnf : CNF n, cnf.length ≤ cnfSize cnf
  | [] => Nat.le_refl 0
  | c :: cs => by
      have := length_le_cnfSize cs
      simp only [cnfSize, List.length_cons]
      omega

/-- Evaluation of a concatenated sparse polynomial is the sum of the evaluations. -/
theorem sparsePoly_evalHom_append {R S : Type} [CommRing R] [CommRing S] {n : Nat}
    (ι : R →+* S) (p q : SparsePoly R n) (x : Fin n → S) :
    SparsePoly.evalHom ι (p ++ q) x = SparsePoly.evalHom ι p x + SparsePoly.evalHom ι q x := by
  simp only [SparsePoly.evalHom, List.map_append, List.sum_append]

/-- Symbol size of a concatenated sparse polynomial is the sum of the symbol sizes. -/
theorem sparsePoly_symbolSize_append {R : Type} {n : Nat} (p q : SparsePoly R n) :
    SparsePoly.symbolSize (p ++ q) = SparsePoly.symbolSize p + SparsePoly.symbolSize q := by
  simp only [SparsePoly.symbolSize, List.map_append, List.sum_append]

/-- Evaluation of a filtered concatenation is a sum of guarded evaluations. -/
theorem evalHom_flatMap_filter {R S α : Type} [CommRing R] [CommRing S] {n : Nat}
    (ι : R →+* S) (x : Fin n → S) (p : α → Bool) (P : α → SparsePoly R n) :
    ∀ l : List α, SparsePoly.evalHom ι ((l.filter p).flatMap P) x =
      (l.map fun k => if p k = true then SparsePoly.evalHom ι (P k) x else 0).sum
  | [] => by simp only [List.filter_nil, List.flatMap_nil, List.map_nil, List.sum_nil]; rfl
  | a :: l => by
      rw [List.filter_cons, List.map_cons, List.sum_cons]
      by_cases hp : p a = true
      · simp [hp, List.flatMap_cons, sparsePoly_evalHom_append, evalHom_flatMap_filter ι x p P l]
      · simp [hp, evalHom_flatMap_filter ι x p P l]

/-- Symbol size of a filtered concatenation is a sum of guarded symbol sizes. -/
theorem symbolSize_flatMap_filter {R α : Type} {n : Nat} (p : α → Bool) (P : α → SparsePoly R n) :
    ∀ l : List α, SparsePoly.symbolSize ((l.filter p).flatMap P) =
      (l.map fun k => if p k = true then SparsePoly.symbolSize (P k) else 0).sum
  | [] => rfl
  | a :: l => by
      rw [List.filter_cons, List.map_cons, List.sum_cons]
      by_cases hp : p a = true
      · simp [hp, List.flatMap_cons, sparsePoly_symbolSize_append, symbolSize_flatMap_filter p P l]
      · simp [hp, symbolSize_flatMap_filter p P l]

/-- A list sum over `l` equals the `Fin`-indexed sum over its positions. -/
theorem list_sum_map_eq_fin_sum {β M : Type} [AddCommMonoid M] (f : β → M) (l : List β) {m : Nat}
    (hl : l.length = m) : (l.map f).sum = ∑ k : Fin m, f (l[k.val]'(hl ▸ k.isLt)) := by
  subst hl
  rw [← List.sum_ofFn, List.ofFn_getElem_eq_map]

/-- **Clause-reordering transfer for Nullstellensatz (`nsProof_reorder`):** an `NSProof` from
`axioms` yields one from any `axioms'` containing every member of `axioms`, with size increased by at
most `axioms'.length`. -/
theorem nsProof_reorder {R : Type} [CommRing R] {n : Nat} {axioms axioms' : List (AlgCircuit R n)}
    (hsub : ∀ A ∈ axioms, A ∈ axioms') (π : NSProof R axioms) :
    ∃ π' : NSProof R axioms', π'.size ≤ π.size + axioms'.length := by
  classical
  let m := axioms.length
  let m' := axioms'.length
  let idx : Fin m → Fin m' := fun k =>
    Classical.choose (List.mem_iff_get.mp (hsub _ (List.get_mem axioms k)))
  have hidx : ∀ k, axioms'.get (idx k) = axioms.get k := fun k =>
    Classical.choose_spec (List.mem_iff_get.mp (hsub _ (List.get_mem axioms k)))
  let P : Fin m → SparsePoly R n := fun k => π.axPolys[k.val]'(by rw [π.axLen]; exact k.isLt)
  let F : Fin m' → SparsePoly R n := fun j =>
    ((List.finRange m).filter fun k => decide (idx k = j)).flatMap P
  let Fs : List (SparsePoly R n) := (List.finRange m').map F
  have hlen : Fs.length = m' := by
    rw [List.length_map, List.length_finRange]
  have hget : ∀ (j : Nat) (hj : j < Fs.length), Fs[j] = F ⟨j, by rw [hlen] at hj; exact hj⟩ := by
    intro j hj
    simp only [Fs, List.getElem_map, List.getElem_finRange]
    rfl
  refine ⟨⟨Fs, hlen, π.boolPolys, ?_⟩, ?_⟩
  · intro S _ ι x
    have h0 := π.sum_eq_one ι x
    let e : Fin m → S := fun k => (P k).evalHom ι x
    let a : Fin m → S := fun k => (axioms[k.val]'k.isLt).evalHom ι x
    let a' : Fin m' → S := fun j => (axioms'[j.val]'j.isLt).evalHom ι x
    have ha : ∀ k, a' (idx k) = a k := fun k => by
      have := hidx k
      simp only [List.get_eq_getElem] at this
      simp only [a', a, this]
    have hF : ∀ j, (F j).evalHom ι x = ∑ k : Fin m, if idx k = j then e k else 0 := by
      intro j
      rw [evalHom_flatMap_filter, ← Fin.sum_univ_def]
      simp only [decide_eq_true_eq]
      rfl
    have hsum : ((List.finRange m').map fun j =>
        (Fs[j.val]'(by rw [hlen]; exact j.isLt)).evalHom ι x *
          (axioms'[j.val]'j.isLt).evalHom ι x).sum =
        ((List.finRange m).map fun k => e k * a k).sum := by
      rw [← Fin.sum_univ_def, ← Fin.sum_univ_def]
      simp only [hget]
      change ∑ j : Fin m', (F j).evalHom ι x * a' j = _
      simp only [hF, Finset.sum_mul]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro k _
      simp only [ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ite_true, ha]
    rw [hsum]
    exact h0
  · show ((Fs.map SparsePoly.symbolSize).sum +
        ((List.finRange n).map fun i => (π.boolPolys i).symbolSize).sum + m' + n + 1) ≤
      ((π.axPolys.map SparsePoly.symbolSize).sum +
        ((List.finRange n).map fun i => (π.boolPolys i).symbolSize).sum + m + n + 1) + m'
    have hA : (Fs.map SparsePoly.symbolSize).sum =
        ∑ k : Fin m, (P k).symbolSize := by
      rw [List.map_map, ← Fin.sum_univ_def]
      simp only [Function.comp_apply, F, symbolSize_flatMap_filter, ← Fin.sum_univ_def,
        decide_eq_true_eq]
      rw [Finset.sum_comm]
      simp only [Finset.sum_ite_eq, Finset.mem_univ, ite_true]
    have hB : (π.axPolys.map SparsePoly.symbolSize).sum = ∑ k : Fin m, (P k).symbolSize :=
      list_sum_map_eq_fin_sum _ π.axPolys π.axLen
    rw [hA, hB]
    omega

/-- **Linear-size `NS_R` refutations of `expanderOddPM n`** over every nontrivial commutative ring. -/
theorem expanderOddPM_ns_linear (R : Type) [CommRing R] [Nontrivial R] (n : Nat) :
    ∃ π : (nsCNFSystem R).Proof (expanderOddPM n), (nsCNFSystem R).size π ≤ 2510000 * (n + 2) := by
  obtain ⟨_, _, hcs, ⟨π₀, hπ₀⟩, _⟩ := explicitExpanderGraphPHP_ns_pc_collapse R n
  have hsub : ∀ A ∈ cnfToPolySystem R (graphBijectivePHPCNF (explicitExpanderBipartiteGraph n)),
      A ∈ cnfToPolySystem R (expanderOddPM n) := by
    intro A hA
    obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hA
    exact List.mem_map.mpr ⟨c, graphPHP_sub_pm _ c hc, rfl⟩
  obtain ⟨π, hπ⟩ := nsProof_reorder hsub π₀
  refine ⟨π, ?_⟩
  have hl : (cnfToPolySystem R (expanderOddPM n)).length ≤ 2222 * (n + 2) := by
    rw [cnfToPolySystem, List.length_map]
    have hp := cnfSize_perm (pmCNF_bipartiteOddGraph_perm (explicitExpanderBipartiteGraph n))
    exact le_trans (length_le_cnfSize _) (hp.trans_le hcs)
  change π.size ≤ _
  change π₀.size ≤ _ at hπ₀
  calc π.size ≤ π₀.size + (cnfToPolySystem R (expanderOddPM n)).length := hπ
    _ ≤ 2500000 * (n + 2) + 2222 * (n + 2) := Nat.add_le_add hπ₀ hl
    _ ≤ 2510000 * (n + 2) := by omega

/-- `cnfSize (expanderOddPM n) ≤ 2222 * (n + 2)`. -/
theorem expanderOddPM_cnfSize_le (n : Nat) : cnfSize (expanderOddPM n) ≤ 2222 * (n + 2) := by
  obtain ⟨_, _, hcs, _⟩ := explicitExpanderGraphPHP_ns_pc_collapse ℤ n
  exact (cnfSize_perm (pmCNF_bipartiteOddGraph_perm (explicitExpanderBipartiteGraph n))).trans_le hcs

/-- **Polynomial-size algebraic refutations of `expanderOddPM n`** in `NS_R`, `AlgNS_R`, `PC_R`, and
`PCR_R` over every nontrivial commutative ring `R`. -/
theorem expanderOddPM_algebraic_poly (R : Type) [CommRing R] [Nontrivial R] :
    (∀ n, ∃ π : (nsCNFSystem R).Proof (expanderOddPM n),
      (nsCNFSystem R).size π ≤ 2510000 * (n + 2) ^ 1) ∧
    (∀ n, ∃ π : (algNSCNFSystem R).Proof (expanderOddPM n),
      (algNSCNFSystem R).size π ≤ 2600000000 * (n + 2) ^ 1) ∧
    (∃ C d : Nat, 1 ≤ d ∧ ∀ n,
      ∃ π : (pcCNFSystem R).Proof (expanderOddPM n), (pcCNFSystem R).size π ≤ C * (n + 2) ^ d) ∧
    (∃ C d : Nat, 1 ≤ d ∧ ∀ n,
      ∃ π : (pcrCNFSystem R).Proof (expanderOddPM n), (pcrCNFSystem R).size π ≤ C * (n + 2) ^ d) := by
  have hns : ∀ n, ∃ π : (nsCNFSystem R).Proof (expanderOddPM n),
      (nsCNFSystem R).size π ≤ 2510000 * (n + 2) ^ 1 := fun n => by
    simpa only [Nat.pow_one] using expanderOddPM_ns_linear R n
  have hans : ∀ n, ∃ π : (algNSCNFSystem R).Proof (expanderOddPM n),
      (algNSCNFSystem R).size π ≤ 2600000000 * (n + 2) ^ 1 := fun n => by
    obtain ⟨π, hπ⟩ := expanderOddPM_ns_linear R n
    refine ⟨ns_to_algNS π, ?_⟩
    have hb := ns_to_algNS_size_le π 10 (expanderOddPM_clause_length_le n)
    change (ns_to_algNS π).size ≤ _
    change π.size ≤ _ at hπ
    have h2 : (2 ^ 10 + 2) * π.size ≤ 1026 * (2510000 * (n + 2)) := by
      have : (2 ^ 10 + 2 : Nat) = 1026 := by decide
      rw [this]
      exact Nat.mul_le_mul_left _ hπ
    rw [Nat.pow_one]
    omega
  have hV : ∀ n, (expanderOddGraph n).numE ≤ 10 * (n + 2) := expanderOddGraph_numE_le
  exact ⟨hns, hans,
    poly_proof_of_pSimulates_fam (pc_p_simulates_algNS R) (fun n => (expanderOddGraph n).numE)
      expanderOddPM (by decide) hV expanderOddPM_cnfSize_le hans,
    poly_proof_of_pSimulates_fam (pcr_p_simulates_algNS R) (fun n => (expanderOddGraph n).numE)
      expanderOddPM (by decide) hV expanderOddPM_cnfSize_le hans⟩

/-- **`DAGRes` cannot `p`-simulate `NS_F`, `AlgNS_F`, `PC_F`, or `PCR_F` over any field, witnessed by
perfect matching formulas (`dagRes_cannot_p_simulate_algebraic_via_pm`):** the odd expander family
`expanderOddPM n` has polynomial-size refutations in all four algebraic systems but requires
`DAGRes` size `≥ 2 ^ (n / 150000000000000)`. Instantiating `F := ZMod 2` gives the `𝔽₂` case. -/
theorem dagRes_cannot_p_simulate_algebraic_via_pm (F : Type) [Field F] :
    ¬ PSimulates dagResSystem (nsCNFSystem F) ∧
    ¬ PSimulates dagResSystem (algNSCNFSystem F) ∧
    ¬ PSimulates dagResSystem (pcCNFSystem F) ∧
    ¬ PSimulates dagResSystem (pcrCNFSystem F) := by
  have hV : ∀ n, (expanderOddGraph n).numE ≤ 10 * (n + 2) := expanderOddGraph_numE_le
  have hexp : ∀ n, expGraphResConst ≤ n →
      ∀ π : dagResSystem.Proof (expanderOddPM n), 2 ^ (n / expGraphResConst) ≤ dagResSystem.size π := by
    intro n hn π
    have h64 : 6400000 ≤ n := by
      have hce : 6400000 ≤ expGraphResConst := by decide
      omega
    exact (expanderOddPM_dagRes_exp_lb h64).2 π
  have hC : 1 ≤ expGraphResConst := by decide
  obtain ⟨hns, hans, ⟨_, _, hdpc, hpc⟩, ⟨_, _, hdpcr, hpcr⟩⟩ := expanderOddPM_algebraic_poly F
  exact ⟨not_pSimulates_of_poly_and_exp _ expanderOddPM (by decide) hC hV expanderOddPM_cnfSize_le
      hns hexp,
    not_pSimulates_of_poly_and_exp _ expanderOddPM (by decide) hC hV expanderOddPM_cnfSize_le
      hans hexp,
    not_pSimulates_of_poly_and_exp _ expanderOddPM hdpc hC hV expanderOddPM_cnfSize_le hpc hexp,
    not_pSimulates_of_poly_and_exp _ expanderOddPM hdpcr hC hV expanderOddPM_cnfSize_le hpcr hexp⟩

/-- The `𝔽₂` instance of `dagRes_cannot_p_simulate_algebraic_via_pm`. -/
theorem dagRes_cannot_p_simulate_f2_algebraic_via_pm :
    ¬ PSimulates dagResSystem (nsCNFSystem (ZMod 2)) ∧
    ¬ PSimulates dagResSystem (algNSCNFSystem (ZMod 2)) ∧
    ¬ PSimulates dagResSystem (pcCNFSystem (ZMod 2)) ∧
    ¬ PSimulates dagResSystem (pcrCNFSystem (ZMod 2)) :=
  dagRes_cannot_p_simulate_algebraic_via_pm (ZMod 2)

end PNP.ExpanderOddMatchingResLB
