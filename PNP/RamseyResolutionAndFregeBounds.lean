/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.RamseyFregeUpperBounds
import PNP.TreeCPCommunicationCore
import PNP.ABSRWAC0PHPLowerBounds
import PNP.SipserDepthTautologiesCore

/-!
# Pudlák (*IPL* 2012) `PHP` / `WPHP` Pullback & Exponential `DAGRes` / `AC⁰`-Frege Ramsey Lower Bounds

Building on `PNP.PropositionalRamseyCore`, `PNP.RamseyFregeUpperBounds`,
`PNP.TreeCPCommunicationCore`, `PNP.ABSRWAC0PHPLowerBounds`, and `PNP.SipserDepthTautologiesCore`,
this module formalizes Pudlák's (*IPL* 2012) pigeonhole pullback and establishes unconditional
exponential and super-polynomial proof-size lower bounds for propositional Ramsey tautologies in
general DAG Resolution (`DAGResProof`) and constant-depth `AC⁰`-Frege (`AC0FregeRefutation`),
completing the exponential separation against depth-`2` `TC⁰`-Frege and unrestricted `Frege`:

1. **Section 1 — Functional `WPHP` (`funcPhpCNF`) & Pair-Product Tseitin Extension (`extFuncPhpCNF`):**
   - Defines `firstHole N M u h` (`p_{u, h} ∧ ⋀_{h' < h} ¬p_{u, h'}`) and compiles any depth-`d`
     `AC⁰`-Frege refutation of functional weak pigeonhole `funcPhpCNF N M` into a depth-`max (d + 1) 2`
     refutation of `weakPhpCNF N M` with `O(M ^ 4)` overhead (`funcPhp_to_weakPhp_ac0`).
   - Defines the pair-product Tseitin extension `extFuncPhpCNF N M` (`r_{e, h₁, h₂} ↔ q_{u, h₁} ∧ q_{v, h₂}`)
     and compiles refutations down to `funcPhpCNF N M` with `O(M)` overhead (`extFuncPhp_to_funcPhp_ac0`).

2. **Section 2 — Pudlák's Edge-Gadget Pullback (`ac0Frege_ramsey_to_weakPhp`, `lexProd_diagRamsey_weakPhp_pullback`):**
   - Given any `(s, t)`-Ramsey-free graph `H` on `M` vertices (`(ramseyCNF s t M).eval H = true`),
     substitutes `e_{u, v} ↦ ⋁_{(h₁, h₂) ∈ pudlakPairs H} r_{e, h₁, h₂}` and derives every substituted
     clique- and independent-set-exclusion clause of `ramseyCNF s t N` in depth `2` from
     `extFuncPhpCNF N M` (`ramsey_to_extFuncPhp_ac0`), yielding `ac0Frege_ramsey_to_weakPhp`,
     `lexProd_diagRamsey_weakPhp_pullback` (via `G ×_lex G`), `ac0Frege_ramsey_to_php`, and
     `dagRes_ramsey_to_ac0Frege_php`.

3. **Section 3 — Unconditional Exponential & Super-Polynomial `DAGRes` / `AC⁰`-Frege Lower Bounds:**
   - Combines `ac0Frege_ramsey_to_php` at the exact Ramsey threshold `N = diagRamseyNumber K`
     (`M = N - 1 ≥ 2 ^ (K / 2)` by Erdős's lower bound) with `ac0_frege_php_exp_lower_bound_of_pow`
     to prove unconditional `2 ^ (2 ^ Ω_d(K))` symbol-size lower bounds and strict super-polynomial
     lower bounds in `(diagRamseyCNF K (diagRamseyNumber K)).length` for every fixed depth `d`
     (`ac0Frege_diagRamsey_exp_lb`, `ac0Frege_diagRamsey_superpoly_in_cnfSize`) and for general
     `DAGResProof` (`dagRes_diagRamsey_pudlak_lb`, `dagRes_diagRamsey_superpoly_in_cnfSize`),
     paired side-by-side with polynomial-size `TC⁰`-Frege / `Frege` upper bounds
     (`ramsey_resolution_vs_frege_separation`).

## References

- Pavel Pudlák, *A lower bound on the size of resolution proofs of the Ramsey theorem*, Information
  Processing Letters 112(14–15):610–611, 2012.
- Jan Krajíček, *Structured pigeonhole principle, search problems and hard tautologies*, Journal of
  Symbolic Logic 70(2):619–630, 2005; *Annals of Pure and Applied Logic* 132(1):1–16, 2005.
- Massimo Lauria, Pavel Pudlák, Vojtěch Rödl, and Neil Thapen, *The complexity of proving that a
  graph is Ramsey*, Combinatorica 37(2):253–268, 2017.
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

namespace PNP.RamseyResolutionAndFregeBounds

open PNP.FiniteSearch
open PNP.PigeonholeTreeResolution hiding Word
open PNP.DAGResolutionWidthSize
open PNP.BoundedDepthFregeAndInterpolation hiding Word
open PNP.AC02FregeWRPBarrier hiding Word
open PNP.ParisWilkieAC0FregeIndependence hiding Word
open PNP.AC0FregePHPLowerBound
open PNP.ParallelKtAndWeakProofBarrier
open PNP.BussFregePHP
open PNP.TC0Frege
open PNP.TreeCPCommunicationCore
open PNP.PropositionalRamseyCore
open PNP.RamseyFregeUpperBounds
open PNP.ABSRWGenerator (substAC02 substAC0Seq ac0Frege_formula_subst)
open PNP.SipserDepthTautologies
  (AC0DerivesL AC0Derives depth_le_maxDepth_loc maxDepth_le_iff_loc sumSize_le_length_mul_loc)

/-! ## Section 1: Functional `WPHP` (`funcPhpCNF`) & Pair-Product Tseitin Extension (`extFuncPhpCNF`) -/

private theorem substAC02_clauseToAC02 {N M : Nat} (σ : Fin N → AC02Formula M) (c : Clause N) :
    substAC02 σ (clauseToAC02 c) =
      .orList (c.map fun l => if l.sign then σ l.var else .neg (σ l.var)) := by
  have hmap : ∀ fs : List (AC02Formula N), substAC02.substList σ fs = fs.map (substAC02 σ) := by
    intro fs; induction fs with
    | nil => rfl
    | cons f fs' ih => simp only [substAC02.substList, List.map_cons, ih]
  dsimp only [clauseToAC02]
  simp only [substAC02, hmap, List.map_map]
  congr 1
  apply List.map_congr_left; intro l _; cases l with | mk v s => cases s <;> rfl

private theorem ac0_seq_depth_le {n d : Nat} {Γ Δ : List (AC02Formula n)}
    (hL : ∀ φ ∈ Γ, φ.depth ≤ d) (hR : ∀ ψ ∈ Δ, ψ.depth ≤ d) :
    (⟨Γ, Δ⟩ : AC0Sequent n).depth ≤ d :=
  Nat.max_le.mpr ⟨(maxDepth_le_iff_loc Γ d).mpr hL, (maxDepth_le_iff_loc Δ d).mpr hR⟩

private theorem hasNoXor_andList_iff {n : Nat} (fs : List (AC02Formula n)) :
    (AC02Formula.andList fs).hasNoXor = true ↔ ∀ f ∈ fs, f.hasNoXor = true := by
  dsimp only [AC02Formula.hasNoXor]
  induction fs with
  | nil => simp [AC02Formula.hasNoXor.allNoXor]
  | cons f fs' ih => simp [AC02Formula.hasNoXor.allNoXor, ih]

private theorem hasNoXor_orList_iff {n : Nat} (fs : List (AC02Formula n)) :
    (AC02Formula.orList fs).hasNoXor = true ↔ ∀ f ∈ fs, f.hasNoXor = true := by
  dsimp only [AC02Formula.hasNoXor]
  induction fs with
  | nil => simp [AC02Formula.hasNoXor.allNoXor]
  | cons f fs' ih => simp [AC02Formula.hasNoXor.allNoXor, ih]

private theorem ac0Derives_toDerivation {n d w k : Nat} {cnf : CNF n} {S : AC0Sequent n}
    (hnxL : ∀ φ ∈ S.lhs, φ.hasNoXor = true) (hnxR : ∀ ψ ∈ S.rhs, ψ.hasNoXor = true)
    (hd : S.depth ≤ d) (hw : S.size ≤ w)
    (h : AC0Derives cnf d [] w S k) :
    ∃ δ : AC0FregeDerivation cnf d S, δ.symbolSize ≤ (k + 1) * w + 1 := by
  have hrun_eq : ∀ (prev : List (AC0Sequent n)) (steps : List (AC0FregeStep n)),
      ac0FregeRun prev steps = prev ++ steps.map AC0FregeStep.sequent := by
    intro prev steps; induction steps generalizing prev with
    | nil => exact (List.append_nil prev).symm
    | cons s ss ih =>
        rw [ac0FregeRun, ih (prev ++ [s.sequent]), List.map_cons, List.append_assoc,
          List.singleton_append]
  obtain ⟨ext, hv, hlen, hdp, hsz, hm⟩ := h [] rfl nofun
  simp only [List.nil_append] at hv hm
  have hrun : ac0FregeRun [] ext = ext.map AC0FregeStep.sequent := by
    rw [hrun_eq, List.nil_append]
  let b₀ : AC0FregeBuilder cnf d w :=
    { steps := ext
      valid := hv
      depth_le := fun T hT => by
        rw [hrun] at hT; obtain ⟨s, hs, rfl⟩ := List.mem_map.mp hT; exact hdp s hs
      size_le := fun T hT => by
        rw [hrun] at hT; obtain ⟨s, hs, rfl⟩ := List.mem_map.mp hT; exact hsz s hs }
  have hS_in : S ∈ ac0FregeRun [] b₀.steps := hrun ▸ hm S List.mem_cons_self
  obtain ⟨idx, hidx_lt, hidx_eq⟩ := List.mem_iff_getElem.mp hS_in
  let finStep : AC0FregeStep n := .struct idx S.lhs S.rhs
  have hfin_seq : finStep.sequent = S := rfl
  have hfin_val : finStep.isValid cnf (ac0FregeRun [] b₀.steps) = true := by
    dsimp only [finStep, AC0FregeStep.isValid]
    rw [List.getElem?_eq_getElem hidx_lt, hidx_eq]
    simp only [Bool.and_eq_true, listSubsetBool_ac0_eq_true_iff, List.all_eq_true]
    exact ⟨⟨⟨fun _ hx => hx, fun _ hx => hx⟩, hnxL⟩, hnxR⟩
  obtain ⟨⟨b₁, idx₁⟩, hb₁_eq, hidx₁, hb₁_get⟩ := b₀.push finStep hfin_val
    (hfin_seq ▸ hd) (hfin_seq ▸ hw)
  dsimp only at hb₁_eq hidx₁ hb₁_get
  have hne₁ : b₁.steps ≠ [] := by
    rw [hb₁_eq]; exact List.append_ne_nil_of_right_ne_nil _ (List.cons_ne_nil _ _)
  have hlen₁_sub : b₁.steps.length - 1 = idx₁ := by
    rw [hb₁_eq, List.length_append, List.length_singleton, hidx₁, Nat.add_sub_cancel]
  have hlast₁ : ac0FregeGet (ac0FregeRun [] b₁.steps) (b₁.steps.length - 1) = some S := by
    rw [hlen₁_sub]; exact hb₁_get
  refine ⟨b₁.toDerivation hne₁ hlast₁, Nat.le_trans (b₁.toDerivation_symbolSize_le hne₁ hlast₁) ?_⟩
  have hb₁_len : b₁.steps.length ≤ k + 1 := by
    rw [hb₁_eq, List.length_append, List.length_singleton]
    dsimp only [b₀]; omega
  exact Nat.add_le_add_right (Nat.mul_le_mul_right w hb₁_len) 1

private theorem ac0_struct {n d w k : Nat} {cnf : CNF n} {avail : List (AC0Sequent n)}
    {S : AC0Sequent n} {Γ' Δ' : List (AC02Formula n)}
    (h : AC0Derives cnf d avail w S k)
    (hL : ∀ φ ∈ S.lhs, φ ∈ Γ') (hR : ∀ ψ ∈ S.rhs, ψ ∈ Δ')
    (hnxL : ∀ φ ∈ Γ', φ.hasNoXor = true) (hnxR : ∀ ψ ∈ Δ', ψ.hasNoXor = true)
    (hd : (⟨Γ', Δ'⟩ : AC0Sequent n).depth ≤ d)
    (hw : (⟨Γ', Δ'⟩ : AC0Sequent n).size ≤ w) :
    AC0Derives cnf d avail w ⟨Γ', Δ'⟩ (k + 1) :=
  AC0DerivesL.chain h
    (AC0Derives.struct_of_avail S List.mem_cons_self Γ' Δ' hL hR hnxL hnxR hd hw)

private theorem ac0_cut {n d w k₁ k₂ : Nat} {cnf : CNF n} {avail : List (AC0Sequent n)}
    (φ : AC02Formula n) {Γ Δ : List (AC02Formula n)}
    (h₁ : AC0Derives cnf d avail w ⟨Γ, φ :: Δ⟩ k₁)
    (h₂ : AC0Derives cnf d avail w ⟨φ :: Γ, Δ⟩ k₂)
    (hd : (⟨Γ, Δ⟩ : AC0Sequent n).depth ≤ d)
    (hw : (⟨Γ, Δ⟩ : AC0Sequent n).size ≤ w) :
    AC0Derives cnf d avail w ⟨Γ, Δ⟩ (k₁ + k₂ + 1) := by
  exact AC0DerivesL.chain (AC0DerivesL.append h₁ h₂)
    (AC0Derives.cut_of_avail φ Γ Δ List.mem_cons_self
      (List.mem_cons_of_mem _ List.mem_cons_self) hd hw)

private theorem ac0_negL {n d w k : Nat} {cnf : CNF n} {avail : List (AC0Sequent n)}
    (φ : AC02Formula n) {Γ Δ : List (AC02Formula n)}
    (h : AC0Derives cnf d avail w ⟨Γ, φ :: Δ⟩ k)
    (hd : (⟨.neg φ :: Γ, Δ⟩ : AC0Sequent n).depth ≤ d)
    (hw : (⟨.neg φ :: Γ, Δ⟩ : AC0Sequent n).size ≤ w) :
    AC0Derives cnf d avail w ⟨.neg φ :: Γ, Δ⟩ (k + 1) :=
  AC0DerivesL.chain h (AC0Derives.negL_of_avail φ Γ Δ List.mem_cons_self hd hw)

private theorem ac0_negR {n d w k : Nat} {cnf : CNF n} {avail : List (AC0Sequent n)}
    (φ : AC02Formula n) {Γ Δ : List (AC02Formula n)}
    (h : AC0Derives cnf d avail w ⟨φ :: Γ, Δ⟩ k)
    (hd : (⟨Γ, .neg φ :: Δ⟩ : AC0Sequent n).depth ≤ d)
    (hw : (⟨Γ, .neg φ :: Δ⟩ : AC0Sequent n).size ≤ w) :
    AC0Derives cnf d avail w ⟨Γ, .neg φ :: Δ⟩ (k + 1) :=
  AC0DerivesL.chain h (AC0Derives.negR_of_avail φ Γ Δ List.mem_cons_self hd hw)

private theorem ac0_andL_mem {n d w k : Nat} {cnf : CNF n} {avail : List (AC0Sequent n)}
    {f : AC02Formula n} {fs Γ Δ : List (AC02Formula n)}
    (hf : f ∈ fs) (hnx : ∀ g ∈ fs, g.hasNoXor = true)
    (h : AC0Derives cnf d avail w ⟨f :: Γ, Δ⟩ k)
    (hd : (⟨.andList fs :: Γ, Δ⟩ : AC0Sequent n).depth ≤ d)
    (hw : (⟨.andList fs :: Γ, Δ⟩ : AC0Sequent n).size ≤ w) :
    AC0Derives cnf d avail w ⟨.andList fs :: Γ, Δ⟩ (k + 1) := by
  obtain ⟨idx, hidx, hget⟩ := List.mem_iff_getElem.mp hf
  have hgetD : fs.getD idx (.const false) = f := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hidx, Option.getD_some, hget]
  have h' : AC0Derives cnf d avail w ⟨fs.getD idx (.const false) :: Γ, Δ⟩ k := hgetD.symm ▸ h
  exact AC0DerivesL.chain h'
    (AC0Derives.andL_of_avail idx fs Γ Δ hidx hnx List.mem_cons_self hd hw)

private theorem ac0_orR_mem {n d w k : Nat} {cnf : CNF n} {avail : List (AC0Sequent n)}
    {f : AC02Formula n} {fs Γ Δ : List (AC02Formula n)}
    (hf : f ∈ fs) (hnx : ∀ g ∈ fs, g.hasNoXor = true)
    (h : AC0Derives cnf d avail w ⟨Γ, f :: Δ⟩ k)
    (hd : (⟨Γ, .orList fs :: Δ⟩ : AC0Sequent n).depth ≤ d)
    (hw : (⟨Γ, .orList fs :: Δ⟩ : AC0Sequent n).size ≤ w) :
    AC0Derives cnf d avail w ⟨Γ, .orList fs :: Δ⟩ (k + 1) := by
  obtain ⟨idx, hidx, hget⟩ := List.mem_iff_getElem.mp hf
  have hgetD : fs.getD idx (.const false) = f := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hidx, Option.getD_some, hget]
  have h' : AC0Derives cnf d avail w ⟨Γ, fs.getD idx (.const false) :: Δ⟩ k := hgetD.symm ▸ h
  exact AC0DerivesL.chain h'
    (AC0Derives.orR_of_avail idx fs Γ Δ hidx hnx List.mem_cons_self hd hw)

private theorem ac0_andR_list {n d w k_s : Nat} {cnf : CNF n} {avail : List (AC0Sequent n)}
    (fs Γ Δ : List (AC02Formula n))
    (hnxL : ∀ φ ∈ Γ, φ.hasNoXor = true) (hnxR : ∀ ψ ∈ Δ, ψ.hasNoXor = true)
    (hprems : ∀ f ∈ fs, AC0Derives cnf d avail w ⟨Γ, f :: Δ⟩ k_s)
    (hd : (⟨Γ, .andList fs :: Δ⟩ : AC0Sequent n).depth ≤ d)
    (hw : (⟨Γ, .andList fs :: Δ⟩ : AC0Sequent n).size ≤ w) :
    AC0Derives cnf d avail w ⟨Γ, .andList fs :: Δ⟩ (fs.length * k_s + 1) := by
  have hall := AC0DerivesL.map fs (fun f => (⟨Γ, f :: Δ⟩ : AC0Sequent n)) k_s hprems
  refine AC0DerivesL.chain hall (AC0Derives.andR_of_avail fs Γ Δ hnxL hnxR ?_ hd hw)
  intro f hf
  exact List.mem_append_left _ (List.mem_map_of_mem hf)

private theorem ac0_orL_list {n d w k_s : Nat} {cnf : CNF n} {avail : List (AC0Sequent n)}
    (fs Γ Δ : List (AC02Formula n))
    (hnxL : ∀ φ ∈ Γ, φ.hasNoXor = true) (hnxR : ∀ ψ ∈ Δ, ψ.hasNoXor = true)
    (hprems : ∀ f ∈ fs, AC0Derives cnf d avail w ⟨f :: Γ, Δ⟩ k_s)
    (hd : (⟨.orList fs :: Γ, Δ⟩ : AC0Sequent n).depth ≤ d)
    (hw : (⟨.orList fs :: Γ, Δ⟩ : AC0Sequent n).size ≤ w) :
    AC0Derives cnf d avail w ⟨.orList fs :: Γ, Δ⟩ (fs.length * k_s + 1) := by
  have hall := AC0DerivesL.map fs (fun f => (⟨f :: Γ, Δ⟩ : AC0Sequent n)) k_s hprems
  refine AC0DerivesL.chain hall (AC0Derives.orL_of_avail fs Γ Δ hnxL hnxR ?_ hd hw)
  intro f hf
  exact List.mem_append_left _ (List.mem_map_of_mem hf)

/-! ### Stage 3: Functional Weak Pigeonhole (`funcPhpCNF`) → `weakPhpCNF` via `firstHole` -/

/-- Pigeon-uniqueness clause `¬p_{u, h₁} ∨ ¬p_{u, h₂}` forbidding pigeon `u` from occupying two
distinct holes `h₁ < h₂`. -/
def funcPhpUniqClause (N M : Nat) (u : Fin N) (h₁ h₂ : Fin M) : Clause (N * M) :=
  [⟨weakPhpVar N M u h₁, false⟩, ⟨weakPhpVar N M u h₂, false⟩]

/-- Functional weak pigeonhole CNF `funcPhpCNF N M`: `weakPhpCNF N M` augmented with
pigeon-uniqueness clauses `funcPhpUniqClause N M u h₁ h₂` for all `h₁ < h₂`. -/
def funcPhpCNF (N M : Nat) : CNF (N * M) :=
  weakPhpCNF N M ++
    (List.finRange N).flatMap fun u =>
      (List.finRange M).flatMap fun h₁ =>
        ((List.finRange M).filter fun h₂ => decide (h₁.val < h₂.val)).map fun h₂ =>
          funcPhpUniqClause N M u h₁ h₂

private theorem lexBlock_weakPhpVar {N M : Nat} (u : Fin N) (h : Fin M) :
    lexBlock (weakPhpVar N M u h) = u ∧ lexSlot (weakPhpVar N M u h) = h :=
  ⟨lexBlock_lexPack u h, lexSlot_lexPack u h⟩

private theorem clauseToAC02_props {n : Nat} (c : Clause n) :
    (clauseToAC02 c).hasNoXor = true ∧
    (clauseToAC02 c).depth ≤ 1 ∧
    (clauseToAC02 c).size ≤ 2 * c.length + 1 := by
  dsimp only [clauseToAC02]
  have hall : ∀ f ∈ c.map litToAC02,
      f.hasNoXor = true ∧ f.depth = 0 ∧ f.size ≤ 2 := by
    intro f hf
    obtain ⟨l, _, rfl⟩ := List.mem_map.mp hf
    cases l with
    | mk v s =>
        cases s
        · exact ⟨rfl, rfl, Nat.le_refl 2⟩
        · exact ⟨rfl, rfl, Nat.le_succ 1⟩
  refine ⟨(hasNoXor_orList_iff _).mpr fun f hf => (hall f hf).1, ?_, ?_⟩
  · dsimp only [AC02Formula.depth]
    have hm := (maxDepth_le_iff_loc _ 0).mpr fun f hf => Nat.le_of_eq (hall f hf).2.1
    omega
  · dsimp only [AC02Formula.size]
    have hs := sumSize_le_length_mul_loc _ 2 fun f hf => (hall f hf).2.2
    rw [List.length_map] at hs; omega

private def negBelowLits (N M : Nat) (u : Fin N) (k : Nat) : List (AC02Formula (N * M)) :=
  ((List.finRange M).filter fun h' => decide (h'.val < k)).map fun h' =>
    .neg (.var (weakPhpVar N M u h'))

/-- Depth-`1` first-hole formula `p_{u, h} ∧ ⋀_{h' < h} ¬p_{u, h'}` selecting the least hole
occupied by pigeon `u`. -/
def firstHole (N M : Nat) (u : Fin N) (h : Fin M) : AC02Formula (N * M) :=
  .andList (.var (weakPhpVar N M u h) :: negBelowLits N M u h.val)

private def firstHoleSubst (N M : Nat) (q : Fin (N * M)) : AC02Formula (N * M) :=
  firstHole N M (lexBlock q) (lexSlot q)

private theorem firstHoleSubst_weakPhpVar {N M : Nat} (u : Fin N) (h : Fin M) :
    firstHoleSubst N M (weakPhpVar N M u h) = firstHole N M u h := by
  dsimp only [firstHoleSubst]
  obtain ⟨hb, hs⟩ := lexBlock_weakPhpVar u h
  rw [hb, hs]

private theorem negBelowLits_props {N M : Nat} (u : Fin N) (k : Nat) :
    (∀ f ∈ negBelowLits N M u k, f.hasNoXor = true ∧ f.depth = 0 ∧ f.size = 2) ∧
    (negBelowLits N M u k).length ≤ M ∧
    AC02Formula.size.sumSize (negBelowLits N M u k) ≤ 2 * M := by
  have hall : ∀ f ∈ negBelowLits N M u k, f.hasNoXor = true ∧ f.depth = 0 ∧ f.size = 2 := by
    intro f hf
    obtain ⟨h', _, rfl⟩ := List.mem_map.mp hf
    exact ⟨rfl, rfl, rfl⟩
  have hlen : (negBelowLits N M u k).length ≤ M := by
    dsimp only [negBelowLits]
    rw [List.length_map]
    exact Nat.le_trans (List.length_filter_le _ _) (by rw [List.length_finRange])
  have hsz := sumSize_le_length_mul_loc (negBelowLits N M u k) 2 fun f hf =>
    Nat.le_of_eq (hall f hf).2.2
  exact ⟨hall, hlen, by omega⟩

private theorem firstHole_props {N M : Nat} (u : Fin N) (h : Fin M) :
    (firstHole N M u h).hasNoXor = true ∧
    (firstHole N M u h).depth = 1 ∧
    (firstHole N M u h).size ≤ 2 * M + 2 := by
  obtain ⟨hall, _, hsz⟩ := negBelowLits_props (M := M) u h.val
  refine ⟨?_, ?_, ?_⟩
  · rw [firstHole, hasNoXor_andList_iff]
    intro f hf
    rcases List.mem_cons.mp hf with rfl | hr
    · rfl
    · exact (hall f hr).1
  · dsimp only [firstHole, AC02Formula.depth, AC02Formula.depth.maxDepth]
    have h0 : AC02Formula.depth.maxDepth (negBelowLits N M u h.val) = 0 :=
      Nat.eq_zero_of_le_zero ((maxDepth_le_iff_loc _ 0).mpr fun f hf =>
        Nat.le_of_eq (hall f hf).2.1)
    rw [h0]; rfl
  · dsimp only [firstHole, AC02Formula.size, AC02Formula.size.sumSize]
    omega

private def totTarget (N M : Nat) (u : Fin N) : AC02Formula (N * M) :=
  .orList ((List.finRange M).map (firstHole N M u))

private theorem totTarget_props {N M : Nat} (u : Fin N) :
    (totTarget N M u).hasNoXor = true ∧
    (totTarget N M u).depth ≤ 2 ∧
    (totTarget N M u).size ≤ M * (2 * M + 2) + 1 := by
  refine ⟨?_, ?_, ?_⟩
  · rw [totTarget, hasNoXor_orList_iff]
    intro f hf; obtain ⟨h, _, rfl⟩ := List.mem_map.mp hf; exact (firstHole_props u h).1
  · dsimp only [totTarget, AC02Formula.depth]
    have hm : AC02Formula.depth.maxDepth ((List.finRange M).map (firstHole N M u)) ≤ 1 :=
      (maxDepth_le_iff_loc _ 1).mpr fun f hf => by
        obtain ⟨h, _, rfl⟩ := List.mem_map.mp hf; exact Nat.le_of_eq (firstHole_props u h).2.1
    omega
  · dsimp only [totTarget, AC02Formula.size]
    have h := sumSize_le_length_mul_loc ((List.finRange M).map (firstHole N M u)) (2 * M + 2)
      fun f hf => by obtain ⟨h, _, rfl⟩ := List.mem_map.mp hf; exact (firstHole_props u h).2.2
    rw [List.length_map, List.length_finRange] at h
    omega

private theorem weakPhpTot_mem {N M : Nat} (u : Fin N) :
    weakPhpTotalityClause N M u ∈ weakPhpCNF N M :=
  List.mem_append_left _ (List.mem_map.mpr ⟨u, List.mem_finRange u, rfl⟩)

private theorem weakPhpInj_mem {N M : Nat} {u₁ u₂ : Fin N} (hlt : u₁.val < u₂.val) (h : Fin M) :
    weakPhpInjectivityClause N M u₁ u₂ h ∈ weakPhpCNF N M := by
  refine List.mem_append_right _ (List.mem_flatMap.mpr ⟨u₁, List.mem_finRange u₁, ?_⟩)
  refine List.mem_flatMap.mpr ⟨u₂, List.mem_filter.mpr ⟨List.mem_finRange u₂, decide_eq_true hlt⟩, ?_⟩
  exact List.mem_map.mpr ⟨h, List.mem_finRange h, rfl⟩

private theorem funcPhpUniq_mem {N M : Nat} (u : Fin N) {h₁ h₂ : Fin M} (hlt : h₁.val < h₂.val) :
    funcPhpUniqClause N M u h₁ h₂ ∈ funcPhpCNF N M := by
  refine List.mem_append_right _ (List.mem_flatMap.mpr ⟨u, List.mem_finRange u, ?_⟩)
  refine List.mem_flatMap.mpr ⟨h₁, List.mem_finRange h₁, ?_⟩
  exact List.mem_map.mpr ⟨h₂, List.mem_filter.mpr ⟨List.mem_finRange h₂, decide_eq_true hlt⟩, rfl⟩

private theorem stage3_peel_avail {N M w : Nat} (u : Fin N) (O : AC02Formula (N * M))
    (hOnx : O.hasNoXor = true) (hOd : O.depth ≤ 2)
    (hw : O.size + 2 * M + 12 ≤ w)
    (P : AC02Formula (N * M)) (hPnx : P.hasNoXor = true) (hPd : P.depth = 0) (hPsz : P.size ≤ 2)
    (avail : List (AC0Sequent (N * M))) :
    ∀ (hs : List (Fin M)) {k₀ : Nat},
      hs.length ≤ M →
      (∀ h' ∈ hs, (⟨[.var (weakPhpVar N M u h')], [O]⟩ : AC0Sequent (N * M)) ∈ avail) →
      AC0Derives (weakPhpCNF N M) 2 avail w
        ⟨P :: hs.map (fun h' => .neg (.var (weakPhpVar N M u h'))), [O]⟩ k₀ →
      AC0Derives (weakPhpCNF N M) 2 avail w ⟨[P], [O]⟩ (k₀ + 4 * hs.length)
  | [], _, _, _, hbase => by simpa using hbase
  | h' :: hs', k₀, hlen, hall, hbase => by
      have hlen' : hs'.length < M := by simp only [List.length_cons] at hlen; omega
      let tailNeg := hs'.map fun x => (AC02Formula.neg (.var (weakPhpVar N M u x)) : AC02Formula (N * M))
      have htail_nx : ∀ f ∈ tailNeg, f.hasNoXor = true := by
        intro f hf; obtain ⟨_, _, rfl⟩ := List.mem_map.mp hf; rfl
      have htail_d : ∀ f ∈ tailNeg, f.depth ≤ 2 := by
        intro f hf; obtain ⟨_, _, rfl⟩ := List.mem_map.mp hf; exact Nat.zero_le 2
      have htail_sz : AC02Formula.size.sumSize tailNeg ≤ 2 * M := by
        have h := sumSize_le_length_mul_loc tailNeg 2 fun f hf => by
          obtain ⟨_, _, rfl⟩ := List.mem_map.mp hf; exact Nat.le_refl 2
        rw [List.length_map] at h; omega
      have hh'_drv : AC0Derives (weakPhpCNF N M) 2 avail w
          ⟨[.var (weakPhpVar N M u h')], [O]⟩ 0 :=
        AC0DerivesL.of_avail fun S hS => by
          rw [List.mem_singleton.mp hS]; exact hall h' List.mem_cons_self
      have hnr := ac0_negR (.var (weakPhpVar N M u h')) hh'_drv
        (ac0_seq_depth_le nofun fun ψ hψ => by
          rcases List.mem_cons.mp hψ with rfl | hr
          · exact Nat.zero_le 2
          · rw [List.mem_singleton.mp hr]; exact hOd)
        (by dsimp only [AC0Sequent.size, AC02Formula.size.sumSize, AC02Formula.size]; omega)
      have hnr_wk := ac0_struct (Γ' := P :: tailNeg)
        (Δ' := [.neg (.var (weakPhpVar N M u h')), O]) hnr nofun (fun ψ hψ => hψ)
        (fun φ hφ => by
          rcases List.mem_cons.mp hφ with rfl | hr
          · exact hPnx
          · exact htail_nx φ hr)
        (fun ψ hψ => by
          rcases List.mem_cons.mp hψ with rfl | hr
          · rfl
          · rw [List.mem_singleton.mp hr]; exact hOnx)
        (ac0_seq_depth_le
          (fun φ hφ => by
            rcases List.mem_cons.mp hφ with rfl | hr
            · omega
            · exact htail_d φ hr)
          (fun ψ hψ => by
            rcases List.mem_cons.mp hψ with rfl | hr
            · exact Nat.zero_le 2
            · rw [List.mem_singleton.mp hr]; exact hOd))
        (by dsimp only [AC0Sequent.size, AC02Formula.size.sumSize, AC02Formula.size]; omega)
      have hbase_sw := ac0_struct
        (Γ' := .neg (.var (weakPhpVar N M u h')) :: P :: tailNeg) (Δ' := [O]) hbase
        (fun φ hφ => by
          rcases List.mem_cons.mp hφ with rfl | h1
          · exact List.mem_cons_of_mem _ List.mem_cons_self
          · rcases List.mem_cons.mp h1 with rfl | h2
            · exact List.mem_cons_self
            · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ h2))
        (fun ψ hψ => hψ)
        (fun φ hφ => by
          rcases List.mem_cons.mp hφ with rfl | h1
          · rfl
          · rcases List.mem_cons.mp h1 with rfl | h2
            · exact hPnx
            · exact htail_nx φ h2)
        (fun ψ hψ => by rw [List.mem_singleton.mp hψ]; exact hOnx)
        (ac0_seq_depth_le
          (fun φ hφ => by
            rcases List.mem_cons.mp hφ with rfl | h1
            · exact Nat.zero_le 2
            · rcases List.mem_cons.mp h1 with rfl | h2
              · omega
              · exact htail_d φ h2)
          (fun ψ hψ => by rw [List.mem_singleton.mp hψ]; exact hOd))
        (by dsimp only [AC0Sequent.size, AC02Formula.size.sumSize, AC02Formula.size]; omega)
      have hcut := ac0_cut (.neg (.var (weakPhpVar N M u h'))) hnr_wk hbase_sw
        (ac0_seq_depth_le
          (fun φ hφ => by
            rcases List.mem_cons.mp hφ with rfl | hr
            · omega
            · exact htail_d φ hr)
          (fun ψ hψ => by rw [List.mem_singleton.mp hψ]; exact hOd))
        (by dsimp only [AC0Sequent.size, AC02Formula.size.sumSize]; omega)
      have ih := stage3_peel_avail u O hOnx hOd hw P hPnx hPd hPsz avail hs' (by omega)
        (fun x hx => hall x (List.mem_cons_of_mem h' hx)) hcut
      simp only [List.length_cons, Nat.mul_add, Nat.mul_one]
      exact ih.steps_le (by omega)

private def finPrefix (M : Nat) : Nat → List (Fin M)
  | 0 => []
  | m + 1 => finPrefix M m ++ (if hm : m < M then [⟨m, hm⟩] else [])

private theorem mem_finPrefix {M : Nat} :
    ∀ (m : Nat) (h : Fin M), h.val < m → h ∈ finPrefix M m
  | 0, _, hlt => absurd hlt (Nat.not_lt_zero _)
  | m + 1, h, hlt => by
      dsimp only [finPrefix]
      rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hlt) with hlt' | heq
      · exact List.mem_append_left _ (mem_finPrefix m h hlt')
      · refine List.mem_append_right _ ?_
        have hltM : m < M := heq ▸ h.isLt
        simp only [hltM, ↓reduceDIte, List.mem_singleton]
        exact Fin.ext heq

private theorem stage3_le_w4 (M : Nat) : 16 * M + 16 ≤ 4 * (M + 2) * (M + 2) := by
  rw [Nat.mul_add 4 M 2, Nat.add_mul, Nat.mul_add, Nat.mul_add]; omega

private theorem stage3_m2_le_w4 (M : Nat) :
    M * (2 * M + 2) + 2 * M + 16 ≤ 4 * (M + 2) * (M + 2) := by
  rw [Nat.mul_add, Nat.mul_left_comm M 2 M, Nat.mul_add 4 M 2, Nat.add_mul, Nat.mul_add,
    Nat.mul_add, Nat.mul_assoc 4 M M]
  omega

private theorem stage3_le_6w4 (M : Nat) : M * (6 * M + 6) + 4 ≤ 6 * (M + 2) * (M + 2) := by
  rw [Nat.mul_add, Nat.mul_left_comm M 6 M, Nat.mul_add 6 M 2, Nat.add_mul, Nat.mul_add,
    Nat.mul_add, Nat.mul_assoc 6 M M]
  omega

private theorem stage3_one_var {N M w : Nat} (u : Fin N) (h : Fin M)
    (hw : 4 * (M + 2) * (M + 2) ≤ w)
    (avail : List (AC0Sequent (N * M)))
    (hav : ∀ h' : Fin M, h'.val < h.val →
      (⟨[.var (weakPhpVar N M u h')], [totTarget N M u]⟩ : AC0Sequent (N * M)) ∈ avail) :
    AC0Derives (weakPhpCNF N M) 2 avail w
      ⟨[.var (weakPhpVar N M u h)], [totTarget N M u]⟩ (6 * M + 6) := by
  obtain ⟨hOnx, hOd, hOsz⟩ := totTarget_props (M := M) u
  obtain ⟨hFnx, hFd, hFsz⟩ := firstHole_props u h
  obtain ⟨hnb_all, hnb_len, hnb_sz⟩ := negBelowLits_props (M := M) u h.val
  let conjs := (AC02Formula.var (weakPhpVar N M u h) : AC02Formula (N * M)) ::
    negBelowLits N M u h.val
  have hconjs_nx : ∀ f ∈ conjs, f.hasNoXor = true := by
    intro f hf; rcases List.mem_cons.mp hf with rfl | hr
    · rfl
    · exact (hnb_all f hr).1
  have hconjs_d : ∀ f ∈ conjs, f.depth ≤ 2 := by
    intro f hf; rcases List.mem_cons.mp hf with rfl | hr
    · exact Nat.zero_le 2
    · exact Nat.le_trans (Nat.le_of_eq (hnb_all f hr).2.1) (Nat.zero_le 2)
  have hconjs_sz : AC02Formula.size.sumSize conjs ≤ 2 * M + 2 := by
    dsimp only [conjs, AC02Formula.size.sumSize, AC02Formula.size]; omega
  have hM2 := Nat.le_trans (stage3_m2_le_w4 M) hw
  have hw8 : 16 * M + 16 ≤ w := Nat.le_trans (stage3_le_w4 M) hw
  have handc : AC0Derives (weakPhpCNF N M) 2 avail w ⟨conjs, [firstHole N M u h]⟩
      (conjs.length * 2 + 1) := by
    refine ac0_andR_list (k_s := 2) conjs conjs [] hconjs_nx nofun (fun f hf => ?_)
      (ac0_seq_depth_le hconjs_d fun ψ hψ => by
        rw [List.mem_singleton.mp hψ]; exact Nat.le_trans (Nat.le_of_eq hFd) (by decide))
      (by
        change AC0Sequent.size ⟨conjs, [firstHole N M u h]⟩ ≤ w
        dsimp only [AC0Sequent.size, AC02Formula.size.sumSize]; omega)
    have hax : AC0Derives (weakPhpCNF N M) 2 avail w ⟨[f], [f]⟩ 1 :=
      AC0Derives.ax f (hconjs_nx f hf) (ac0_seq_depth_le
        (fun φ hφ => by rw [List.mem_singleton.mp hφ]; exact hconjs_d f hf)
        (fun ψ hψ => by rw [List.mem_singleton.mp hψ]; exact hconjs_d f hf))
        (by
          have hfsz : f.size ≤ 2 := by
            rcases List.mem_cons.mp hf with rfl | hr
            · exact Nat.le_succ 1
            · exact Nat.le_of_eq (hnb_all f hr).2.2
          dsimp only [AC0Sequent.size, AC02Formula.size.sumSize]; omega)
    exact ac0_struct (Γ' := conjs) (Δ' := [f]) hax (fun φ hφ => by rw [List.mem_singleton.mp hφ]; exact hf)
      (fun ψ hψ => hψ) hconjs_nx (fun ψ hψ => by rw [List.mem_singleton.mp hψ]; exact hconjs_nx f hf)
      (ac0_seq_depth_le hconjs_d fun ψ hψ => by rw [List.mem_singleton.mp hψ]; exact hconjs_d f hf)
      (by
        have hfsz : f.size ≤ 2 := by
          rcases List.mem_cons.mp hf with rfl | hr
          · exact Nat.le_succ 1
          · exact Nat.le_of_eq (hnb_all f hr).2.2
        dsimp only [AC0Sequent.size, AC02Formula.size.sumSize]; omega)
  have hor := ac0_orR_mem (f := firstHole N M u h)
    (fs := (List.finRange M).map (firstHole N M u))
    (List.mem_map_of_mem (List.mem_finRange h))
    (fun g hg => by obtain ⟨x, _, rfl⟩ := List.mem_map.mp hg; exact (firstHole_props u x).1)
    handc
    (ac0_seq_depth_le hconjs_d fun ψ hψ => by rw [List.mem_singleton.mp hψ]; exact hOd)
    (by
      change AC0Sequent.size ⟨conjs, [totTarget N M u]⟩ ≤ w
      dsimp only [AC0Sequent.size, AC02Formula.size.sumSize]; omega)
  let hs := (List.finRange M).filter fun h' => decide (h'.val < h.val)
  have hhs_len : hs.length ≤ M :=
    Nat.le_trans (List.length_filter_le _ _) (by rw [List.length_finRange])
  have hpeel := stage3_peel_avail u (totTarget N M u) hOnx hOd (by omega)
    (.var (weakPhpVar N M u h)) rfl rfl (Nat.le_succ 1) avail hs hhs_len
    (fun h' hh' => hav h' (of_decide_eq_true (List.mem_filter.mp hh').2))
    hor
  have hconjs_len : conjs.length ≤ M + 1 := by
    dsimp only [conjs, List.length_cons]; omega
  exact hpeel.steps_le (by omega)

private theorem stage3_prefix_derives {N M w : Nat} (u : Fin N)
    (hw : 4 * (M + 2) * (M + 2) ≤ w) :
    ∀ m : Nat,
      AC0DerivesL (weakPhpCNF N M) 2 [] w
        ((finPrefix M m).map fun h =>
          (⟨[.var (weakPhpVar N M u h)], [totTarget N M u]⟩ : AC0Sequent (N * M)))
        (m * (6 * M + 6))
  | 0 => by simpa [finPrefix] using (AC0DerivesL.nil (cnf := weakPhpCNF N M) (d := 2) (avail := []) (w := w))
  | m + 1 => by
      have ih := stage3_prefix_derives u hw m
      dsimp only [finPrefix]
      rw [List.map_append]
      by_cases hm : m < M
      · simp only [hm, ↓reduceDIte, List.map_singleton]
        have hone : AC0Derives (weakPhpCNF N M) 2
            (((finPrefix M m).map fun h =>
              (⟨[.var (weakPhpVar N M u h)], [totTarget N M u]⟩ : AC0Sequent (N * M))) ++ [])
            w ⟨[.var (weakPhpVar N M u ⟨m, hm⟩)], [totTarget N M u]⟩ (6 * M + 6) :=
          stage3_one_var u ⟨m, hm⟩ hw _ fun h' hh' =>
            List.mem_append_left _ (List.mem_map_of_mem (mem_finPrefix m h' hh'))
        exact (AC0DerivesL.chain_keep ih hone).steps_le (Nat.le_of_eq (Nat.succ_mul m (6 * M + 6)).symm)
      · simp only [hm, ↓reduceDIte, List.map_nil, List.append_nil]
        exact ih.steps_le (Nat.mul_le_mul_right _ (Nat.le_succ m))

private theorem stage3_tot_clause {N M : Nat} (u : Fin N) :
    let w := 4 * (M + 2) * (M + 2)
    AC0Derives (weakPhpCNF N M) 2 [] w
      ⟨[], [substAC02 (firstHoleSubst N M) (clauseToAC02 (weakPhpTotalityClause N M u))]⟩
      (M * (6 * M + 6) + 4) := by
  intro w
  have hsub : substAC02 (firstHoleSubst N M) (clauseToAC02 (weakPhpTotalityClause N M u)) =
      totTarget N M u := by
    rw [substAC02_clauseToAC02]
    dsimp only [weakPhpTotalityClause, totTarget]
    simp only [List.map_map]
    congr 1; apply List.map_congr_left; intro h _
    exact firstHoleSubst_weakPhpVar u h
  rw [hsub]
  obtain ⟨hOnx, hOd, hOsz⟩ := totTarget_props (M := M) u
  have hM2 : M * (2 * M + 2) + 2 * M + 16 ≤ w := stage3_m2_le_w4 M
  have hpref := stage3_prefix_derives u (Nat.le_refl w) M
  let totForm := clauseToAC02 (weakPhpTotalityClause N M u)
  have htot_eq : totForm = .orList ((List.finRange M).map fun h => .var (weakPhpVar N M u h)) := by
    dsimp only [totForm, clauseToAC02, weakPhpTotalityClause]
    simp only [List.map_map]; rfl
  have htot_nx : totForm.hasNoXor = true := by
    rw [htot_eq, hasNoXor_orList_iff]
    intro f hf; obtain ⟨_, _, rfl⟩ := List.mem_map.mp hf; rfl
  have htot_d : totForm.depth ≤ 2 := by
    rw [htot_eq]; dsimp only [AC02Formula.depth]
    have hm : AC02Formula.depth.maxDepth
        ((List.finRange M).map fun h => (AC02Formula.var (weakPhpVar N M u h) : AC02Formula (N * M))) ≤ 0 :=
      (maxDepth_le_iff_loc _ 0).mpr fun f hf => by
        obtain ⟨_, _, rfl⟩ := List.mem_map.mp hf; exact Nat.le_refl 0
    omega
  have htot_sz : totForm.size ≤ M + 1 := by
    rw [htot_eq]; dsimp only [AC02Formula.size]
    have h := sumSize_le_length_mul_loc
      ((List.finRange M).map fun h => (AC02Formula.var (weakPhpVar N M u h) : AC02Formula (N * M))) 1
      fun f hf => by obtain ⟨_, _, rfl⟩ := List.mem_map.mp hf; exact Nat.le_refl 1
    rw [List.length_map, List.length_finRange] at h; omega
  let avail₀ : List (AC0Sequent (N * M)) :=
    ((finPrefix M M).map fun h =>
      (⟨[.var (weakPhpVar N M u h)], [totTarget N M u]⟩ : AC0Sequent (N * M))) ++ []
  have horL : AC0Derives (weakPhpCNF N M) 2 avail₀ w ⟨[totForm], [totTarget N M u]⟩ 1 := by
    rw [htot_eq]
    have h0 := ac0_orL_list (cnf := weakPhpCNF N M) (d := 2) (w := w) (avail := avail₀)
      ((List.finRange M).map fun h => (AC02Formula.var (weakPhpVar N M u h) : AC02Formula (N * M)))
      [] [totTarget N M u] nofun (fun ψ hψ => by rw [List.mem_singleton.mp hψ]; exact hOnx)
      (fun f hf => by
        obtain ⟨h, _, rfl⟩ := List.mem_map.mp hf
        exact AC0DerivesL.of_avail (avail := avail₀) fun S hS => by
          rw [List.mem_singleton.mp hS]
          exact List.mem_append_left _ (List.mem_map_of_mem (mem_finPrefix M h h.isLt)))
      (ac0_seq_depth_le (fun φ hφ => by rw [List.mem_singleton.mp hφ, ← htot_eq]; exact htot_d)
        (fun ψ hψ => by rw [List.mem_singleton.mp hψ]; exact hOd))
      (by
        rw [← htot_eq]
        dsimp only [AC0Sequent.size, AC02Formula.size.sumSize]; omega)
    simpa only [Nat.mul_zero, Nat.zero_add] using h0
  have hhyp : AC0Derives (weakPhpCNF N M) 2 avail₀ w ⟨[], [totForm]⟩ 1 :=
    AC0Derives.hyp (weakPhpTotalityClause N M u) (weakPhpTot_mem u)
      (ac0_seq_depth_le nofun fun ψ hψ => by rw [List.mem_singleton.mp hψ]; exact htot_d)
      (by
        change AC0Sequent.size ⟨[], [totForm]⟩ ≤ w
        dsimp only [AC0Sequent.size, AC02Formula.size.sumSize]; omega)
  have hhyp_wk := ac0_struct (Γ' := []) (Δ' := [totForm, totTarget N M u]) hhyp nofun
    (fun ψ hψ => by rw [List.mem_singleton.mp hψ]; exact List.mem_cons_self)
    nofun (fun ψ hψ => by
      rcases List.mem_cons.mp hψ with rfl | hr
      · exact htot_nx
      · rw [List.mem_singleton.mp hr]; exact hOnx)
    (ac0_seq_depth_le nofun fun ψ hψ => by
      rcases List.mem_cons.mp hψ with rfl | hr
      · exact htot_d
      · rw [List.mem_singleton.mp hr]; exact hOd)
    (by dsimp only [AC0Sequent.size, AC02Formula.size.sumSize]; omega)
  exact (AC0DerivesL.chain hpref (ac0_cut totForm hhyp_wk horL
    (ac0_seq_depth_le nofun fun ψ hψ => by rw [List.mem_singleton.mp hψ]; exact hOd)
    (by dsimp only [AC0Sequent.size, AC02Formula.size.sumSize]; omega))).steps_le (by omega)

private theorem stage3_neg_var_imp {N M w : Nat} (u : Fin N) (h : Fin M)
    (fs : List (AC02Formula (N * M)))
    (hmem : .neg (firstHole N M u h) ∈ fs)
    (hfs_nx : ∀ g ∈ fs, g.hasNoXor = true)
    (hfs_d : (AC02Formula.orList fs).depth ≤ 2)
    (hw : (AC02Formula.orList fs).size + 2 * M + 10 ≤ w) :
    AC0Derives (weakPhpCNF N M) 2 [] w
      ⟨[.neg (.var (weakPhpVar N M u h))], [.orList fs]⟩ 6 := by
  obtain ⟨hFnx, hFd, hFsz⟩ := firstHole_props u h
  obtain ⟨hnb_all, _, _⟩ := negBelowLits_props (M := M) u h.val
  let p := (AC02Formula.var (weakPhpVar N M u h) : AC02Formula (N * M))
  have h1 : AC0Derives (weakPhpCNF N M) 2 [] w ⟨[p], [p]⟩ 1 :=
    AC0Derives.ax p rfl (ac0_seq_depth_le
      (fun φ hφ => by rw [List.mem_singleton.mp hφ]; exact Nat.zero_le 2)
      (fun ψ hψ => by rw [List.mem_singleton.mp hψ]; exact Nat.zero_le 2))
      (by dsimp only [AC0Sequent.size, AC02Formula.size.sumSize, p, AC02Formula.size]; omega)
  have h2 := ac0_andL_mem (f := p)
    (fs := p :: negBelowLits N M u h.val) List.mem_cons_self
    (fun g hg => by
      rcases List.mem_cons.mp hg with rfl | hr
      · rfl
      · exact (hnb_all g hr).1)
    h1
    (ac0_seq_depth_le
      (fun φ hφ => by rw [List.mem_singleton.mp hφ]; exact Nat.le_trans (Nat.le_of_eq hFd) (by decide))
      (fun ψ hψ => by rw [List.mem_singleton.mp hψ]; exact Nat.zero_le 2))
    (by
      change AC0Sequent.size ⟨[firstHole N M u h], [p]⟩ ≤ w
      dsimp only [AC0Sequent.size, AC02Formula.size.sumSize, p, AC02Formula.size]; omega)
  have h3 := ac0_negL p h2
    (ac0_seq_depth_le
      (fun φ hφ => by
        rcases List.mem_cons.mp hφ with rfl | hr
        · exact Nat.zero_le 2
        · rw [List.mem_singleton.mp hr]; exact Nat.le_trans (Nat.le_of_eq hFd) (by decide))
      nofun)
    (by
      change AC0Sequent.size ⟨[.neg p, firstHole N M u h], []⟩ ≤ w
      dsimp only [AC0Sequent.size, AC02Formula.size.sumSize, p, AC02Formula.size]; omega)
  have h4 := ac0_struct (Γ' := [firstHole N M u h, .neg p]) (Δ' := []) h3
    (fun φ hφ => by
      rcases List.mem_cons.mp hφ with rfl | hr
      · exact List.mem_cons_of_mem _ List.mem_cons_self
      · rw [List.mem_singleton.mp hr]; exact List.mem_cons_self)
    nofun
    (fun φ hφ => by
      rcases List.mem_cons.mp hφ with rfl | hr
      · exact hFnx
      · rw [List.mem_singleton.mp hr]; rfl)
    nofun
    (ac0_seq_depth_le
      (fun φ hφ => by
        rcases List.mem_cons.mp hφ with rfl | hr
        · exact Nat.le_trans (Nat.le_of_eq hFd) (by decide)
        · rw [List.mem_singleton.mp hr]; exact Nat.zero_le 2)
      nofun)
    (by dsimp only [AC0Sequent.size, AC02Formula.size.sumSize, p, AC02Formula.size]; omega)
  have h5 := ac0_negR (firstHole N M u h) h4
    (ac0_seq_depth_le
      (fun φ hφ => by rw [List.mem_singleton.mp hφ]; exact Nat.zero_le 2)
      (fun ψ hψ => by rw [List.mem_singleton.mp hψ]; exact Nat.le_trans (Nat.le_of_eq hFd) (by decide)))
    (by dsimp only [AC0Sequent.size, AC02Formula.size.sumSize, p, AC02Formula.size]; omega)
  exact ac0_orR_mem hmem hfs_nx h5
    (ac0_seq_depth_le
      (fun φ hφ => by rw [List.mem_singleton.mp hφ]; exact Nat.zero_le 2)
      (fun ψ hψ => by rw [List.mem_singleton.mp hψ]; exact hfs_d))
    (by
      change ((AC02Formula.neg p).size + 0) + ((AC02Formula.orList fs).size + 0) + 1 ≤ w
      have hp_sz : (AC02Formula.neg p).size = 2 := rfl
      omega)

private theorem stage3_inj_clause {N M : Nat} {u₁ u₂ : Fin N} (hlt : u₁.val < u₂.val) (h : Fin M) :
    let w := 4 * (M + 2) * (M + 2)
    AC0Derives (weakPhpCNF N M) 2 [] w
      ⟨[], [substAC02 (firstHoleSubst N M) (clauseToAC02 (weakPhpInjectivityClause N M u₁ u₂ h))]⟩
      16 := by
  intro w
  let fs : List (AC02Formula (N * M)) := [.neg (firstHole N M u₁ h), .neg (firstHole N M u₂ h)]
  have hsub : substAC02 (firstHoleSubst N M)
      (clauseToAC02 (weakPhpInjectivityClause N M u₁ u₂ h)) = .orList fs := by
    rw [substAC02_clauseToAC02]
    dsimp only [weakPhpInjectivityClause, List.map, fs]
    rw [firstHoleSubst_weakPhpVar, firstHoleSubst_weakPhpVar]; rfl
  rw [hsub]
  obtain ⟨hF1nx, hF1d, hF1sz⟩ := firstHole_props u₁ h
  obtain ⟨hF2nx, hF2d, hF2sz⟩ := firstHole_props u₂ h
  have hfs_nx : ∀ g ∈ fs, g.hasNoXor = true := by
    intro g hg; rcases List.mem_cons.mp hg with rfl | hr
    · exact hF1nx
    · rw [List.mem_singleton.mp hr]; exact hF2nx
  have hOd : (AC02Formula.orList fs).depth ≤ 2 := by
    dsimp only [fs, AC02Formula.depth, AC02Formula.depth.maxDepth]
    rw [hF1d, hF2d]; decide
  have hOsz : (AC02Formula.orList fs).size ≤ 4 * M + 7 := by
    dsimp only [fs, AC02Formula.size, AC02Formula.size.sumSize]; omega
  have hM1 : 1 ≤ M := Nat.lt_of_le_of_lt (Nat.zero_le _) h.isLt
  have hw8 : 16 * M + 16 ≤ w := stage3_le_w4 M
  have hw_ok : (AC02Formula.orList fs).size + 2 * M + 10 ≤ w := by omega
  have hd1 := stage3_neg_var_imp u₁ h fs List.mem_cons_self hfs_nx hOd hw_ok
  have hd2 := stage3_neg_var_imp u₂ h fs (List.mem_cons_of_mem _ List.mem_cons_self) hfs_nx hOd hw_ok
  let cInj := weakPhpInjectivityClause N M u₁ u₂ h
  let rawFs : List (AC02Formula (N * M)) :=
    [.neg (.var (weakPhpVar N M u₁ h)), .neg (.var (weakPhpVar N M u₂ h))]
  have hraw_eq : clauseToAC02 cInj = .orList rawFs := rfl
  have horL := ac0_orL_list rawFs [] [.orList fs] nofun
    (fun ψ hψ => by rw [List.mem_singleton.mp hψ, hasNoXor_orList_iff]; exact hfs_nx)
    (fun f hf => by
      rcases List.mem_cons.mp hf with rfl | hr
      · exact hd1
      · rw [List.mem_singleton.mp hr]; exact hd2)
    (ac0_seq_depth_le
      (fun φ hφ => by
        rw [List.mem_singleton.mp hφ]
        dsimp only [rawFs, AC02Formula.depth, AC02Formula.depth.maxDepth, AC02Formula.depth]; omega)
      (fun ψ hψ => by rw [List.mem_singleton.mp hψ]; exact hOd))
    (by dsimp only [AC0Sequent.size, AC02Formula.size.sumSize, rawFs, fs, AC02Formula.size]; omega)
  have hhyp : AC0Derives (weakPhpCNF N M) 2 [] w ⟨[], [clauseToAC02 cInj, .orList fs]⟩ 2 := by
    have h0 : AC0Derives (weakPhpCNF N M) 2 [] w ⟨[], [clauseToAC02 cInj]⟩ 1 :=
      AC0Derives.hyp cInj (weakPhpInj_mem hlt h)
        (ac0_seq_depth_le nofun fun ψ hψ => by
          rw [List.mem_singleton.mp hψ, hraw_eq]
          dsimp only [rawFs, AC02Formula.depth, AC02Formula.depth.maxDepth, AC02Formula.depth]; omega)
        (by
          dsimp only [AC0Sequent.size, AC02Formula.size.sumSize]
          rw [hraw_eq]; dsimp only [rawFs, AC02Formula.size, AC02Formula.size.sumSize]; omega)
    exact ac0_struct (Γ' := []) (Δ' := [clauseToAC02 cInj, .orList fs]) h0 nofun
      (fun ψ hψ => by rw [List.mem_singleton.mp hψ]; exact List.mem_cons_self) nofun
      (fun ψ hψ => by
        rcases List.mem_cons.mp hψ with rfl | hr
        · rw [hraw_eq]; rfl
        · rw [List.mem_singleton.mp hr, hasNoXor_orList_iff]; exact hfs_nx)
      (ac0_seq_depth_le nofun fun ψ hψ => by
        rcases List.mem_cons.mp hψ with rfl | hr
        · rw [hraw_eq]
          dsimp only [rawFs, AC02Formula.depth, AC02Formula.depth.maxDepth, AC02Formula.depth]; omega
        · rw [List.mem_singleton.mp hr]; exact hOd)
      (by
        dsimp only [AC0Sequent.size, AC02Formula.size.sumSize]
        rw [hraw_eq]; dsimp only [rawFs, fs, AC02Formula.size, AC02Formula.size.sumSize]; omega)
  exact (ac0_cut (clauseToAC02 cInj) hhyp horL
    (ac0_seq_depth_le nofun fun ψ hψ => by rw [List.mem_singleton.mp hψ]; exact hOd)
    (by dsimp only [AC0Sequent.size, AC02Formula.size.sumSize]; omega)).steps_le
    (by dsimp only [rawFs, List.length]; omega)

private theorem stage3_uniq_clause {N M : Nat} (u : Fin N) {h₁ h₂ : Fin M} (hlt : h₁.val < h₂.val) :
    let w := 4 * (M + 2) * (M + 2)
    AC0Derives (weakPhpCNF N M) 2 [] w
      ⟨[], [substAC02 (firstHoleSubst N M) (clauseToAC02 (funcPhpUniqClause N M u h₁ h₂))]⟩
      10 := by
  intro w
  let F₁ := firstHole N M u h₁
  let F₂ := firstHole N M u h₂
  let fs : List (AC02Formula (N * M)) := [.neg F₁, .neg F₂]
  have hsub : substAC02 (firstHoleSubst N M)
      (clauseToAC02 (funcPhpUniqClause N M u h₁ h₂)) = .orList fs := by
    rw [substAC02_clauseToAC02]
    dsimp only [funcPhpUniqClause, List.map, fs, F₁, F₂]
    rw [firstHoleSubst_weakPhpVar, firstHoleSubst_weakPhpVar]; rfl
  rw [hsub]
  obtain ⟨hF1nx, hF1d, hF1sz⟩ := firstHole_props u h₁
  obtain ⟨hF2nx, hF2d, hF2sz⟩ := firstHole_props u h₂
  obtain ⟨hnb1_all, _, _⟩ := negBelowLits_props (M := M) u h₁.val
  obtain ⟨hnb2_all, _, _⟩ := negBelowLits_props (M := M) u h₂.val
  have hfs_nx : ∀ g ∈ fs, g.hasNoXor = true := by
    intro g hg; rcases List.mem_cons.mp hg with rfl | hr
    · exact hF1nx
    · rw [List.mem_singleton.mp hr]; exact hF2nx
  have hOnx : (AC02Formula.orList fs).hasNoXor = true := (hasNoXor_orList_iff fs).mpr hfs_nx
  have hOd : (AC02Formula.orList fs).depth ≤ 2 := by
    dsimp only [fs, AC02Formula.depth, AC02Formula.depth.maxDepth]
    rw [hF1d, hF2d]; decide
  have hOsz : (AC02Formula.orList fs).size ≤ 4 * M + 7 := by
    dsimp only [fs, F₁, F₂, AC02Formula.size, AC02Formula.size.sumSize]; omega
  have hF1sz' : F₁.size ≤ 2 * M + 2 := hF1sz
  have hF2sz' : F₂.size ≤ 2 * M + 2 := hF2sz
  have hM1 : 1 ≤ M := Nat.lt_of_le_of_lt (Nat.zero_le _) h₁.isLt
  have hw8 : 16 * M + 16 ≤ w := stage3_le_w4 M
  let p₁ := (AC02Formula.var (weakPhpVar N M u h₁) : AC02Formula (N * M))
  have hneg_in_F2 : .neg p₁ ∈
      (AC02Formula.var (weakPhpVar N M u h₂) : AC02Formula (N * M)) :: negBelowLits N M u h₂.val :=
    List.mem_cons_of_mem _ (List.mem_map.mpr ⟨h₁,
      List.mem_filter.mpr ⟨List.mem_finRange h₁, decide_eq_true hlt⟩, rfl⟩)
  have s1 : AC0Derives (weakPhpCNF N M) 2 [] w ⟨[p₁], [p₁]⟩ 1 :=
    AC0Derives.ax p₁ rfl (ac0_seq_depth_le
      (fun φ hφ => by rw [List.mem_singleton.mp hφ]; exact Nat.zero_le 2)
      (fun ψ hψ => by rw [List.mem_singleton.mp hψ]; exact Nat.zero_le 2))
      (by dsimp only [AC0Sequent.size, AC02Formula.size.sumSize, p₁, AC02Formula.size]; omega)
  have s2 := ac0_andL_mem (f := p₁)
    (fs := p₁ :: negBelowLits N M u h₁.val) List.mem_cons_self
    (fun g hg => by
      rcases List.mem_cons.mp hg with rfl | hr
      · rfl
      · exact (hnb1_all g hr).1)
    s1
    (ac0_seq_depth_le
      (fun φ hφ => by rw [List.mem_singleton.mp hφ]; exact Nat.le_trans (Nat.le_of_eq hF1d) (by decide))
      (fun ψ hψ => by rw [List.mem_singleton.mp hψ]; exact Nat.zero_le 2))
    (by
      change AC0Sequent.size ⟨[F₁], [p₁]⟩ ≤ w
      dsimp only [AC0Sequent.size, AC02Formula.size.sumSize, p₁, AC02Formula.size]; omega)
  have s3 := ac0_negL p₁ s2
    (ac0_seq_depth_le
      (fun φ hφ => by
        rcases List.mem_cons.mp hφ with rfl | hr
        · exact Nat.zero_le 2
        · rw [List.mem_singleton.mp hr]; exact Nat.le_trans (Nat.le_of_eq hF1d) (by decide))
      nofun)
    (by dsimp only [AC0Sequent.size, AC02Formula.size.sumSize, p₁, AC02Formula.size]; omega)
  have s4 := ac0_andL_mem hneg_in_F2
    (fun g hg => by
      rcases List.mem_cons.mp hg with rfl | hr
      · rfl
      · exact (hnb2_all g hr).1)
    s3
    (ac0_seq_depth_le
      (fun φ hφ => by
        rcases List.mem_cons.mp hφ with rfl | hr
        · exact Nat.le_trans (Nat.le_of_eq hF2d) (by decide)
        · rw [List.mem_singleton.mp hr]; exact Nat.le_trans (Nat.le_of_eq hF1d) (by decide))
      nofun)
    (by
      change AC0Sequent.size ⟨[F₂, F₁], []⟩ ≤ w
      dsimp only [AC0Sequent.size, AC02Formula.size.sumSize]; omega)
  have s5 := ac0_struct (Γ' := [F₁, F₂]) (Δ' := []) s4
    (fun φ hφ => by
      rcases List.mem_cons.mp hφ with rfl | hr
      · exact List.mem_cons_of_mem _ List.mem_cons_self
      · rw [List.mem_singleton.mp hr]; exact List.mem_cons_self)
    nofun
    (fun φ hφ => by
      rcases List.mem_cons.mp hφ with rfl | hr
      · exact hF1nx
      · rw [List.mem_singleton.mp hr]; exact hF2nx)
    nofun
    (ac0_seq_depth_le
      (fun φ hφ => by
        rcases List.mem_cons.mp hφ with rfl | hr
        · exact Nat.le_trans (Nat.le_of_eq hF1d) (by decide)
        · rw [List.mem_singleton.mp hr]; exact Nat.le_trans (Nat.le_of_eq hF2d) (by decide))
      nofun)
    (by dsimp only [AC0Sequent.size, AC02Formula.size.sumSize]; omega)
  have s6 := ac0_negR F₁ s5
    (ac0_seq_depth_le
      (fun φ hφ => by rw [List.mem_singleton.mp hφ]; exact Nat.le_trans (Nat.le_of_eq hF2d) (by decide))
      (fun ψ hψ => by rw [List.mem_singleton.mp hψ]; exact Nat.le_trans (Nat.le_of_eq hF1d) (by decide)))
    (by dsimp only [AC0Sequent.size, AC02Formula.size.sumSize, AC02Formula.size]; omega)
  have s7 := ac0_orR_mem (fs := fs) List.mem_cons_self hfs_nx s6
    (ac0_seq_depth_le
      (fun φ hφ => by rw [List.mem_singleton.mp hφ]; exact Nat.le_trans (Nat.le_of_eq hF2d) (by decide))
      (fun ψ hψ => by rw [List.mem_singleton.mp hψ]; exact hOd))
    (by dsimp only [AC0Sequent.size, AC02Formula.size.sumSize]; omega)
  have s8 := ac0_negR F₂ s7
    (ac0_seq_depth_le nofun fun ψ hψ => by
      rcases List.mem_cons.mp hψ with rfl | hr
      · exact Nat.le_trans (Nat.le_of_eq hF2d) (by decide)
      · rw [List.mem_singleton.mp hr]; exact hOd)
    (by dsimp only [AC0Sequent.size, AC02Formula.size.sumSize, fs, AC02Formula.size]; omega)
  have s9 := ac0_orR_mem (fs := fs) (List.mem_cons_of_mem _ List.mem_cons_self) hfs_nx s8
    (ac0_seq_depth_le nofun fun ψ hψ => by
      rcases List.mem_cons.mp hψ with rfl | hr
      · exact hOd
      · rw [List.mem_singleton.mp hr]; exact hOd)
    (by dsimp only [AC0Sequent.size, AC02Formula.size.sumSize]; omega)
  exact ac0_struct (Γ' := []) (Δ' := [.orList fs]) s9 nofun
    (fun ψ hψ => by
      rcases List.mem_cons.mp hψ with rfl | hr
      · exact List.mem_cons_self
      · rw [List.mem_singleton.mp hr]; exact List.mem_cons_self)
    nofun (fun ψ hψ => by rw [List.mem_singleton.mp hψ]; exact hOnx)
    (ac0_seq_depth_le nofun fun ψ hψ => by rw [List.mem_singleton.mp hψ]; exact hOd)
    (by dsimp only [AC0Sequent.size, AC02Formula.size.sumSize]; omega)

private theorem funcPhp_to_weakPhp_ac0 {N M d : Nat}
    (π : AC0FregeRefutation (funcPhpCNF N M) d) :
    ∃ π' : AC0FregeRefutation (weakPhpCNF N M) (max (d + 1) 2),
      π'.symbolSize ≤ 28 * (M + 2) ^ 4 * π.symbolSize := by
  let w := 4 * (M + 2) * (M + 2)
  let B := 28 * (M + 2) ^ 4
  have hσ_nx : ∀ q : Fin (N * M), (firstHoleSubst N M q).hasNoXor = true := fun q =>
    (firstHole_props (lexBlock q) (lexSlot q)).1
  have hσ_d : ∀ q : Fin (N * M), (firstHoleSubst N M q).depth ≤ 1 := fun q =>
    Nat.le_of_eq (firstHole_props (lexBlock q) (lexSlot q)).2.1
  have hσ_sz : ∀ q : Fin (N * M), (firstHoleSubst N M q).size ≤ 2 * M + 2 := fun q =>
    (firstHole_props (lexBlock q) (lexSlot q)).2.2
  have hclauses : ∀ c ∈ funcPhpCNF N M,
      ∃ δ : AC0FregeDerivation (weakPhpCNF N M) 2
        ⟨[], [substAC02 (firstHoleSubst N M) (clauseToAC02 c)]⟩, δ.symbolSize ≤ B := by
    intro c hc
    have hdrv : AC0Derives (weakPhpCNF N M) 2 [] w
        ⟨[], [substAC02 (firstHoleSubst N M) (clauseToAC02 c)]⟩ (6 * (M + 2) * (M + 2)) ∧
        (substAC02 (firstHoleSubst N M) (clauseToAC02 c)).hasNoXor = true ∧
        (substAC02 (firstHoleSubst N M) (clauseToAC02 c)).depth ≤ 2 ∧
        (substAC02 (firstHoleSubst N M) (clauseToAC02 c)).size ≤ w := by
      rcases List.mem_append.mp hc with hweak | huniq
      · rcases List.mem_append.mp hweak with htot | hinj
        · obtain ⟨u, _, rfl⟩ := List.mem_map.mp htot
          have hsub : substAC02 (firstHoleSubst N M) (clauseToAC02 (weakPhpTotalityClause N M u)) =
              totTarget N M u := by
            rw [substAC02_clauseToAC02]; dsimp only [weakPhpTotalityClause, totTarget]
            simp only [List.map_map]; congr 1; apply List.map_congr_left; intro h _; exact firstHoleSubst_weakPhpVar u h
          obtain ⟨hnx, hd, hsz⟩ := totTarget_props (M := M) u
          have hw8 : M * (2 * M + 2) + 2 * M + 16 ≤ w := stage3_m2_le_w4 M
          refine ⟨(stage3_tot_clause u).steps_le (stage3_le_6w4 M), ?_, ?_, ?_⟩
          · rw [hsub]; exact hnx
          · rw [hsub]; exact hd
          · rw [hsub]; omega
        · obtain ⟨u₁, _, h1⟩ := List.mem_flatMap.mp hinj
          obtain ⟨u₂, hu₂, h2⟩ := List.mem_flatMap.mp h1
          obtain ⟨h, _, rfl⟩ := List.mem_map.mp h2
          have hlt : u₁.val < u₂.val := of_decide_eq_true (List.mem_filter.mp hu₂).2
          have hsub : substAC02 (firstHoleSubst N M)
              (clauseToAC02 (weakPhpInjectivityClause N M u₁ u₂ h)) =
              .orList [.neg (firstHole N M u₁ h), .neg (firstHole N M u₂ h)] := by
            rw [substAC02_clauseToAC02]; dsimp only [weakPhpInjectivityClause, List.map]
            rw [firstHoleSubst_weakPhpVar, firstHoleSubst_weakPhpVar]; rfl
          obtain ⟨h1nx, h1d, h1sz⟩ := firstHole_props u₁ h
          obtain ⟨h2nx, h2d, h2sz⟩ := firstHole_props u₂ h
          have hM1 : 1 ≤ M := Nat.lt_of_le_of_lt (Nat.zero_le _) h.isLt
          have hw8 : 16 * M + 16 ≤ w := stage3_le_w4 M
          have h16 : 16 ≤ 6 * (M + 2) * (M + 2) :=
            Nat.le_trans (by decide : 16 ≤ 6 * 2 * 2)
              (Nat.mul_le_mul (Nat.mul_le_mul_left 6 (by omega)) (by omega))
          refine ⟨(stage3_inj_clause hlt h).steps_le h16, ?_, ?_, ?_⟩
          · rw [hsub, hasNoXor_orList_iff]
            intro g hg; rcases List.mem_cons.mp hg with rfl | hr
            · exact h1nx
            · rw [List.mem_singleton.mp hr]; exact h2nx
          · rw [hsub]; dsimp only [AC02Formula.depth, AC02Formula.depth.maxDepth]
            rw [h1d, h2d]; decide
          · rw [hsub]; dsimp only [AC02Formula.size, AC02Formula.size.sumSize]; omega
      · obtain ⟨u, _, h1⟩ := List.mem_flatMap.mp huniq
        obtain ⟨h₁, _, h2⟩ := List.mem_flatMap.mp h1
        obtain ⟨h₂, hh₂, rfl⟩ := List.mem_map.mp h2
        have hlt : h₁.val < h₂.val := of_decide_eq_true (List.mem_filter.mp hh₂).2
        have hsub : substAC02 (firstHoleSubst N M)
            (clauseToAC02 (funcPhpUniqClause N M u h₁ h₂)) =
            .orList [.neg (firstHole N M u h₁), .neg (firstHole N M u h₂)] := by
          rw [substAC02_clauseToAC02]; dsimp only [funcPhpUniqClause, List.map]
          rw [firstHoleSubst_weakPhpVar, firstHoleSubst_weakPhpVar]; rfl
        obtain ⟨h1nx, h1d, h1sz⟩ := firstHole_props u h₁
        obtain ⟨h2nx, h2d, h2sz⟩ := firstHole_props u h₂
        have hw8 : 16 * M + 16 ≤ w := stage3_le_w4 M
        have h10 : 10 ≤ 6 * (M + 2) * (M + 2) :=
          Nat.le_trans (by decide : 10 ≤ 6 * 2 * 2)
            (Nat.mul_le_mul (Nat.mul_le_mul_left 6 (by omega)) (by omega))
        refine ⟨(stage3_uniq_clause u hlt).steps_le h10, ?_, ?_, ?_⟩
        · rw [hsub, hasNoXor_orList_iff]
          intro g hg; rcases List.mem_cons.mp hg with rfl | hr
          · exact h1nx
          · rw [List.mem_singleton.mp hr]; exact h2nx
        · rw [hsub]; dsimp only [AC02Formula.depth, AC02Formula.depth.maxDepth]
          rw [h1d, h2d]; decide
        · rw [hsub]; dsimp only [AC02Formula.size, AC02Formula.size.sumSize]; omega
    obtain ⟨δ, hδ⟩ := ac0Derives_toDerivation
      (w := w + 1) (S := ⟨[], [substAC02 (firstHoleSubst N M) (clauseToAC02 c)]⟩) nofun
      (fun ψ hψ => by rw [List.mem_singleton.mp hψ]; exact hdrv.2.1)
      (ac0_seq_depth_le nofun fun ψ hψ => by rw [List.mem_singleton.mp hψ]; exact hdrv.2.2.1)
      (by dsimp only [AC0Sequent.size, AC02Formula.size.sumSize]; have := hdrv.2.2.2; omega)
      (hdrv.1.mono (fun _ h => h) (Nat.le_refl 2) (Nat.le_succ w) (Nat.le_refl _))
    refine ⟨δ, Nat.le_trans hδ ?_⟩
    dsimp only [w, B]
    let X := (M + 2) * (M + 2)
    have hX : 4 ≤ X := Nat.mul_le_mul (by omega : 2 ≤ M + 2) (by omega : 2 ≤ M + 2)
    have hpow : (M + 2) ^ 4 = X * X := by dsimp only [X]; ring
    have hwX : 4 * (M + 2) * (M + 2) = 4 * X := Nat.mul_assoc 4 (M + 2) (M + 2)
    have hkX : 6 * (M + 2) * (M + 2) = 6 * X := Nat.mul_assoc 6 (M + 2) (M + 2)
    rw [hpow, hwX, hkX]
    have h10 : 10 * X + 2 ≤ 4 * (X * X) := by have := Nat.mul_le_mul_right X hX; omega
    have hmul : (6 * X + 1) * (4 * X + 1) + 1 = 24 * (X * X) + 10 * X + 2 := by ring
    rw [hmul]; omega
  obtain ⟨π', hπ'⟩ := ac0Frege_formula_subst (firstHoleSubst N M) hσ_nx hσ_d hσ_sz (by omega)
    hclauses π
  have hmax : max (2 * M + 2) B = B := by
    apply Nat.max_eq_right
    dsimp only [B]
    have hp := Nat.pow_le_pow_right (by omega : 1 ≤ M + 2) (by decide : 1 ≤ 4)
    rw [Nat.pow_one] at hp; omega
  rw [hmax] at hπ'
  exact ⟨π', hπ'⟩

/-! ### Stage 2: Pair-Product Tseitin Extension (`extFuncPhpCNF`) → `funcPhpCNF` -/

private def extNumVars (N M : Nat) : Nat :=
  N * M + ramseyNumVars N * (M * M)

private def extQVar (N M : Nat) (q : Fin (N * M)) : Fin (extNumVars N M) :=
  Fin.castAdd (ramseyNumVars N * (M * M)) q

private def extRVar (N M : Nat) (e : Fin (ramseyNumVars N)) (h₁ h₂ : Fin M) :
    Fin (extNumVars N M) :=
  Fin.natAdd (N * M) (lexPack e (lexPack h₁ h₂))

private def liftClauseToExt (N M : Nat) (c : Clause (N * M)) : Clause (extNumVars N M) :=
  c.map fun l => ⟨extQVar N M l.var, l.sign⟩

private def extTseitin1 (N M : Nat) (e : Fin (ramseyNumVars N)) (h₁ h₂ : Fin M) :
    Clause (extNumVars N M) :=
  [⟨extRVar N M e h₁ h₂, false⟩,
   ⟨extQVar N M (weakPhpVar N M (decodeEdgeVar e).1.1 h₁), true⟩]

private def extTseitin2 (N M : Nat) (e : Fin (ramseyNumVars N)) (h₁ h₂ : Fin M) :
    Clause (extNumVars N M) :=
  [⟨extRVar N M e h₁ h₂, false⟩,
   ⟨extQVar N M (weakPhpVar N M (decodeEdgeVar e).1.2 h₂), true⟩]

private def extTseitin3 (N M : Nat) (e : Fin (ramseyNumVars N)) (h₁ h₂ : Fin M) :
    Clause (extNumVars N M) :=
  [⟨extQVar N M (weakPhpVar N M (decodeEdgeVar e).1.1 h₁), false⟩,
   ⟨extQVar N M (weakPhpVar N M (decodeEdgeVar e).1.2 h₂), false⟩,
   ⟨extRVar N M e h₁ h₂, true⟩]

private def extFuncPhpCNF (N M : Nat) : CNF (extNumVars N M) :=
  (funcPhpCNF N M).map (liftClauseToExt N M) ++
    (List.finRange (ramseyNumVars N)).flatMap fun e =>
      (List.finRange M).flatMap fun h₁ =>
        (List.finRange M).flatMap fun h₂ =>
          [extTseitin1 N M e h₁ h₂, extTseitin2 N M e h₁ h₂, extTseitin3 N M e h₁ h₂]

private def stage2Subst (N M : Nat) (x : Fin (extNumVars N M)) : AC02Formula (N * M) :=
  if hx : x.val < N * M then
    .var ⟨x.val, hx⟩
  else
    let idx : Fin (ramseyNumVars N * (M * M)) :=
      ⟨x.val - N * M, by have := x.isLt; dsimp only [extNumVars] at this; omega⟩
    let e := lexBlock idx
    let pair := lexSlot idx
    let p := (decodeEdgeVar e).1
    .andList [.var (weakPhpVar N M p.1 (lexBlock pair)), .var (weakPhpVar N M p.2 (lexSlot pair))]

private theorem stage2Subst_q {N M : Nat} (q : Fin (N * M)) :
    stage2Subst N M (extQVar N M q) = .var q := by
  dsimp only [stage2Subst, extQVar]
  have hlt : (Fin.castAdd (ramseyNumVars N * (M * M)) q).val < N * M := q.isLt
  simp only [hlt, ↓reduceDIte]; rfl

private theorem stage2Subst_r {N M : Nat} (e : Fin (ramseyNumVars N)) (h₁ h₂ : Fin M) :
    stage2Subst N M (extRVar N M e h₁ h₂) =
      .andList [.var (weakPhpVar N M (decodeEdgeVar e).1.1 h₁),
                .var (weakPhpVar N M (decodeEdgeVar e).1.2 h₂)] := by
  dsimp only [stage2Subst, extRVar]
  have hge : ¬ (Fin.natAdd (N * M) (lexPack e (lexPack h₁ h₂))).val < N * M := by
    change ¬ N * M + (lexPack e (lexPack h₁ h₂)).val < N * M; omega
  simp only [hge, ↓reduceDIte]
  have hidx : (⟨(Fin.natAdd (N * M) (lexPack e (lexPack h₁ h₂))).val - N * M,
      by have := (Fin.natAdd (N * M) (lexPack e (lexPack h₁ h₂))).isLt; omega⟩ :
      Fin (ramseyNumVars N * (M * M))) = lexPack e (lexPack h₁ h₂) := by
    apply Fin.ext; change N * M + (lexPack e (lexPack h₁ h₂)).val - N * M = _
    exact Nat.add_sub_cancel_left _ _
  rw [hidx]
  rw [lexBlock_lexPack, lexSlot_lexPack, lexBlock_lexPack, lexSlot_lexPack]

private theorem stage2Subst_props {N M : Nat} (x : Fin (extNumVars N M)) :
    (stage2Subst N M x).hasNoXor = true ∧
    (stage2Subst N M x).depth ≤ 1 ∧
    (stage2Subst N M x).size ≤ 3 := by
  dsimp only [stage2Subst]
  split_ifs with hx
  · exact ⟨rfl, Nat.zero_le 1, by dsimp only [AC02Formula.size]; omega⟩
  · exact ⟨rfl, Nat.le_refl 1, by
      dsimp only [AC02Formula.size, AC02Formula.size.sumSize]; omega⟩

private theorem stage2_taut12 {n w : Nat} {cnf : CNF n} (hw : 20 ≤ w) (q₁ q₂ : Fin n)
    (first : Bool) :
    let A : AC02Formula n := .andList [.var q₁, .var q₂]
    let target : AC02Formula n := .orList [.neg A, .var (if first then q₁ else q₂)]
    AC0Derives cnf 2 [] w ⟨[], [target]⟩ 6 := by
  intro A target
  let q := if first then q₁ else q₂
  have hmemA : (AC02Formula.var q : AC02Formula n) ∈ [.var q₁, .var q₂] := by
    cases first <;> simp [q]
  have hfs_nx : ∀ g ∈ ([.neg A, .var q] : List (AC02Formula n)), g.hasNoXor = true := by
    intro g hg; rcases List.mem_cons.mp hg with rfl | hr
    · rfl
    · rw [List.mem_singleton.mp hr]; rfl
  have hAd : A.depth ≤ 2 := by
    dsimp only [A, AC02Formula.depth, AC02Formula.depth.maxDepth]; omega
  have htd : target.depth ≤ 2 := by
    dsimp only [target, A, AC02Formula.depth, AC02Formula.depth.maxDepth]; omega
  have htsz : target.size ≤ 6 := by
    dsimp only [target, A, AC02Formula.size, AC02Formula.size.sumSize]; omega
  have s1 : AC0Derives cnf 2 [] w ⟨[.var q], [.var q]⟩ 1 :=
    AC0Derives.ax (.var q) rfl (ac0_seq_depth_le
      (fun φ hφ => by rw [List.mem_singleton.mp hφ]; exact Nat.zero_le 2)
      (fun ψ hψ => by rw [List.mem_singleton.mp hψ]; exact Nat.zero_le 2))
      (by dsimp only [AC0Sequent.size, AC02Formula.size.sumSize, AC02Formula.size]; omega)
  have s2 := ac0_andL_mem hmemA
    (fun g hg => by
      rcases List.mem_cons.mp hg with rfl | hr
      · rfl
      · rw [List.mem_singleton.mp hr]; rfl)
    s1
    (ac0_seq_depth_le
      (fun φ hφ => by rw [List.mem_singleton.mp hφ]; exact hAd)
      (fun ψ hψ => by rw [List.mem_singleton.mp hψ]; exact Nat.zero_le 2))
    (by dsimp only [AC0Sequent.size, AC02Formula.size.sumSize, A, AC02Formula.size]; omega)
  have s3 := ac0_orR_mem (fs := [.neg A, .var q])
    (List.mem_cons_of_mem _ List.mem_cons_self) hfs_nx s2
    (ac0_seq_depth_le
      (fun φ hφ => by rw [List.mem_singleton.mp hφ]; exact hAd)
      (fun ψ hψ => by rw [List.mem_singleton.mp hψ]; exact htd))
    (by dsimp only [AC0Sequent.size, AC02Formula.size.sumSize, A, AC02Formula.size]; omega)
  have s4 := ac0_negR A s3
    (ac0_seq_depth_le nofun fun ψ hψ => by
      rcases List.mem_cons.mp hψ with rfl | hr
      · exact hAd
      · rw [List.mem_singleton.mp hr]; exact htd)
    (by dsimp only [AC0Sequent.size, AC02Formula.size.sumSize, A, AC02Formula.size]; omega)
  have s5 := ac0_orR_mem (fs := [.neg A, .var q]) List.mem_cons_self hfs_nx s4
    (ac0_seq_depth_le nofun fun ψ hψ => by
      rcases List.mem_cons.mp hψ with rfl | hr
      · exact htd
      · rw [List.mem_singleton.mp hr]; exact htd)
    (by dsimp only [AC0Sequent.size, AC02Formula.size.sumSize, target, A, AC02Formula.size]; omega)
  exact ac0_struct (Γ' := []) (Δ' := [target]) s5 nofun
    (fun ψ hψ => by
      rcases List.mem_cons.mp hψ with rfl | hr
      · exact List.mem_cons_self
      · rw [List.mem_singleton.mp hr]; exact List.mem_cons_self)
    nofun (fun ψ hψ => by rw [List.mem_singleton.mp hψ, hasNoXor_orList_iff]; exact hfs_nx)
    (ac0_seq_depth_le nofun fun ψ hψ => by rw [List.mem_singleton.mp hψ]; exact htd)
    (by dsimp only [AC0Sequent.size, AC02Formula.size.sumSize, target, A, AC02Formula.size]; omega)

private theorem stage2_taut3 {n w : Nat} {cnf : CNF n} (hw : 32 ≤ w) (q₁ q₂ : Fin n) :
    let A : AC02Formula n := .andList [.var q₁, .var q₂]
    let target : AC02Formula n := .orList [.neg (.var q₁), .neg (.var q₂), A]
    AC0Derives cnf 2 [] w ⟨[], [target]⟩ 12 := by
  intro A target
  let fs : List (AC02Formula n) := [.neg (.var q₁), .neg (.var q₂), A]
  have hfs_nx : ∀ g ∈ fs, g.hasNoXor = true := by
    intro g hg; rcases List.mem_cons.mp hg with rfl | h1
    · rfl
    · rcases List.mem_cons.mp h1 with rfl | h2
      · rfl
      · rw [List.mem_singleton.mp h2]; rfl
  have hAd : A.depth ≤ 2 := by
    dsimp only [A, AC02Formula.depth, AC02Formula.depth.maxDepth]; omega
  have htd : target.depth ≤ 2 := by
    dsimp only [target, fs, A, AC02Formula.depth, AC02Formula.depth.maxDepth]; omega
  have htsz : target.size ≤ 8 := by
    dsimp only [target, fs, A, AC02Formula.size, AC02Formula.size.sumSize]; omega
  have handR : AC0Derives cnf 2 [] w ⟨[.var q₁, .var q₂], [A]⟩ 5 := by
    refine ac0_andR_list (k_s := 2) ([.var q₁, .var q₂] : List (AC02Formula n))
      ([.var q₁, .var q₂] : List (AC02Formula n)) []
      (fun φ hφ => by
        rcases List.mem_cons.mp hφ with rfl | hr
        · rfl
        · rw [List.mem_singleton.mp hr]; rfl)
      nofun (fun f hf => ?_)
      (ac0_seq_depth_le
        (fun φ hφ => by
          rcases List.mem_cons.mp hφ with rfl | hr
          · exact Nat.zero_le 2
          · rw [List.mem_singleton.mp hr]; exact Nat.zero_le 2)
        (fun ψ hψ => by rw [List.mem_singleton.mp hψ]; exact hAd))
      (by dsimp only [AC0Sequent.size, AC02Formula.size.sumSize, A, AC02Formula.size]; omega)
    have hfsz : f.size = 1 := by
      rcases List.mem_cons.mp hf with rfl | hr
      · rfl
      · rw [List.mem_singleton.mp hr]; rfl
    have hfnx : f.hasNoXor = true := by
      rcases List.mem_cons.mp hf with rfl | hr
      · rfl
      · rw [List.mem_singleton.mp hr]; rfl
    have hfd : f.depth ≤ 2 := by
      rcases List.mem_cons.mp hf with rfl | hr
      · exact Nat.zero_le 2
      · rw [List.mem_singleton.mp hr]; exact Nat.zero_le 2
    have hax : AC0Derives cnf 2 [] w ⟨[f], [f]⟩ 1 :=
      AC0Derives.ax f hfnx (ac0_seq_depth_le
        (fun φ hφ => by rw [List.mem_singleton.mp hφ]; exact hfd)
        (fun ψ hψ => by rw [List.mem_singleton.mp hψ]; exact hfd))
        (by dsimp only [AC0Sequent.size, AC02Formula.size.sumSize]; omega)
    exact ac0_struct hax (fun φ hφ => by rw [List.mem_singleton.mp hφ]; exact hf)
      (fun ψ hψ => hψ)
      (fun φ hφ => by
        rcases List.mem_cons.mp hφ with rfl | hr
        · rfl
        · rw [List.mem_singleton.mp hr]; rfl)
      (fun ψ hψ => by rw [List.mem_singleton.mp hψ]; exact hfnx)
      (ac0_seq_depth_le
        (fun φ hφ => by
          rcases List.mem_cons.mp hφ with rfl | hr
          · exact Nat.zero_le 2
          · rw [List.mem_singleton.mp hr]; exact Nat.zero_le 2)
        (fun ψ hψ => by rw [List.mem_singleton.mp hψ]; exact hfd))
      (by dsimp only [AC0Sequent.size, AC02Formula.size.sumSize, AC02Formula.size]; omega)
  have s1 := ac0_orR_mem (fs := fs)
    (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)) hfs_nx handR
    (ac0_seq_depth_le
      (fun φ hφ => by
        rcases List.mem_cons.mp hφ with rfl | hr
        · exact Nat.zero_le 2
        · rw [List.mem_singleton.mp hr]; exact Nat.zero_le 2)
      (fun ψ hψ => by rw [List.mem_singleton.mp hψ]; exact htd))
    (by dsimp only [AC0Sequent.size, AC02Formula.size.sumSize, fs, A, AC02Formula.size]; omega)
  have s2 := ac0_negR (.var q₁) s1
    (ac0_seq_depth_le
      (fun φ hφ => by rw [List.mem_singleton.mp hφ]; exact Nat.zero_le 2)
      (fun ψ hψ => by
        rcases List.mem_cons.mp hψ with rfl | hr
        · exact Nat.zero_le 2
        · rw [List.mem_singleton.mp hr]; exact htd))
    (by dsimp only [AC0Sequent.size, AC02Formula.size.sumSize, fs, A, AC02Formula.size]; omega)
  have s3 := ac0_orR_mem (fs := fs) List.mem_cons_self hfs_nx s2
    (ac0_seq_depth_le
      (fun φ hφ => by rw [List.mem_singleton.mp hφ]; exact Nat.zero_le 2)
      (fun ψ hψ => by
        rcases List.mem_cons.mp hψ with rfl | hr
        · exact htd
        · rw [List.mem_singleton.mp hr]; exact htd))
    (by dsimp only [AC0Sequent.size, AC02Formula.size.sumSize, fs, A, AC02Formula.size]; omega)
  have s4 := ac0_negR (.var q₂) s3
    (ac0_seq_depth_le nofun fun ψ hψ => by
      rcases List.mem_cons.mp hψ with rfl | h1
      · exact Nat.zero_le 2
      · rcases List.mem_cons.mp h1 with rfl | h2
        · exact htd
        · rw [List.mem_singleton.mp h2]; exact htd)
    (by dsimp only [AC0Sequent.size, AC02Formula.size.sumSize, fs, A, AC02Formula.size]; omega)
  have s5 := ac0_orR_mem (fs := fs) (List.mem_cons_of_mem _ List.mem_cons_self) hfs_nx s4
    (ac0_seq_depth_le nofun fun ψ hψ => by
      rcases List.mem_cons.mp hψ with rfl | h1
      · exact htd
      · rcases List.mem_cons.mp h1 with rfl | h2
        · exact htd
        · rw [List.mem_singleton.mp h2]; exact htd)
    (by dsimp only [AC0Sequent.size, AC02Formula.size.sumSize, fs, A, AC02Formula.size]; omega)
  exact (ac0_struct (Γ' := []) (Δ' := [target]) s5 nofun
    (fun ψ hψ => by
      rcases List.mem_cons.mp hψ with rfl | h1
      · exact List.mem_cons_self
      · rcases List.mem_cons.mp h1 with rfl | h2
        · exact List.mem_cons_self
        · rw [List.mem_singleton.mp h2]; exact List.mem_cons_self)
    nofun (fun ψ hψ => by rw [List.mem_singleton.mp hψ, hasNoXor_orList_iff]; exact hfs_nx)
    (ac0_seq_depth_le nofun fun ψ hψ => by rw [List.mem_singleton.mp hψ]; exact htd)
    (by dsimp only [AC0Sequent.size, AC02Formula.size.sumSize, target, fs, A, AC02Formula.size]; omega)).steps_le
    (by omega)

private theorem extFuncPhp_to_funcPhp_ac0 {N M d : Nat}
    (π : AC0FregeRefutation (extFuncPhpCNF N M) d) :
    ∃ π' : AC0FregeRefutation (funcPhpCNF N M) (max (d + 1) 2),
      π'.symbolSize ≤ 28 * (M + 18) * π.symbolSize := by
  let w := 2 * M + 32
  let B := 28 * (M + 18)
  have hclauses : ∀ c ∈ extFuncPhpCNF N M,
      ∃ δ : AC0FregeDerivation (funcPhpCNF N M) 2
        ⟨[], [substAC02 (stage2Subst N M) (clauseToAC02 c)]⟩, δ.symbolSize ≤ B := by
    intro c hc
    have hdrv : AC0Derives (funcPhpCNF N M) 2 [] w
        ⟨[], [substAC02 (stage2Subst N M) (clauseToAC02 c)]⟩ 12 ∧
        (substAC02 (stage2Subst N M) (clauseToAC02 c)).hasNoXor = true ∧
        (substAC02 (stage2Subst N M) (clauseToAC02 c)).depth ≤ 2 ∧
        (substAC02 (stage2Subst N M) (clauseToAC02 c)).size ≤ w := by
      rcases List.mem_append.mp hc with hlift | htseit
      · obtain ⟨c₀, hc₀, rfl⟩ := List.mem_map.mp hlift
        have hsub : substAC02 (stage2Subst N M) (clauseToAC02 (liftClauseToExt N M c₀)) =
            clauseToAC02 c₀ := by
          rw [substAC02_clauseToAC02]
          dsimp only [liftClauseToExt, clauseToAC02]
          simp only [List.map_map]
          congr 1
          apply List.map_congr_left; intro l _
          dsimp only [Function.comp_apply, litToAC02]
          rw [stage2Subst_q]
        have hc₀_len : c₀.length ≤ max M 2 := by
          rcases List.mem_append.mp hc₀ with hweak | huniq
          · rcases List.mem_append.mp hweak with htot | hinj
            · obtain ⟨u, _, rfl⟩ := List.mem_map.mp htot
              rw [weakPhpTotalityClause, List.length_map, List.length_finRange]
              exact Nat.le_max_left M 2
            · obtain ⟨_, _, h1⟩ := List.mem_flatMap.mp hinj
              obtain ⟨_, _, h2⟩ := List.mem_flatMap.mp h1
              obtain ⟨_, _, rfl⟩ := List.mem_map.mp h2
              exact Nat.le_max_right M 2
          · obtain ⟨_, _, h1⟩ := List.mem_flatMap.mp huniq
            obtain ⟨_, _, h2⟩ := List.mem_flatMap.mp h1
            obtain ⟨_, _, rfl⟩ := List.mem_map.mp h2
            exact Nat.le_max_right M 2
        obtain ⟨hnx, hd, hsz⟩ := clauseToAC02_props c₀
        rw [hsub]
        refine ⟨(AC0Derives.hyp c₀ hc₀
          (ac0_seq_depth_le nofun fun ψ hψ => by
            rw [List.mem_singleton.mp hψ]; exact Nat.le_trans hd (by decide))
          (by dsimp only [AC0Sequent.size, AC02Formula.size.sumSize, w]; omega)).steps_le (by omega),
          hnx, Nat.le_trans hd (by decide), by dsimp only [w]; omega⟩
      · obtain ⟨e, _, h1⟩ := List.mem_flatMap.mp htseit
        obtain ⟨h₁, _, h2⟩ := List.mem_flatMap.mp h1
        obtain ⟨h₂, _, h3⟩ := List.mem_flatMap.mp h2
        let q₁ := weakPhpVar N M (decodeEdgeVar e).1.1 h₁
        let q₂ := weakPhpVar N M (decodeEdgeVar e).1.2 h₂
        let A : AC02Formula (N * M) := .andList [.var q₁, .var q₂]
        rcases List.mem_cons.mp h3 with rfl | h3'
        · have hsub : substAC02 (stage2Subst N M) (clauseToAC02 (extTseitin1 N M e h₁ h₂)) =
              .orList [.neg A, .var q₁] := by
            rw [substAC02_clauseToAC02]; dsimp only [extTseitin1, List.map]
            rw [stage2Subst_r, stage2Subst_q]; rfl
          rw [hsub]
          refine ⟨(stage2_taut12 (by dsimp only [w]; omega) q₁ q₂ true).steps_le (by omega),
            rfl, by dsimp only [A, AC02Formula.depth, AC02Formula.depth.maxDepth]; omega,
            by dsimp only [A, AC02Formula.size, AC02Formula.size.sumSize, w]; omega⟩
        · rcases List.mem_cons.mp h3' with rfl | h3''
          · have hsub : substAC02 (stage2Subst N M) (clauseToAC02 (extTseitin2 N M e h₁ h₂)) =
                .orList [.neg A, .var q₂] := by
              rw [substAC02_clauseToAC02]; dsimp only [extTseitin2, List.map]
              rw [stage2Subst_r, stage2Subst_q]; rfl
            rw [hsub]
            refine ⟨(stage2_taut12 (by dsimp only [w]; omega) q₁ q₂ false).steps_le (by omega),
              rfl, by dsimp only [A, AC02Formula.depth, AC02Formula.depth.maxDepth]; omega,
              by dsimp only [A, AC02Formula.size, AC02Formula.size.sumSize, w]; omega⟩
          · rcases List.mem_cons.mp h3'' with rfl | hnil
            · have hsub : substAC02 (stage2Subst N M) (clauseToAC02 (extTseitin3 N M e h₁ h₂)) =
                  .orList [.neg (.var q₁), .neg (.var q₂), A] := by
                rw [substAC02_clauseToAC02]; dsimp only [extTseitin3, List.map]
                rw [stage2Subst_q, stage2Subst_q, stage2Subst_r]; rfl
              rw [hsub]
              refine ⟨stage2_taut3 (by dsimp only [w]; omega) q₁ q₂,
                rfl, by dsimp only [A, AC02Formula.depth, AC02Formula.depth.maxDepth]; omega,
                by dsimp only [A, AC02Formula.size, AC02Formula.size.sumSize, w]; omega⟩
            · cases hnil
    obtain ⟨δ, hδ⟩ := ac0Derives_toDerivation
      (w := w + 1) (S := ⟨[], [substAC02 (stage2Subst N M) (clauseToAC02 c)]⟩) nofun
      (fun ψ hψ => by rw [List.mem_singleton.mp hψ]; exact hdrv.2.1)
      (ac0_seq_depth_le nofun fun ψ hψ => by rw [List.mem_singleton.mp hψ]; exact hdrv.2.2.1)
      (by dsimp only [AC0Sequent.size, AC02Formula.size.sumSize]; have := hdrv.2.2.2; omega)
      (hdrv.1.mono (fun _ h => h) (Nat.le_refl 2) (Nat.le_succ w) (Nat.le_refl _))
    refine ⟨δ, Nat.le_trans hδ ?_⟩
    dsimp only [w, B]; omega
  obtain ⟨π', hπ'⟩ := ac0Frege_formula_subst (stage2Subst N M)
    (fun x => (stage2Subst_props x).1)
    (fun x => (stage2Subst_props x).2.1)
    (fun x => (stage2Subst_props x).2.2)
    (by omega) hclauses π
  have hmax : max 3 B = B := Nat.max_eq_right (by dsimp only [B]; omega)
  rw [hmax] at hπ'
  exact ⟨π', hπ'⟩

/-! ## Section 2: Pudlák's Edge-Gadget Pullback (`ramseyCNF` → `extFuncPhpCNF` → `weakPhpCNF`) -/

/-- Ordered hole pairs `(h₁, h₂) ∈ Fin M × Fin M` joined by an edge in `H` (`graphEdge H h₁ h₂ = true`). -/
def pudlakPairs {M : Nat} (H : Assignment (ramseyNumVars M)) : List (Fin M × Fin M) :=
  (List.finRange M).flatMap fun h₁ =>
    ((List.finRange M).filter fun h₂ => graphEdge H h₁ h₂).map fun h₂ => (h₁, h₂)

private theorem mem_pudlakPairs {M : Nat} (H : Assignment (ramseyNumVars M)) (h₁ h₂ : Fin M) :
    (h₁, h₂) ∈ pudlakPairs H ↔ graphEdge H h₁ h₂ = true := by
  simp [pudlakPairs, List.mem_finRange]

private theorem length_pudlakPairs_le {M : Nat} (H : Assignment (ramseyNumVars M)) :
    (pudlakPairs H).length ≤ M * M := by
  have hfm : ∀ xs : List (Fin M),
      (xs.flatMap fun h₁ =>
        ((List.finRange M).filter fun h₂ => graphEdge H h₁ h₂).map fun h₂ => (h₁, h₂)).length ≤
      xs.length * M := by
    intro xs; induction xs with
    | nil => simp
    | cons x xs' ih =>
        simp only [List.flatMap_cons, List.length_append, List.length_cons, List.length_map,
          Nat.add_mul, Nat.one_mul]
        have hx : ((List.finRange M).filter fun h₂ => graphEdge H x h₂).length ≤ M :=
          Nat.le_trans (List.length_filter_le _ _) (by rw [List.length_finRange])
        omega
  have h := hfm (List.finRange M)
  rwa [List.length_finRange] at h

private def pudlakSubst (N M : Nat) (H : Assignment (ramseyNumVars M))
    (e : Fin (ramseyNumVars N)) : AC02Formula (extNumVars N M) :=
  .orList ((pudlakPairs H).map fun p => .var (extRVar N M e p.1 p.2))

private theorem pudlakSubst_props {N M : Nat} (H : Assignment (ramseyNumVars M))
    (e : Fin (ramseyNumVars N)) :
    (pudlakSubst N M H e).hasNoXor = true ∧
    (pudlakSubst N M H e).depth = 1 ∧
    (pudlakSubst N M H e).size ≤ M * M + 1 := by
  refine ⟨?_, ?_, ?_⟩
  · rw [pudlakSubst, hasNoXor_orList_iff]
    intro f hf; obtain ⟨_, _, rfl⟩ := List.mem_map.mp hf; rfl
  · dsimp only [pudlakSubst, AC02Formula.depth]
    have hm : AC02Formula.depth.maxDepth
        ((pudlakPairs H).map fun p =>
          (AC02Formula.var (extRVar N M e p.1 p.2) : AC02Formula (extNumVars N M))) = 0 :=
      Nat.eq_zero_of_le_zero ((maxDepth_le_iff_loc _ 0).mpr fun f hf => by
        obtain ⟨_, _, rfl⟩ := List.mem_map.mp hf; exact Nat.le_refl 0)
    rw [hm]
  · dsimp only [pudlakSubst, AC02Formula.size]
    have hs := sumSize_le_length_mul_loc
      ((pudlakPairs H).map fun p =>
        (AC02Formula.var (extRVar N M e p.1 p.2) : AC02Formula (extNumVars N M))) 1
      fun f hf => by obtain ⟨_, _, rfl⟩ := List.mem_map.mp hf; exact Nat.le_refl 1
    rw [List.length_map] at hs
    have hl := length_pudlakPairs_le H
    omega

private theorem extTot_mem {N M : Nat} (u : Fin N) :
    liftClauseToExt N M (weakPhpTotalityClause N M u) ∈ extFuncPhpCNF N M :=
  List.mem_append_left _ (List.mem_map_of_mem (List.mem_append_left _ (weakPhpTot_mem u)))

private theorem extInj_mem {N M : Nat} {u₁ u₂ : Fin N} (hlt : u₁.val < u₂.val) (h : Fin M) :
    liftClauseToExt N M (weakPhpInjectivityClause N M u₁ u₂ h) ∈ extFuncPhpCNF N M :=
  List.mem_append_left _ (List.mem_map_of_mem (List.mem_append_left _ (weakPhpInj_mem hlt h)))

private theorem extUniq_mem {N M : Nat} (u : Fin N) {h₁ h₂ : Fin M} (hlt : h₁.val < h₂.val) :
    liftClauseToExt N M (funcPhpUniqClause N M u h₁ h₂) ∈ extFuncPhpCNF N M :=
  List.mem_append_left _ (List.mem_map_of_mem (funcPhpUniq_mem u hlt))

private theorem extTseitin1_mem {N M : Nat} (e : Fin (ramseyNumVars N)) (h₁ h₂ : Fin M) :
    extTseitin1 N M e h₁ h₂ ∈ extFuncPhpCNF N M := by
  refine List.mem_append_right _ (List.mem_flatMap.mpr ⟨e, List.mem_finRange e, ?_⟩)
  refine List.mem_flatMap.mpr ⟨h₁, List.mem_finRange h₁, ?_⟩
  exact List.mem_flatMap.mpr ⟨h₂, List.mem_finRange h₂, List.mem_cons_self⟩

private theorem extTseitin2_mem {N M : Nat} (e : Fin (ramseyNumVars N)) (h₁ h₂ : Fin M) :
    extTseitin2 N M e h₁ h₂ ∈ extFuncPhpCNF N M := by
  refine List.mem_append_right _ (List.mem_flatMap.mpr ⟨e, List.mem_finRange e, ?_⟩)
  refine List.mem_flatMap.mpr ⟨h₁, List.mem_finRange h₁, ?_⟩
  exact List.mem_flatMap.mpr ⟨h₂, List.mem_finRange h₂, List.mem_cons_of_mem _ List.mem_cons_self⟩

private theorem extTseitin3_mem {N M : Nat} (e : Fin (ramseyNumVars N)) (h₁ h₂ : Fin M) :
    extTseitin3 N M e h₁ h₂ ∈ extFuncPhpCNF N M := by
  refine List.mem_append_right _ (List.mem_flatMap.mpr ⟨e, List.mem_finRange e, ?_⟩)
  refine List.mem_flatMap.mpr ⟨h₁, List.mem_finRange h₁, ?_⟩
  exact List.mem_flatMap.mpr ⟨h₂, List.mem_finRange h₂,
    List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)⟩

private theorem ac0_neg_var_of_mem {n w : Nat} {cnf : CNF n} {v : Fin n}
    {Γ Δ : List (AC02Formula n)}
    (hv : .var v ∈ Γ)
    (hnxL : ∀ φ ∈ Γ, φ.hasNoXor = true) (hnxR : ∀ ψ ∈ Δ, ψ.hasNoXor = true)
    (hdpL : ∀ φ ∈ Γ, φ.depth ≤ 2) (hdpR : ∀ ψ ∈ Δ, ψ.depth ≤ 2)
    (hw : (⟨Γ, Δ⟩ : AC0Sequent n).size + 8 ≤ w) :
    AC0Derives cnf 2 [] w ⟨.neg (.var v) :: Γ, Δ⟩ 3 := by
  have s1 : AC0Derives cnf 2 [] w ⟨[.var v], [.var v]⟩ 1 :=
    AC0Derives.ax (.var v) rfl (ac0_seq_depth_le
      (fun φ hφ => by rw [List.mem_singleton.mp hφ]; exact Nat.zero_le 2)
      (fun ψ hψ => by rw [List.mem_singleton.mp hψ]; exact Nat.zero_le 2))
      (by dsimp only [AC0Sequent.size, AC02Formula.size.sumSize, AC02Formula.size] at hw ⊢; omega)
  have s2 := ac0_negL (.var v) s1
    (ac0_seq_depth_le
      (fun φ hφ => by
        rcases List.mem_cons.mp hφ with rfl | hr
        · exact Nat.zero_le 2
        · rw [List.mem_singleton.mp hr]; exact Nat.zero_le 2)
      nofun)
    (by dsimp only [AC0Sequent.size, AC02Formula.size.sumSize, AC02Formula.size] at hw ⊢; omega)
  exact ac0_struct (Γ' := .neg (.var v) :: Γ) (Δ' := Δ) s2
    (fun φ hφ => by
      rcases List.mem_cons.mp hφ with rfl | hr
      · exact List.mem_cons_self
      · rw [List.mem_singleton.mp hr]; exact List.mem_cons_of_mem _ hv)
    nofun
    (fun φ hφ => by
      rcases List.mem_cons.mp hφ with rfl | hr
      · rfl
      · exact hnxL φ hr)
    hnxR
    (ac0_seq_depth_le
      (fun φ hφ => by
        rcases List.mem_cons.mp hφ with rfl | hr
        · exact Nat.zero_le 2
        · exact hdpL φ hr)
      hdpR)
    (by dsimp only [AC0Sequent.size, AC02Formula.size.sumSize, AC02Formula.size] at hw ⊢; omega)

private theorem ac0_refute_neg_pair {n w : Nat} {cnf : CNF n} {v₁ v₂ : Fin n}
    (hc : [⟨v₁, false⟩, ⟨v₂, false⟩] ∈ cnf)
    {Γ Δ : List (AC02Formula n)}
    (hv₁ : .var v₁ ∈ Γ) (hv₂ : .var v₂ ∈ Γ)
    (hnxL : ∀ φ ∈ Γ, φ.hasNoXor = true) (hnxR : ∀ ψ ∈ Δ, ψ.hasNoXor = true)
    (hdpL : ∀ φ ∈ Γ, φ.depth ≤ 2) (hdpR : ∀ ψ ∈ Δ, ψ.depth ≤ 2)
    (hw : (⟨Γ, Δ⟩ : AC0Sequent n).size + 16 ≤ w) :
    AC0Derives cnf 2 [] w ⟨Γ, Δ⟩ 10 := by
  have d1 := ac0_neg_var_of_mem (w := w) (cnf := cnf) hv₁ hnxL hnxR hdpL hdpR (by omega)
  have d2 := ac0_neg_var_of_mem (w := w) (cnf := cnf) hv₂ hnxL hnxR hdpL hdpR (by omega)
  let cPair : Clause n := [⟨v₁, false⟩, ⟨v₂, false⟩]
  let fs : List (AC02Formula n) := [.neg (.var v₁), .neg (.var v₂)]
  have hc_eq : clauseToAC02 cPair = .orList fs := rfl
  have horL := ac0_orL_list (k_s := 3) fs Γ Δ hnxL hnxR
    (fun f hf => by
      rcases List.mem_cons.mp hf with rfl | hr
      · exact d1
      · rw [List.mem_singleton.mp hr]; exact d2)
    (ac0_seq_depth_le
      (fun φ hφ => by
        rcases List.mem_cons.mp hφ with rfl | hr
        · dsimp only [fs, AC02Formula.depth, AC02Formula.depth.maxDepth]; omega
        · exact hdpL φ hr)
      hdpR)
    (by dsimp only [AC0Sequent.size, AC02Formula.size.sumSize, fs, AC02Formula.size] at hw ⊢; omega)
  have hhyp0 : AC0Derives cnf 2 [] w ⟨[], [clauseToAC02 cPair]⟩ 1 :=
    AC0Derives.hyp cPair hc
      (ac0_seq_depth_le nofun fun ψ hψ => by
        rw [List.mem_singleton.mp hψ, hc_eq]
        dsimp only [fs, AC02Formula.depth, AC02Formula.depth.maxDepth]; omega)
      (by
        dsimp only [AC0Sequent.size, AC02Formula.size.sumSize] at hw ⊢
        rw [hc_eq]; dsimp only [fs, AC02Formula.size, AC02Formula.size.sumSize]; omega)
  have hhyp := ac0_struct (Γ' := Γ) (Δ' := clauseToAC02 cPair :: Δ) hhyp0
    nofun (fun ψ hψ => by rw [List.mem_singleton.mp hψ]; exact List.mem_cons_self)
    hnxL (fun ψ hψ => by
      rcases List.mem_cons.mp hψ with rfl | hr
      · rw [hc_eq]; rfl
      · exact hnxR ψ hr)
    (ac0_seq_depth_le hdpL fun ψ hψ => by
      rcases List.mem_cons.mp hψ with rfl | hr
      · rw [hc_eq]; dsimp only [fs, AC02Formula.depth, AC02Formula.depth.maxDepth]; omega
      · exact hdpR ψ hr)
    (by
      dsimp only [AC0Sequent.size, AC02Formula.size.sumSize] at hw ⊢
      rw [hc_eq]; dsimp only [fs, AC02Formula.size, AC02Formula.size.sumSize]; omega)
  exact (ac0_cut (clauseToAC02 cPair) hhyp horL
    (ac0_seq_depth_le hdpL hdpR) (by omega)).steps_le
    (by have hl : fs.length = 2 := rfl; rw [hl])

private theorem ac0_tseitin_elim {n w : Nat} {cnf : CNF n} {r q : Fin n}
    (hc : [⟨r, false⟩, ⟨q, true⟩] ∈ cnf)
    {Γ Δ : List (AC02Formula n)}
    (hr : .var r ∈ Γ)
    (hq : AC0Derives cnf 2 [] w ⟨.var q :: Γ, Δ⟩ 10)
    (hnxL : ∀ φ ∈ Γ, φ.hasNoXor = true) (hnxR : ∀ ψ ∈ Δ, ψ.hasNoXor = true)
    (hdpL : ∀ φ ∈ Γ, φ.depth ≤ 2) (hdpR : ∀ ψ ∈ Δ, ψ.depth ≤ 2)
    (hw : (⟨Γ, Δ⟩ : AC0Sequent n).size + 20 ≤ w) :
    AC0Derives cnf 2 [] w ⟨Γ, Δ⟩ 24 := by
  have dr := (ac0_neg_var_of_mem (w := w) (cnf := cnf) hr hnxL hnxR hdpL hdpR (by omega)).steps_le
    (by omega : 3 ≤ 10)
  let cTs : Clause n := [⟨r, false⟩, ⟨q, true⟩]
  let fs : List (AC02Formula n) := [.neg (.var r), .var q]
  have hc_eq : clauseToAC02 cTs = .orList fs := rfl
  have horL := ac0_orL_list (k_s := 10) fs Γ Δ hnxL hnxR
    (fun f hf => by
      rcases List.mem_cons.mp hf with rfl | hrest
      · exact dr
      · rw [List.mem_singleton.mp hrest]; exact hq)
    (ac0_seq_depth_le
      (fun φ hφ => by
        rcases List.mem_cons.mp hφ with rfl | hrest
        · dsimp only [fs, AC02Formula.depth, AC02Formula.depth.maxDepth]; omega
        · exact hdpL φ hrest)
      hdpR)
    (by dsimp only [AC0Sequent.size, AC02Formula.size.sumSize, fs, AC02Formula.size] at hw ⊢; omega)
  have hhyp0 : AC0Derives cnf 2 [] w ⟨[], [clauseToAC02 cTs]⟩ 1 :=
    AC0Derives.hyp cTs hc
      (ac0_seq_depth_le nofun fun ψ hψ => by
        rw [List.mem_singleton.mp hψ, hc_eq]
        dsimp only [fs, AC02Formula.depth, AC02Formula.depth.maxDepth]; omega)
      (by
        dsimp only [AC0Sequent.size, AC02Formula.size.sumSize] at hw ⊢
        rw [hc_eq]; dsimp only [fs, AC02Formula.size, AC02Formula.size.sumSize]; omega)
  have hhyp := ac0_struct (Γ' := Γ) (Δ' := clauseToAC02 cTs :: Δ) hhyp0
    nofun (fun ψ hψ => by rw [List.mem_singleton.mp hψ]; exact List.mem_cons_self)
    hnxL (fun ψ hψ => by
      rcases List.mem_cons.mp hψ with rfl | hrest
      · rw [hc_eq]; rfl
      · exact hnxR ψ hrest)
    (ac0_seq_depth_le hdpL fun ψ hψ => by
      rcases List.mem_cons.mp hψ with rfl | hrest
      · rw [hc_eq]; dsimp only [fs, AC02Formula.depth, AC02Formula.depth.maxDepth]; omega
      · exact hdpR ψ hrest)
    (by
      dsimp only [AC0Sequent.size, AC02Formula.size.sumSize] at hw ⊢
      rw [hc_eq]; dsimp only [fs, AC02Formula.size, AC02Formula.size.sumSize]; omega)
  exact (ac0_cut (clauseToAC02 cTs) hhyp horL
    (ac0_seq_depth_le hdpL hdpR) (by omega)).steps_le
    (by have hl : fs.length = 2 := rfl; rw [hl])

private theorem ac0_tseitin3_intro {n w : Nat} {cnf : CNF n} {q₁ q₂ r : Fin n}
    (hc : [⟨q₁, false⟩, ⟨q₂, false⟩, ⟨r, true⟩] ∈ cnf)
    {Γ Δ : List (AC02Formula n)}
    (hq₁ : .var q₁ ∈ Γ) (hq₂ : .var q₂ ∈ Γ)
    (hr : AC0Derives cnf 2 [] w ⟨.var r :: Γ, Δ⟩ 4)
    (hnxL : ∀ φ ∈ Γ, φ.hasNoXor = true) (hnxR : ∀ ψ ∈ Δ, ψ.hasNoXor = true)
    (hdpL : ∀ φ ∈ Γ, φ.depth ≤ 2) (hdpR : ∀ ψ ∈ Δ, ψ.depth ≤ 2)
    (hw : (⟨Γ, Δ⟩ : AC0Sequent n).size + 24 ≤ w) :
    AC0Derives cnf 2 [] w ⟨Γ, Δ⟩ 16 := by
  have dq₁ := (ac0_neg_var_of_mem (w := w) (cnf := cnf) hq₁ hnxL hnxR hdpL hdpR (by omega)).steps_le
    (by omega : 3 ≤ 4)
  have dq₂ := (ac0_neg_var_of_mem (w := w) (cnf := cnf) hq₂ hnxL hnxR hdpL hdpR (by omega)).steps_le
    (by omega : 3 ≤ 4)
  let cTs : Clause n := [⟨q₁, false⟩, ⟨q₂, false⟩, ⟨r, true⟩]
  let fs : List (AC02Formula n) := [.neg (.var q₁), .neg (.var q₂), .var r]
  have hc_eq : clauseToAC02 cTs = .orList fs := rfl
  have horL := ac0_orL_list (k_s := 4) fs Γ Δ hnxL hnxR
    (fun f hf => by
      rcases List.mem_cons.mp hf with rfl | h1
      · exact dq₁
      · rcases List.mem_cons.mp h1 with rfl | h2
        · exact dq₂
        · rw [List.mem_singleton.mp h2]; exact hr)
    (ac0_seq_depth_le
      (fun φ hφ => by
        rcases List.mem_cons.mp hφ with rfl | hrest
        · dsimp only [fs, AC02Formula.depth, AC02Formula.depth.maxDepth]; omega
        · exact hdpL φ hrest)
      hdpR)
    (by dsimp only [AC0Sequent.size, AC02Formula.size.sumSize, fs, AC02Formula.size] at hw ⊢; omega)
  have hhyp0 : AC0Derives cnf 2 [] w ⟨[], [clauseToAC02 cTs]⟩ 1 :=
    AC0Derives.hyp cTs hc
      (ac0_seq_depth_le nofun fun ψ hψ => by
        rw [List.mem_singleton.mp hψ, hc_eq]
        dsimp only [fs, AC02Formula.depth, AC02Formula.depth.maxDepth]; omega)
      (by
        dsimp only [AC0Sequent.size, AC02Formula.size.sumSize] at hw ⊢
        rw [hc_eq]; dsimp only [fs, AC02Formula.size, AC02Formula.size.sumSize]; omega)
  have hhyp := ac0_struct (Γ' := Γ) (Δ' := clauseToAC02 cTs :: Δ) hhyp0
    nofun (fun ψ hψ => by rw [List.mem_singleton.mp hψ]; exact List.mem_cons_self)
    hnxL (fun ψ hψ => by
      rcases List.mem_cons.mp hψ with rfl | hrest
      · rw [hc_eq]; rfl
      · exact hnxR ψ hrest)
    (ac0_seq_depth_le hdpL fun ψ hψ => by
      rcases List.mem_cons.mp hψ with rfl | hrest
      · rw [hc_eq]; dsimp only [fs, AC02Formula.depth, AC02Formula.depth.maxDepth]; omega
      · exact hdpR ψ hrest)
    (by
      dsimp only [AC0Sequent.size, AC02Formula.size.sumSize] at hw ⊢
      rw [hc_eq]; dsimp only [fs, AC02Formula.size, AC02Formula.size.sumSize]; omega)
  exact (ac0_cut (clauseToAC02 cTs) hhyp horL
    (ac0_seq_depth_le hdpL hdpR) (by omega)).steps_le
    (by have hl : fs.length = 3 := rfl; rw [hl])

private theorem mem_orderedPairs_of_lt {N : Nat} :
    ∀ {S : List (Fin N)}, S.Pairwise (fun u v => u.val < v.val) →
      ∀ {u v : Fin N}, u ∈ S → v ∈ S → u.val < v.val → (u, v) ∈ orderedPairs S
  | [], _, _, _, hu, _, _ => by cases hu
  | x :: xs, hpw, u, v, hu, hv, hlt => by
      obtain ⟨hx, hxs⟩ := List.pairwise_cons.mp hpw
      dsimp only [orderedPairs]
      rcases List.mem_cons.mp hu with rfl | hu'
      · rcases List.mem_cons.mp hv with rfl | hv'
        · exact absurd hlt (Nat.lt_irrefl _)
        · exact List.mem_append_left _ (List.mem_map.mpr ⟨v, hv', rfl⟩)
      · rcases List.mem_cons.mp hv with rfl | hv'
        · exact absurd (Nat.lt_trans hlt (hx u hu')) (Nat.lt_irrefl _)
        · exact List.mem_append_right _ (mem_orderedPairs_of_lt hxs hu' hv' hlt)

private theorem edgeVar_mem_orderedEdgeVars {N : Nat} {S : List (Fin N)}
    (hpw : S.Pairwise (fun u v => u.val < v.val)) {u v : Fin N}
    (hu : u ∈ S) (hv : v ∈ S) (hlt : u.val < v.val) :
    edgeVar u v hlt ∈ orderedEdgeVars S := by
  dsimp only [orderedEdgeVars]
  refine List.mem_filterMap.mpr ⟨(u, v), mem_orderedPairs_of_lt hpw hu hv hlt, ?_⟩
  simp [hlt]

private theorem nodup_or_exists_dup {α : Type} [DecidableEq α] :
    ∀ xs : List α, xs.Nodup ∨ ∃ (i j : Nat) (hi : i < xs.length) (hj : j < xs.length),
      i < j ∧ xs[i] = xs[j]
  | [] => Or.inl List.nodup_nil
  | x :: xs' => by
      by_cases hx : x ∈ xs'
      · obtain ⟨k, hk, hget⟩ := List.mem_iff_getElem.mp hx
        exact Or.inr ⟨0, k + 1, Nat.succ_pos _, Nat.succ_lt_succ hk, Nat.zero_lt_succ k, hget.symm⟩
      · rcases nodup_or_exists_dup xs' with hnd | ⟨i, j, hi, hj, hij, heq⟩
        · exact Or.inl (List.nodup_cons.mpr ⟨hx, hnd⟩)
        · exact Or.inr ⟨i + 1, j + 1, Nat.succ_lt_succ hi, Nat.succ_lt_succ hj,
            Nat.succ_lt_succ hij, heq⟩

private theorem find_violating_pair {M : Nat} (H : Assignment (ramseyNumVars M))
    (badColor : Bool) {hs : List (Fin M)} (hnd : hs.Nodup)
    (hnot : ¬ IsMonochromaticList H badColor hs) :
    ∃ (i j : Nat) (hi : i < hs.length) (hj : j < hs.length),
      i < j ∧ graphEdge H hs[i] hs[j] = !badColor := by
  let idxPairs : List (Fin hs.length × Fin hs.length) :=
    (List.finRange hs.length).flatMap fun i =>
      ((List.finRange hs.length).filter fun j => decide (i.val < j.val)).map fun j => (i, j)
  cases hf : idxPairs.find? (fun p => decide (graphEdge H hs[p.1.val] hs[p.2.val] = !badColor)) with
  | some p =>
      have hmem := List.mem_of_find?_eq_some hf
      have hp0 : decide (graphEdge H hs[p.1.val] hs[p.2.val] = !badColor) = true :=
        (List.find?_eq_some_iff_append.mp hf).1
      have hpred := of_decide_eq_true hp0
      obtain ⟨i, _, hm1⟩ := List.mem_flatMap.mp hmem
      obtain ⟨j, hjf, rfl⟩ := List.mem_map.mp hm1
      have hij : i.val < j.val := of_decide_eq_true (List.mem_filter.mp hjf).2
      exact ⟨i.val, j.val, i.isLt, j.isLt, hij, hpred⟩
  | none =>
      exfalso
      apply hnot
      refine ⟨hnd, fun u hu v hv hne => ?_⟩
      obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hu
      obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hv
      have hij_ne : i ≠ j := fun heq => hne (by subst heq; rfl)
      have hlt_eq : ∀ {a b : Nat} (ha : a < hs.length) (hb : b < hs.length), a < b →
          graphEdge H hs[a] hs[b] = badColor := by
        intro a b ha hb hab
        have hmem_ab : ((⟨a, ha⟩ : Fin hs.length), (⟨b, hb⟩ : Fin hs.length)) ∈ idxPairs := by
          refine List.mem_flatMap.mpr ⟨⟨a, ha⟩, List.mem_finRange _, ?_⟩
          exact List.mem_map.mpr ⟨⟨b, hb⟩,
            List.mem_filter.mpr ⟨List.mem_finRange _, decide_eq_true hab⟩, rfl⟩
        have hnone := List.find?_eq_none.mp hf _ hmem_ab
        cases hg : graphEdge H hs[a] hs[b] <;> cases badColor <;> simp [hg] at hnone ⊢
      rcases Nat.lt_or_gt_of_ne hij_ne with hij | hji
      · exact hlt_eq hi hj hij
      · rw [graphEdge_symm]; exact hlt_eq hj hi hji

private def holeCtx (N M : Nat) (pairs : List (Fin N × Fin M)) :
    List (AC02Formula (extNumVars N M)) :=
  pairs.map fun p => .var (extQVar N M (weakPhpVar N M p.1 p.2))

private theorem holeCtx_props {N M : Nat} (pairs : List (Fin N × Fin M)) :
    (∀ φ ∈ holeCtx N M pairs, φ.hasNoXor = true ∧ φ.depth ≤ 2 ∧ φ.size = 1) ∧
    AC02Formula.size.sumSize (holeCtx N M pairs) = pairs.length := by
  refine ⟨fun φ hφ => ?_, ?_⟩
  · obtain ⟨_, _, rfl⟩ := List.mem_map.mp hφ
    exact ⟨rfl, Nat.zero_le 2, rfl⟩
  · induction pairs with
    | nil => rfl
    | cons p ps ih =>
        simp only [holeCtx, List.map_cons, AC02Formula.size.sumSize, AC02Formula.size,
          List.length_cons] at ih ⊢
        omega

private theorem stage1_branch {N M R w K_leaf : Nat} (hK : 1 ≤ K_leaf)
    (O : AC02Formula (extNumVars N M)) (hOnx : O.hasNoXor = true) (hOd : O.depth ≤ 2)
    (hw : O.size + 2 * M + R + 32 ≤ w) :
    ∀ (rem : List (Fin N)) (acc : List (Fin N × Fin M)),
      acc.length + rem.length ≤ R →
      (∀ pairs : List (Fin N × Fin M),
        (pairs.reverse).map Prod.fst = (acc.reverse).map Prod.fst ++ rem →
        AC0Derives (extFuncPhpCNF N M) 2 [] w ⟨holeCtx N M pairs, [O]⟩ K_leaf) →
      AC0Derives (extFuncPhpCNF N M) 2 [] w ⟨holeCtx N M acc, [O]⟩
        ((M + 4) ^ rem.length * K_leaf)
  | [], acc, _, hleaf => by
      have h := hleaf acc (List.append_nil _).symm
      simpa only [List.length_nil, Nat.pow_zero, Nat.one_mul] using h
  | u :: rem', acc, hlen, hleaf => by
      simp only [List.length_cons] at hlen
      obtain ⟨hacc_all, hacc_sz⟩ := holeCtx_props (N := N) (M := M) acc
      let K' := (M + 4) ^ rem'.length * K_leaf
      have hK' : 1 ≤ K' := Nat.mul_pos (Nat.pow_pos (by omega)) hK
      have hchildren : ∀ h : Fin M,
          AC0Derives (extFuncPhpCNF N M) 2 [] w
            ⟨.var (extQVar N M (weakPhpVar N M u h)) :: holeCtx N M acc, [O]⟩ K' := by
        intro h
        refine stage1_branch hK O hOnx hOd hw rem' ((u, h) :: acc)
          (by simp only [List.length_cons]; omega) fun pairs hpairs => hleaf pairs ?_
        rw [hpairs, List.reverse_cons, List.map_append, List.map_singleton,
          List.append_assoc, List.singleton_append]
      let cTot := liftClauseToExt N M (weakPhpTotalityClause N M u)
      let totFs : List (AC02Formula (extNumVars N M)) :=
        (List.finRange M).map fun h => .var (extQVar N M (weakPhpVar N M u h))
      have htot_eq : clauseToAC02 cTot = .orList totFs := by
        dsimp only [cTot, liftClauseToExt, weakPhpTotalityClause, clauseToAC02, totFs]
        simp only [List.map_map]; rfl
      have htot_nx : (clauseToAC02 cTot).hasNoXor = true := (clauseToAC02_props cTot).1
      have htot_d : (clauseToAC02 cTot).depth ≤ 2 :=
        Nat.le_trans (clauseToAC02_props cTot).2.1 (by decide)
      have htot_sz : (clauseToAC02 cTot).size ≤ 2 * M + 1 := by
        have hs := (clauseToAC02_props cTot).2.2
        have hl : cTot.length = M := by
          simp [cTot, liftClauseToExt, weakPhpTotalityClause]
        omega
      have horL : AC0Derives (extFuncPhpCNF N M) 2 [] w
          ⟨clauseToAC02 cTot :: holeCtx N M acc, [O]⟩ (M * K' + 1) := by
        rw [htot_eq]
        have h0 := ac0_orL_list (k_s := K') totFs (holeCtx N M acc) [O]
          (fun φ hφ => (hacc_all φ hφ).1)
          (fun ψ hψ => by rw [List.mem_singleton.mp hψ]; exact hOnx)
          (fun f hf => by obtain ⟨h, _, rfl⟩ := List.mem_map.mp hf; exact hchildren h)
          (ac0_seq_depth_le
            (fun φ hφ => by
              rcases List.mem_cons.mp hφ with rfl | hr
              · rw [← htot_eq]; exact htot_d
              · exact (hacc_all φ hr).2.1)
            (fun ψ hψ => by rw [List.mem_singleton.mp hψ]; exact hOd))
          (by
            rw [← htot_eq]
            dsimp only [AC0Sequent.size, AC02Formula.size.sumSize]; omega)
        have hlen_fs : totFs.length = M := by simp [totFs]
        rwa [hlen_fs] at h0
      have hhyp0 : AC0Derives (extFuncPhpCNF N M) 2 [] w ⟨[], [clauseToAC02 cTot]⟩ 1 :=
        AC0Derives.hyp cTot (extTot_mem u)
          (ac0_seq_depth_le nofun fun ψ hψ => by rw [List.mem_singleton.mp hψ]; exact htot_d)
          (by dsimp only [AC0Sequent.size, AC02Formula.size.sumSize]; omega)
      have hhyp := ac0_struct (Γ' := holeCtx N M acc) (Δ' := [clauseToAC02 cTot, O]) hhyp0
        nofun (fun ψ hψ => by rw [List.mem_singleton.mp hψ]; exact List.mem_cons_self)
        (fun φ hφ => (hacc_all φ hφ).1)
        (fun ψ hψ => by
          rcases List.mem_cons.mp hψ with rfl | hr
          · exact htot_nx
          · rw [List.mem_singleton.mp hr]; exact hOnx)
        (ac0_seq_depth_le (fun φ hφ => (hacc_all φ hφ).2.1) fun ψ hψ => by
          rcases List.mem_cons.mp hψ with rfl | hr
          · exact htot_d
          · rw [List.mem_singleton.mp hr]; exact hOd)
        (by dsimp only [AC0Sequent.size, AC02Formula.size.sumSize]; omega)
      have hcut := ac0_cut (clauseToAC02 cTot) hhyp horL
        (ac0_seq_depth_le (fun φ hφ => (hacc_all φ hφ).2.1)
          (fun ψ hψ => by rw [List.mem_singleton.mp hψ]; exact hOd))
        (by dsimp only [AC0Sequent.size, AC02Formula.size.sumSize]; omega)
      simp only [List.length_cons, Nat.pow_succ']
      refine hcut.steps_le ?_
      rw [Nat.mul_assoc]
      change (1 + 1) + (M * K' + 1) + 1 ≤ (M + 4) * K'
      rw [Nat.add_mul]
      omega

private theorem subst_pudlak_props {N M : Nat} (H : Assignment (ramseyNumVars M))
    (c : Clause (ramseyNumVars N)) :
    let O := substAC02 (pudlakSubst N M H) (clauseToAC02 c)
    O.hasNoXor = true ∧ O.depth ≤ 2 ∧ O.size ≤ c.length * (M * M + 2) + 1 := by
  intro O
  have hsub := substAC02_clauseToAC02 (pudlakSubst N M H) c
  let fs := c.map fun l =>
    if l.sign then pudlakSubst N M H l.var else .neg (pudlakSubst N M H l.var)
  have hO_eq : O = .orList fs := hsub
  have hall : ∀ f ∈ fs, f.hasNoXor = true ∧ f.depth = 1 ∧ f.size ≤ M * M + 2 := by
    intro f hf
    obtain ⟨l, _, rfl⟩ := List.mem_map.mp hf
    obtain ⟨hnx, hd, hsz⟩ := pudlakSubst_props (N := N) H l.var
    cases l.sign
    · exact ⟨hnx, hd, by change (AC02Formula.neg _).size ≤ _; dsimp only [AC02Formula.size]; omega⟩
    · exact ⟨hnx, hd, by change (pudlakSubst N M H l.var).size ≤ _; omega⟩
  rw [hO_eq]
  refine ⟨(hasNoXor_orList_iff fs).mpr fun f hf => (hall f hf).1, ?_, ?_⟩
  · dsimp only [AC02Formula.depth]
    have hm := (maxDepth_le_iff_loc fs 1).mpr fun f hf => Nat.le_of_eq (hall f hf).2.1
    omega
  · dsimp only [AC02Formula.size]
    have hs := sumSize_le_length_mul_loc fs (M * M + 2) fun f hf => (hall f hf).2.2
    have hlen : fs.length = c.length := List.length_map _
    rw [hlen] at hs; omega

private theorem stage1_indep_leaf {s t N M R w : Nat}
    {H : Assignment (ramseyNumVars M)} (hH : (ramseyCNF s t M).eval H = true)
    {T : List (Fin N)} (hTpw : T.Pairwise (fun u v => u.val < v.val)) (hTlen : T.length = t)
    (htR : t ≤ R)
    (hw : (substAC02 (pudlakSubst N M H) (clauseToAC02 (noIndepClause T))).size +
      2 * (M * M) + R + 48 ≤ w)
    (fwd : List (Fin N × Fin M)) (hfwd : fwd.map Prod.fst = T) :
    AC0Derives (extFuncPhpCNF N M) 2 [] w
      ⟨holeCtx N M fwd, [substAC02 (pudlakSubst N M H) (clauseToAC02 (noIndepClause T))]⟩ 16 := by
  let O := substAC02 (pudlakSubst N M H) (clauseToAC02 (noIndepClause T))
  have hwO : O.size + 2 * (M * M) + R + 48 ≤ w := hw
  obtain ⟨hOnx, hOd, _⟩ := subst_pudlak_props (N := N) H (noIndepClause T)
  obtain ⟨hctx_all, hctx_sz⟩ := holeCtx_props (N := N) (M := M) fwd
  have hlen_fwd : fwd.length = t := by
    have hl := congrArg List.length hfwd; rw [List.length_map, hTlen] at hl; exact hl
  rcases nodup_or_exists_dup (fwd.map Prod.snd) with hnd | ⟨i, j, hi, hj, hij, hdup⟩
  · obtain ⟨_, hnoI⟩ := (eval_ramseyCNF_eq_true_iff H).mp hH
    have hnot : ¬ IsMonochromaticList H false (fwd.map Prod.snd) := fun hmono =>
      hnoI ⟨fwd.map Prod.snd, by rw [List.length_map, hlen_fwd], hmono⟩
    obtain ⟨i, j, hi, hj, hij, hedge⟩ := find_violating_pair H false hnd hnot
    simp only [Bool.not_false, List.getElem_map] at hedge
    have hi_f : i < fwd.length := by rw [List.length_map] at hi; exact hi
    have hj_f : j < fwd.length := by rw [List.length_map] at hj; exact hj
    let u₁ := (fwd[i]'hi_f).1
    let u₂ := (fwd[j]'hj_f).1
    let h₁ := (fwd[i]'hi_f).2
    let h₂ := (fwd[j]'hj_f).2
    have hlt_u : u₁.val < u₂.val := by
      have hpw_f : (fwd.map Prod.fst).Pairwise (fun u v => u.val < v.val) := hfwd.symm ▸ hTpw
      have hp := List.pairwise_iff_getElem.mp hpw_f i j
        (by rw [List.length_map]; exact hi_f) (by rw [List.length_map]; exact hj_f) hij
      simpa only [List.getElem_map] using hp
    let e := edgeVar u₁ u₂ hlt_u
    have hdec : (decodeEdgeVar e).1 = (u₁, u₂) := decodeEdgeVar_edgeVar u₁ u₂ hlt_u
    have hu₁_T : u₁ ∈ T := hfwd ▸ List.mem_map_of_mem (List.getElem_mem hi_f)
    have hu₂_T : u₂ ∈ T := hfwd ▸ List.mem_map_of_mem (List.getElem_mem hj_f)
    have he_ord : e ∈ orderedEdgeVars T := edgeVar_mem_orderedEdgeVars hTpw hu₁_T hu₂_T hlt_u
    let cTs : Clause (extNumVars N M) :=
      [⟨extQVar N M (weakPhpVar N M u₁ h₁), false⟩,
       ⟨extQVar N M (weakPhpVar N M u₂ h₂), false⟩,
       ⟨extRVar N M e h₁ h₂, true⟩]
    have hcTs_mem : cTs ∈ extFuncPhpCNF N M := by
      have heq : extTseitin3 N M e h₁ h₂ = cTs := by
        dsimp only [extTseitin3, cTs]; rw [hdec]
      exact heq ▸ extTseitin3_mem e h₁ h₂
    have hq₁_in : .var (extQVar N M (weakPhpVar N M u₁ h₁)) ∈ holeCtx N M fwd :=
      List.mem_map_of_mem (List.getElem_mem hi_f)
    have hq₂_in : .var (extQVar N M (weakPhpVar N M u₂ h₂)) ∈ holeCtx N M fwd :=
      List.mem_map_of_mem (List.getElem_mem hj_f)
    let r := extRVar N M e h₁ h₂
    have hr_drv : AC0Derives (extFuncPhpCNF N M) 2 [] w
        ⟨.var r :: holeCtx N M fwd, [O]⟩ 4 := by
      obtain ⟨hPnx, hPd, hPsz⟩ := pudlakSubst_props (N := N) H e
      have s1 : AC0Derives (extFuncPhpCNF N M) 2 [] w ⟨[.var r], [.var r]⟩ 1 :=
        AC0Derives.ax (.var r) rfl (ac0_seq_depth_le
          (fun φ hφ => by rw [List.mem_singleton.mp hφ]; exact Nat.zero_le 2)
          (fun ψ hψ => by rw [List.mem_singleton.mp hψ]; exact Nat.zero_le 2))
          (by dsimp only [AC0Sequent.size, AC02Formula.size.sumSize, AC02Formula.size]; omega)
      have hr_in_P : (AC02Formula.var r : AC02Formula (extNumVars N M)) ∈
          (pudlakPairs H).map (fun p => .var (extRVar N M e p.1 p.2)) := by
        refine List.mem_map.mpr ⟨(h₁, h₂), (mem_pudlakPairs H h₁ h₂).mpr hedge, rfl⟩
      have s2 := ac0_orR_mem hr_in_P
        (fun g hg => by obtain ⟨_, _, rfl⟩ := List.mem_map.mp hg; rfl) s1
        (ac0_seq_depth_le
          (fun φ hφ => by rw [List.mem_singleton.mp hφ]; exact Nat.zero_le 2)
          (fun ψ hψ => by rw [List.mem_singleton.mp hψ]; exact Nat.le_trans (Nat.le_of_eq hPd) (by decide)))
        (by
          change AC0Sequent.size ⟨[.var r], [pudlakSubst N M H e]⟩ ≤ w
          dsimp only [AC0Sequent.size, AC02Formula.size.sumSize, AC02Formula.size]; omega)
      let oFs := (noIndepClause T).map fun l =>
        if l.sign then pudlakSubst N M H l.var else .neg (pudlakSubst N M H l.var)
      have hO_eq : O = .orList oFs := substAC02_clauseToAC02 (pudlakSubst N M H) (noIndepClause T)
      have hP_in_O : pudlakSubst N M H e ∈ oFs := by
        refine List.mem_map.mpr ⟨⟨e, true⟩, ?_, rfl⟩
        exact List.mem_map.mpr ⟨e, he_ord, rfl⟩
      have s3 : AC0Derives (extFuncPhpCNF N M) 2 [] w ⟨[.var r], [O]⟩ 3 := by
        rw [hO_eq]
        exact ac0_orR_mem hP_in_O
          (fun g hg => (hasNoXor_orList_iff oFs).mp (hO_eq ▸ hOnx) g hg) s2
          (ac0_seq_depth_le
            (fun φ hφ => by rw [List.mem_singleton.mp hφ]; exact Nat.zero_le 2)
            (fun ψ hψ => by rw [List.mem_singleton.mp hψ, ← hO_eq]; exact hOd))
          (by
            rw [← hO_eq]
            dsimp only [AC0Sequent.size, AC02Formula.size.sumSize, AC02Formula.size]; omega)
      exact ac0_struct (Γ' := .var r :: holeCtx N M fwd) (Δ' := [O]) s3
        (fun φ hφ => by rw [List.mem_singleton.mp hφ]; exact List.mem_cons_self)
        (fun ψ hψ => hψ)
        (fun φ hφ => by
          rcases List.mem_cons.mp hφ with rfl | hrest
          · rfl
          · exact (hctx_all φ hrest).1)
        (fun ψ hψ => by rw [List.mem_singleton.mp hψ]; exact hOnx)
        (ac0_seq_depth_le
          (fun φ hφ => by
            rcases List.mem_cons.mp hφ with rfl | hrest
            · exact Nat.zero_le 2
            · exact (hctx_all φ hrest).2.1)
          (fun ψ hψ => by rw [List.mem_singleton.mp hψ]; exact hOd))
        (by dsimp only [AC0Sequent.size, AC02Formula.size.sumSize, AC02Formula.size]; omega)
    exact ac0_tseitin3_intro hcTs_mem hq₁_in hq₂_in hr_drv
      (fun φ hφ => (hctx_all φ hφ).1)
      (fun ψ hψ => by rw [List.mem_singleton.mp hψ]; exact hOnx)
      (fun φ hφ => (hctx_all φ hφ).2.1)
      (fun ψ hψ => by rw [List.mem_singleton.mp hψ]; exact hOd)
      (by dsimp only [AC0Sequent.size, AC02Formula.size.sumSize]; omega)
  · have hi_f : i < fwd.length := by rw [List.length_map] at hi; exact hi
    have hj_f : j < fwd.length := by rw [List.length_map] at hj; exact hj
    let u₁ := (fwd[i]'hi_f).1
    let u₂ := (fwd[j]'hj_f).1
    let h := (fwd[i]'hi_f).2
    have hh_eq : (fwd[j]'hj_f).2 = h := by
      simpa only [List.getElem_map] using hdup.symm
    have hlt_u : u₁.val < u₂.val := by
      have hpw_f : (fwd.map Prod.fst).Pairwise (fun u v => u.val < v.val) := hfwd.symm ▸ hTpw
      have hp := List.pairwise_iff_getElem.mp hpw_f i j
        (by rw [List.length_map]; exact hi_f) (by rw [List.length_map]; exact hj_f) hij
      simpa only [List.getElem_map] using hp
    have hq₁ : .var (extQVar N M (weakPhpVar N M u₁ h)) ∈ holeCtx N M fwd :=
      List.mem_map_of_mem (List.getElem_mem hi_f)
    have hq₂ : .var (extQVar N M (weakPhpVar N M u₂ h)) ∈ holeCtx N M fwd := by
      have hm := List.mem_map_of_mem (f := fun p : Fin N × Fin M =>
        (AC02Formula.var (extQVar N M (weakPhpVar N M p.1 p.2)) : AC02Formula (extNumVars N M)))
        (List.getElem_mem hj_f)
      rwa [hh_eq] at hm
    exact (ac0_refute_neg_pair (extInj_mem hlt_u h) hq₁ hq₂
      (fun φ hφ => (hctx_all φ hφ).1)
      (fun ψ hψ => by rw [List.mem_singleton.mp hψ]; exact hOnx)
      (fun φ hφ => (hctx_all φ hφ).2.1)
      (fun ψ hψ => by rw [List.mem_singleton.mp hψ]; exact hOd)
      (by dsimp only [AC0Sequent.size, AC02Formula.size.sumSize]; omega)).steps_le (by omega)

private theorem stage1_uniq_contradict {N M w : Nat} (u : Fin N) {a h₀ : Fin M} (hne : a ≠ h₀)
    {Γ Δ : List (AC02Formula (extNumVars N M))}
    (hh₀ : .var (extQVar N M (weakPhpVar N M u h₀)) ∈ Γ)
    (hnxL : ∀ φ ∈ Γ, φ.hasNoXor = true) (hnxR : ∀ ψ ∈ Δ, ψ.hasNoXor = true)
    (hdpL : ∀ φ ∈ Γ, φ.depth ≤ 2) (hdpR : ∀ ψ ∈ Δ, ψ.depth ≤ 2)
    (hw : (⟨Γ, Δ⟩ : AC0Sequent (extNumVars N M)).size + 20 ≤ w) :
    AC0Derives (extFuncPhpCNF N M) 2 [] w
      ⟨.var (extQVar N M (weakPhpVar N M u a)) :: Γ, Δ⟩ 10 := by
  let qa := extQVar N M (weakPhpVar N M u a)
  let q0 := extQVar N M (weakPhpVar N M u h₀)
  rcases Nat.lt_or_gt_of_ne (fun hv => hne (Fin.ext hv)) with hlt | hgt
  · exact ac0_refute_neg_pair (extUniq_mem u hlt)
      List.mem_cons_self (List.mem_cons_of_mem _ hh₀)
      (fun φ hφ => by
        rcases List.mem_cons.mp hφ with rfl | hr
        · rfl
        · exact hnxL φ hr)
      hnxR
      (fun φ hφ => by
        rcases List.mem_cons.mp hφ with rfl | hr
        · exact Nat.zero_le 2
        · exact hdpL φ hr)
      hdpR
      (by dsimp only [AC0Sequent.size, AC02Formula.size.sumSize, AC02Formula.size] at hw ⊢; omega)
  · exact ac0_refute_neg_pair (extUniq_mem u hgt)
      (List.mem_cons_of_mem _ hh₀) List.mem_cons_self
      (fun φ hφ => by
        rcases List.mem_cons.mp hφ with rfl | hr
        · rfl
        · exact hnxL φ hr)
      hnxR
      (fun φ hφ => by
        rcases List.mem_cons.mp hφ with rfl | hr
        · exact Nat.zero_le 2
        · exact hdpL φ hr)
      hdpR
      (by dsimp only [AC0Sequent.size, AC02Formula.size.sumSize, AC02Formula.size] at hw ⊢; omega)

private theorem stage1_clique_leaf {s t N M R w : Nat}
    {H : Assignment (ramseyNumVars M)} (hH : (ramseyCNF s t M).eval H = true)
    {S : List (Fin N)} (hSpw : S.Pairwise (fun u v => u.val < v.val)) (hSlen : S.length = s)
    (hsR : s ≤ R)
    (hw : 2 * (substAC02 (pudlakSubst N M H) (clauseToAC02 (noCliqueClause S))).size +
      2 * (M * M) + R + 48 ≤ w)
    (fwd : List (Fin N × Fin M)) (hfwd : fwd.map Prod.fst = S) :
    AC0Derives (extFuncPhpCNF N M) 2 [] w
      ⟨holeCtx N M fwd, [substAC02 (pudlakSubst N M H) (clauseToAC02 (noCliqueClause S))]⟩
      (24 * (M * M) + 16) := by
  let O := substAC02 (pudlakSubst N M H) (clauseToAC02 (noCliqueClause S))
  have hwO : 2 * O.size + 2 * (M * M) + R + 48 ≤ w := hw
  obtain ⟨hOnx, hOd, _⟩ := subst_pudlak_props (N := N) H (noCliqueClause S)
  obtain ⟨hctx_all, hctx_sz⟩ := holeCtx_props (N := N) (M := M) fwd
  have hlen_fwd : fwd.length = s := by
    have hl := congrArg List.length hfwd; rw [List.length_map, hSlen] at hl; exact hl
  rcases nodup_or_exists_dup (fwd.map Prod.snd) with hnd | ⟨i, j, hi, hj, hij, hdup⟩
  · obtain ⟨hnoC, _⟩ := (eval_ramseyCNF_eq_true_iff H).mp hH
    have hnot : ¬ IsMonochromaticList H true (fwd.map Prod.snd) := fun hmono =>
      hnoC ⟨fwd.map Prod.snd, by rw [List.length_map, hlen_fwd], hmono⟩
    obtain ⟨i, j, hi, hj, hij, hedge⟩ := find_violating_pair H true hnd hnot
    simp only [Bool.not_true, List.getElem_map] at hedge
    have hi_f : i < fwd.length := by rw [List.length_map] at hi; exact hi
    have hj_f : j < fwd.length := by rw [List.length_map] at hj; exact hj
    let u₁ := (fwd[i]'hi_f).1
    let u₂ := (fwd[j]'hj_f).1
    let h₁ := (fwd[i]'hi_f).2
    let h₂ := (fwd[j]'hj_f).2
    have hlt_u : u₁.val < u₂.val := by
      have hpw_f : (fwd.map Prod.fst).Pairwise (fun u v => u.val < v.val) := hfwd.symm ▸ hSpw
      have hp := List.pairwise_iff_getElem.mp hpw_f i j
        (by rw [List.length_map]; exact hi_f) (by rw [List.length_map]; exact hj_f) hij
      simpa only [List.getElem_map] using hp
    let e := edgeVar u₁ u₂ hlt_u
    have hdec : (decodeEdgeVar e).1 = (u₁, u₂) := decodeEdgeVar_edgeVar u₁ u₂ hlt_u
    have hu₁_S : u₁ ∈ S := hfwd ▸ List.mem_map_of_mem (List.getElem_mem hi_f)
    have hu₂_S : u₂ ∈ S := hfwd ▸ List.mem_map_of_mem (List.getElem_mem hj_f)
    have he_ord : e ∈ orderedEdgeVars S := edgeVar_mem_orderedEdgeVars hSpw hu₁_S hu₂_S hlt_u
    have hq₁_in : .var (extQVar N M (weakPhpVar N M u₁ h₁)) ∈ holeCtx N M fwd :=
      List.mem_map_of_mem (List.getElem_mem hi_f)
    have hq₂_in : .var (extQVar N M (weakPhpVar N M u₂ h₂)) ∈ holeCtx N M fwd :=
      List.mem_map_of_mem (List.getElem_mem hj_f)
    have href_pair : ∀ p ∈ pudlakPairs H,
        AC0Derives (extFuncPhpCNF N M) 2 [] w
          ⟨.var (extRVar N M e p.1 p.2) :: holeCtx N M fwd, [O]⟩ 24 := by
      intro p hp
      have hp_edge : graphEdge H p.1 p.2 = true := (mem_pudlakPairs H p.1 p.2).mp hp
      have hne_pair : p.1 ≠ h₁ ∨ p.2 ≠ h₂ := by
        by_cases h1 : p.1 = h₁
        · right; intro h2; rw [h1, h2, hedge] at hp_edge; cases hp_edge
        · exact Or.inl h1
      let r := extRVar N M e p.1 p.2
      rcases hne_pair with hne1 | hne2
      · have hq_ref := stage1_uniq_contradict (w := w) u₁ hne1
          (Γ := .var r :: holeCtx N M fwd) (Δ := [O])
          (List.mem_cons_of_mem _ hq₁_in)
          (fun φ hφ => by
            rcases List.mem_cons.mp hφ with rfl | hr
            · rfl
            · exact (hctx_all φ hr).1)
          (fun ψ hψ => by rw [List.mem_singleton.mp hψ]; exact hOnx)
          (fun φ hφ => by
            rcases List.mem_cons.mp hφ with rfl | hr
            · exact Nat.zero_le 2
            · exact (hctx_all φ hr).2.1)
          (fun ψ hψ => by rw [List.mem_singleton.mp hψ]; exact hOd)
          (by dsimp only [AC0Sequent.size, AC02Formula.size.sumSize, AC02Formula.size]; omega)
        have hc1 : [⟨r, false⟩, ⟨extQVar N M (weakPhpVar N M u₁ p.1), true⟩] ∈
            extFuncPhpCNF N M := by
          have heq : extTseitin1 N M e p.1 p.2 =
              [⟨r, false⟩, ⟨extQVar N M (weakPhpVar N M u₁ p.1), true⟩] := by
            dsimp only [extTseitin1, r]; rw [hdec]
          exact heq ▸ extTseitin1_mem e p.1 p.2
        exact ac0_tseitin_elim hc1 List.mem_cons_self hq_ref
          (fun φ hφ => by
            rcases List.mem_cons.mp hφ with rfl | hr
            · rfl
            · exact (hctx_all φ hr).1)
          (fun ψ hψ => by rw [List.mem_singleton.mp hψ]; exact hOnx)
          (fun φ hφ => by
            rcases List.mem_cons.mp hφ with rfl | hr
            · exact Nat.zero_le 2
            · exact (hctx_all φ hr).2.1)
          (fun ψ hψ => by rw [List.mem_singleton.mp hψ]; exact hOd)
          (by dsimp only [AC0Sequent.size, AC02Formula.size.sumSize, AC02Formula.size]; omega)
      · have hq_ref := stage1_uniq_contradict (w := w) u₂ hne2
          (Γ := .var r :: holeCtx N M fwd) (Δ := [O])
          (List.mem_cons_of_mem _ hq₂_in)
          (fun φ hφ => by
            rcases List.mem_cons.mp hφ with rfl | hr
            · rfl
            · exact (hctx_all φ hr).1)
          (fun ψ hψ => by rw [List.mem_singleton.mp hψ]; exact hOnx)
          (fun φ hφ => by
            rcases List.mem_cons.mp hφ with rfl | hr
            · exact Nat.zero_le 2
            · exact (hctx_all φ hr).2.1)
          (fun ψ hψ => by rw [List.mem_singleton.mp hψ]; exact hOd)
          (by dsimp only [AC0Sequent.size, AC02Formula.size.sumSize, AC02Formula.size]; omega)
        have hc2 : [⟨r, false⟩, ⟨extQVar N M (weakPhpVar N M u₂ p.2), true⟩] ∈
            extFuncPhpCNF N M := by
          have heq : extTseitin2 N M e p.1 p.2 =
              [⟨r, false⟩, ⟨extQVar N M (weakPhpVar N M u₂ p.2), true⟩] := by
            dsimp only [extTseitin2, r]; rw [hdec]
          exact heq ▸ extTseitin2_mem e p.1 p.2
        exact ac0_tseitin_elim hc2 List.mem_cons_self hq_ref
          (fun φ hφ => by
            rcases List.mem_cons.mp hφ with rfl | hr
            · rfl
            · exact (hctx_all φ hr).1)
          (fun ψ hψ => by rw [List.mem_singleton.mp hψ]; exact hOnx)
          (fun φ hφ => by
            rcases List.mem_cons.mp hφ with rfl | hr
            · exact Nat.zero_le 2
            · exact (hctx_all φ hr).2.1)
          (fun ψ hψ => by rw [List.mem_singleton.mp hψ]; exact hOd)
          (by dsimp only [AC0Sequent.size, AC02Formula.size.sumSize, AC02Formula.size]; omega)
    obtain ⟨hPnx, hPd, hPsz⟩ := pudlakSubst_props (N := N) H e
    let rFs := (pudlakPairs H).map fun p =>
      (AC02Formula.var (extRVar N M e p.1 p.2) : AC02Formula (extNumVars N M))
    have horL : AC0Derives (extFuncPhpCNF N M) 2 [] w
        ⟨pudlakSubst N M H e :: holeCtx N M fwd, [O]⟩ (rFs.length * 24 + 1) :=
      ac0_orL_list (k_s := 24) rFs (holeCtx N M fwd) [O]
        (fun φ hφ => (hctx_all φ hφ).1)
        (fun ψ hψ => by rw [List.mem_singleton.mp hψ]; exact hOnx)
        (fun f hf => by obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hf; exact href_pair p hp)
        (ac0_seq_depth_le
          (fun φ hφ => by
            rcases List.mem_cons.mp hφ with rfl | hr
            · exact Nat.le_trans (Nat.le_of_eq hPd) (by decide)
            · exact (hctx_all φ hr).2.1)
          (fun ψ hψ => by rw [List.mem_singleton.mp hψ]; exact hOd))
        (by
          change AC0Sequent.size ⟨pudlakSubst N M H e :: holeCtx N M fwd, [O]⟩ ≤ w
          dsimp only [AC0Sequent.size, AC02Formula.size.sumSize]; omega)
    have hnr := ac0_negR (pudlakSubst N M H e) horL
      (ac0_seq_depth_le (fun φ hφ => (hctx_all φ hφ).2.1) fun ψ hψ => by
        rcases List.mem_cons.mp hψ with rfl | hr
        · exact Nat.le_trans (Nat.le_of_eq hPd) (by decide)
        · rw [List.mem_singleton.mp hr]; exact hOd)
      (by dsimp only [AC0Sequent.size, AC02Formula.size.sumSize, AC02Formula.size]; omega)
    let oFs := (noCliqueClause S).map fun l =>
      if l.sign then pudlakSubst N M H l.var else .neg (pudlakSubst N M H l.var)
    have hO_eq : O = .orList oFs := substAC02_clauseToAC02 (pudlakSubst N M H) (noCliqueClause S)
    have hnegP_in_O : .neg (pudlakSubst N M H e) ∈ oFs := by
      refine List.mem_map.mpr ⟨⟨e, false⟩, ?_, rfl⟩
      exact List.mem_map.mpr ⟨e, he_ord, rfl⟩
    have horR : AC0Derives (extFuncPhpCNF N M) 2 [] w
        ⟨holeCtx N M fwd, [O, O]⟩ (rFs.length * 24 + 1 + 1 + 1) := by
      have hnr' : AC0Derives (extFuncPhpCNF N M) 2 [] w
          ⟨holeCtx N M fwd, [.neg (pudlakSubst N M H e), .orList oFs]⟩ (rFs.length * 24 + 1 + 1) :=
        hO_eq ▸ hnr
      have h0 := ac0_orR_mem hnegP_in_O
        (fun g hg => (hasNoXor_orList_iff oFs).mp (hO_eq ▸ hOnx) g hg) hnr'
        (ac0_seq_depth_le (fun φ hφ => (hctx_all φ hφ).2.1) fun ψ hψ => by
          rcases List.mem_cons.mp hψ with rfl | hr
          · rw [← hO_eq]; exact hOd
          · rw [List.mem_singleton.mp hr, ← hO_eq]; exact hOd)
        (by
          rw [← hO_eq]
          dsimp only [AC0Sequent.size, AC02Formula.size.sumSize]; omega)
      exact hO_eq.symm ▸ h0
    have hfin := ac0_struct (Γ' := holeCtx N M fwd) (Δ' := [O]) horR
      (fun φ hφ => hφ)
      (fun ψ hψ => by
        rcases List.mem_cons.mp hψ with rfl | hr
        · exact List.mem_cons_self
        · rw [List.mem_singleton.mp hr]; exact List.mem_cons_self)
      (fun φ hφ => (hctx_all φ hφ).1)
      (fun ψ hψ => by rw [List.mem_singleton.mp hψ]; exact hOnx)
      (ac0_seq_depth_le (fun φ hφ => (hctx_all φ hφ).2.1)
        (fun ψ hψ => by rw [List.mem_singleton.mp hψ]; exact hOd))
      (by dsimp only [AC0Sequent.size, AC02Formula.size.sumSize]; omega)
    have hrFs_len : rFs.length ≤ M * M := by
      dsimp only [rFs]; rw [List.length_map]; exact length_pudlakPairs_le H
    exact hfin.steps_le (by omega)
  · have hi_f : i < fwd.length := by rw [List.length_map] at hi; exact hi
    have hj_f : j < fwd.length := by rw [List.length_map] at hj; exact hj
    let u₁ := (fwd[i]'hi_f).1
    let u₂ := (fwd[j]'hj_f).1
    let h := (fwd[i]'hi_f).2
    have hh_eq : (fwd[j]'hj_f).2 = h := by
      simpa only [List.getElem_map] using hdup.symm
    have hlt_u : u₁.val < u₂.val := by
      have hpw_f : (fwd.map Prod.fst).Pairwise (fun u v => u.val < v.val) := hfwd.symm ▸ hSpw
      have hp := List.pairwise_iff_getElem.mp hpw_f i j
        (by rw [List.length_map]; exact hi_f) (by rw [List.length_map]; exact hj_f) hij
      simpa only [List.getElem_map] using hp
    have hq₁ : .var (extQVar N M (weakPhpVar N M u₁ h)) ∈ holeCtx N M fwd :=
      List.mem_map_of_mem (List.getElem_mem hi_f)
    have hq₂ : .var (extQVar N M (weakPhpVar N M u₂ h)) ∈ holeCtx N M fwd := by
      have hm := List.mem_map_of_mem (f := fun p : Fin N × Fin M =>
        (AC02Formula.var (extQVar N M (weakPhpVar N M p.1 p.2)) : AC02Formula (extNumVars N M)))
        (List.getElem_mem hj_f)
      rwa [hh_eq] at hm
    exact (ac0_refute_neg_pair (extInj_mem hlt_u h) hq₁ hq₂
      (fun φ hφ => (hctx_all φ hφ).1)
      (fun ψ hψ => by rw [List.mem_singleton.mp hψ]; exact hOnx)
      (fun φ hφ => (hctx_all φ hφ).2.1)
      (fun ψ hψ => by rw [List.mem_singleton.mp hψ]; exact hOd)
      (by dsimp only [AC0Sequent.size, AC02Formula.size.sumSize]; omega)).steps_le (by omega)

private theorem ramseyCNF_clause_len_le {s t N : Nat} {c : Clause (ramseyNumVars N)}
    (hc : c ∈ ramseyCNF s t N) : c.length ≤ N * N := by
  rcases List.mem_append.mp hc with hcl | hind
  · have hlen := (cliqueClauses_vars_and_width hcl).2.1
    by_cases hsN : s ≤ N
    · rw [hlen]
      exact Nat.le_trans (choose_le_pow s 2) (by rw [Nat.pow_two]; exact Nat.mul_le_mul hsN hsN)
    · exfalso
      have h0 : (cliqueClauses s N).length = 0 := by
        rw [length_cliqueClauses]; exact Nat.choose_eq_zero_of_lt (by omega)
      rw [List.length_eq_zero_iff] at h0
      rw [h0] at hcl; cases hcl
  · have hlen := (indepClauses_vars_and_width hind).2.1
    by_cases htN : t ≤ N
    · rw [hlen]
      exact Nat.le_trans (choose_le_pow t 2) (by rw [Nat.pow_two]; exact Nat.mul_le_mul htN htN)
    · exfalso
      have h0 : (indepClauses t N).length = 0 := by
        rw [length_indepClauses]; exact Nat.choose_eq_zero_of_lt (by omega)
      rw [List.length_eq_zero_iff] at h0
      rw [h0] at hind; cases hind

private theorem ramsey_to_extFuncPhp_ac0 {s t N M d : Nat}
    {H : Assignment (ramseyNumVars M)} (hH : (ramseyCNF s t M).eval H = true)
    (π : AC0FregeRefutation (ramseyCNF s t N) d) :
    ∃ π' : AC0FregeRefutation (extFuncPhpCNF N M) (max (d + 1) 2),
      π'.symbolSize ≤
        256 * (N + 2) ^ 2 * (max s t + 2) * (M + 4) ^ (max s t + 4) * π.symbolSize := by
  let R := max s t
  let w := 4 * (N + 2) * (N + 2) * ((M + 2) * (M + 2)) + 2 * R + 64
  let K_leaf := 24 * (M * M) + 20
  let k_tot := (M + 4) ^ R * K_leaf
  let B := 256 * (N + 2) ^ 2 * (R + 2) * (M + 4) ^ (R + 4)
  have hM_le_MM : M ≤ M * M := by
    cases M with
    | zero => exact Nat.le_refl 0
    | succ m => exact Nat.le_mul_of_pos_right _ (Nat.succ_pos m)
  have hfr_pw : (List.finRange N).Pairwise (fun u v : Fin N => u.val < v.val) := by
    rw [List.pairwise_iff_getElem]; intro i j _ _ hij; simp [hij]
  have hclauses : ∀ c ∈ ramseyCNF s t N,
      ∃ δ : AC0FregeDerivation (extFuncPhpCNF N M) 2
        ⟨[], [substAC02 (pudlakSubst N M H) (clauseToAC02 c)]⟩, δ.symbolSize ≤ B := by
    intro c hc
    let O := substAC02 (pudlakSubst N M H) (clauseToAC02 c)
    obtain ⟨hOnx, hOd, hOsz_raw⟩ := subst_pudlak_props (N := N) H c
    have hclen := ramseyCNF_clause_len_le hc
    have hOsz : O.size ≤ N * N * (M * M + 2) + 1 :=
      Nat.le_trans hOsz_raw (Nat.add_le_add_right (Nat.mul_le_mul_right _ hclen) 1)
    have hOsz2 : 2 * O.size + 2 * (M * M) + R + 48 ≤ w := by
      dsimp only [w]
      have h1 : N * N ≤ (N + 2) * (N + 2) := Nat.mul_le_mul (by omega) (by omega)
      have h2 : M * M + 2 ≤ (M + 2) * (M + 2) := by
        rw [Nat.mul_add, Nat.add_mul, Nat.add_mul]; omega
      have hprod := Nat.mul_le_mul h1 h2
      have hmm : 2 * (M * M) ≤ ((N + 2) * (N + 2)) * ((M + 2) * (M + 2)) :=
        Nat.le_trans (by omega : 2 * (M * M) ≤ 4 * (M * M))
          (Nat.mul_le_mul (Nat.mul_le_mul (by omega : 2 ≤ N + 2) (by omega : 2 ≤ N + 2))
            (Nat.mul_le_mul (by omega : M ≤ M + 2) (by omega : M ≤ M + 2)))
      have h4 : 4 * (((N + 2) * (N + 2)) * ((M + 2) * (M + 2))) =
          4 * (N + 2) * (N + 2) * ((M + 2) * (M + 2)) := by ring
      omega
    have hdrv : AC0Derives (extFuncPhpCNF N M) 2 [] w ⟨[], [O]⟩ k_tot := by
      rcases List.mem_append.mp hc with hcl | hind
      · obtain ⟨S, hS_mem, rfl⟩ := List.mem_map.mp hcl
        have hSpw := pairwise_of_mem_kSublists hfr_pw hS_mem
        have hSlen := length_of_mem_kSublists hS_mem
        have hsR : s ≤ R := Nat.le_max_left s t
        have hOsz_cl : 2 * (substAC02 (pudlakSubst N M H) (clauseToAC02 (noCliqueClause S))).size +
            2 * (M * M) + R + 48 ≤ w := hOsz2
        have hbr := stage1_branch (R := R) (w := w) (K_leaf := K_leaf) (by dsimp only [K_leaf]; omega)
          O hOnx hOd (by omega) S [] (by simp [hSlen, hsR]) fun pairs hpairs => by
            simp only [List.reverse_nil, List.map_nil, List.nil_append] at hpairs
            have hfwd := stage1_clique_leaf (R := R) (w := w) hH hSpw hSlen hsR hOsz_cl
              pairs.reverse hpairs
            obtain ⟨hp_all, hp_sz⟩ := holeCtx_props (N := N) (M := M) pairs
            have hp_len : pairs.length = s := by
              have hl := congrArg List.length hpairs
              rw [List.length_map, List.length_reverse, hSlen] at hl; exact hl
            exact (ac0_struct (Γ' := holeCtx N M pairs) (Δ' := [O]) hfwd
              (fun φ hφ => by
                obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hφ
                exact List.mem_map_of_mem (List.mem_reverse.mp hp))
              (fun ψ hψ => hψ)
              (fun φ hφ => (hp_all φ hφ).1)
              (fun ψ hψ => by rw [List.mem_singleton.mp hψ]; exact hOnx)
              (ac0_seq_depth_le (fun φ hφ => (hp_all φ hφ).2.1)
                (fun ψ hψ => by rw [List.mem_singleton.mp hψ]; exact hOd))
              (by dsimp only [AC0Sequent.size, AC02Formula.size.sumSize]; omega)).steps_le
              (by dsimp only [K_leaf]; omega)
        rw [hSlen] at hbr
        exact hbr.steps_le (Nat.mul_le_mul_right K_leaf
          (Nat.pow_le_pow_right (by omega) hsR))
      · obtain ⟨T, hT_mem, rfl⟩ := List.mem_map.mp hind
        have hTpw := pairwise_of_mem_kSublists hfr_pw hT_mem
        have hTlen := length_of_mem_kSublists hT_mem
        have htR : t ≤ R := Nat.le_max_right s t
        have hOsz_in : (substAC02 (pudlakSubst N M H) (clauseToAC02 (noIndepClause T))).size +
            2 * (M * M) + R + 48 ≤ w := by
          change O.size + 2 * (M * M) + R + 48 ≤ w
          omega
        have hbr := stage1_branch (R := R) (w := w) (K_leaf := K_leaf) (by dsimp only [K_leaf]; omega)
          O hOnx hOd (by omega) T [] (by simp [hTlen, htR]) fun pairs hpairs => by
            simp only [List.reverse_nil, List.map_nil, List.nil_append] at hpairs
            have hfwd := stage1_indep_leaf (R := R) (w := w) hH hTpw hTlen htR hOsz_in
              pairs.reverse hpairs
            obtain ⟨hp_all, hp_sz⟩ := holeCtx_props (N := N) (M := M) pairs
            have hp_len : pairs.length = t := by
              have hl := congrArg List.length hpairs
              rw [List.length_map, List.length_reverse, hTlen] at hl; exact hl
            exact (ac0_struct (Γ' := holeCtx N M pairs) (Δ' := [O]) hfwd
              (fun φ hφ => by
                obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hφ
                exact List.mem_map_of_mem (List.mem_reverse.mp hp))
              (fun ψ hψ => hψ)
              (fun φ hφ => (hp_all φ hφ).1)
              (fun ψ hψ => by rw [List.mem_singleton.mp hψ]; exact hOnx)
              (ac0_seq_depth_le (fun φ hφ => (hp_all φ hφ).2.1)
                (fun ψ hψ => by rw [List.mem_singleton.mp hψ]; exact hOd))
              (by dsimp only [AC0Sequent.size, AC02Formula.size.sumSize]; omega)).steps_le
              (by dsimp only [K_leaf]; omega)
        rw [hTlen] at hbr
        exact hbr.steps_le (Nat.mul_le_mul_right K_leaf
          (Nat.pow_le_pow_right (by omega) htR))
    obtain ⟨δ, hδ⟩ := ac0Derives_toDerivation (w := w + 1) (S := ⟨[], [O]⟩) nofun
      (fun ψ hψ => by rw [List.mem_singleton.mp hψ]; exact hOnx)
      (ac0_seq_depth_le nofun fun ψ hψ => by rw [List.mem_singleton.mp hψ]; exact hOd)
      (by dsimp only [AC0Sequent.size, AC02Formula.size.sumSize]; omega)
      (hdrv.mono (fun _ h => h) (Nat.le_refl 2) (Nat.le_succ w) (Nat.le_refl k_tot))
    refine ⟨δ, Nat.le_trans hδ ?_⟩
    have hk_le : k_tot + 1 ≤ 25 * (M + 4) ^ (R + 2) := by
      have hKl : K_leaf ≤ 24 * ((M + 4) * (M + 4)) := by
        dsimp only [K_leaf]; rw [Nat.add_mul M 4, Nat.mul_add M, Nat.mul_add 4,
          Nat.mul_add 24, Nat.mul_add 24]; omega
      have hpow1 : 1 ≤ (M + 4) ^ (R + 2) := Nat.pow_pos (by omega)
      have hmul : k_tot ≤ 24 * (M + 4) ^ (R + 2) := by
        have h1 := Nat.mul_le_mul_left ((M + 4) ^ R) hKl
        rw [Nat.mul_left_comm, ← Nat.pow_two, ← Nat.pow_add] at h1; exact h1
      omega
    have hw_le : w + 1 ≤ 8 * (N + 2) ^ 2 * (R + 2) * (M + 4) ^ 2 := by
      dsimp only [w]
      have hN1 : 1 ≤ (N + 2) ^ 2 := Nat.pow_pos (by omega)
      have hM2 : (M + 2) * (M + 2) ≤ (M + 4) ^ 2 := by
        rw [Nat.pow_two]; exact Nat.mul_le_mul (by omega : M + 2 ≤ M + 4) (by omega : M + 2 ≤ M + 4)
      have hM16 : 16 ≤ (M + 4) ^ 2 := by
        rw [Nat.pow_two]; exact Nat.mul_le_mul (by omega : 4 ≤ M + 4) (by omega : 4 ≤ M + 4)
      let Z := (N + 2) ^ 2 * (R + 2) * (M + 4) ^ 2
      have ht1 : 4 * (N + 2) * (N + 2) * ((M + 2) * (M + 2)) ≤ 4 * Z := by
        have h := Nat.mul_le_mul_left 4
          (Nat.mul_le_mul (Nat.mul_le_mul_left ((N + 2) ^ 2) (by omega : 1 ≤ R + 2)) hM2)
        have hrew : 4 * (N + 2) * (N + 2) * ((M + 2) * (M + 2)) =
            4 * ((N + 2) ^ 2 * 1 * ((M + 2) * (M + 2))) := by ring
        rw [hrew]; exact h
      have ht2 : 2 * R + 65 ≤ 4 * Z := by
        have hb := Nat.mul_le_mul_left 4 (Nat.mul_le_mul (Nat.mul_le_mul_right (R + 2) hN1) hM16)
        rw [Nat.one_mul] at hb; omega
      have h8Z : 8 * (N + 2) ^ 2 * (R + 2) * (M + 4) ^ 2 = 8 * Z := by dsimp only [Z]; ring
      rw [h8Z]; omega
    have hpos_rhs : 1 ≤ (N + 2) ^ 2 * (R + 2) * (M + 4) ^ (R + 4) :=
      Nat.mul_pos (Nat.mul_pos (Nat.pow_pos (by omega)) (by omega)) (Nat.pow_pos (by omega))
    have hmul := Nat.add_le_add_right (Nat.mul_le_mul hk_le hw_le) 1
    have h200 : (25 * (M + 4) ^ (R + 2)) * (8 * (N + 2) ^ 2 * (R + 2) * (M + 4) ^ 2) =
        200 * ((N + 2) ^ 2 * (R + 2) * (M + 4) ^ (R + 4)) := by
      have hp : (M + 4) ^ (R + 2) * (M + 4) ^ 2 = (M + 4) ^ (R + 4) := by
        rw [← Nat.pow_add, Nat.add_assoc R 2 2]
      rw [← hp]; ring
    have h256 : 256 * (N + 2) ^ 2 * (R + 2) * (M + 4) ^ (R + 4) =
        256 * ((N + 2) ^ 2 * (R + 2) * (M + 4) ^ (R + 4)) := by
      rw [Nat.mul_assoc 256, Nat.mul_assoc 256]
    rw [h200] at hmul; dsimp only [B]; rw [h256]; omega
  obtain ⟨π', hπ'⟩ := ac0Frege_formula_subst (pudlakSubst N M H)
    (fun e => (pudlakSubst_props H e).1)
    (fun e => Nat.le_of_eq (pudlakSubst_props H e).2.1)
    (fun e => (pudlakSubst_props H e).2.2)
    (by omega) hclauses π
  have hmax : max (M * M + 1) B = B := by
    apply Nat.max_eq_right
    dsimp only [B]
    have h1 : M * M + 1 ≤ (M + 4) ^ 2 := by
      rw [Nat.pow_two, Nat.mul_add, Nat.add_mul, Nat.add_mul]; omega
    have h2 : (M + 4) ^ 2 ≤ (M + 4) ^ (R + 4) := Nat.pow_le_pow_right (by omega) (by omega)
    have h3 : (M + 4) ^ (R + 4) ≤ 256 * (N + 2) ^ 2 * (R + 2) * (M + 4) ^ (R + 4) :=
      Nat.le_mul_of_pos_left _ (Nat.mul_pos (Nat.mul_pos (by decide) (Nat.pow_pos (by omega)))
        (by omega))
    exact Nat.le_trans h1 (Nat.le_trans h2 h3)
  rw [hmax] at hπ'
  exact ⟨π', hπ'⟩

/-! ## Section 3: Unconditional Exponential & Super-Polynomial `DAGRes` / `AC⁰`-Frege Lower Bounds -/

private def castRefutationDepth {n d₁ d₂ : Nat} {cnf : CNF n}
    (h : d₁ = d₂) (π : AC0FregeRefutation cnf d₁) :
    { π' : AC0FregeRefutation cnf d₂ // π'.symbolSize = π.symbolSize } := by
  subst h; exact ⟨π, rfl⟩

/-- Explicit symbol-size overhead factor of Pudlák's 3-stage `ramseyCNF s t N` → `weakPhpCNF N M`
pullback. -/
def pudlakPullbackFactor (s t N M : Nat) : Nat :=
  2 ^ 18 * (N + 2) ^ 2 * (max s t + 2) * (M + 18) ^ (max s t + 9)

/-- **Pudlák's `AC⁰`-Frege `ramseyCNF` → `weakPhpCNF` Pullback (`ac0Frege_ramsey_to_weakPhp`):**
For any `(s, t)`-Ramsey-free graph `H` on `M` vertices (`(ramseyCNF s t M).eval H = true`), every
depth-`d` `AC⁰`-Frege refutation of `ramseyCNF s t N` compiles into a depth-`max (d + 3) 4`
`AC⁰`-Frege refutation of `weakPhpCNF N M` of symbol size at most
`pudlakPullbackFactor s t N M * π.symbolSize`. -/
theorem ac0Frege_ramsey_to_weakPhp {s t N M d : Nat}
    {H : Assignment (ramseyNumVars M)} (hH : (ramseyCNF s t M).eval H = true)
    (π : AC0FregeRefutation (ramseyCNF s t N) d) :
    ∃ π' : AC0FregeRefutation (weakPhpCNF N M) (max (d + 3) 4),
      π'.symbolSize ≤ pudlakPullbackFactor s t N M * π.symbolSize := by
  obtain ⟨ref1, href1⟩ := ramsey_to_extFuncPhp_ac0 hH π
  obtain ⟨ref2, href2⟩ := extFuncPhp_to_funcPhp_ac0 ref1
  obtain ⟨ref3, href3⟩ := funcPhp_to_weakPhp_ac0 ref2
  have hd_eq : max (max (max (d + 1) 2 + 1) 2 + 1) 2 = max (d + 3) 4 := by omega
  let cRes := castRefutationDepth hd_eq ref3
  refine ⟨cRes.1, ?_⟩
  rw [cRes.2]
  let R := max s t
  have h1 : (M + 2) ^ 4 ≤ (M + 18) ^ 4 := Nat.pow_le_pow_left (by omega) 4
  have h2 : (M + 4) ^ (R + 4) ≤ (M + 18) ^ (R + 4) := Nat.pow_le_pow_left (by omega) (R + 4)
  have hc : 28 * 28 * 256 ≤ 2 ^ 18 := by decide
  have hprod_f :
      (28 * (M + 2) ^ 4) * (28 * (M + 18)) *
        (256 * (N + 2) ^ 2 * (R + 2) * (M + 4) ^ (R + 4)) ≤
      pudlakPullbackFactor s t N M := by
    have hs1 := Nat.mul_le_mul
      (Nat.mul_le_mul_right (28 * (M + 18)) (Nat.mul_le_mul_left 28 h1))
      (Nat.mul_le_mul_left (256 * (N + 2) ^ 2 * (R + 2)) h2)
    have hs2 : (28 * (M + 18) ^ 4) * (28 * (M + 18)) *
          (256 * (N + 2) ^ 2 * (R + 2) * (M + 18) ^ (R + 4)) =
        (28 * 28 * 256) * ((N + 2) ^ 2 * (R + 2) * (M + 18) ^ (R + 9)) := by
      have hp : (M + 18) ^ 4 * (M + 18) * (M + 18) ^ (R + 4) = (M + 18) ^ (R + 9) := by
        rw [← Nat.pow_succ, ← Nat.pow_add, show 4 + 1 + (R + 4) = R + 9 by omega]
      rw [← hp]; ring
    have hs3 : 2 ^ 18 * ((N + 2) ^ 2 * (R + 2) * (M + 18) ^ (R + 9)) =
        pudlakPullbackFactor s t N M := by
      dsimp only [pudlakPullbackFactor, R]; ring
    exact Nat.le_trans hs1 (Nat.le_trans (Nat.le_of_eq hs2)
      (Nat.le_trans (Nat.mul_le_mul_right _ hc) (Nat.le_of_eq hs3)))
  have hm := Nat.le_trans href3 (Nat.le_trans (Nat.mul_le_mul_left (28 * (M + 2) ^ 4) href2)
    (Nat.mul_le_mul_left (28 * (M + 2) ^ 4) (Nat.mul_le_mul_left (28 * (M + 18)) href1)))
  rw [← Nat.mul_assoc, ← Nat.mul_assoc] at hm
  exact Nat.le_trans hm (Nat.mul_le_mul_right _ hprod_f)

/-- **Pudlák (*IPL* 2012) Diagonal Lexicographic-Square Pullback
(`lexProd_diagRamsey_weakPhp_pullback`):**
For every `k ≥ 1`, any `m`-vertex `(k, k)`-Ramsey-free graph `G` (`(diagRamseyCNF k m).eval G = true`)
induces a `(k ^ 2, k ^ 2)`-Ramsey-free lexicographic square `lexSquareAssign G` on `m ^ 2` vertices,
pulling back every depth-`d` `AC⁰`-Frege refutation of `diagRamseyCNF (k ^ 2) N` (in particular at
`N = 4 ^ (k ^ 2)`) to a depth-`max (d + 3) 4` `AC⁰`-Frege refutation of `weakPhpCNF N (m ^ 2)`. -/
theorem lexProd_diagRamsey_weakPhp_pullback {k m N d : Nat} (hk : 1 ≤ k)
    {G : Assignment (ramseyNumVars m)} (hG : (diagRamseyCNF k m).eval G = true)
    (π : AC0FregeRefutation (diagRamseyCNF (k ^ 2) N) d) :
    ∃ π' : AC0FregeRefutation (weakPhpCNF N (m ^ 2)) (max (d + 3) 4),
      π'.symbolSize ≤ pudlakPullbackFactor (k ^ 2) (k ^ 2) N (m ^ 2) * π.symbolSize :=
  ac0Frege_ramsey_to_weakPhp (lexProd_diagRamsey_sat hk hG).2 π

/-- **Direct Pullback to Standard `phpCNF M` (`ac0Frege_ramsey_to_php`):**
Since `weakPhpCNF (M + 1) M = phpCNF M` definitionally, any `(s, t)`-Ramsey-free graph `H` on `M`
vertices pulls back every depth-`d` `AC⁰`-Frege refutation of `ramseyCNF s t (M + 1)` to a
depth-`max (d + 3) 4` `AC⁰`-Frege refutation of `phpCNF M`. -/
theorem ac0Frege_ramsey_to_php {s t M d : Nat}
    {H : Assignment (ramseyNumVars M)} (hH : (ramseyCNF s t M).eval H = true)
    (π : AC0FregeRefutation (ramseyCNF s t (M + 1)) d) :
    ∃ π' : AC0FregeRefutation (phpCNF M) (max (d + 3) 4),
      π'.symbolSize ≤ pudlakPullbackFactor s t (M + 1) M * π.symbolSize :=
  ac0Frege_ramsey_to_weakPhp hH π

/-- **General `DAGResProof` Pullback to Depth-`4` `AC⁰`-Frege `PHP` (`dagRes_ramsey_to_ac0Frege_php`):**
Every general DAG Resolution refutation `π : DAGResProof (ramseyCNF s t (M + 1))` compiles (given an
`(s, t)`-Ramsey-free graph `H` on `M` vertices) into a depth-`4` `AC⁰`-Frege refutation of `phpCNF M`. -/
theorem dagRes_ramsey_to_ac0Frege_php {s t M : Nat}
    {H : Assignment (ramseyNumVars M)} (hH : (ramseyCNF s t M).eval H = true)
    (π : DAGResProof (ramseyCNF s t (M + 1))) :
    let L := (M + 1) * (M + 1)
    ∃ π' : AC0FregeRefutation (phpCNF M) 4,
      π'.symbolSize ≤
        pudlakPullbackFactor s t (M + 1) M *
          ((π.size * (3 * L + 4) + 1) * (2 * ramseyNumVars (M + 1) + 2 * L + 5) + 1) := by
  intro L
  let res := dagRes_to_ac0Frege_depth1 π L fun c hc => ramseyCNF_clause_len_le hc
  obtain ⟨π', hπ'⟩ := ac0Frege_ramsey_to_php hH res.1
  exact ⟨π', Nat.le_trans hπ' (Nat.mul_le_mul_left _ res.2)⟩

private theorem pullbackFactor_diag_le_two_pow {K : Nat} (hK : 4 ≤ K) :
    pudlakPullbackFactor K K (diagRamseyNumber K) (diagRamseyNumber K - 1) ≤ 2 ^ (10 * K ^ 2) := by
  obtain ⟨_, hleB, hbin4, h4le, _, _⟩ := diagRamseyNumber_bounds hK
  have hN_le : diagRamseyNumber K ≤ 4 ^ K := Nat.le_trans hleB (Nat.le_trans hbin4 h4le)
  have h4K_ge : 256 ≤ 4 ^ K := Nat.pow_le_pow_right (by decide : 0 < 4) hK
  have h4K_eq : 4 ^ K = 2 ^ (2 * K) := by rw [show (4 : Nat) = 2 ^ 2 by rfl, ← Nat.pow_mul]
  have hN2 : diagRamseyNumber K + 2 ≤ 2 ^ (2 * K + 1) := by rw [Nat.pow_succ, ← h4K_eq]; omega
  have hN2_sq : (diagRamseyNumber K + 2) ^ 2 ≤ 2 ^ (4 * K + 2) := by
    rw [← show (2 ^ (2 * K + 1)) ^ 2 = 2 ^ (4 * K + 2) by
      rw [← Nat.pow_mul, show (2 * K + 1) * 2 = 4 * K + 2 by omega]]
    exact Nat.pow_le_pow_left hN2 2
  have hK2 : K + 2 ≤ 2 ^ K := by
    have hle : ∀ n : Nat, 4 ≤ n → n + 2 ≤ 2 ^ n := by
      intro n hn; induction n with
      | zero => omega
      | succ m ih =>
          by_cases hm : 4 ≤ m
          · have ihm := ih hm; rw [Nat.pow_succ]; omega
          · have hm3 : m = 3 := by omega
            subst hm3; decide
    exact hle K hK
  have hM18 : diagRamseyNumber K - 1 + 18 ≤ 2 ^ (2 * K + 1) := by rw [Nat.pow_succ, ← h4K_eq]; omega
  have hM_pow : (diagRamseyNumber K - 1 + 18) ^ (K + 9) ≤ 2 ^ ((2 * K + 1) * (K + 9)) := by
    rw [Nat.pow_mul]; exact Nat.pow_le_pow_left hM18 (K + 9)
  have hexp_le : 18 + (4 * K + 2) + K + (2 * K + 1) * (K + 9) ≤ 10 * K ^ 2 := by
    have h24 : 24 * K ≤ 6 * (K * K) := by
      have h6 := Nat.mul_le_mul_left 6 (Nat.mul_le_mul_right K hK)
      rw [← Nat.mul_assoc] at h6; exact h6
    have h29 : 29 ≤ 2 * (K * K) := by have := Nat.mul_le_mul hK hK; omega
    rw [Nat.pow_two, Nat.add_mul, Nat.mul_add, Nat.mul_add, Nat.one_mul, Nat.mul_assoc 2 K K]
    omega
  dsimp only [pudlakPullbackFactor]; rw [Nat.max_self]
  have hm := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left (2 ^ 18) hN2_sq) hK2) hM_pow
  rw [← Nat.pow_add, ← Nat.pow_add, ← Nat.pow_add] at hm
  exact Nat.le_trans hm (Nat.pow_le_pow_right (by decide) hexp_le)

/-- **Unconditional Doubly-Exponential-in-`K` Constant-Depth `AC⁰`-Frege Lower Bound on Pure
`diagRamseyCNF` (`ac0Frege_diagRamsey_exp_lb`):**
For every fixed depth `d`, setting `d' := max (d + 3) 4` and `E := 5 ^ (d' + 2)`, for every
`K ≥ 8 * E`:
1. `diagRamseyCNF K (diagRamseyNumber K)` is unsatisfiable, and
2. every depth-`d` pure `AC⁰`-Frege refutation `π` of `diagRamseyCNF K (diagRamseyNumber K)`
   satisfies `2 ^ (2 ^ (K / (2 * E))) ≤ 2 ^ (10 * K ^ 2) * π.symbolSize`. -/
theorem ac0Frege_diagRamsey_exp_lb (d : Nat) :
    let d' := max (d + 3) 4
    let E := 5 ^ (d' + 2)
    ∀ (K : Nat), 8 * E ≤ K →
      (diagRamseyCNF K (diagRamseyNumber K)).Unsatisfiable ∧
      ∀ (π : AC0FregeRefutation (diagRamseyCNF K (diagRamseyNumber K)) d),
        2 ^ (2 ^ (K / (2 * E))) ≤ 2 ^ (10 * K ^ 2) * π.symbolSize := by
  intro d' E K hK
  have hE_pos : 1 ≤ E := Nat.pow_pos (by omega)
  have hK4 : 4 ≤ K := by omega
  obtain ⟨hgt_exp, _, _, _, hunsat, ⟨H, hH⟩⟩ := diagRamseyNumber_bounds hK4
  refine ⟨hunsat, fun π => ?_⟩
  let N := diagRamseyNumber K
  let M := N - 1
  have hNM : N = M + 1 := by
    have hpos : 0 < N := Nat.lt_of_le_of_lt (Nat.zero_le _) hgt_exp
    dsimp only [M]; omega
  have hM_ge : 2 ^ (K / 2) ≤ M := by dsimp only [M, N]; omega
  let r := K / (2 * E)
  have hr4 : 4 ≤ r := (Nat.le_div_iff_mul_le (by omega : 0 < 2 * E)).mpr (by omega)
  let m₀ := 2 ^ r
  have hm₀4 : 4 ≤ m₀ := show 2 ^ 2 ≤ 2 ^ r from Nat.pow_le_pow_right (by decide) (by omega)
  have hm₀_pow : m₀ ^ E ≤ M := by
    have hrE : r * E ≤ K / 2 := by
      have h2 : 2 * (r * E) ≤ K := by
        dsimp only [r]; rw [Nat.mul_left_comm]; exact Nat.div_mul_le_self K (2 * E)
      omega
    have hpow := Nat.pow_le_pow_right (by decide : 0 < 2) hrE
    rw [Nat.pow_mul] at hpow
    exact Nat.le_trans hpow hM_ge
  have hπ_cast : ∃ π₀ : AC0FregeRefutation (ramseyCNF K K (M + 1)) d,
      π₀.symbolSize = π.symbolSize := by
    rw [← hNM]; exact ⟨π, rfl⟩
  obtain ⟨π₀, hπ₀_sz⟩ := hπ_cast
  obtain ⟨π_php, hπ_php⟩ := ac0Frege_ramsey_to_php (d := d) hH π₀
  have hlb := ac0_frege_php_exp_lower_bound_of_pow d' M m₀ hm₀4 hm₀_pow π_php
  have hfac0 := pullbackFactor_diag_le_two_pow hK4
  conv at hfac0 => lhs; arg 3; rw [show diagRamseyNumber K = diagRamseyNumber K - 1 + 1 from hNM]
  have hfac := Nat.mul_le_mul_right π.symbolSize hfac0
  rw [hπ₀_sz] at hπ_php
  exact Nat.le_trans hlb (Nat.le_trans hπ_php hfac)

/-- **Pudlák (*IPL* 2012) Unconditional Exponential `DAGRes` Lower Bound on Pure `diagRamseyCNF`
(`dagRes_diagRamsey_pudlak_lb`):**
Setting `E := 5 ^ 6 = 15625`, for every `K ≥ 8 * E`:
1. `diagRamseyCNF K (diagRamseyNumber K)` is unsatisfiable, and
2. every general DAG Resolution refutation `π : DAGResProof (diagRamseyCNF K (diagRamseyNumber K))`
   satisfies `2 ^ (2 ^ (K / (2 * E))) ≤ 2 ^ (13 * K ^ 2) * π.size`. -/
theorem dagRes_diagRamsey_pudlak_lb :
    let E := 5 ^ 6
    ∀ (K : Nat), 8 * E ≤ K →
      (diagRamseyCNF K (diagRamseyNumber K)).Unsatisfiable ∧
      ∀ (π : DAGResProof (diagRamseyCNF K (diagRamseyNumber K))),
        2 ^ (2 ^ (K / (2 * E))) ≤ 2 ^ (13 * K ^ 2) * π.size := by
  intro E K hK
  have hE_eq : 5 ^ (max (1 + 3) 4 + 2) = E := rfl
  obtain ⟨hunsat, hlb_ac0⟩ := ac0Frege_diagRamsey_exp_lb 1 K (hE_eq.symm ▸ hK)
  refine ⟨hunsat, fun π => ?_⟩
  have hK4 : 4 ≤ K := by dsimp only [E] at hK; omega
  obtain ⟨_, hleB, hbin4, h4le, _, _⟩ := diagRamseyNumber_bounds hK4
  let N := diagRamseyNumber K
  have hN_le : N ≤ 4 ^ K := Nat.le_trans hleB (Nat.le_trans hbin4 h4le)
  have h4K_eq : 4 ^ K = 2 ^ (2 * K) := by
    rw [show (4 : Nat) = 2 ^ 2 by rfl, ← Nat.pow_mul]
  let L := N * N
  let res := dagRes_to_ac0Frege_depth1 π L fun c hc => ramseyCNF_clause_len_le hc
  let ref1 := res.1
  have href1 := res.2
  have hlb := hE_eq ▸ hlb_ac0 ref1
  have hL_le : L ≤ 2 ^ (4 * K) := by
    have hm := Nat.mul_le_mul hN_le hN_le
    rw [h4K_eq, ← Nat.pow_add, show 2 * K + 2 * K = 4 * K by omega] at hm; exact hm
  have hnv_le : ramseyNumVars N ≤ L :=
    Nat.le_trans (Nat.div_le_self _ 2) (Nat.mul_le_mul_left N (Nat.sub_le N 1))
  have h4K_ge : 256 ≤ 2 ^ (4 * K) := show 2 ^ 8 ≤ 2 ^ (4 * K) from Nat.pow_le_pow_right (by decide) (by omega)
  have hπ_pos : 1 ≤ π.size := DAGResProof.one_le_size π
  have hf1 : π.size * (3 * L + 4) + 1 ≤ π.size * (4 * 2 ^ (4 * K)) :=
    Nat.le_trans (Nat.add_le_add_left hπ_pos (π.size * (3 * L + 4)))
      (by rw [← Nat.mul_succ]; exact Nat.mul_le_mul_left π.size (by omega))
  have hf2 : 2 * ramseyNumVars N + 2 * L + 5 ≤ 5 * 2 ^ (4 * K) := by omega
  have hcomp_le : ref1.symbolSize ≤ 2 ^ (3 * K ^ 2) * π.size := by
    have hprod : (π.size * (3 * L + 4) + 1) * (2 * ramseyNumVars N + 2 * L + 5) + 1 ≤
        32 * 2 ^ (8 * K) * π.size := by
      have hp1 : 1 ≤ 2 ^ (8 * K) * π.size := Nat.mul_pos (Nat.two_pow_pos _) hπ_pos
      have hm := Nat.add_le_add_right (Nat.mul_le_mul hf1 hf2) 1
      have h20 : (π.size * (4 * 2 ^ (4 * K))) * (5 * 2 ^ (4 * K)) = 20 * (2 ^ (8 * K) * π.size) := by
        have hp : 2 ^ (4 * K) * 2 ^ (4 * K) = 2 ^ (8 * K) := by
          rw [← Nat.pow_add, show 4 * K + 4 * K = 8 * K by omega]
        rw [← hp]; ring
      rw [h20] at hm; rw [Nat.mul_assoc 32]; omega
    have hexp3 : 5 + 8 * K ≤ 3 * K ^ 2 := by
      have := Nat.mul_le_mul_right K (by omega : 4 ≤ K); rw [Nat.pow_two]; omega
    have h32 : 32 * 2 ^ (8 * K) ≤ 2 ^ (3 * K ^ 2) := by
      rw [show (32 : Nat) = 2 ^ 5 by rfl, ← Nat.pow_add]
      exact Nat.pow_le_pow_right (by decide) hexp3
    exact Nat.le_trans href1 (Nat.le_trans hprod (Nat.mul_le_mul_right π.size h32))
  have hm := Nat.le_trans hlb (Nat.mul_le_mul_left (2 ^ (10 * K ^ 2)) hcomp_le)
  have hp : 2 ^ (10 * K ^ 2) * (2 ^ (3 * K ^ 2) * π.size) = 2 ^ (13 * K ^ 2) * π.size := by
    rw [← Nat.mul_assoc, ← Nat.pow_add, show 10 * K ^ 2 + 3 * K ^ 2 = 13 * K ^ 2 by omega]
  exact hp ▸ hm

private theorem cube_le_two_pow_of_ge_ten : ∀ r : Nat, 10 ≤ r → r ^ 3 ≤ 2 ^ r
  | 0, h | 1, h | 2, h | 3, h | 4, h | 5, h | 6, h | 7, h | 8, h | 9, h => by omega
  | 10, _ => by decide
  | r + 11, _ => by
      have ih := cube_le_two_pow_of_ge_ten (r + 10) (by omega)
      have hstep : (r + 11) ^ 3 ≤ 2 * (r + 10) ^ 3 := by
        have h1 : (r + 11) ^ 3 = (r + 10) ^ 3 + 3 * (r + 10) ^ 2 + 3 * (r + 10) + 1 := by ring
        have h2 : 3 * (r + 10) ^ 2 + 3 * (r + 10) + 1 ≤ (r + 10) ^ 3 := by
          have hge : 10 ≤ r + 10 := by omega
          have hsq : 4 * (r + 10) ^ 2 ≤ (r + 10) ^ 3 := by
            rw [show (r + 10) ^ 3 = (r + 10) * (r + 10) ^ 2 by ring]
            exact Nat.mul_le_mul_right _ (by omega)
          have hlin : 3 * (r + 10) + 1 ≤ (r + 10) ^ 2 := by
            have := Nat.mul_le_mul_right (r + 10) hge; rw [Nat.pow_two]; omega
          omega
        omega
      have hp2 : 2 ^ (r + 11) = 2 * 2 ^ (r + 10) := by
        rw [show r + 11 = (r + 10) + 1 by omega, Nat.pow_succ]; ring
      rw [hp2]
      exact Nat.le_trans hstep (Nat.mul_le_mul_left 2 ih)

private theorem diagRamseyCNF_len_plus_two_le {K : Nat} (hK : 4 ≤ K) :
    (diagRamseyCNF K (diagRamseyNumber K)).length + 2 ≤ 2 ^ (3 * K ^ 2) := by
  obtain ⟨_, hleB, hbin4, h4le, _, _⟩ := diagRamseyNumber_bounds hK
  have hN_le : diagRamseyNumber K ≤ 4 ^ K := Nat.le_trans hleB (Nat.le_trans hbin4 h4le)
  have h4K : (4 ^ K) ^ K = 2 ^ (2 * K ^ 2) := by
    rw [show (4 : Nat) = 2 ^ 2 by rfl, ← Nat.pow_mul, ← Nat.pow_mul]; congr 1; ring
  have hch : Nat.choose (diagRamseyNumber K) K ≤ 2 ^ (2 * K ^ 2) :=
    h4K ▸ Nat.le_trans (choose_le_pow _ K) (Nat.pow_le_pow_left hN_le K)
  rw [length_diagRamseyCNF]
  have hK2 : 4 ≤ K ^ 2 := by
    rw [Nat.pow_two]; exact Nat.le_trans (by decide : 4 ≤ 4 * 4) (Nat.mul_le_mul hK hK)
  have hge4 : 4 ≤ 2 ^ (2 * K ^ 2) := show 2 ^ 2 ≤ 2 ^ (2 * K ^ 2) from Nat.pow_le_pow_right (by decide) (by omega)
  have h2pow : 4 * 2 ^ (2 * K ^ 2) ≤ 2 ^ (3 * K ^ 2) := by
    rw [show (4 : Nat) = 2 ^ 2 by rfl, ← Nat.pow_add]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  omega

/-- **Super-Polynomial-in-`|CNF|` Constant-Depth `AC⁰`-Frege Lower Bound on `diagRamseyCNF`
(`ac0Frege_diagRamsey_superpoly_in_cnfSize`):**
For every fixed depth `d` and every polynomial `(C, D)`, there exists `K ≥ 4` such that
`diagRamseyCNF K (diagRamseyNumber K)` is unsatisfiable and every depth-`d` `AC⁰`-Frege refutation
`π` satisfies `C * ((diagRamseyCNF K (diagRamseyNumber K)).length + 2) ^ D < π.symbolSize`. -/
theorem ac0Frege_diagRamsey_superpoly_in_cnfSize (d C D : Nat) :
    ∃ K : Nat, 4 ≤ K ∧
      (diagRamseyCNF K (diagRamseyNumber K)).Unsatisfiable ∧
      ∀ (π : AC0FregeRefutation (diagRamseyCNF K (diagRamseyNumber K)) d),
        C * ((diagRamseyCNF K (diagRamseyNumber K)).length + 2) ^ D < π.symbolSize := by
  let d' := max (d + 3) 4
  let E := 5 ^ (d' + 2)
  have hE_pos : 1 ≤ E := Nat.pow_pos (by omega)
  let A := (11 + 3 * D + C) * (4 * E * E)
  let r := max 10 A
  let K := 2 * E * r
  have hr10 : 10 ≤ r := Nat.le_max_left 10 A
  have hrA : A ≤ r := Nat.le_max_right 10 A
  have hK_8E : 8 * E ≤ K := by
    have h8 : 8 * E ≤ 10 * (2 * E) := by
      rw [← Nat.mul_assoc]; exact Nat.mul_le_mul_right E (by decide)
    exact Nat.le_trans h8
      (by dsimp only [K]; rw [Nat.mul_comm (2 * E) r]; exact Nat.mul_le_mul_right (2 * E) hr10)
  have hK4 : 4 ≤ K := by omega
  obtain ⟨hunsat, hlb⟩ := ac0Frege_diagRamsey_exp_lb d K hK_8E
  refine ⟨K, hK4, hunsat, fun π => ?_⟩
  have hdiv : K / (2 * E) = r := by
    dsimp only [K]; rw [Nat.mul_comm (2 * E) r]; exact Nat.mul_div_cancel r (by omega : 0 < 2 * E)
  have hlb_r : 2 ^ (2 ^ r) ≤ 2 ^ (10 * K ^ 2) * π.symbolSize := hdiv ▸ hlb π
  by_contra hnot_lt
  have hπ_le : π.symbolSize ≤ C * ((diagRamseyCNF K (diagRamseyNumber K)).length + 2) ^ D := by omega
  have hlenD : ((diagRamseyCNF K (diagRamseyNumber K)).length + 2) ^ D ≤ 2 ^ (3 * D * K ^ 2) := by
    rw [Nat.mul_right_comm 3 D, Nat.pow_mul]
    exact Nat.pow_le_pow_left (diagRamseyCNF_len_plus_two_le hK4) D
  have hprod_lt : 2 ^ (10 * K ^ 2) * π.symbolSize < 2 ^ ((11 + 3 * D + C) * K ^ 2) := by
    have hK2_pos : 1 ≤ K ^ 2 := Nat.pow_pos (by omega)
    have hexp_le : 10 * K ^ 2 + C + 3 * D * K ^ 2 ≤ (11 + 3 * D + C) * K ^ 2 := by
      have hCK : C ≤ C * K ^ 2 := Nat.le_mul_of_pos_right C hK2_pos
      rw [Nat.add_mul, Nat.add_mul, Nat.mul_assoc 3 D]; omega
    have hlt := Nat.lt_of_le_of_lt
      (Nat.mul_le_mul_left (2 ^ (10 * K ^ 2)) (Nat.le_trans hπ_le (Nat.mul_le_mul_left C hlenD)))
      (Nat.mul_lt_mul_of_pos_left
        (Nat.mul_lt_mul_of_pos_right Nat.lt_two_pow_self (Nat.two_pow_pos _)) (Nat.two_pow_pos _))
    rw [← Nat.mul_assoc, ← Nat.pow_add, ← Nat.pow_add] at hlt
    exact Nat.lt_of_lt_of_le hlt (Nat.pow_le_pow_right (by decide) hexp_le)
  have hexp_r : (11 + 3 * D + C) * K ^ 2 ≤ 2 ^ r := by
    have hK2 : K ^ 2 = 4 * E * E * r ^ 2 := by dsimp only [K]; ring
    rw [hK2, ← Nat.mul_assoc]
    exact Nat.le_trans (Nat.mul_le_mul_right _ hrA)
      (by rw [show r * r ^ 2 = r ^ 3 by ring]; exact cube_le_two_pow_of_ge_ten r hr10)
  have hpow_le : 2 ^ ((11 + 3 * D + C) * K ^ 2) ≤ 2 ^ (2 ^ r) :=
    Nat.pow_le_pow_right (by decide) hexp_r
  exact absurd (Nat.lt_of_lt_of_le hprod_lt hpow_le) (Nat.not_lt.mpr hlb_r)

/-- **Super-Polynomial-in-`|CNF|` General `DAGRes` Lower Bound on `diagRamseyCNF`
(`dagRes_diagRamsey_superpoly_in_cnfSize`):**
For every polynomial `(C, D)`, there exists `K ≥ 4` such that `diagRamseyCNF K (diagRamseyNumber K)`
is unsatisfiable and every `DAGResProof` `π` satisfies
`C * ((diagRamseyCNF K (diagRamseyNumber K)).length + 2) ^ D < π.size`. -/
theorem dagRes_diagRamsey_superpoly_in_cnfSize (C D : Nat) :
    ∃ K : Nat, 4 ≤ K ∧
      (diagRamseyCNF K (diagRamseyNumber K)).Unsatisfiable ∧
      ∀ (π : DAGResProof (diagRamseyCNF K (diagRamseyNumber K))),
        C * ((diagRamseyCNF K (diagRamseyNumber K)).length + 2) ^ D < π.size := by
  let E := 5 ^ 6
  have hE_pos : 1 ≤ E := by decide
  let A := (14 + 3 * D + C) * (4 * E * E)
  let r := max 10 A
  let K := 2 * E * r
  have hr10 : 10 ≤ r := Nat.le_max_left 10 A
  have hrA : A ≤ r := Nat.le_max_right 10 A
  have hK_8E : 8 * E ≤ K := by
    have h8 : 8 * E ≤ 10 * (2 * E) := by
      rw [← Nat.mul_assoc]; exact Nat.mul_le_mul_right E (by decide)
    exact Nat.le_trans h8
      (by dsimp only [K]; rw [Nat.mul_comm (2 * E) r]; exact Nat.mul_le_mul_right (2 * E) hr10)
  have hK4 : 4 ≤ K := by omega
  obtain ⟨hunsat, hlb⟩ := dagRes_diagRamsey_pudlak_lb K hK_8E
  refine ⟨K, hK4, hunsat, fun π => ?_⟩
  have hdiv : K / (2 * E) = r := by
    dsimp only [K]; rw [Nat.mul_comm (2 * E) r]; exact Nat.mul_div_cancel r (by omega : 0 < 2 * E)
  have hlb_r : 2 ^ (2 ^ r) ≤ 2 ^ (13 * K ^ 2) * π.size := hdiv ▸ hlb π
  by_contra hnot_lt
  have hπ_le : π.size ≤ C * ((diagRamseyCNF K (diagRamseyNumber K)).length + 2) ^ D := by omega
  have hlenD : ((diagRamseyCNF K (diagRamseyNumber K)).length + 2) ^ D ≤ 2 ^ (3 * D * K ^ 2) := by
    rw [Nat.mul_right_comm 3 D, Nat.pow_mul]
    exact Nat.pow_le_pow_left (diagRamseyCNF_len_plus_two_le hK4) D
  have hprod_lt : 2 ^ (13 * K ^ 2) * π.size < 2 ^ ((14 + 3 * D + C) * K ^ 2) := by
    have hK2_pos : 1 ≤ K ^ 2 := Nat.pow_pos (by omega)
    have hexp_le : 13 * K ^ 2 + C + 3 * D * K ^ 2 ≤ (14 + 3 * D + C) * K ^ 2 := by
      have hCK : C ≤ C * K ^ 2 := Nat.le_mul_of_pos_right C hK2_pos
      rw [Nat.add_mul, Nat.add_mul, Nat.mul_assoc 3 D]; omega
    have hlt := Nat.lt_of_le_of_lt
      (Nat.mul_le_mul_left (2 ^ (13 * K ^ 2)) (Nat.le_trans hπ_le (Nat.mul_le_mul_left C hlenD)))
      (Nat.mul_lt_mul_of_pos_left
        (Nat.mul_lt_mul_of_pos_right Nat.lt_two_pow_self (Nat.two_pow_pos _)) (Nat.two_pow_pos _))
    rw [← Nat.mul_assoc, ← Nat.pow_add, ← Nat.pow_add] at hlt
    exact Nat.lt_of_lt_of_le hlt (Nat.pow_le_pow_right (by decide) hexp_le)
  have hexp_r : (14 + 3 * D + C) * K ^ 2 ≤ 2 ^ r := by
    have hK2 : K ^ 2 = 4 * E * E * r ^ 2 := by dsimp only [K]; ring
    rw [hK2, ← Nat.mul_assoc]
    exact Nat.le_trans (Nat.mul_le_mul_right _ hrA)
      (by rw [show r * r ^ 2 = r ^ 3 by ring]; exact cube_le_two_pow_of_ge_ten r hr10)
  have hpow_le : 2 ^ ((14 + 3 * D + C) * K ^ 2) ≤ 2 ^ (2 ^ r) :=
    Nat.pow_le_pow_right (by decide) hexp_r
  exact absurd (Nat.lt_of_lt_of_le hprod_lt hpow_le) (Nat.not_lt.mpr hlb_r)

/-- **Unified Propositional Ramsey Proof-Complexity Separation
(`ramsey_resolution_vs_frege_separation`):**
1. **Polynomial-size `TC⁰`-Frege & `Frege` upper bounds** (`tc0Frege_proves_diagRamsey_poly`,
   `frege_proves_diagRamsey_poly`): for every `k` and `N ≥ 4 ^ k`, `diagRamseyCNF k N` admits
   polynomial-in-`|CNF|` refutations in depth-`2` `TC⁰`-Frege and unrestricted `Frege`.
2. **Super-polynomial & doubly-exponential-in-`K` `DAGRes` & `AC⁰`-Frege lower bounds**
   (`dagRes_diagRamsey_superpoly_in_cnfSize`, `ac0Frege_diagRamsey_superpoly_in_cnfSize`):
   no polynomial in `|diagRamseyCNF K (diagRamseyNumber K)|` bounds `DAGResProof` size or
   depth-`d` `AC⁰`-Frege symbol size. -/
theorem ramsey_resolution_vs_frege_separation :
    (∀ k N : Nat, 4 ^ k ≤ N →
      ∃ π : PKTRefutation (diagRamseyCNF k N) 2,
        π.symbolSize ≤ 5000000 * ((diagRamseyCNF k N).length + 2) ^ 18) ∧
    (∀ k N : Nat, 4 ^ k ≤ N →
      ∃ π : FregeRefutation (diagRamseyCNF k N),
        π.symbolSize ≤ 2 ^ 77 * (2 ^ 23) ^ 34 * (((diagRamseyCNF k N).length + 2) ^ 18) ^ 34) ∧
    (∀ C D : Nat, ∃ K : Nat, 4 ≤ K ∧
      (diagRamseyCNF K (diagRamseyNumber K)).Unsatisfiable ∧
      ∀ π : DAGResProof (diagRamseyCNF K (diagRamseyNumber K)),
        C * ((diagRamseyCNF K (diagRamseyNumber K)).length + 2) ^ D < π.size) ∧
    (∀ d C D : Nat, ∃ K : Nat, 4 ≤ K ∧
      (diagRamseyCNF K (diagRamseyNumber K)).Unsatisfiable ∧
      ∀ π : AC0FregeRefutation (diagRamseyCNF K (diagRamseyNumber K)) d,
        C * ((diagRamseyCNF K (diagRamseyNumber K)).length + 2) ^ D < π.symbolSize) :=
  ⟨tc0Frege_proves_diagRamsey_poly, frege_proves_diagRamsey_poly,
   dagRes_diagRamsey_superpoly_in_cnfSize, ac0Frege_diagRamsey_superpoly_in_cnfSize⟩

end PNP.RamseyResolutionAndFregeBounds
