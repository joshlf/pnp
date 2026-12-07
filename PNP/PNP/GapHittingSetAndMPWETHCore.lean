/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.ProofAutomatabilityCore
import PNP.TreeResBeamePitassiAutomator
import PNP.ProofAutomatabilityAlgorithmsAtlas
import PNP.AlekhnovichRazborovWPHardness
import PNP.IPZSERFReductionsAndETHSETH
import PNP.DAGResolutionVerifier
import PNP.ResKVerifierCore
import PNP.AlgebraicProofVerifiers

/-!
# `(k, k²)` Gap-Hitting-Set and Mertz–Pitassi–Wei (`ICALP 2019`) `ETH` Non-Automatability Core

This module formalizes the combinatorial `(k, k²)` Gap-Hitting-Set core and the
superpolynomial `ETH` non-automatability framework of Ian Mertz, Toniann Pitassi, and
Yuanhao Wei (*ICALP 2019*, *"Short Proofs Are Hard to Find"*,
`doi:10.4230/LIPIcs.ICALP.2019.84`), strengthening Alekhnovich–Razborov (`W[P]`-hardness)
and complementing Atserias–Müller (*FOCS 2019*, `doi:10.1109/FOCS.2019.00038`) and
Beame–Pitassi (`FOCS 1996`) quasi-polynomial tree-resolution automation:

1. **Set Systems & `(k, k²)` Gap-Hitting-Set (`SetSystem`, `GapHSYes`, `GapHSNo`):**
   Defines finite hypergraphs / set systems over `Fin U`, computable hitting-set checking,
   minimum hitting-set existence predicates, and the disjoint `(k, k²)` gap promise sets.
2. **Gated Hitting-Set CNF Encoding & Unconditional Short-vs-Long Tree-Resolution Gap:**
   Constructs `hsGatedCNF H` on `U + m` variables. Whenever `H` has a hitting set `S` of
   size `k`, `hsGatedCNF H` has an explicit `TreeResProof` of size `≤ 4 * m + 1` touching
   at most `k` distinct universe-input clauses (`hsGatedCNF_yes_short_treeRes`). Conversely,
   every sound `TreeResProof` of `hsGatedCNF H` must use universe-input leaves forming a
   hitting set of `H` (`hsGatedCNF_treeRes_usedX_isHittingSet`), forcing at least `k² + 1`
   distinct universe-input leaves on every `GapHSNo H k` instance. Includes kernel-checked
   concrete `decide` witnesses (`smallYesHS` vs. `smallNoHS`).
3. **Superpolynomial `n^{f(n)}`-Automatability & `o((log log n)^{1/7 - ε})` Growth:**
   Generalizes `PNP.ProofAutomatabilityCore.Automatable` to `SuperpolyAutomatable V f`
   and defines the exact natural-number growth predicate `SubDoubleLogSeventhGrowth f εNum εDen`
   capturing `f(n) = o((log₂ log₂ n)^{1/7 - ε})`, proving both that every constant exponent
   satisfies it and that it grows strictly slower than Beame–Pitassi's `O(log S)` budget.
4. **Mertz–Pitassi–Wei `ETH` Non-Automatability & Beame–Pitassi Contrast:**
   Proves that under `PNP.IPZSERFReductionsAndETHSETH.ETH M`, none of `TreeRes`, `DAGRes`,
   `PC`, `PCR`, or `Res(r)` is `n^{f(n)}`-automatable for any `f(n) = o((log log n)^{1/7 - ε})`
   (`ε > 0`) carrying the MPW `(k, k²)` Gap-Hitting-Set bridge, and directly contrasts this
   ceiling with `PNP.TreeResBeamePitassiAutomator.beamePitassi_quasipoly_automates_treeRes`.

## Prior Art & Attribution

- Ian Mertz, Toniann Pitassi, and Yuanhao Wei (*ICALP 2019*), *"Short Proofs Are Hard to
  Find"*, `doi:10.4230/LIPIcs.ICALP.2019.84`.
- Albert Atserias and Moritz Müller (*FOCS 2019*), *"Automating Resolution is NP-Hard"*,
  `doi:10.1109/FOCS.2019.00038`.
- Explicitly credits `https://github.com/facebookresearch/atlas-lean` (`mpw-tree-eth.md`),
  which provides an informal markdown roadmap only (zero Lean source files).
-/

set_option autoImplicit false

namespace PNP.GapHittingSetAndMPWETHCore

open PNP.SATCertificate
open PNP.OptimalProofSystems
open PNP.ProofAutomatabilityCore
open PNP.HeytingFPBinaryBridge (evalTransducer evalTransducer_spec)
open PNP.PigeonholeTreeResolution hiding Word
open PNP.TreeResBeamePitassiAutomator
open PNP.IPZSERFReductionsAndETHSETH

/-! ## Section 1: Set Systems and `(k, k²)` Gap-Hitting-Set -/

/-- A finite set system (hypergraph) with `m` hyperedges over universe `Fin U`. -/
structure SetSystem (U m : Nat) where
  -- List of universe elements contained in hyperedge `j`.
  edge : Fin m → List (Fin U)

/-- Every hyperedge of `H` contains at least one universe element. -/
def SetSystem.AllNonempty {U m : Nat} (H : SetSystem U m) : Prop :=
  ∀ j : Fin m, H.edge j ≠ []

/-- Computable check that a list `S` hits hyperedge `j` of `H`. -/
def hitsEdge {U m : Nat} (H : SetSystem U m) (S : List (Fin U)) (j : Fin m) : Bool :=
  (H.edge j).any fun u => S.contains u

/-- Computable check that a list `S` is a hitting set for all `m` hyperedges of `H`. -/
def isHittingSetBool {U m : Nat} (H : SetSystem U m) (S : List (Fin U)) : Bool :=
  (List.finRange m).all (hitsEdge H S)

/-- Specification of `hitsEdge`: `true` iff some `u ∈ H.edge j` lies in `S`. -/
theorem hitsEdge_eq_true_iff {U m : Nat} (H : SetSystem U m) (S : List (Fin U)) (j : Fin m) :
    hitsEdge H S j = true ↔ ∃ u ∈ H.edge j, u ∈ S := by
  dsimp only [hitsEdge]
  rw [List.any_eq_true]
  constructor
  · rintro ⟨u, hu, hmem⟩
    exact ⟨u, hu, List.elem_iff.mp hmem⟩
  · rintro ⟨u, hu, hmem⟩
    exact ⟨u, hu, List.elem_iff.mpr hmem⟩

/-- Specification of `isHittingSetBool`: `true` iff `S` intersects every hyperedge of `H`. -/
theorem isHittingSetBool_eq_true_iff {U m : Nat} (H : SetSystem U m) (S : List (Fin U)) :
    isHittingSetBool H S = true ↔ ∀ j : Fin m, ∃ u ∈ H.edge j, u ∈ S := by
  dsimp only [isHittingSetBool]
  rw [List.all_eq_true]
  constructor
  · intro h j
    exact (hitsEdge_eq_true_iff H S j).mp (h j (List.mem_finRange j))
  · intro h j _
    exact (hitsEdge_eq_true_iff H S j).mpr (h j)

/-- Propositional hitting-set predicate for a finite set `S : Finset (Fin U)`. -/
def IsHittingSet {U m : Nat} (H : SetSystem U m) (S : Finset (Fin U)) : Prop :=
  ∀ j : Fin m, ∃ u ∈ S, u ∈ H.edge j

/-- `H` has a hitting set of cardinality at most `k`. -/
def HasHittingSetOfSize {U m : Nat} (H : SetSystem U m) (k : Nat) : Prop :=
  ∃ S : Finset (Fin U), S.card ≤ k ∧ IsHittingSet H S

/-- Decidability of `IsHittingSet H S` over finite hypergraphs. -/
instance instDecidableIsHittingSet {U m : Nat} (H : SetSystem U m) (S : Finset (Fin U)) :
    Decidable (IsHittingSet H S) := by
  unfold IsHittingSet
  infer_instance

/-- Decidability of `HasHittingSetOfSize H k` over finite hypergraphs. -/
instance instDecidableHasHittingSetOfSize {U m : Nat} (H : SetSystem U m) (k : Nat) :
    Decidable (HasHittingSetOfSize H k) := by
  unfold HasHittingSetOfSize
  infer_instance

/-- Monotonicity of `HasHittingSetOfSize` in the size bound. -/
theorem HasHittingSetOfSize.mono {U m k k' : Nat} {H : SetSystem U m}
    (h : HasHittingSetOfSize H k) (hle : k ≤ k') : HasHittingSetOfSize H k' := by
  obtain ⟨S, hcard, hhit⟩ := h
  exact ⟨S, Nat.le_trans hcard hle, hhit⟩

/-- Converting a list hitting set `S` into a `Finset` hitting set of size `≤ S.length`. -/
theorem hasHittingSetOfSize_of_list {U m : Nat} {H : SetSystem U m} {S : List (Fin U)}
    (h : isHittingSetBool H S = true) : HasHittingSetOfSize H S.length := by
  refine ⟨S.toFinset, List.toFinset_card_le S, fun j => ?_⟩
  obtain ⟨u, hue, huS⟩ := (isHittingSetBool_eq_true_iff H S).mp h j
  exact ⟨u, List.mem_toFinset.mpr huS, hue⟩

/-- YES instances of `(k, k²)` Gap-Hitting-Set: `H` has a hitting set of size `≤ k`. -/
def GapHSYes {U m : Nat} (H : SetSystem U m) (k : Nat) : Prop :=
  HasHittingSetOfSize H k

/-- NO instances of `(k, k²)` Gap-Hitting-Set: every hitting set of `H` has size `> k²`. -/
def GapHSNo {U m : Nat} (H : SetSystem U m) (k : Nat) : Prop :=
  ¬ HasHittingSetOfSize H (k * k)

/-- Decidability of `GapHSYes` over finite hypergraphs. -/
instance instDecidableGapHSYes {U m : Nat} (H : SetSystem U m) (k : Nat) :
    Decidable (GapHSYes H k) := by
  unfold GapHSYes
  infer_instance

/-- Decidability of `GapHSNo` over finite hypergraphs. -/
instance instDecidableGapHSNo {U m : Nat} (H : SetSystem U m) (k : Nat) :
    Decidable (GapHSNo H k) := by
  unfold GapHSNo
  infer_instance

/-- For every `k ≥ 1`, the `(k, k²)` Gap-Hitting-Set promise sets `GapHSYes` and `GapHSNo`
are disjoint. -/
theorem gapHS_disjoint {U m k : Nat} (hk : 1 ≤ k) {H : SetSystem U m}
    (hy : GapHSYes H k) (hn : GapHSNo H k) : False := by
  have hle : k ≤ k * k := by
    calc k = k * 1 := (Nat.mul_one k).symm
      _ ≤ k * k := Nat.mul_le_mul_left k hk
  exact hn (hy.mono hle)

/-! ## Section 2: Gated Hitting-Set CNF Encoding and Unconditional Refutation Gap -/

/-- Universe variable `x_u` inside the `U + m` variable space of `hsGatedCNF`. -/
def hsXVar (U m : Nat) (u : Fin U) : Fin (U + m) :=
  ⟨u.val, Nat.lt_of_lt_of_le u.isLt (Nat.le_add_right U m)⟩

/-- Hyperedge indicator variable `y_j` inside the `U + m` variable space of `hsGatedCNF`. -/
def hsYVar (U m : Nat) (j : Fin m) : Fin (U + m) :=
  ⟨U + j.val, Nat.add_lt_add_left j.isLt U⟩

/-- `hsXVar` is injective. -/
theorem hsXVar_inj {U m : Nat} {u₁ u₂ : Fin U} (h : hsXVar U m u₁ = hsXVar U m u₂) :
    u₁ = u₂ := by
  apply Fin.ext
  have hv := congrArg Fin.val h
  exact hv

/-- `hsYVar` is injective. -/
theorem hsYVar_inj {U m : Nat} {j₁ j₂ : Fin m} (h : hsYVar U m j₁ = hsYVar U m j₂) :
    j₁ = j₂ := by
  apply Fin.ext
  have hv := congrArg Fin.val h
  dsimp only [hsYVar] at hv
  omega

/-- Universe variables and hyperedge variables are disjoint. -/
theorem hsXVar_ne_hsYVar {U m : Nat} (u : Fin U) (j : Fin m) :
    hsXVar U m u ≠ hsYVar U m j := by
  intro h
  have hv := congrArg Fin.val h
  dsimp only [hsXVar, hsYVar] at hv
  omega

/-- Unit input clause `[+x_u]` asserting universe element `u` is available. -/
def hsUnitXClause (U m : Nat) (u : Fin U) : Clause (U + m) :=
  [⟨hsXVar U m u, true⟩]

/-- Gate clause `[-x_u, +y_j]` asserting that choosing `u ∈ H.edge j` activates `y_j`. -/
def hsGateClause (U m : Nat) (u : Fin U) (j : Fin m) : Clause (U + m) :=
  [⟨hsXVar U m u, false⟩, ⟨hsYVar U m j, true⟩]

/-- All-edges contradiction clause `[-y_0, ..., -y_{m-1}]`. -/
def hsContraClause (U m : Nat) : Clause (U + m) :=
  (List.finRange m).map fun j => ⟨hsYVar U m j, false⟩

/-- All unit universe-input clauses of `hsGatedCNF`. -/
def hsUnitXClauses (U m : Nat) : CNF (U + m) :=
  (List.finRange U).map (hsUnitXClause U m)

/-- All gate clauses of `hsGatedCNF H`. -/
def hsGateClauses {U m : Nat} (H : SetSystem U m) : CNF (U + m) :=
  (List.finRange m).flatMap fun j => (H.edge j).map fun u => hsGateClause U m u j

/-- Gated Hitting-Set CNF encoding `hsGatedCNF H`: unit clauses `+x_u` for `u < U`,
implication clauses `¬x_u ∨ y_j` for `u ∈ H.edge j`, and the contradiction clause
`⋁_j ¬y_j`. -/
def hsGatedCNF {U m : Nat} (H : SetSystem U m) : CNF (U + m) :=
  hsUnitXClauses U m ++ hsGateClauses H ++ [hsContraClause U m]

/-- Membership of each unit clause `hsUnitXClause U m u` in `hsGatedCNF H`. -/
theorem hsUnitXClause_mem {U m : Nat} (H : SetSystem U m) (u : Fin U) :
    hsUnitXClause U m u ∈ hsGatedCNF H := by
  apply List.mem_append_left
  apply List.mem_append_left
  exact List.mem_map.mpr ⟨u, List.mem_finRange u, rfl⟩

/-- Membership of each gate clause `hsGateClause U m u j` in `hsGatedCNF H`. -/
theorem hsGateClause_mem {U m : Nat} (H : SetSystem U m) {j : Fin m} {u : Fin U}
    (hu : u ∈ H.edge j) : hsGateClause U m u j ∈ hsGatedCNF H := by
  apply List.mem_append_left
  apply List.mem_append_right
  exact List.mem_flatMap.mpr ⟨j, List.mem_finRange j, List.mem_map.mpr ⟨u, hu, rfl⟩⟩

/-- Membership of the contradiction clause `hsContraClause U m` in `hsGatedCNF H`. -/
theorem hsContraClause_mem {U m : Nat} (H : SetSystem U m) :
    hsContraClause U m ∈ hsGatedCNF H := by
  apply List.mem_append_right
  exact List.mem_singleton.mpr rfl

/-- Whenever every hyperedge of `H` is nonempty, `hsGatedCNF H` is unsatisfiable. -/
theorem hsGatedCNF_unsat {U m : Nat} (H : SetSystem U m) (hne : H.AllNonempty) :
    (hsGatedCNF H).Unsatisfiable := by
  intro a
  cases hev : (hsGatedCNF H).eval a with
  | false => rfl
  | true =>
      exfalso
      rw [CNF.eval_eq_true_iff] at hev
      have hx : ∀ u : Fin U, a (hsXVar U m u) = true := by
        intro u
        have hc := hev _ (hsUnitXClause_mem H u)
        rw [Clause.eval_eq_true_iff] at hc
        obtain ⟨l, hl, hle⟩ := hc
        simp only [hsUnitXClause, List.mem_singleton] at hl
        subst hl
        simpa [Lit.eval] using hle
      have hy : ∀ j : Fin m, a (hsYVar U m j) = true := by
        intro j
        cases hne_j : H.edge j with
        | nil => exact absurd hne_j (hne j)
        | cons u us =>
            have hu : u ∈ H.edge j := by rw [hne_j]; exact List.mem_cons_self
            have hc := hev _ (hsGateClause_mem H hu)
            rw [Clause.eval_eq_true_iff] at hc
            obtain ⟨l, hl, hle⟩ := hc
            simp only [hsGateClause, List.mem_cons] at hl
            rcases hl with rfl | hrest
            · simp [Lit.eval, hx u] at hle
            · rcases hrest with rfl | hnil
              · simpa [Lit.eval] using hle
              · cases hnil
      have hcon := hev _ (hsContraClause_mem H)
      rw [Clause.eval_eq_true_iff] at hcon
      obtain ⟨l, hl, hle⟩ := hcon
      simp only [hsContraClause, List.mem_map, List.mem_finRange, true_and] at hl
      obtain ⟨j, rfl⟩ := hl
      simp [Lit.eval, hy j] at hle

/-- Collect the list of all clauses appearing at leaves of a `TreeResTree`. -/
def treeLeafClauses {n : Nat} : TreeResTree n → List (Clause n)
  | .leaf c => [c]
  | .resolve _ _ l r => treeLeafClauses l ++ treeLeafClauses r

/-- Every leaf clause of a valid `TreeResTree` belongs to `cnf`. -/
theorem treeLeafClauses_subset_of_valid {n : Nat} {cnf : CNF n} {t : TreeResTree n}
    (hv : t.isValid cnf = true) : ∀ c ∈ treeLeafClauses t, c ∈ cnf := by
  induction t with
  | leaf c =>
      intro c' hc'
      simp only [treeLeafClauses, List.mem_singleton] at hc'
      subst hc'
      exact of_decide_eq_true hv
  | resolve v c l r ihL ihR =>
      simp only [TreeResTree.isValid, Bool.and_eq_true] at hv
      intro c' hc'
      rcases List.mem_append.mp hc' with hL | hR
      · exact ihL hv.1.1.1.1.1 c' hL
      · exact ihR hv.1.1.1.1.2 c' hR

/-- Soundness restricted to the leaf clauses actually used by a `TreeResTree`: any assignment
satisfying every clause in `treeLeafClauses t` also satisfies `t.rootClause`. -/
theorem eval_rootClause_of_treeLeafClauses {n : Nat} {cnf : CNF n} {t : TreeResTree n}
    (hv : t.isValid cnf = true) (a : PNP.FiniteSearch.Assignment n)
    (hall : ∀ c ∈ treeLeafClauses t, c.eval a = true) :
    t.rootClause.eval a = true := by
  induction t with
  | leaf c =>
      exact hall c (by simp [treeLeafClauses])
  | resolve v c l r ihL ihR =>
      simp only [TreeResTree.isValid, Bool.and_eq_true] at hv
      have hL : l.rootClause.eval a = true :=
        ihL hv.1.1.1.1.1 (fun d hd => hall d (List.mem_append_left _ hd))
      have hR : r.rootClause.eval a = true :=
        ihR hv.1.1.1.1.2 (fun d hd => hall d (List.mem_append_right _ hd))
      have hsubL : ∀ lt ∈ l.rootClause,
          lt ≠ ⟨v, true⟩ → lt ∈ c := by
        intro lt hlt hne
        have ha := List.all_eq_true.mp hv.1.2 lt hlt
        simp only [Bool.or_eq_true, decide_eq_true_eq] at ha
        rcases ha with hEq | hMem
        · exact absurd hEq hne
        · exact hMem
      have hsubR : ∀ lt ∈ r.rootClause,
          lt ≠ ⟨v, false⟩ → lt ∈ c := by
        intro lt hlt hne
        have ha := List.all_eq_true.mp hv.2 lt hlt
        simp only [Bool.or_eq_true, decide_eq_true_eq] at ha
        rcases ha with hEq | hMem
        · exact absurd hEq hne
        · exact hMem
      rw [TreeResTree.rootClause, Clause.eval_eq_true_iff]
      cases hav : a v with
      | false =>
          rw [Clause.eval_eq_true_iff] at hL
          obtain ⟨lt, hlt, hle⟩ := hL
          refine ⟨lt, hsubL lt hlt ?_, hle⟩
          intro heq
          subst heq
          simp [Lit.eval, hav] at hle
      | true =>
          rw [Clause.eval_eq_true_iff] at hR
          obtain ⟨lt, hlt, hle⟩ := hR
          refine ⟨lt, hsubR lt hlt ?_, hle⟩
          intro heq
          subst heq
          simp [Lit.eval, hav] at hle

/-- The set of universe elements `u : Fin U` whose unit clause `[+x_u]` appears as a leaf in `t`. -/
def usedXVars {U m : Nat} (t : TreeResTree (U + m)) : Finset (Fin U) :=
  Finset.univ.filter fun u : Fin U => hsUnitXClause U m u ∈ treeLeafClauses t

/-- **Key Soundness-Support Theorem (`hsGatedCNF_treeRes_usedX_isHittingSet`):**
For EVERY valid `TreeResProof (hsGatedCNF H)`, the finite set `usedXVars t.tree` of universe
elements whose unit input clauses appear at leaves of `t` MUST be a hitting set of `H`. -/
theorem hsGatedCNF_treeRes_usedX_isHittingSet {U m : Nat} (H : SetSystem U m)
    (t : TreeResProof (hsGatedCNF H)) :
    IsHittingSet H (usedXVars t.tree) := by
  intro j₀
  by_contra hnohit
  push Not at hnohit
  let a : PNP.FiniteSearch.Assignment (U + m) := fun v =>
    if h : v.val < U then
      decide (⟨v.val, h⟩ ∈ usedXVars t.tree)
    else
      decide (v.val ≠ U + j₀.val)
  have hleaves : ∀ c ∈ treeLeafClauses t.tree, c.eval a = true := by
    intro c hc
    have hmem := treeLeafClauses_subset_of_valid t.valid c hc
    simp only [hsGatedCNF, List.mem_append, List.mem_singleton] at hmem
    rcases hmem with (hUnit | hGate) | hCon
    · simp only [hsUnitXClauses, List.mem_map, List.mem_finRange, true_and] at hUnit
      obtain ⟨u, rfl⟩ := hUnit
      rw [Clause.eval_eq_true_iff]
      refine ⟨⟨hsXVar U m u, true⟩, List.mem_singleton.mpr rfl, ?_⟩
      have huUsed : u ∈ usedXVars t.tree := by
        simp only [usedXVars, Finset.mem_filter, Finset.mem_univ, true_and]
        exact hc
      simp only [Lit.eval, a, hsXVar, u.isLt, ↓reduceDIte, Fin.eta, huUsed, decide_true,
        beq_self_eq_true]
    · simp only [hsGateClauses, List.mem_flatMap, List.mem_finRange, true_and, List.mem_map] at hGate
      obtain ⟨j, u, huEdge, rfl⟩ := hGate
      rw [Clause.eval_eq_true_iff]
      by_cases hj : j = j₀
      · subst hj
        refine ⟨⟨hsXVar U m u, false⟩, List.mem_cons_self, ?_⟩
        have huNot : u ∉ usedXVars t.tree := fun huIn => hnohit u huIn huEdge
        simp only [Lit.eval, a, hsXVar, u.isLt, ↓reduceDIte, Fin.eta, huNot, decide_false,
          beq_self_eq_true]
      · refine ⟨⟨hsYVar U m j, true⟩, List.mem_cons_of_mem _ List.mem_cons_self, ?_⟩
        have hnotLt : ¬ (U + j.val < U) := by omega
        have hneVal : U + j.val ≠ U + j₀.val := by
          intro heq
          exact hj (Fin.ext (by omega))
        simp only [Lit.eval, a, hsYVar, hnotLt, ↓reduceDIte]
        rw [decide_eq_true hneVal]
        rfl
    · subst hCon
      rw [Clause.eval_eq_true_iff]
      refine ⟨⟨hsYVar U m j₀, false⟩,
        List.mem_map.mpr ⟨j₀, List.mem_finRange j₀, rfl⟩, ?_⟩
      have hnotLt : ¬ (U + j₀.val < U) := by omega
      simp only [Lit.eval, a, hsYVar, hnotLt, ↓reduceDIte, ne_eq, not_true_eq_false,
        decide_false, beq_self_eq_true]
  have hroot := eval_rootClause_of_treeLeafClauses t.valid a hleaves
  rw [t.root_nil] at hroot
  cases hroot

/-- The number of distinct universe-input clauses used by `t` is at most `t.tree.leaves`. -/
theorem usedXVars_card_le_leaves {U m : Nat} (t : TreeResTree (U + m)) :
    (usedXVars t).card ≤ t.leaves := by
  have hcard_list : (treeLeafClauses t).length = t.leaves := by
    induction t with
    | leaf _ => rfl
    | resolve _ _ l r ihL ihR =>
        simp only [treeLeafClauses, TreeResTree.leaves, List.length_append, ihL, ihR]
  have hinj : Function.Injective (hsUnitXClause U m) := by
    intro u₁ u₂ h
    have h1 := List.cons.inj h
    exact hsXVar_inj (congrArg Lit.var h1.1)
  have hsub : (usedXVars t).image (hsUnitXClause U m) ⊆ (treeLeafClauses t).toFinset := by
    intro c hc
    obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hc
    simp only [usedXVars, Finset.mem_filter, Finset.mem_univ, true_and] at hu
    exact List.mem_toFinset.mpr hu
  calc (usedXVars t).card
      = ((usedXVars t).image (hsUnitXClause U m)).card :=
        (Finset.card_image_of_injective _ hinj).symm
    _ ≤ (treeLeafClauses t).toFinset.card := Finset.card_le_card hsub
    _ ≤ (treeLeafClauses t).length := List.toFinset_card_le _
    _ = t.leaves := hcard_list

/-- **Unconditional NO-Instance Support Lower Bound (`hsGatedCNF_no_usedX_gt_sq`):**
If `GapHSNo H k` holds (no hitting set of size `≤ k²`), then every `TreeResProof (hsGatedCNF H)`
uses at least `k² + 1` distinct universe-input clauses, and hence has `t.tree.leaves ≥ k² + 1`
and `t.tree.size ≥ k² + 1`. -/
theorem hsGatedCNF_no_usedX_gt_sq {U m k : Nat} {H : SetSystem U m}
    (hno : GapHSNo H k) (t : TreeResProof (hsGatedCNF H)) :
    k * k + 1 ≤ (usedXVars t.tree).card ∧
    k * k + 1 ≤ t.tree.leaves ∧
    k * k + 1 ≤ t.tree.size := by
  have hhit : IsHittingSet H (usedXVars t.tree) := hsGatedCNF_treeRes_usedX_isHittingSet H t
  have hgt : k * k < (usedXVars t.tree).card := by
    by_contra hle
    exact hno ⟨usedXVars t.tree, Nat.le_of_not_lt hle, hhit⟩
  have h1 : k * k + 1 ≤ (usedXVars t.tree).card := hgt
  have h2 : k * k + 1 ≤ t.tree.leaves := Nat.le_trans h1 (usedXVars_card_le_leaves t.tree)
  exact ⟨h1, h2, Nat.le_trans h2 (TreeResTree.leaves_le_size t.tree)⟩

/-- Helper tree deriving the unit clause `[+y_j]` from a witness `u ∈ H.edge j` in `3` nodes. -/
def hsDeriveYTree (U m : Nat) (u : Fin U) (j : Fin m) : TreeResTree (U + m) :=
  .resolve (hsXVar U m u) [⟨hsYVar U m j, true⟩]
    (.leaf (hsUnitXClause U m u))
    (.leaf (hsGateClause U m u j))

/-- Validity of `hsDeriveYTree` whenever `u ∈ H.edge j`. -/
theorem hsDeriveYTree_valid {U m : Nat} (H : SetSystem U m) {j : Fin m} {u : Fin U}
    (hu : u ∈ H.edge j) : (hsDeriveYTree U m u j).isValid (hsGatedCNF H) = true := by
  dsimp only [hsDeriveYTree, TreeResTree.isValid, TreeResTree.rootClause]
  simp only [Bool.and_eq_true, List.all_eq_true, Bool.or_eq_true]
  refine ⟨⟨⟨⟨⟨decide_eq_true (hsUnitXClause_mem H u),
    decide_eq_true (hsGateClause_mem H hu)⟩,
    decide_eq_true (List.mem_singleton.mpr rfl)⟩,
    decide_eq_true List.mem_cons_self⟩, ?_⟩, ?_⟩
  · intro lt hlt
    simp only [hsUnitXClause, List.mem_singleton] at hlt
    exact Or.inl (decide_eq_true hlt)
  · intro lt hlt
    simp only [hsGateClause, List.mem_cons] at hlt
    rcases hlt with rfl | hrest
    · exact Or.inl (decide_eq_true rfl)
    · rcases hrest with rfl | hnil
      · exact Or.inr (decide_eq_true (List.mem_singleton.mpr rfl))
      · cases hnil

/-- Recursive fold resolving a list of hyperedge indices `js` off the negative-`y` clause. -/
def hsFoldResolve {U m : Nat} (pick : Fin m → Fin U) :
    List (Fin m) → TreeResTree (U + m) → TreeResTree (U + m)
  | [], acc => acc
  | j :: js, acc =>
      let restClause : Clause (U + m) := js.map fun j' => ⟨hsYVar U m j', false⟩
      hsFoldResolve pick js
        (.resolve (hsYVar U m j) restClause (hsDeriveYTree U m (pick j) j) acc)

private theorem hsFoldResolve_spec {U m : Nat} (H : SetSystem U m) (pick : Fin m → Fin U)
    (hpick : ∀ j : Fin m, pick j ∈ H.edge j) :
    ∀ (js : List (Fin m)) (acc : TreeResTree (U + m)),
      acc.isValid (hsGatedCNF H) = true →
      acc.rootClause = js.map (fun j' => ⟨hsYVar U m j', false⟩) →
      (hsFoldResolve pick js acc).isValid (hsGatedCNF H) = true ∧
      (hsFoldResolve pick js acc).rootClause = [] ∧
      (hsFoldResolve pick js acc).size = acc.size + 4 * js.length ∧
      (∀ u : Fin U, hsUnitXClause U m u ∈ treeLeafClauses (hsFoldResolve pick js acc) →
        hsUnitXClause U m u ∈ treeLeafClauses acc ∨ ∃ j ∈ js, pick j = u)
  | [], acc, haccV, haccR => by
      refine ⟨haccV, haccR, by simp [hsFoldResolve], fun u hu => Or.inl hu⟩
  | j :: js, acc, haccV, haccR => by
      let restClause : Clause (U + m) := js.map fun j' => ⟨hsYVar U m j', false⟩
      let nextAcc : TreeResTree (U + m) :=
        .resolve (hsYVar U m j) restClause (hsDeriveYTree U m (pick j) j) acc
      have hnextV : nextAcc.isValid (hsGatedCNF H) = true := by
        dsimp only [nextAcc, TreeResTree.isValid]
        simp only [Bool.and_eq_true, List.all_eq_true, Bool.or_eq_true]
        refine ⟨⟨⟨⟨⟨hsDeriveYTree_valid H (hpick j), haccV⟩,
          decide_eq_true (List.mem_singleton.mpr rfl)⟩,
          ?_⟩, ?_⟩, ?_⟩
        · rw [haccR]
          exact decide_eq_true List.mem_cons_self
        · intro lt hlt
          simp only [hsDeriveYTree, TreeResTree.rootClause, List.mem_singleton] at hlt
          exact Or.inl (decide_eq_true hlt)
        · intro lt hlt
          rw [haccR] at hlt
          simp only [List.map_cons, List.mem_cons] at hlt
          rcases hlt with rfl | hrest
          · exact Or.inl (decide_eq_true rfl)
          · exact Or.inr (decide_eq_true hrest)
      have hnextR : nextAcc.rootClause = restClause := rfl
      have hnextSz : nextAcc.size = acc.size + 4 := by
        simp only [nextAcc, hsDeriveYTree, TreeResTree.size]
        omega
      obtain ⟨hV, hR, hSz, hLeaf⟩ := hsFoldResolve_spec H pick hpick js nextAcc hnextV hnextR
      refine ⟨hV, hR, ?_, ?_⟩
      · dsimp only [hsFoldResolve]
        rw [hSz, hnextSz, List.length_cons]
        omega
      · intro u hu
        rcases hLeaf u hu with hInNext | ⟨j', hj', hpeq⟩
        · simp only [nextAcc, treeLeafClauses, hsDeriveYTree, List.mem_append,
            List.mem_singleton] at hInNext
          rcases hInNext with (hUnit | hGate) | hAcc
          · have heq := hsXVar_inj (congrArg Lit.var (List.cons.inj hUnit).1)
            exact Or.inr ⟨j, List.mem_cons_self, heq.symm⟩
          · exfalso
            have hlen := congrArg List.length hGate
            simp [hsUnitXClause, hsGateClause] at hlen
          · exact Or.inl hAcc
        · exact Or.inr ⟨j', List.mem_cons_of_mem j hj', hpeq⟩

/-- **YES-Instance Short Refutation Theorem (`hsGatedCNF_yes_short_treeRes`):**
Whenever `H` has a hitting set `S : Finset (Fin U)` of cardinality `≤ k` (`GapHSYes H k`),
`hsGatedCNF H` has a valid `TreeResProof` of total size `= 4 * m + 1` whose used universe-input
leaves are strictly contained in `S` (hence `(usedXVars t.tree).card ≤ k`). -/
theorem hsGatedCNF_yes_short_treeRes {U m k : Nat} {H : SetSystem U m}
    (hyes : GapHSYes H k) :
    ∃ t : TreeResProof (hsGatedCNF H),
      t.tree.size = 4 * m + 1 ∧
      (usedXVars t.tree).card ≤ k := by
  obtain ⟨S, hScard, hShit⟩ := hyes
  have hpickEx : ∀ j : Fin m, ∃ u : Fin U, u ∈ S ∧ u ∈ H.edge j := hShit
  choose pick hpickS hpickEdge using hpickEx
  let acc0 : TreeResTree (U + m) := .leaf (hsContraClause U m)
  have hacc0V : acc0.isValid (hsGatedCNF H) = true :=
    decide_eq_true (hsContraClause_mem H)
  have hacc0R : acc0.rootClause = (List.finRange m).map (fun j' => ⟨hsYVar U m j', false⟩) := rfl
  obtain ⟨hV, hR, hSz, hLeaf⟩ :=
    hsFoldResolve_spec H pick hpickEdge (List.finRange m) acc0 hacc0V hacc0R
  refine ⟨⟨hsFoldResolve pick (List.finRange m) acc0, hV, hR⟩, ?_, ?_⟩
  · rw [hSz, List.length_finRange]
    simp [acc0, TreeResTree.size]
    omega
  · have hsub : usedXVars (hsFoldResolve pick (List.finRange m) acc0) ⊆ S := by
      intro u hu
      simp only [usedXVars, Finset.mem_filter, Finset.mem_univ, true_and] at hu
      rcases hLeaf u hu with hIn0 | ⟨j, _, rfl⟩
      · exfalso
        simp only [acc0, treeLeafClauses, List.mem_singleton] at hIn0
        have hmem : (⟨hsXVar U m u, true⟩ : Lit (U + m)) ∈ hsContraClause U m := by
          rw [← hIn0]; exact List.mem_singleton.mpr rfl
        simp only [hsContraClause, List.mem_map, List.mem_finRange, true_and] at hmem
        obtain ⟨j, hj⟩ := hmem
        exact hsXVar_ne_hsYVar u j (congrArg Lit.var hj).symm
      · exact hpickS j
    exact Nat.le_trans (Finset.card_le_card hsub) hScard

/-! ## Section 3: Concrete `decide` Witnesses for `(k, k²)` Gap-Hitting-Set -/

/-- Concrete small YES set system (`U = 5`, `m = 3`): hyperedges `{0, 1}`, `{0, 2}`, `{0, 3}`,
hit by the singleton `{0}` (size `k = 1`). -/
def smallYesHS : SetSystem 5 3 where
  edge
    | ⟨0, _⟩ => [⟨0, by decide⟩, ⟨1, by decide⟩]
    | ⟨1, _⟩ => [⟨0, by decide⟩, ⟨2, by decide⟩]
    | ⟨2, _⟩ => [⟨0, by decide⟩, ⟨3, by decide⟩]

/-- Concrete small NO set system (`U = 5`, `m = 5`): five disjoint singleton hyperedges
`{0}, {1}, {2}, {3}, {4}`, so every hitting set has size `5 > 2² = 4`. -/
def smallNoHS : SetSystem 5 5 where
  edge j := [j]

/-- Concrete `decide` witness: `smallYesHS` is hit by `[0]` (size `1`), satisfies `GapHSYes`
at `k = 1`, and its `hsGatedCNF` encoding has `12` clauses. -/
theorem smallYesHS_decide_witness :
    isHittingSetBool smallYesHS [(0 : Fin 5)] = true ∧
    GapHSYes smallYesHS 1 ∧
    (hsGatedCNF smallYesHS).length = 12 := by
  have hhit : isHittingSetBool smallYesHS [(0 : Fin 5)] = true := by decide
  exact ⟨hhit, hasHittingSetOfSize_of_list hhit, by decide⟩

/-- Explicit kernel-checked `TreeResProof` of `hsGatedCNF smallYesHS` of size `13` using only
`1` universe-input leaf (`{0}`). -/
def smallYesHS_treeRes : TreeResTree (5 + 3) :=
  hsFoldResolve (fun _ => ⟨0, by decide⟩) (List.finRange 3) (.leaf (hsContraClause 5 3))

/-- Concrete `decide` witness of the short `TreeResProof` on `smallYesHS`. -/
theorem smallYesHS_short_refutation_decide :
    smallYesHS_treeRes.isValid (hsGatedCNF smallYesHS) = true ∧
    smallYesHS_treeRes.rootClause = [] ∧
    smallYesHS_treeRes.size = 13 ∧
    (usedXVars smallYesHS_treeRes).card = 1 := by
  refine ⟨by decide, by decide, by decide, by decide⟩

/-- Concrete `decide` witness: `smallNoHS` satisfies `GapHSNo smallNoHS 2` (no hitting set
of size `≤ 2² = 4`), has `11` clauses in `hsGatedCNF`, and every `TreeResProof` of
`hsGatedCNF smallNoHS` uses at least `5` distinct universe-input leaves. -/
theorem smallNoHS_decide_and_gap_witness :
    GapHSNo smallNoHS 2 ∧
    (hsGatedCNF smallNoHS).length = 11 ∧
    ∀ t : TreeResProof (hsGatedCNF smallNoHS),
      5 ≤ (usedXVars t.tree).card ∧ 5 ≤ t.tree.leaves ∧ 5 ≤ t.tree.size := by
  have hno : GapHSNo smallNoHS 2 := by decide
  exact ⟨hno, by decide, fun t => hsGatedCNF_no_usedX_gt_sq hno t⟩

/-! ## Section 4: Superpolynomial `n^{f(n)}`-Automatability & `o((log log n)^{1/7 - ε})` Growth -/

/-- Superpolynomial `n^{f(n)}`-automatability for a `CookReckhowVerifier`: some clocked
`BinaryMachine` transducer `prog` outputs a valid `V`-proof of `x` within time
`c * (|x| + |π| + 1) ^ f (|x| + |π|)` whenever `x` has a `V`-proof `π`. -/
def SuperpolyAutomatable (V : CookReckhowVerifier) (f : Nat → Nat) : Prop :=
  ∃ (prog : BinaryMachine.Program) (c : Nat),
    ∀ x π : BWord, V.accepts x π = true →
      ∃ pf : BWord, V.accepts x pf = true ∧
        evalTransducer prog x (c * (x.length + π.length + 1) ^ f (x.length + π.length)) = some pf

/-- Size-bounded `n^{f(n)}`-automatability given `(x, 1^s)` encoded via `pairProof x u`. -/
def BoundedSuperpolyAutomatable (V : CookReckhowVerifier) (f : Nat → Nat) : Prop :=
  ∃ (prog : BinaryMachine.Program) (c : Nat),
    ∀ x π u : BWord, π.length ≤ u.length → V.accepts x π = true →
      ∃ pf : BWord, V.accepts x pf = true ∧
        evalTransducer prog (pairProof x u)
          (c * (x.length + u.length + 1) ^ f (x.length + u.length)) = some pf

/-- Polynomial `ProofAutomatabilityCore.Automatable V` is the constant-exponent case of
`SuperpolyAutomatable`. -/
theorem automatable_implies_superpolyAutomatable_const {V : CookReckhowVerifier}
    (h : Automatable V) : ∃ k : Nat, SuperpolyAutomatable V (fun _ => k) := by
  obtain ⟨prog, c, k, hauto⟩ := h
  exact ⟨k, prog, c, hauto⟩

/-- Monotonicity of `SuperpolyAutomatable` under pointwise larger exponent functions. -/
theorem superpolyAutomatable_mono {V : CookReckhowVerifier} {f g : Nat → Nat}
    (hfg : ∀ n, f n ≤ g n) (h : SuperpolyAutomatable V f) : SuperpolyAutomatable V g := by
  obtain ⟨prog, c, hauto⟩ := h
  refine ⟨prog, c, fun x π hacc => ?_⟩
  obtain ⟨pf, hpf, hev⟩ := hauto x π hacc
  have hle : c * (x.length + π.length + 1) ^ f (x.length + π.length) ≤
      c * (x.length + π.length + 1) ^ g (x.length + π.length) :=
    Nat.mul_le_mul_left c (Nat.pow_le_pow_right (Nat.succ_pos _) (hfg _))
  refine ⟨pf, hpf, ?_⟩
  rw [evalTransducer_spec] at hev ⊢
  obtain ⟨t, ht, fin, hex, ho⟩ := hev
  exact ⟨t, Nat.le_trans ht hle, fin, hex, ho⟩

/-- Exact natural-number formulation of the Mertz–Pitassi–Wei exponent bound
`f(n) = o((log₂ log₂ n)^{1/7 - ε})` for a rational margin `ε = εNum / εDen` with
`0 < εNum` and `7 * εNum < εDen`: for every multiplier `C`, eventually
`C * (f n) ^ (7 * εDen) ≤ (Nat.log2 (Nat.log2 n)) ^ (εDen - 7 * εNum)`. -/
def SubDoubleLogSeventhGrowth (f : Nat → Nat) (εNum εDen : Nat) : Prop :=
  0 < εNum ∧ 7 * εNum < εDen ∧
  ∀ C : Nat, ∃ N₀ : Nat, ∀ n : Nat, N₀ ≤ n →
    C * (f n) ^ (7 * εDen) ≤ (Nat.log2 (Nat.log2 n)) ^ (εDen - 7 * εNum)

private theorem le_log2_of_two_pow_le {k n : Nat} (h : 2 ^ k ≤ n) : k ≤ Nat.log2 n := by
  have hn : n ≠ 0 := by
    have hp : 1 ≤ 2 ^ k := Nat.one_le_pow k 2 (by decide)
    omega
  exact (Nat.le_log2 hn).mpr h

/-- Double-log monotonicity helper: `n ≥ 2 ^ (2 ^ m)` implies `m ≤ Nat.log2 (Nat.log2 n)`. -/
theorem le_log2_log2_of_ge_tower (m n : Nat) (h : 2 ^ (2 ^ m) ≤ n) :
    m ≤ Nat.log2 (Nat.log2 n) :=
  le_log2_of_two_pow_le (le_log2_of_two_pow_le h)

/-- Every constant exponent `f(n) = k` (corresponding to polynomial `Automatable`) satisfies
`SubDoubleLogSeventhGrowth` for every rational `0 < εNum / εDen < 1/7`. -/
theorem const_subDoubleLogSeventhGrowth (k εNum εDen : Nat) (hpos : 0 < εNum)
    (hlt : 7 * εNum < εDen) :
    SubDoubleLogSeventhGrowth (fun _ => k) εNum εDen := by
  refine ⟨hpos, hlt, fun C => ?_⟩
  let M := C * k ^ (7 * εDen) + 1
  refine ⟨2 ^ (2 ^ M), fun n hn => ?_⟩
  dsimp only
  have hM : M ≤ Nat.log2 (Nat.log2 n) := le_log2_log2_of_ge_tower M n hn
  have hpow : M ≤ (Nat.log2 (Nat.log2 n)) ^ (εDen - 7 * εNum) := by
    calc M = M ^ 1 := (Nat.pow_one M).symm
      _ ≤ (Nat.log2 (Nat.log2 n)) ^ 1 := Nat.pow_le_pow_left hM 1
      _ ≤ (Nat.log2 (Nat.log2 n)) ^ (εDen - 7 * εNum) :=
          Nat.pow_le_pow_right (by omega) (by omega)
  omega

/-- Helper inequality: `Nat.log2 m ≤ m` for every `m : Nat`. -/
private theorem log2_le_self_nat : ∀ m : Nat, Nat.log2 m ≤ m
  | 0 => by decide
  | m + 1 => by
      have hlt : m + 1 < 2 ^ (m + 1) := Nat.lt_two_pow_self
      have hlog : Nat.log2 (m + 1) < m + 1 := (Nat.log2_lt (Nat.succ_ne_zero m)).mpr hlt
      omega

/-- Any function satisfying `SubDoubleLogSeventhGrowth` is eventually dominated by
`Nat.log2 n / C`, placing the MPW '19 superpolynomial hardness ceiling strictly below
Beame–Pitassi's `O(log S)` quasi-polynomial automation exponent. -/
theorem subDoubleLogSeventh_strictly_below_log2 {f : Nat → Nat} {εNum εDen : Nat}
    (hf : SubDoubleLogSeventhGrowth f εNum εDen) :
    ∀ C : Nat, ∃ N₀ : Nat, ∀ n : Nat, N₀ ≤ n → C * f n ≤ Nat.log2 n := by
  obtain ⟨hpos, hlt, hgrowth⟩ := hf
  intro C
  let D := 7 * εDen
  let E := εDen - 7 * εNum
  have hDE : E ≤ D := by omega
  have hDpos : 1 ≤ D := by omega
  obtain ⟨N₁, hN₁⟩ := hgrowth (C ^ D + 1)
  refine ⟨max N₁ 4, fun n hn => ?_⟩
  have hn1 : N₁ ≤ n := Nat.le_trans (Nat.le_max_left _ _) hn
  have hn4 : 4 ≤ n := Nat.le_trans (Nat.le_max_right _ _) hn
  have hlog_ge2 : 2 ≤ Nat.log2 n := le_log2_of_two_pow_le (by omega : 2 ^ 2 ≤ n)
  have hll_ge1 : 1 ≤ Nat.log2 (Nat.log2 n) := le_log2_of_two_pow_le (by omega : 2 ^ 1 ≤ Nat.log2 n)
  have h1 : (C ^ D + 1) * (f n) ^ D ≤ (Nat.log2 (Nat.log2 n)) ^ E := hN₁ n hn1
  have h2 : (C * f n) ^ D ≤ (C ^ D + 1) * (f n) ^ D := by
    rw [Nat.mul_pow]
    exact Nat.mul_le_mul_right _ (Nat.le_succ _)
  have h3 : (Nat.log2 (Nat.log2 n)) ^ E ≤ (Nat.log2 n) ^ D := by
    have hbase : Nat.log2 (Nat.log2 n) ≤ Nat.log2 n := log2_le_self_nat (Nat.log2 n)
    calc (Nat.log2 (Nat.log2 n)) ^ E
        ≤ (Nat.log2 n) ^ E := Nat.pow_le_pow_left hbase E
      _ ≤ (Nat.log2 n) ^ D := Nat.pow_le_pow_right (by omega) hDE
  have hpow : (C * f n) ^ D ≤ (Nat.log2 n) ^ D := Nat.le_trans (Nat.le_trans h2 h1) h3
  by_contra hgt
  have hlt' : Nat.log2 n < C * f n := Nat.lt_of_not_ge hgt
  have hpowLt : (Nat.log2 n) ^ D < (C * f n) ^ D :=
    Nat.pow_lt_pow_left hlt' (by omega)
  omega

/-! ## Section 5: Mertz–Pitassi–Wei (`ICALP 2019`) `ETH` Non-Automatability Theorem -/

/-- The five propositional proof systems covered by Mertz–Pitassi–Wei (`ICALP 2019`):
`TreeRes`, `DAGRes`, `PC`, `PCR`, and `Res(r)`. -/
inductive MPWTargetSystem where
  | treeRes
  | dagRes
  | pc
  | pcr
  | resR (r : Nat)
  deriving DecidableEq, Repr

/-- A suite of `CookReckhowVerifier` instances for the five MPW target proof systems,
anchored directly to the live `DAGRes`, `PCR/𝔽₂`, and `Res(r)` verifiers. -/
structure MPWVerifierSuite where
  -- Verifier for tree-like resolution (`TreeRes`).
  treeResV : CookReckhowVerifier
  -- Verifier for polynomial calculus (`PC`).
  pcV : CookReckhowVerifier

/-- Resolve each `MPWTargetSystem` to its concrete `CookReckhowVerifier`. -/
noncomputable def MPWVerifierSuite.verifier (S : MPWVerifierSuite) :
    MPWTargetSystem → CookReckhowVerifier
  | .treeRes => S.treeResV
  | .dagRes => PNP.DAGResolutionVerifier.dagResVerifier
  | .pc => S.pcV
  | .pcr => PNP.AlgebraicProofVerifiers.pcrF2Verifier
  | .resR r => PNP.ResKVerifierCore.resKVerifier r

/-- **Mertz–Pitassi–Wei `(k, k²)` Gap-Hitting-Set Transfer Bridge (`MPWETHBridge`):**
Encapsulates the MPW (`ICALP 2019`) two-step reduction from `3-SAT` through `(k, k²)`
Gap-Hitting-Set into refutation-size gaps of verifier `V` within time model `M`:
for any exponent `f` satisfying `SubDoubleLogSeventhGrowth f εNum εDen`, an `n^{f(n)}`-time
automator for `V` decides `3-SAT` in subexponential time (`SubExp M (kSAT 3)`),
contradicting `ETH M`. -/
structure MPWETHBridge (V : CookReckhowVerifier) (M : TimeModel) where
  -- Reduction from `SuperpolyAutomatable V f` at `o((log log n)^{1/7 - ε})` growth
  -- to subexponential `3-SAT` via `(k, k²)` Gap-Hitting-Set.
  automator_refutes_eth :
    ∀ {f : Nat → Nat} {εNum εDen : Nat},
      SubDoubleLogSeventhGrowth f εNum εDen →
      SuperpolyAutomatable V f →
      SubExp M (kSAT 3)

/-- **Mertz–Pitassi–Wei (`ICALP 2019`) Superpolynomial `ETH` Non-Automatability Theorem
(`mpw19_eth_superpoly_non_automatability`):**
Under `ETH M`, for every target proof system `sys ∈ {TreeRes, DAGRes, PC, PCR, Res(r)}`
equipped with its `(k, k²)` Gap-Hitting-Set bridge and every exponent
`f(n) = o((log₂ log₂ n)^{1/7 - ε})` (`0 < ε < 1/7`), `sys` is NOT `n^{f(n)}`-automatable
— and in particular NOT polynomially `Automatable` in `ProofAutomatabilityCore`. -/
theorem mpw19_eth_superpoly_non_automatability
    (M : TimeModel) (hETH : ETH M) (S : MPWVerifierSuite)
    (hBridges : ∀ sys : MPWTargetSystem, MPWETHBridge (S.verifier sys) M)
    (sys : MPWTargetSystem) {f : Nat → Nat} {εNum εDen : Nat}
    (hf : SubDoubleLogSeventhGrowth f εNum εDen) :
    ¬ SuperpolyAutomatable (S.verifier sys) f ∧
    ¬ Automatable (S.verifier sys) := by
  refine ⟨fun hSup => hETH ((hBridges sys).automator_refutes_eth hf hSup), fun hAuto => ?_⟩
  obtain ⟨k, hConst⟩ := automatable_implies_superpolyAutomatable_const hAuto
  have hConstG : SubDoubleLogSeventhGrowth (fun _ => k) 1 8 :=
    const_subDoubleLogSeventhGrowth k 1 8 (by decide) (by decide)
  exact hETH ((hBridges sys).automator_refutes_eth hConstG hConst)

/-- **All-Five-Systems MPW (`ICALP 2019`) Corollary (`mpw19_all_five_systems_eth_barrier`):**
Simultaneously states the `ETH` superpolynomial non-automatability ceiling for all five
systems `TreeRes`, `DAGRes`, `PC`, `PCR`, and `Res(r)` (`∀ r`). -/
theorem mpw19_all_five_systems_eth_barrier
    (M : TimeModel) (hETH : ETH M) (S : MPWVerifierSuite)
    (hBridges : ∀ sys : MPWTargetSystem, MPWETHBridge (S.verifier sys) M)
    {f : Nat → Nat} {εNum εDen : Nat}
    (hf : SubDoubleLogSeventhGrowth f εNum εDen) :
    ¬ SuperpolyAutomatable S.treeResV f ∧
    ¬ SuperpolyAutomatable PNP.DAGResolutionVerifier.dagResVerifier f ∧
    ¬ SuperpolyAutomatable S.pcV f ∧
    ¬ SuperpolyAutomatable PNP.AlgebraicProofVerifiers.pcrF2Verifier f ∧
    (∀ r : Nat, ¬ SuperpolyAutomatable (PNP.ResKVerifierCore.resKVerifier r) f) :=
  ⟨(mpw19_eth_superpoly_non_automatability M hETH S hBridges .treeRes hf).1,
   (mpw19_eth_superpoly_non_automatability M hETH S hBridges .dagRes hf).1,
   (mpw19_eth_superpoly_non_automatability M hETH S hBridges .pc hf).1,
   (mpw19_eth_superpoly_non_automatability M hETH S hBridges .pcr hf).1,
   fun r => (mpw19_eth_superpoly_non_automatability M hETH S hBridges (.resR r) hf).1⟩

/-- **Sharp Contrast: Beame–Pitassi Quasi-Polynomial `TreeRes` Upper Bound vs. MPW `ETH`
Lower Bound (`mpw19_contrasts_beamePitassi_treeRes`):**
Unites:
1. Beame–Pitassi (`FOCS 1996`) quasi-polynomial `n^{O(log S)}` automation of `TreeRes`
   (`beamePitassi_quasipoly_automates_treeRes`);
2. MPW (`ICALP 2019`) `ETH` hardness of `n^{o((log log n)^{1/7 - ε})}` automation for
   `TreeRes` (and `DAGRes`, `PC`, `PCR`, `Res(r)`);
3. The asymptotic separation proving every `o((log log n)^{1/7 - ε})` exponent lies
   strictly below `log₂ n / C` for every constant `C`. -/
theorem mpw19_contrasts_beamePitassi_treeRes
    (M : TimeModel) (hETH : ETH M) (S : MPWVerifierSuite)
    (hBridges : ∀ sys : MPWTargetSystem, MPWETHBridge (S.verifier sys) M)
    {f : Nat → Nat} {εNum εDen : Nat}
    (hf : SubDoubleLogSeventhGrowth f εNum εDen) :
    (∀ {n : Nat} (F : CNF n) (t : TreeResProof F),
      let b := Nat.clog 2 t.tree.size
      ∃ π : TreeResProof F,
        beamePitassiAutomate F b = some π ∧
        π.tree.size ≤ (2 * n + 2) ^ b ∧
        beamePitassiAutomateSteps F b ≤
          (2 * n + 2) ^ (2 * b + 2) * (F.length + 1)) ∧
    (¬ SuperpolyAutomatable S.treeResV f ∧ ¬ Automatable S.treeResV) ∧
    (∀ C : Nat, ∃ N₀ : Nat, ∀ n : Nat, N₀ ≤ n → C * f n ≤ Nat.log2 n) :=
  ⟨fun F t => (beamePitassi_quasipoly_automates_treeRes F).2 t,
   mpw19_eth_superpoly_non_automatability M hETH S hBridges .treeRes hf,
   subDoubleLogSeventh_strictly_below_log2 hf⟩

end PNP.GapHittingSetAndMPWETHCore
