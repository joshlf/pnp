/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/

import PNP.BenSassonTreeVsDAGSpaceCore
import PNP.PebblingSubstitutionTimeSpace

/-!
# Ben-Sasson (2009) Tree-Like Resolution Space Lower Bounds & Tree-vs-DAG Separations

Mechanizes the tree-like Resolution space and size–space trade-off theory of Eli Ben-Sasson (2009),
*Size–Space Tradeoffs for Resolution*, SIAM J. Comput. 38(6), 2511–2525
(`doi:10.1137/080723880`, STOC 2002):

1. **DPLL Strahler Rank & Restriction Monotonicity (`Section 1`):**
   - `dpllStrahler`, `dpllStrahler_treeResToDPLL_le`, and `restrictDPLL` with exact validity,
     size, and Strahler-rank monotonicity under partial-assignment extensions.
2. **Exact Black-Pebbling Lower Bound for `TreeRes` Space on `pebORCNF G` (`Section 2`):**
   - `dpll_pebORCNF_to_blackPeb` and `treeRes_pebORCNF_to_blackPeb`: for every fan-in-2 `PebDAG G`,
     every `TreeResProof (pebORCNF G)` and `TreeResBBProof (pebORCNF G)` induces a pure black
     pebbling `BlackPebReachDAG G s ∅ {G.sink}` with `s ≤ TreeResSpace`.
   - `pebORCNF_linear_dagRes_ub`: every `pebORCNF G` admits a linear-length (`≤ 10 * G.numVerts + 4`),
     width-`≤ 4` weakening-free `ResConfigProof` (and `DAGResProof`).
   - `pebORCNF_pyr_treeRes_space_and_size_lb` and `pebORCNF_tree_treeRes_space_and_size_lb`:
     on pyramids `pyrPebDAG h` (`N = tri h` vertices), `TreeRes` requires clause space `≥ h = Ω(√N)`
     and leaf count `≥ 2 ^ (h - 1)` (`2^{Ω(√N)}`), while `DAGRes` refutes `pebORCNF (pyrPebDAG h)`
     in linear length `O(N)` and constant width `≤ 4`; on complete binary trees `treePebDAG h`,
     `TreeRes` requires clause space `≥ h` and leaf count `≥ 2 ^ (h - 1)`.
3. **Strict Unconditional `TreeRes` vs. `DAGRes` Clause-Space Separation (`Section 3`):**
   - `lineXorCNF_dagRes_const_space`: for every `h : Nat`, `lineXorCNF h` admits a weakening-free
     `ResConfigProof` (and `ResSpaceProof`) of **constant clause space `≤ 8`**, width `≤ 4`, and
     linear length `12 * h + 7`.
   - `lineXorCNF_treeRes_space_lb`: every `TreeResProof` and `TreeResBBProof` of `lineXorCNF h`
     (`h ≥ 1`) satisfies `h ≤ 2 ^ (TreeResSpace - 1)`, hence `Nat.clog 2 h + 1 ≤ TreeResSpace`
     (`Ω(log N)`).
   - `treeRes_vs_dagRes_clauseSpace_separation`: for every target `K : Nat`, an explicit
     unsatisfiable `4`-CNF separates constant `≤ 8` `DAGRes` clause space from `> K` `TreeRes`
     clause space.
4. **Unconditional `TreeRes` Size–Space Trade-Offs (`Section 4`):**
   - `treeRes_space_size_universal`: universal Esteban–Torán / Ben-Sasson relation
     `TreeResSpace ≤ Nat.log2 leaves + 1 ≤ Nat.log2 size + 1` and `2 ^ (TreeResSpace - 1) ≤ leaves`.
   - `treeRes_size_space_tradeoff_cs`: explicit `TreeRes` size–space trade-off on
     `pebXorCNF (csTradeoffDAG k L m)` derived from the `ResConfigProof` compilation.

## References

- Eli Ben-Sasson (2009), *Size–Space Tradeoffs for Resolution*, SIAM J. Comput. 38(6),
  2511–2525, `doi:10.1137/080723880`.
- Juan Luis Esteban and Jacobo Torán (2001), *Space bounds for resolution*,
  Inform. and Comput. 171(1), 84–97.
-/

set_option maxHeartbeats 1200000
set_option linter.unusedSimpArgs false

namespace PNP.BenSassonTreeSpaceLowerBounds

open PNP.FiniteSearch
open PNP.PigeonholeTreeResolution hiding Word nodup_length_le_of_subset
open PNP.DAGResolutionWidthSize
open PNP.BlackboardProofSpaceCore
open PNP.ResolutionBlackboardSpaceCore
open PNP.EstebanToranStrahlerTreeSpace
open PNP.TreeCPDensityCore (tri)
open PNP.BenSassonTreeVsDAGSpaceCore

/-! ## Section 1: DPLL Strahler Rank, Restriction Monotonicity & `TreeRes` Bridge -/

/-- Strahler rank of a `DPLLTree n`. -/
def dpllStrahler {n : Nat} : DPLLTree n → Nat
  | .falsified _ => 1
  | .branch _ l r =>
      if dpllStrahler l = dpllStrahler r then dpllStrahler l + 1
      else max (dpllStrahler l) (dpllStrahler r)

/-- Every `DPLLTree` has Strahler rank at least `1`. -/
theorem dpllStrahler_pos {n : Nat} : ∀ d : DPLLTree n, 1 ≤ dpllStrahler d
  | .falsified _ => le_refl 1
  | .branch _ l r => by
      have hl := dpllStrahler_pos l
      dsimp only [dpllStrahler]
      split
      · omega
      · exact Nat.le_trans hl (Nat.le_max_left _ _)

/-- Strahler rank monotonicity in the two children of a branch node. -/
private theorem strahler_step_mono {a₁ a₂ b₁ b₂ : Nat} (ha : a₁ ≤ a₂) (hb : b₁ ≤ b₂) :
    (if a₁ = b₁ then a₁ + 1 else max a₁ b₁) ≤ (if a₂ = b₂ then a₂ + 1 else max a₂ b₂) := by
  split <;> split <;> omega

/-- Every `DPLLTree` satisfies `2 ^ (dpllStrahler d - 1) ≤ d.leaves`. -/
theorem two_pow_dpllStrahler_sub_one_le_leaves {n : Nat} :
    ∀ d : DPLLTree n, 2 ^ (dpllStrahler d - 1) ≤ d.leaves
  | .falsified _ => by simp [dpllStrahler, DPLLTree.leaves]
  | .branch _ l r => by
      have ihl := two_pow_dpllStrahler_sub_one_le_leaves l
      have ihr := two_pow_dpllStrahler_sub_one_le_leaves r
      have hl := dpllStrahler_pos l
      have hr := dpllStrahler_pos r
      dsimp only [dpllStrahler, DPLLTree.leaves]
      split
      case isTrue heq =>
        have hsub : dpllStrahler l + 1 - 1 = (dpllStrahler l - 1) + 1 := by omega
        rw [hsub, Nat.pow_succ, Nat.mul_two]
        have heq1 : dpllStrahler l - 1 = dpllStrahler r - 1 := by omega
        rw [← heq1] at ihr
        exact Nat.add_le_add ihl ihr
      case isFalse hne =>
        by_cases hle : dpllStrahler l ≤ dpllStrahler r
        · rw [Nat.max_eq_right hle]; exact Nat.le_trans ihr (Nat.le_add_left _ _)
        · rw [Nat.max_eq_left (Nat.le_of_not_ge hle)]; exact Nat.le_trans ihl (Nat.le_add_right _ _)

/-- Translating a `TreeResTree` via `treeResToDPLL` never increases Strahler rank. -/
theorem dpllStrahler_treeResToDPLL_le {n : Nat} :
    ∀ (t : TreeResTree n) (ρ : PartialAssign n),
      dpllStrahler (treeResToDPLL t ρ) ≤ strahlerRank (treeResToBinTree t)
  | .leaf _, _ => le_refl 1
  | .resolve v _ l r, ρ => by
      have ihl_s := dpllStrahler_treeResToDPLL_le l (assignSet ρ v false)
      have ihr_s := dpllStrahler_treeResToDPLL_le r (assignSet ρ v true)
      have ihl := dpllStrahler_treeResToDPLL_le l ρ
      have ihr := dpllStrahler_treeResToDPLL_le r ρ
      dsimp only [treeResToDPLL, treeResToBinTree, strahlerRank]
      cases hρ : ρ v with
      | none =>
          simp only [dpllStrahler]
          exact strahler_step_mono ihl_s ihr_s
      | some b =>
          cases b with
          | false =>
              dsimp only
              split
              · omega
              · exact Nat.le_trans ihl (Nat.le_max_left _ _)
          | true =>
              dsimp only
              split
              · omega
              · exact Nat.le_trans ihr (Nat.le_max_right _ _)

/-- Restrict a `DPLLTree n` by a partial assignment `σ`, pruning branches already fixed by `σ`. -/
def restrictDPLL {n : Nat} : DPLLTree n → PartialAssign n → DPLLTree n
  | .falsified c, _ => .falsified c
  | .branch v l r, σ =>
      match σ v with
      | some false => restrictDPLL l σ
      | some true => restrictDPLL r σ
      | none => .branch v (restrictDPLL l (assignSet σ v false))
                          (restrictDPLL r (assignSet σ v true))

/-- `restrictDPLL` never increases Strahler rank. -/
theorem restrictDPLL_strahler_le {n : Nat} :
    ∀ (d : DPLLTree n) (σ : PartialAssign n),
      dpllStrahler (restrictDPLL d σ) ≤ dpllStrahler d
  | .falsified _, _ => le_refl 1
  | .branch v l r, σ => by
      have ihl_s := restrictDPLL_strahler_le l (assignSet σ v false)
      have ihr_s := restrictDPLL_strahler_le r (assignSet σ v true)
      have ihl := restrictDPLL_strahler_le l σ
      have ihr := restrictDPLL_strahler_le r σ
      dsimp only [restrictDPLL]
      cases hσ : σ v with
      | none =>
          dsimp only [dpllStrahler]
          exact strahler_step_mono ihl_s ihr_s
      | some b =>
          cases b with
          | false =>
              dsimp only [dpllStrahler]
              split
              · omega
              · exact Nat.le_trans ihl (Nat.le_max_left _ _)
          | true =>
              dsimp only [dpllStrahler]
              split
              · omega
              · exact Nat.le_trans ihr (Nat.le_max_right _ _)

/-- `restrictDPLL` never increases tree node count `size`. -/
theorem restrictDPLL_size_le {n : Nat} :
    ∀ (d : DPLLTree n) (σ : PartialAssign n),
      (restrictDPLL d σ).size ≤ d.size
  | .falsified _, _ => le_refl 1
  | .branch v l r, σ => by
      have ihl_s := restrictDPLL_size_le l (assignSet σ v false)
      have ihr_s := restrictDPLL_size_le r (assignSet σ v true)
      have ihl := restrictDPLL_size_le l σ
      have ihr := restrictDPLL_size_le r σ
      dsimp only [restrictDPLL]
      cases σ v with
      | none => dsimp only [DPLLTree.size]; omega
      | some b => cases b <;> dsimp only [DPLLTree.size] <;> omega

/-- `restrictDPLL` preserves validity whenever `σ` extends `ρ`. -/
theorem restrictDPLL_valid {n : Nat} {cnf : CNF n} :
    ∀ (d : DPLLTree n) {ρ σ : PartialAssign n},
      d.isValid cnf ρ = true →
      (∀ u b, ρ u = some b → σ u = some b) →
      (restrictDPLL d σ).isValid cnf σ = true
  | .falsified c, ρ, σ, hv, hsub => by
      simp only [DPLLTree.isValid, Bool.and_eq_true, decide_eq_true_eq] at hv
      simp only [restrictDPLL, DPLLTree.isValid, Bool.and_eq_true, decide_eq_true_eq]
      exact ⟨hv.1, Clause.falsifiedBy_of_sub hsub hv.2⟩
  | .branch v l r, ρ, σ, hv, hsub => by
      simp only [DPLLTree.isValid, Bool.and_eq_true, Option.isNone_iff_eq_none] at hv
      obtain ⟨⟨hnone, hlv⟩, hrv⟩ := hv
      have hext : ∀ (b : Bool), σ v = some b →
          ∀ u b', assignSet ρ v b u = some b' → σ u = some b' := by
        intro b hsb u b' hu
        by_cases huv : u = v
        · subst huv; simp only [assignSet_self, Option.some.injEq] at hu; rw [hsb, hu]
        · rw [assignSet_ne ρ huv] at hu; exact hsub u b' hu
      have hext2 : ∀ (b : Bool),
          ∀ u b', assignSet ρ v b u = some b' → assignSet σ v b u = some b' := by
        intro b u b' hu
        by_cases huv : u = v
        · subst huv; simp only [assignSet_self, Option.some.injEq] at hu; simp [hu]
        · rw [assignSet_ne ρ huv] at hu; rw [assignSet_ne σ huv]; exact hsub u b' hu
      dsimp only [restrictDPLL]
      cases hσv : σ v with
      | some b =>
          cases b with
          | false => exact restrictDPLL_valid l hlv (hext false hσv)
          | true => exact restrictDPLL_valid r hrv (hext true hσv)
      | none =>
          simp only [DPLLTree.isValid, Bool.and_eq_true, Option.isNone_iff_eq_none]
          exact ⟨⟨hσv, restrictDPLL_valid l hlv (hext2 false)⟩,
                 restrictDPLL_valid r hrv (hext2 true)⟩

/-! ## Section 2: Exact Black-Pebbling Lower Bound for `TreeRes` Space on `pebORCNF G` -/

/-- Semantic 2-OR vertex state induced by partial assignment `σ`: `some true` when at least one
of `x_v, y_v` is `some true`, `some false` when both are `some false`, and `none` otherwise. -/
def orVertState {G : PebDAG} (σ : PartialAssign (2 * G.numVerts)) (v : Fin G.numVerts) :
    Option Bool :=
  if σ (xorVarX v) = some true ∨ σ (xorVarY v) = some true then some true
  else if σ (xorVarX v) = some false ∧ σ (xorVarY v) = some false then some false
  else none

/-- A partial assignment `σ` on `pebORCNF G` is `OR`-aligned if no vertex is half-falsified
(one variable `some false` and the partner `none`). -/
def orAligned {G : PebDAG} (σ : PartialAssign (2 * G.numVerts)) : Prop :=
  ∀ v : Fin G.numVerts,
    (σ (xorVarX v) = some true ∨ σ (xorVarY v) = some true) ∨
    (σ (xorVarX v) = some false ∧ σ (xorVarY v) = some false) ∨
    (σ (xorVarX v) = none ∧ σ (xorVarY v) = none)

/-- Finite set of black-pebbled vertices (`orVertState σ v = some true`) under `σ`. -/
def orPebSet {G : PebDAG} (σ : PartialAssign (2 * G.numVerts)) : Finset (Fin G.numVerts) :=
  Finset.univ.filter (fun v => orVertState σ v == some true)

private theorem mem_orPebSet_iff {G : PebDAG} (σ : PartialAssign (2 * G.numVerts))
    (v : Fin G.numVerts) :
    v ∈ orPebSet σ ↔ (σ (xorVarX v) = some true ∨ σ (xorVarY v) = some true) := by
  simp only [orPebSet, Finset.mem_filter, Finset.mem_univ, true_and, beq_iff_eq, orVertState]
  split_ifs with h1 h2
  · simp [h1]
  · simp [h1]
  · simp [h1]

private theorem orVertState_eq_false_iff {G : PebDAG} (σ : PartialAssign (2 * G.numVerts))
    (v : Fin G.numVerts) :
    orVertState σ v = some false ↔
      (σ (xorVarX v) = some false ∧ σ (xorVarY v) = some false) := by
  unfold orVertState
  split_ifs with h1 h2
  · constructor
    · intro h; cases h
    · rintro ⟨hx, hy⟩; rcases h1 with h1 | h1 <;> simp_all
  · exact ⟨fun _ => h2, fun _ => rfl⟩
  · exact ⟨fun h => (by cases h), fun h => absurd h h2⟩

private theorem orAligned_assign_true {G : PebDAG} {σ : PartialAssign (2 * G.numVerts)}
    (hal : orAligned σ) (u : Fin (2 * G.numVerts)) :
    orAligned (assignSet σ u true) ∧
    orPebSet (assignSet σ u true) = insert (xorVertOf u) (orPebSet σ) := by
  have hvar : u = xorVarX (xorVertOf u) ∨ u = xorVarY (xorVertOf u) := by
    by_cases hev : u.val % 2 = 0
    · left; ext; simp [xorVarX, xorVertOf]; omega
    · right; ext; simp [xorVarY, xorVertOf]; omega
  constructor
  · intro v
    by_cases hveq : v = xorVertOf u
    · subst hveq; left
      rcases hvar with hu | hu
      · left; rw [← hu, assignSet_self]
      · right; rw [← hu, assignSet_self]
    · have hnx : xorVarX v ≠ u := fun h => hveq (by
        rcases hvar with hu | hu
        · exact xorVarX_inj (h.trans hu)
        · exact False.elim (xorVarX_ne_xorVarY _ _ (h.trans hu)))
      have hny : xorVarY v ≠ u := fun h => hveq (by
        rcases hvar with hu | hu
        · exact False.elim (xorVarY_ne_xorVarX _ _ (h.trans hu))
        · exact xorVarY_inj (h.trans hu))
      simpa [assignSet_ne σ hnx, assignSet_ne σ hny] using hal v
  · ext v
    simp only [mem_orPebSet_iff, Finset.mem_insert]
    by_cases hveq : v = xorVertOf u
    · subst hveq
      rcases hvar with hu | hu
      · simp [← hu]
      · simp [← hu]
    · have hnx : xorVarX v ≠ u := fun h => hveq (by
        rcases hvar with hu | hu
        · exact xorVarX_inj (h.trans hu)
        · exact False.elim (xorVarX_ne_xorVarY _ _ (h.trans hu)))
      have hny : xorVarY v ≠ u := fun h => hveq (by
        rcases hvar with hu | hu
        · exact False.elim (xorVarY_ne_xorVarX _ _ (h.trans hu))
        · exact xorVarY_inj (h.trans hu))
      simp [assignSet_ne σ hnx, assignSet_ne σ hny, hveq]

private theorem orAligned_assign_pair {G : PebDAG} {σ : PartialAssign (2 * G.numVerts)}
    (hal : orAligned σ) (v : Fin G.numVerts) (bx by_ : Bool)
    (hfree : σ (xorVarX v) = none ∧ σ (xorVarY v) = none)
    (hvalidPair : bx = true ∨ by_ = true ∨ (bx = false ∧ by_ = false)) :
    let σ' := assignSet (assignSet σ (xorVarX v) bx) (xorVarY v) by_
    orAligned σ' ∧
    (bx = false ∧ by_ = false →
      orPebSet σ' = orPebSet σ ∧ orVertState σ' v = some false ∧
      ∀ z, z ≠ v → orVertState σ' z = orVertState σ z) ∧
    (bx = true ∨ by_ = true →
      orPebSet σ' = insert v (orPebSet σ) ∧
      ∀ z, z ≠ v → orVertState σ' z = orVertState σ z) := by
  intro σ'
  have hxy : xorVarX v ≠ xorVarY v := xorVarX_ne_xorVarY v v
  have hx' : σ' (xorVarX v) = some bx := by
    dsimp only [σ']; rw [assignSet_ne _ hxy, assignSet_self]
  have hy' : σ' (xorVarY v) = some by_ := by
    dsimp only [σ']; rw [assignSet_self]
  have hoth : ∀ z : Fin G.numVerts, z ≠ v →
      σ' (xorVarX z) = σ (xorVarX z) ∧ σ' (xorVarY z) = σ (xorVarY z) := by
    intro z hz
    have h1 : xorVarX z ≠ xorVarY v := xorVarX_ne_xorVarY z v
    have h2 : xorVarX z ≠ xorVarX v := fun h => hz (xorVarX_inj h)
    have h3 : xorVarY z ≠ xorVarY v := fun h => hz (xorVarY_inj h)
    have h4 : xorVarY z ≠ xorVarX v := xorVarY_ne_xorVarX z v
    dsimp only [σ']
    exact ⟨by rw [assignSet_ne _ h1, assignSet_ne _ h2],
           by rw [assignSet_ne _ h3, assignSet_ne _ h4]⟩
  have hstate_oth : ∀ z, z ≠ v → orVertState σ' z = orVertState σ z := by
    intro z hz
    obtain ⟨h1, h2⟩ := hoth z hz
    simp only [orVertState, h1, h2]
  refine ⟨?_, ?_, ?_⟩
  · intro z
    by_cases hzv : z = v
    · subst hzv
      rcases hvalidPair with rfl | rfl | ⟨rfl, rfl⟩
      · left; left; exact hx'
      · left; right; exact hy'
      · right; left; exact ⟨hx', hy'⟩
    · obtain ⟨h1, h2⟩ := hoth z hzv
      simpa [h1, h2] using hal z
  · rintro ⟨rfl, rfl⟩
    refine ⟨?_, ?_, hstate_oth⟩
    · ext z
      simp only [mem_orPebSet_iff]
      by_cases hzv : z = v
      · subst hzv; simp [hx', hy', hfree.1, hfree.2]
      · obtain ⟨h1, h2⟩ := hoth z hzv; simp [h1, h2]
    · exact (orVertState_eq_false_iff σ' v).mpr ⟨hx', hy'⟩
  · intro htr
    refine ⟨?_, hstate_oth⟩
    · ext z
      simp only [mem_orPebSet_iff, Finset.mem_insert]
      by_cases hzv : z = v
      · subst hzv
        rcases htr with rfl | rfl <;> simp [hx', hy']
      · obtain ⟨h1, h2⟩ := hoth z hzv; simp [h1, h2, hzv]

private theorem assignSet_comm_ne {n : Nat} (ρ : PartialAssign n) {u v : Fin n} (hne : u ≠ v)
    (a b : Bool) :
    assignSet (assignSet ρ u a) v b = assignSet (assignSet ρ v b) u a := by
  funext w
  by_cases hwu : w = u
  · subst hwu; rw [assignSet_ne _ hne, assignSet_self, assignSet_self]
  · by_cases hwv : w = v
    · subst hwv; rw [assignSet_self, assignSet_ne _ (Ne.symm hne), assignSet_self]
    · rw [assignSet_ne _ hwv, assignSet_ne _ hwu, assignSet_ne _ hwu, assignSet_ne _ hwv]

/-- **Ben-Sasson (2009) Black-Pebbling Extraction from `DPLLTree (pebORCNF G)`
(`dpll_pebORCNF_to_blackPeb`):**
for every `OR`-aligned partial assignment `σ` and every valid `DPLLTree` `d` refuting `pebORCNF G`
under `σ`, there exists a vertex `z` with `orVertState σ z = some false ∨ z = G.sink` and a pure
black-pebbling sequence on `G` from `orPebSet σ` to `insert z (orPebSet σ)` of peak pebble count
at most `(orPebSet σ).card + dpllStrahler d`. -/
theorem dpll_pebORCNF_to_blackPeb {G : PebDAG} :
    ∀ (sz : Nat) (d : DPLLTree (2 * G.numVerts)), d.size ≤ sz →
    ∀ {σ : PartialAssign (2 * G.numVerts)},
      orAligned σ → d.isValid (pebORCNF G) σ = true →
      ∃ z : Fin G.numVerts,
        (orVertState σ z = some false ∨ z = G.sink) ∧
        BlackPebReachDAG G ((orPebSet σ).card + dpllStrahler d)
          (orPebSet σ) (insert z (orPebSet σ)) := by
  intro sz
  induction sz with
  | zero =>
      intro d hsz
      have hpos : 1 ≤ d.size := Nat.le_trans d.one_le_leaves d.leaves_le_size
      omega
  | succ sz ih =>
      intro d hsz σ hal hval
      cases d with
      | falsified c =>
          simp only [DPLLTree.isValid, Bool.and_eq_true, decide_eq_true_eq] at hval
          obtain ⟨hc_mem, hc_fal⟩ := hval
          have hfal := (Clause.falsifiedBy_iff σ c).mp hc_fal
          simp only [pebORCNF, List.mem_append, List.mem_flatMap] at hc_mem
          rcases hc_mem with ⟨v, _, hcv⟩ | hsink
          · unfold pebORVertexClauses at hcv
            cases hpar : G.parents v with
            | none =>
                rw [hpar] at hcv
                simp only [pebORSourceClauses, List.mem_singleton] at hcv
                subst hcv
                have hx := hfal ⟨xorVarX v, true⟩ (by simp)
                have hy := hfal ⟨xorVarY v, true⟩ (by simp)
                refine ⟨v, Or.inl ((orVertState_eq_false_iff σ v).mpr ⟨hx, hy⟩), ?_⟩
                refine .step (by simp [dpllStrahler]) (.place v (fun u w hp => by rw [hpar] at hp; cases hp)) ?_
                exact .refl (by
                  have := Finset.card_insert_le v (orPebSet σ)
                  simp only [dpllStrahler]; omega)
            | some uw =>
                obtain ⟨u, w⟩ := uw
                rw [hpar] at hcv
                simp only [pebORInternalClauses, List.mem_cons, List.not_mem_nil, or_false] at hcv
                have huv : u ∈ orPebSet σ ∧ w ∈ orPebSet σ ∧
                    orVertState σ v = some false := by
                  rcases hcv with rfl | rfl | rfl | rfl
                  · exact ⟨(mem_orPebSet_iff σ u).mpr (Or.inl (hfal ⟨xorVarX u, false⟩ (by simp))),
                           (mem_orPebSet_iff σ w).mpr (Or.inl (hfal ⟨xorVarX w, false⟩ (by simp))),
                           (orVertState_eq_false_iff σ v).mpr
                             ⟨hfal ⟨xorVarX v, true⟩ (by simp), hfal ⟨xorVarY v, true⟩ (by simp)⟩⟩
                  · exact ⟨(mem_orPebSet_iff σ u).mpr (Or.inl (hfal ⟨xorVarX u, false⟩ (by simp))),
                           (mem_orPebSet_iff σ w).mpr (Or.inr (hfal ⟨xorVarY w, false⟩ (by simp))),
                           (orVertState_eq_false_iff σ v).mpr
                             ⟨hfal ⟨xorVarX v, true⟩ (by simp), hfal ⟨xorVarY v, true⟩ (by simp)⟩⟩
                  · exact ⟨(mem_orPebSet_iff σ u).mpr (Or.inr (hfal ⟨xorVarY u, false⟩ (by simp))),
                           (mem_orPebSet_iff σ w).mpr (Or.inl (hfal ⟨xorVarX w, false⟩ (by simp))),
                           (orVertState_eq_false_iff σ v).mpr
                             ⟨hfal ⟨xorVarX v, true⟩ (by simp), hfal ⟨xorVarY v, true⟩ (by simp)⟩⟩
                  · exact ⟨(mem_orPebSet_iff σ u).mpr (Or.inr (hfal ⟨xorVarY u, false⟩ (by simp))),
                           (mem_orPebSet_iff σ w).mpr (Or.inr (hfal ⟨xorVarY w, false⟩ (by simp))),
                           (orVertState_eq_false_iff σ v).mpr
                             ⟨hfal ⟨xorVarX v, true⟩ (by simp), hfal ⟨xorVarY v, true⟩ (by simp)⟩⟩
                refine ⟨v, Or.inl huv.2.2, ?_⟩
                refine .step (by simp [dpllStrahler])
                  (.place v (fun u' w' hp => by
                    rw [hpar] at hp; injection hp with hpair
                    have h1 : u' = u := congrArg Prod.fst hpair |>.symm
                    have h2 : w' = w := congrArg Prod.snd hpair |>.symm
                    subst h1; subst h2; exact ⟨huv.1, huv.2.1⟩)) ?_
                exact .refl (by
                  have := Finset.card_insert_le v (orPebSet σ)
                  simp only [dpllStrahler]; omega)
          · simp only [pebORSinkClauses, List.mem_cons, List.not_mem_nil, or_false] at hsink
            have hmemS : G.sink ∈ orPebSet σ := by
              rcases hsink with rfl | rfl
              · exact (mem_orPebSet_iff σ G.sink).mpr (Or.inl (hfal ⟨xorVarX G.sink, false⟩ (by simp)))
              · exact (mem_orPebSet_iff σ G.sink).mpr (Or.inr (hfal ⟨xorVarY G.sink, false⟩ (by simp)))
            refine ⟨G.sink, Or.inr rfl, ?_⟩
            rw [Finset.insert_eq_of_mem hmemS]
            exact .refl (by simp [dpllStrahler])
      | branch u l r =>
          simp only [DPLLTree.isValid, Bool.and_eq_true, Option.isNone_iff_eq_none] at hval
          obtain ⟨⟨hu_none, hlv⟩, hrv⟩ := hval
          have hl_sz : l.size ≤ sz := by simp only [DPLLTree.size] at hsz; omega
          have hr_sz : r.size ≤ sz := by simp only [DPLLTree.size] at hsz; omega
          let v : Fin G.numVerts := xorVertOf u
          have hu_var : u = xorVarX v ∨ u = xorVarY v := by
            by_cases hev : u.val % 2 = 0
            · left; ext; simp [v, xorVarX, xorVertOf]; omega
            · right; ext; simp [v, xorVarY, xorVertOf]; omega
          have hrl_le : dpllStrahler l ≤ dpllStrahler (.branch u l r) := by
            dsimp only [dpllStrahler]; split <;> omega
          have hrr_le : dpllStrahler r ≤ dpllStrahler (.branch u l r) := by
            dsimp only [dpllStrahler]; split <;> omega
          rcases hal v with hv_true | ⟨hvx_f, hvy_f⟩ | ⟨hvx_n, hvy_n⟩
          · -- `v` is already pebbled (`orPebSet (assignSet σ u true) = orPebSet σ`).
            obtain ⟨halT, hpebT⟩ := orAligned_assign_true hal u
            have hv_in : v ∈ orPebSet σ := (mem_orPebSet_iff σ v).mpr hv_true
            have hpeb_eq : orPebSet (assignSet σ u true) = orPebSet σ := by
              rw [hpebT, Finset.insert_eq_of_mem hv_in]
            obtain ⟨z, hz_st, hreach⟩ := ih r hr_sz halT hrv
            rw [hpeb_eq] at hreach
            have hz_st' : orVertState σ z = some false ∨ z = G.sink := by
              rcases hz_st with hzf | rfl
              · left
                have hzv : z ≠ v := by
                  intro heq; subst heq
                  have hpair := (orVertState_eq_false_iff _ v).mp hzf
                  rcases hu_var with hu_eq | hu_eq
                  · rw [← hu_eq, assignSet_self] at hpair; cases hpair.1
                  · rw [← hu_eq, assignSet_self] at hpair; cases hpair.2
                have hnx : xorVarX z ≠ u := fun h => hzv (by
                  rcases hu_var with hu_eq | hu_eq
                  · exact xorVarX_inj (h.trans hu_eq)
                  · exact False.elim (xorVarX_ne_xorVarY _ _ (h.trans hu_eq)))
                have hny : xorVarY z ≠ u := fun h => hzv (by
                  rcases hu_var with hu_eq | hu_eq
                  · exact False.elim (xorVarY_ne_xorVarX _ _ (h.trans hu_eq))
                  · exact xorVarY_inj (h.trans hu_eq))
                have hpair := (orVertState_eq_false_iff _ z).mp hzf
                rw [assignSet_ne σ hnx, assignSet_ne σ hny] at hpair
                exact (orVertState_eq_false_iff σ z).mpr hpair
              · exact Or.inr rfl
            exact ⟨z, hz_st', hreach.mono (by omega)⟩
          · -- Impossible: `u` is unassigned (`hu_none`), yet both `x_v, y_v` are `some false`.
            exfalso
            rcases hu_var with hu_eq | hu_eq
            · rw [← hu_eq, hu_none] at hvx_f; cases hvx_f
            · rw [← hu_eq, hu_none] at hvy_f; cases hvy_f
          · -- Both `x_v` and `y_v` are free (`none`). Split on whether `r` drops Strahler rank.
            have hv_nmem : v ∉ orPebSet σ := by
              rw [mem_orPebSet_iff]; simp [hvx_n, hvy_n]
            let σFF := assignSet (assignSet σ (xorVarX v) false) (xorVarY v) false
            have hFF_spec := orAligned_assign_pair hal v false false ⟨hvx_n, hvy_n⟩
              (Or.inr (Or.inr ⟨rfl, rfl⟩))
            have hFF_ext : ∀ w b, assignSet σ u false w = some b → σFF w = some b := by
              intro w b hw
              by_cases hwu : w = u
              · subst hwu; simp only [assignSet_self, Option.some.injEq] at hw; subst hw
                rcases hu_var with hu_eq | hu_eq
                · rw [hu_eq]; dsimp only [σFF]
                  rw [assignSet_ne _ (xorVarX_ne_xorVarY v v), assignSet_self]
                · rw [hu_eq]; dsimp only [σFF]; rw [assignSet_self]
              · rw [assignSet_ne σ hwu] at hw
                have hwx : w ≠ xorVarX v := fun h => by subst h; rw [hvx_n] at hw; cases hw
                have hwy : w ≠ xorVarY v := fun h => by subst h; rw [hvy_n] at hw; cases hw
                dsimp only [σFF]; rw [assignSet_ne _ hwy, assignSet_ne _ hwx]; exact hw
            let lFF := restrictDPLL l σFF
            have hlFF_val : lFF.isValid (pebORCNF G) σFF = true :=
              restrictDPLL_valid l hlv hFF_ext
            have hlFF_sz : lFF.size ≤ sz := Nat.le_trans (restrictDPLL_size_le l σFF) hl_sz
            have hlFF_str : dpllStrahler lFF ≤ dpllStrahler l := restrictDPLL_strahler_le l σFF
            obtain ⟨z₀, hz₀_st, hreach₀⟩ := ih lFF hlFF_sz hFF_spec.1 hlFF_val
            obtain ⟨hpebFF, _, hstFF_oth⟩ := hFF_spec.2.1 ⟨rfl, rfl⟩
            rw [hpebFF] at hreach₀
            by_cases hz₀v : z₀ = v
            · subst hz₀v
              -- `hreach₀` pebbles `v` from `orPebSet σ` in `≤ |B| + dpllStrahler l`.
              have hreach₀' : BlackPebReachDAG G
                  ((orPebSet σ).card + dpllStrahler (.branch u l r))
                  (orPebSet σ) (insert v (orPebSet σ)) :=
                hreach₀.mono (by omega)
              have hcombine : ∀ (z₁ : Fin G.numVerts),
                  (orVertState σ z₁ = some false ∨ z₁ = G.sink) →
                  BlackPebReachDAG G ((orPebSet σ).card + dpllStrahler (.branch u l r))
                    (insert v (orPebSet σ)) (insert z₁ (insert v (orPebSet σ))) →
                  ∃ z : Fin G.numVerts, (orVertState σ z = some false ∨ z = G.sink) ∧
                    BlackPebReachDAG G ((orPebSet σ).card + dpllStrahler (.branch u l r))
                      (orPebSet σ) (insert z (orPebSet σ)) := by
                intro z₁ hz₁ h1
                refine ⟨z₁, hz₁, ?_⟩
                by_cases hz₁v : z₁ = v
                · subst hz₁v
                  have hins_eq : insert v (insert v (orPebSet σ)) = insert v (orPebSet σ) := by simp
                  rw [hins_eq] at h1
                  exact hreach₀'.trans h1
                · have her : (insert z₁ (insert v (orPebSet σ))).erase v =
                      insert z₁ (orPebSet σ) := by
                    ext w
                    simp only [Finset.mem_erase, Finset.mem_insert]
                    constructor
                    · rintro ⟨hwv, rfl | rfl | hwB⟩
                      · exact Or.inl rfl
                      · exact absurd rfl hwv
                      · exact Or.inr hwB
                    · rintro (rfl | hwB)
                      · exact ⟨hz₁v, Or.inl rfl⟩
                      · exact ⟨fun h => hv_nmem (h ▸ hwB), Or.inr (Or.inr hwB)⟩
                  have hcard_er : (insert z₁ (orPebSet σ)).card ≤
                      (insert z₁ (insert v (orPebSet σ))).card := by
                    rw [← her]; exact Finset.card_erase_le
                  have hrem : BlackPebReachDAG G
                      ((orPebSet σ).card + dpllStrahler (.branch u l r))
                      (insert z₁ (insert v (orPebSet σ))) (insert z₁ (orPebSet σ)) :=
                    .step h1.end_card_le (.remove v) (by
                      rw [her]
                      exact .refl (Nat.le_trans hcard_er h1.end_card_le))
                  exact (hreach₀'.trans h1).trans hrem
              by_cases hrr_lt : dpllStrahler r < dpllStrahler (.branch u l r)
              · -- Subcase (i): `dpllStrahler r < dpllStrahler d` -> recurse into `r`!
                obtain ⟨halT, hpebT⟩ := orAligned_assign_true hal u
                have hpebT' : orPebSet (assignSet σ u true) = insert v (orPebSet σ) := hpebT
                obtain ⟨z₁, hz₁_st, hreach₁⟩ := ih r hr_sz halT hrv
                rw [hpebT'] at hreach₁
                have hcard_ins : (insert v (orPebSet σ)).card = (orPebSet σ).card + 1 :=
                  Finset.card_insert_of_notMem hv_nmem
                have hz₁_st' : orVertState σ z₁ = some false ∨ z₁ = G.sink := by
                  rcases hz₁_st with hzf | rfl
                  · left
                    have hz₁v : z₁ ≠ v := by
                      intro heq; subst heq
                      have hpair := (orVertState_eq_false_iff _ v).mp hzf
                      rcases hu_var with hu_eq | hu_eq
                      · rw [← hu_eq, assignSet_self] at hpair; cases hpair.1
                      · rw [← hu_eq, assignSet_self] at hpair; cases hpair.2
                    have hnx : xorVarX z₁ ≠ u := fun h => hz₁v (by
                      rcases hu_var with hu_eq | hu_eq
                      · exact xorVarX_inj (h.trans hu_eq)
                      · exact False.elim (xorVarX_ne_xorVarY _ _ (h.trans hu_eq)))
                    have hny : xorVarY z₁ ≠ u := fun h => hz₁v (by
                      rcases hu_var with hu_eq | hu_eq
                      · exact False.elim (xorVarY_ne_xorVarX _ _ (h.trans hu_eq))
                      · exact xorVarY_inj (h.trans hu_eq))
                    have hpair := (orVertState_eq_false_iff _ z₁).mp hzf
                    rw [assignSet_ne σ hnx, assignSet_ne σ hny] at hpair
                    exact (orVertState_eq_false_iff σ z₁).mpr hpair
                  · exact Or.inr rfl
                exact hcombine z₁ hz₁_st' (hreach₁.mono (by rw [hcard_ins]; omega))
              · -- Subcase (ii): `dpllStrahler l < dpllStrahler d` -> set partner variable to `true` in `l`!
                have hrl_lt : dpllStrahler l < dpllStrahler (.branch u l r) := by
                  dsimp only [dpllStrahler] at hrr_lt ⊢
                  split at hrr_lt <;> split <;> omega
                rcases hu_var with hu_eq | hu_eq
                · -- `u = xorVarX v`: set `x_v = false, y_v = true`.
                  let σFT := assignSet (assignSet σ (xorVarX v) false) (xorVarY v) true
                  have hFT_spec := orAligned_assign_pair hal v false true ⟨hvx_n, hvy_n⟩
                    (Or.inr (Or.inl rfl))
                  have hFT_ext : ∀ w b, assignSet σ u false w = some b → σFT w = some b := by
                    intro w b hw
                    rw [hu_eq] at hw
                    by_cases hwx : w = xorVarX v
                    · subst hwx; simp only [assignSet_self, Option.some.injEq] at hw; subst hw
                      dsimp only [σFT]; rw [assignSet_ne _ (xorVarX_ne_xorVarY v v), assignSet_self]
                    · rw [assignSet_ne σ hwx] at hw
                      have hwy : w ≠ xorVarY v := fun h => by subst h; rw [hvy_n] at hw; cases hw
                      dsimp only [σFT]; rw [assignSet_ne _ hwy, assignSet_ne _ hwx]; exact hw
                  let lFT := restrictDPLL l σFT
                  have hlFT_val : lFT.isValid (pebORCNF G) σFT = true :=
                    restrictDPLL_valid l hlv hFT_ext
                  have hlFT_sz : lFT.size ≤ sz := Nat.le_trans (restrictDPLL_size_le l σFT) hl_sz
                  have hlFT_str : dpllStrahler lFT ≤ dpllStrahler l := restrictDPLL_strahler_le l σFT
                  obtain ⟨z₁, hz₁_st, hreach₁⟩ := ih lFT hlFT_sz hFT_spec.1 hlFT_val
                  obtain ⟨hpebFT, hstFT_oth⟩ := hFT_spec.2.2 (Or.inr rfl)
                  rw [hpebFT] at hreach₁
                  have hcard_ins : (insert v (orPebSet σ)).card = (orPebSet σ).card + 1 :=
                    Finset.card_insert_of_notMem hv_nmem
                  have hz₁_st' : orVertState σ z₁ = some false ∨ z₁ = G.sink := by
                    rcases hz₁_st with hzf | rfl
                    · left
                      have hz₁v : z₁ ≠ v := by
                        intro heq; subst heq
                        have := (orVertState_eq_false_iff _ v).mp hzf
                        simp [σFT, assignSet_self] at this
                      rwa [hstFT_oth z₁ hz₁v] at hzf
                    · exact Or.inr rfl
                  exact hcombine z₁ hz₁_st' (hreach₁.mono (by rw [hcard_ins]; omega))
                · -- `u = xorVarY v`: set `x_v = true, y_v = false`.
                  let σTF := assignSet (assignSet σ (xorVarX v) true) (xorVarY v) false
                  have hTF_spec := orAligned_assign_pair hal v true false ⟨hvx_n, hvy_n⟩
                    (Or.inl rfl)
                  have hTF_ext : ∀ w b, assignSet σ u false w = some b → σTF w = some b := by
                    intro w b hw
                    rw [hu_eq] at hw
                    by_cases hwy : w = xorVarY v
                    · subst hwy; simp only [assignSet_self, Option.some.injEq] at hw; subst hw
                      dsimp only [σTF]; rw [assignSet_self]
                    · rw [assignSet_ne σ hwy] at hw
                      have hwx : w ≠ xorVarX v := fun h => by subst h; rw [hvx_n] at hw; cases hw
                      dsimp only [σTF]; rw [assignSet_ne _ hwy, assignSet_ne _ hwx]; exact hw
                  let lTF := restrictDPLL l σTF
                  have hlTF_val : lTF.isValid (pebORCNF G) σTF = true :=
                    restrictDPLL_valid l hlv hTF_ext
                  have hlTF_sz : lTF.size ≤ sz := Nat.le_trans (restrictDPLL_size_le l σTF) hl_sz
                  have hlTF_str : dpllStrahler lTF ≤ dpllStrahler l := restrictDPLL_strahler_le l σTF
                  obtain ⟨z₁, hz₁_st, hreach₁⟩ := ih lTF hlTF_sz hTF_spec.1 hlTF_val
                  obtain ⟨hpebTF, hstTF_oth⟩ := hTF_spec.2.2 (Or.inl rfl)
                  rw [hpebTF] at hreach₁
                  have hcard_ins : (insert v (orPebSet σ)).card = (orPebSet σ).card + 1 :=
                    Finset.card_insert_of_notMem hv_nmem
                  have hz₁_st' : orVertState σ z₁ = some false ∨ z₁ = G.sink := by
                    rcases hz₁_st with hzf | rfl
                    · left
                      have hz₁v : z₁ ≠ v := by
                        intro heq; subst heq
                        have := (orVertState_eq_false_iff _ v).mp hzf
                        simp [σTF, assignSet_ne _ (xorVarX_ne_xorVarY v v), assignSet_self] at this
                      rwa [hstTF_oth z₁ hz₁v] at hzf
                    · exact Or.inr rfl
                  exact hcombine z₁ hz₁_st' (hreach₁.mono (by rw [hcard_ins]; omega))
            · -- `z₀ ≠ v`: already a valid target for `σ`!
              have hz₀_st' : orVertState σ z₀ = some false ∨ z₀ = G.sink := by
                rcases hz₀_st with hzf | rfl
                · left; rwa [hstFF_oth z₀ hz₀v] at hzf
                · exact Or.inr rfl
              exact ⟨z₀, hz₀_st', hreach₀.mono (by omega)⟩

/-- **Ben-Sasson (2009) Black-Pebbling Lower Bound for `TreeRes` Space on `pebORCNF G`
(`treeRes_pebORCNF_to_blackPeb`):**
every `TreeResProof (pebORCNF G)` yields a pure black pebbling of `G` with peak pebble count at
most `strahlerRank (treeResToBinTree π.tree)`, and every `TreeResBBProof (pebORCNF G)` yields a
pure black pebbling of `G` with peak pebble count at most `b.clauseSpace`. -/
theorem treeRes_pebORCNF_to_blackPeb (G : PebDAG) :
    (∀ π : TreeResProof (pebORCNF G),
      BlackPebReachDAG G (strahlerRank (treeResToBinTree π.tree)) ∅ {G.sink}) ∧
    (∀ b : TreeResBBProof (pebORCNF G),
      BlackPebReachDAG G b.clauseSpace ∅ {G.sink}) := by
  have htree : ∀ π : TreeResProof (pebORCNF G),
      BlackPebReachDAG G (strahlerRank (treeResToBinTree π.tree)) ∅ {G.sink} := by
    intro π
    let d := π.toDPLL.tree
    have hval : d.isValid (pebORCNF G) (emptyAssign (2 * G.numVerts)) = true := π.toDPLL.valid
    have hal : orAligned (G := G) (emptyAssign (2 * G.numVerts)) := fun _ =>
      Or.inr (Or.inr ⟨rfl, rfl⟩)
    obtain ⟨z, hz_st, hreach⟩ := dpll_pebORCNF_to_blackPeb d.size d le_rfl hal hval
    have hz_sink : z = G.sink := by
      rcases hz_st with hzf | rfl
      · exfalso
        have := (orVertState_eq_false_iff _ z).mp hzf
        simp [emptyAssign] at this
      · rfl
    subst hz_sink
    have hemp : orPebSet (G := G) (emptyAssign (2 * G.numVerts)) = ∅ := by
      ext v; simp [mem_orPebSet_iff, emptyAssign]
    rw [hemp, Finset.card_empty, Nat.zero_add] at hreach
    have hstr : dpllStrahler d ≤ strahlerRank (treeResToBinTree π.tree) :=
      dpllStrahler_treeResToDPLL_le π.tree (emptyAssign (2 * G.numVerts))
    exact hreach.mono hstr
  refine ⟨htree, fun b => ?_⟩
  obtain ⟨π, hstr, _⟩ := (treeRes_clauseSpace_eq_strahler (pebORCNF G)).2 b
  exact (htree π).mono hstr

/-! ### Linear-Length Constant-Width `DAGRes` Upper Bound for `pebORCNF G` -/

section PebORDAGUB

private def orClauseEqv {n : Nat} (c d : Clause n) : Prop :=
  ∀ l, l ∈ c ↔ l ∈ d

private theorem or_exactResolvent_eqv {n : Nat} {cL cR target : Clause n} {v : Fin n}
    (hL : ∀ l ∈ cL, l = ⟨v, true⟩ ∨ l ∈ target)
    (hR : ∀ l ∈ cR, l = ⟨v, false⟩ ∨ l ∈ target)
    (ht : ∀ l ∈ target, (l ∈ cL ∧ l ≠ ⟨v, true⟩) ∨ (l ∈ cR ∧ l ≠ ⟨v, false⟩)) :
    orClauseEqv (exactResolvent cL cR v) target := by
  intro l
  rw [mem_exactResolvent]
  constructor
  · rintro (⟨hl, hne⟩ | ⟨hl, hne⟩)
    · rcases hL l hl with rfl | ht'
      · exact False.elim (hne rfl)
      · exact ht'
    · rcases hR l hl with rfl | ht'
      · exact False.elim (hne rfl)
      · exact ht'
  · exact ht l

private theorem or_clauseWidth_le_of_eqv {n : Nat} {c target : Clause n}
    (heqv : orClauseEqv c target) (hlen : target.length ≤ 4) : clauseWidth c ≤ 4 :=
  Nat.le_trans (clauseWidth_subset_le (fun l hl => (heqv l).mp hl))
    (Nat.le_trans (clauseWidth_le_length target) hlen)

private theorem or_foldl_max_width_le {n : Nat} (m : List (Clause n))
    (hw : ∀ c ∈ m, clauseWidth c ≤ 4) : cfgMaxWidth m ≤ 4 := by
  dsimp only [cfgMaxWidth]
  have hgen : ∀ (xs : List (Clause n)) (init : Nat),
      init ≤ 4 → (∀ c ∈ xs, clauseWidth c ≤ 4) →
      xs.foldl (fun acc c => max acc (clauseWidth c)) init ≤ 4 := by
    intro xs
    induction xs with
    | nil => intro init hi _; exact hi
    | cons x xs ih =>
        intro init hi hall
        apply ih (max init (clauseWidth x))
        · exact Nat.max_le.mpr ⟨hi, hall x List.mem_cons_self⟩
        · exact fun c hc => hall c (List.mem_cons_of_mem _ hc)
  exact hgen m 0 (Nat.zero_le 4) hw

private structure ORDerState {n : Nat} (cnf : CNF n) where
  cfg : List (Clause n)
  steps : List (ResConfigStep n)
  hrun : resConfigRun [] steps = cfg
  hvalid : resConfigValid cnf [] steps = true
  hwidth : ∀ m ∈ resConfigTrace [] steps, ∀ c ∈ m, clauseWidth c ≤ 4

private def ORDerState.init {n : Nat} (cnf : CNF n) : ORDerState cnf where
  cfg := []
  steps := []
  hrun := rfl
  hvalid := rfl
  hwidth := by
    intro m hm c hc
    simp only [resConfigTrace, List.mem_cons, List.not_mem_nil, or_false] at hm
    subst hm; cases hc

private def ORDerState.pushDownload {n : Nat} {cnf : CNF n} (st : ORDerState cnf)
    (c : Clause n) (hc : c ∈ cnf) (hw : clauseWidth c ≤ 4) : ORDerState cnf where
  cfg := st.cfg ++ [c]
  steps := st.steps ++ [.download c]
  hrun := by rw [resConfigRun_append, st.hrun]; rfl
  hvalid := by rw [resConfigValid_append, st.hvalid, st.hrun]; simp [resConfigValid, ResConfigStep.isValid, hc]
  hwidth := by
    intro m hm c' hc'
    rcases mem_resConfigTrace_append [] st.steps [.download c] hm with h1 | h2
    · exact st.hwidth m h1 c' hc'
    · rw [st.hrun] at h2
      simp only [resConfigTrace, ResConfigStep.next, List.mem_cons, List.not_mem_nil, or_false] at h2
      rcases h2 with rfl | rfl
      · exact st.hwidth st.cfg (st.hrun ▸ resConfigRun_mem_trace [] st.steps) c' hc'
      · simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hc'
        rcases hc' with hOld | rfl
        · exact st.hwidth st.cfg (st.hrun ▸ resConfigRun_mem_trace [] st.steps) c' hOld
        · exact hw

private def ORDerState.pushResolve {n : Nat} {cnf : CNF n} (st : ORDerState cnf)
    (v : Fin n) (iL iR : Nat) {cL cR : Clause n}
    (hL : st.cfg[iL]? = some cL) (hR : st.cfg[iR]? = some cR)
    (hvL : ⟨v, true⟩ ∈ cL) (hvR : ⟨v, false⟩ ∈ cR)
    (hw : clauseWidth (exactResolvent cL cR v) ≤ 4) : ORDerState cnf where
  cfg := st.cfg ++ [exactResolvent cL cR v]
  steps := st.steps ++ [.resolve v iL iR]
  hrun := by
    rw [resConfigRun_append, st.hrun]
    have h1 : st.cfg.getD iL [] = cL := by simp [List.getD, hL]
    have h2 : st.cfg.getD iR [] = cR := by simp [List.getD, hR]
    simp only [resConfigRun, ResConfigStep.next, h1, h2]
  hvalid := by
    rw [resConfigValid_append, st.hvalid, st.hrun]
    simp [resConfigValid, ResConfigStep.isValid, hL, hR, hvL, hvR]
  hwidth := by
    intro m hm c' hc'
    rcases mem_resConfigTrace_append [] st.steps [.resolve v iL iR] hm with h1 | h2
    · exact st.hwidth m h1 c' hc'
    · rw [st.hrun] at h2
      have h1 : st.cfg.getD iL [] = cL := by simp [List.getD, hL]
      have h2' : st.cfg.getD iR [] = cR := by simp [List.getD, hR]
      simp only [resConfigTrace, ResConfigStep.next, h1, h2',
        List.mem_cons, List.not_mem_nil, or_false] at h2
      rcases h2 with rfl | rfl
      · exact st.hwidth st.cfg (st.hrun ▸ resConfigRun_mem_trace [] st.steps) c' hc'
      · simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hc'
        rcases hc' with hOld | rfl
        · exact st.hwidth st.cfg (st.hrun ▸ resConfigRun_mem_trace [] st.steps) c' hOld
        · exact hw

private def ORDerState.pushErase {n : Nat} {cnf : CNF n} (st : ORDerState cnf)
    (keep : List Nat) (hnd : keep.Nodup) (hlt : ∀ i ∈ keep, i < st.cfg.length) :
    ORDerState cnf where
  cfg := keep.map (fun i => st.cfg.getD i [])
  steps := st.steps ++ [.erase keep]
  hrun := by rw [resConfigRun_append, st.hrun]; rfl
  hvalid := by
    rw [resConfigValid_append, st.hvalid, st.hrun]
    simp only [resConfigValid, ResConfigStep.isValid, hnd, decide_true, Bool.true_and,
      Bool.and_true, List.all_eq_true, decide_eq_true_eq]
    exact hlt
  hwidth := by
    intro m hm c' hc'
    rcases mem_resConfigTrace_append [] st.steps [.erase keep] hm with h1 | h2
    · exact st.hwidth m h1 c' hc'
    · rw [st.hrun] at h2
      simp only [resConfigTrace, ResConfigStep.next, List.mem_cons, List.not_mem_nil, or_false] at h2
      rcases h2 with rfl | rfl
      · exact st.hwidth st.cfg (st.hrun ▸ resConfigRun_mem_trace [] st.steps) c' hc'
      · obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hc'
        have hi_lt := hlt i hi
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi_lt]
        exact st.hwidth st.cfg (st.hrun ▸ resConfigRun_mem_trace [] st.steps) _ (List.getElem_mem hi_lt)

private theorem getElem?_append_pres {α : Type} (xs ys : List α) {i : Nat} {a : α}
    (h : xs[i]? = some a) : GetElem?.getElem? (xs ++ ys) i = some a := by
  have hi : i < xs.length := by
    by_contra hge
    rw [List.getElem?_eq_none (Nat.le_of_not_lt hge)] at h; cases h
  rw [List.getElem?_append_left hi]; exact h

private theorem getElem?_append_last {α : Type} (xs : List α) (a : α) :
    GetElem?.getElem? (xs ++ [a]) xs.length = some a := by
  rw [List.getElem?_append_right le_rfl]; simp

private theorem mem_pebORCNF_source {G : PebDAG} {v : Fin G.numVerts} (hp : G.parents v = none) :
    [⟨xorVarX v, true⟩, ⟨xorVarY v, true⟩] ∈ pebORCNF G := by
  simp only [pebORCNF, List.mem_append, List.mem_flatMap]
  left; exact ⟨v, List.mem_finRange v, by simp [pebORVertexClauses, hp, pebORSourceClauses]⟩

private theorem mem_pebORCNF_internal {G : PebDAG} {u w v : Fin G.numVerts}
    (hp : G.parents v = some (u, w)) {c : Clause (2 * G.numVerts)}
    (hc : c ∈ pebORInternalClauses G u w v) : c ∈ pebORCNF G := by
  simp only [pebORCNF, List.mem_append, List.mem_flatMap]
  left; exact ⟨v, List.mem_finRange v, by simp [pebORVertexClauses, hp, hc]⟩

private def buildPebORVerts (G : PebDAG) :
    ∀ k : Nat, k ≤ G.numVerts →
      { st : ORDerState (pebORCNF G) //
        st.steps.length ≤ 10 * k ∧
        ∀ v : Fin G.numVerts, v.val < k →
          ∃ (i : Nat) (c : Clause (2 * G.numVerts)),
            st.cfg[i]? = some c ∧ orClauseEqv c [⟨xorVarX v, true⟩, ⟨xorVarY v, true⟩] }
  | 0, _ => ⟨ORDerState.init (pebORCNF G), Nat.le_refl 0, fun _ hv => absurd hv (Nat.not_lt_zero _)⟩
  | k + 1, hk => by
      let prev := buildPebORVerts G k (Nat.le_of_lt hk)
      let st0 := prev.1
      let v : Fin G.numVerts := ⟨k, hk⟩
      cases hpar : G.parents v with
      | none =>
          let c0 : Clause (2 * G.numVerts) := [⟨xorVarX v, true⟩, ⟨xorVarY v, true⟩]
          let st1 := st0.pushDownload c0 (mem_pebORCNF_source hpar)
            (Nat.le_trans (clauseWidth_le_length c0) (by simp [c0]))
          refine ⟨st1, ?_, fun z hz => ?_⟩
          · have hprev : st0.steps.length ≤ 10 * k := prev.2.1
            simp only [st1, ORDerState.pushDownload, List.length_append, List.length_singleton]
            omega
          · by_cases hzk : z.val < k
            · obtain ⟨i, c, hget, heqv⟩ := prev.2.2 z hzk
              exact ⟨i, c, getElem?_append_pres st0.cfg [c0] hget, heqv⟩
            · have hzv : z = v := Fin.ext (by dsimp [v]; omega)
              subst hzv
              exact ⟨st0.cfg.length, c0, getElem?_append_last st0.cfg c0, fun _ => Iff.rfl⟩
      | some uw =>
          let u := uw.1
          let w := uw.2
          have hpar' : G.parents v = some (u, w) := hpar
          have hacyc := G.acyclic v u w hpar'
          have hne_uw : u ≠ w := G.distinct_parents v u w hpar'
          have hne_uv : u ≠ v := fun h => by have := congrArg Fin.val h; omega
          have hne_wv : w ≠ v := fun h => by have := congrArg Fin.val h; omega
          have hExU := prev.2.2 u hacyc.1
          have hExW := prev.2.2 w hacyc.2
          -- Choose concrete indices cleanly via `List.findIdx?` / `Classical.choose` (choice-free via `find?`)
          let pU : Clause (2 * G.numVerts) → Bool := fun c =>
            decide (⟨xorVarX u, true⟩ ∈ c) && decide (⟨xorVarY u, true⟩ ∈ c) &&
            c.all (fun l => decide (l = ⟨xorVarX u, true⟩) || decide (l = ⟨xorVarY u, true⟩))
          let pW : Clause (2 * G.numVerts) → Bool := fun c =>
            decide (⟨xorVarX w, true⟩ ∈ c) && decide (⟨xorVarY w, true⟩ ∈ c) &&
            c.all (fun l => decide (l = ⟨xorVarX w, true⟩) || decide (l = ⟨xorVarY w, true⟩))
          have hpU_iff : ∀ c, pU c = true ↔ orClauseEqv c [⟨xorVarX u, true⟩, ⟨xorVarY u, true⟩] := by
            intro c
            simp only [pU, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, Bool.or_eq_true,
              orClauseEqv, List.mem_cons, List.not_mem_nil, or_false]
            constructor
            · rintro ⟨⟨h1, h2⟩, hall⟩ l
              exact ⟨hall l, fun h => by rcases h with rfl | rfl <;> assumption⟩
            · intro h
              exact ⟨⟨(h _).mpr (Or.inl rfl), (h _).mpr (Or.inr rfl)⟩, fun l hl => (h l).mp hl⟩
          have hpW_iff : ∀ c, pW c = true ↔ orClauseEqv c [⟨xorVarX w, true⟩, ⟨xorVarY w, true⟩] := by
            intro c
            simp only [pW, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, Bool.or_eq_true,
              orClauseEqv, List.mem_cons, List.not_mem_nil, or_false]
            constructor
            · rintro ⟨⟨h1, h2⟩, hall⟩ l
              exact ⟨hall l, fun h => by rcases h with rfl | rfl <;> assumption⟩
            · intro h
              exact ⟨⟨(h _).mpr (Or.inl rfl), (h _).mpr (Or.inr rfl)⟩, fun l hl => (h l).mp hl⟩
          let iU := st0.cfg.findIdx pU
          let iW := st0.cfg.findIdx pW
          have hiU_lt : iU < st0.cfg.length := by
            rw [List.findIdx_lt_length]
            obtain ⟨i, c, hget, heqv⟩ := hExU
            exact ⟨c, List.mem_of_getElem? hget, (hpU_iff c).mpr heqv⟩
          have hiW_lt : iW < st0.cfg.length := by
            rw [List.findIdx_lt_length]
            obtain ⟨i, c, hget, heqv⟩ := hExW
            exact ⟨c, List.mem_of_getElem? hget, (hpW_iff c).mpr heqv⟩
          let cU := st0.cfg[iU]'hiU_lt
          let cW := st0.cfg[iW]'hiW_lt
          have hcU_get : st0.cfg[iU]? = some cU := List.getElem?_eq_getElem hiU_lt
          have hcW_get : st0.cfg[iW]? = some cW := List.getElem?_eq_getElem hiW_lt
          have hcU_eqv : orClauseEqv cU [⟨xorVarX u, true⟩, ⟨xorVarY u, true⟩] :=
            (hpU_iff cU).mp (List.findIdx_getElem (w := hiU_lt))
          have hcW_eqv : orClauseEqv cW [⟨xorVarX w, true⟩, ⟨xorVarY w, true⟩] :=
            (hpW_iff cW).mp (List.findIdx_getElem (w := hiW_lt))
          -- Axiom clauses for `v`:
          let a1 : Clause (2 * G.numVerts) :=
            [⟨xorVarX u, false⟩, ⟨xorVarX w, false⟩, ⟨xorVarX v, true⟩, ⟨xorVarY v, true⟩]
          let a2 : Clause (2 * G.numVerts) :=
            [⟨xorVarY u, false⟩, ⟨xorVarX w, false⟩, ⟨xorVarX v, true⟩, ⟨xorVarY v, true⟩]
          let a3 : Clause (2 * G.numVerts) :=
            [⟨xorVarX u, false⟩, ⟨xorVarY w, false⟩, ⟨xorVarX v, true⟩, ⟨xorVarY v, true⟩]
          let a4 : Clause (2 * G.numVerts) :=
            [⟨xorVarY u, false⟩, ⟨xorVarY w, false⟩, ⟨xorVarX v, true⟩, ⟨xorVarY v, true⟩]
          -- Step 1: download `a1`
          let st1 := st0.pushDownload a1 (mem_pebORCNF_internal hpar' (by simp [pebORInternalClauses, a1]))
            (Nat.le_trans (clauseWidth_le_length a1) (by simp [a1]))
          -- Step 2: resolve `cU` with `a1` on `xorVarX u` -> `[y_u, ¬x_w, x_v, y_v]`
          let r1 := exactResolvent cU a1 (xorVarX u)
          have hr1_eqv : orClauseEqv r1
              [⟨xorVarY u, true⟩, ⟨xorVarX w, false⟩, ⟨xorVarX v, true⟩, ⟨xorVarY v, true⟩] :=
            or_exactResolvent_eqv
              (fun l hl => by
                have := (hcU_eqv l).mp hl
                simp only [List.mem_cons, List.not_mem_nil, or_false] at this ⊢
                rcases this with rfl | rfl <;> simp)
              (fun l hl => by
                simp only [a1, List.mem_cons, List.not_mem_nil, or_false] at hl ⊢
                rcases hl with rfl | rfl | rfl | rfl <;> simp)
              (fun l hl => by
                simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
                rcases hl with rfl | rfl | rfl | rfl
                · left; exact ⟨(hcU_eqv _).mpr (by simp), by simp [Lit.mk.injEq]⟩
                · right; exact ⟨by simp [a1], by simp [Lit.mk.injEq, hne_uw.symm]⟩
                · right; exact ⟨by simp [a1], by simp [Lit.mk.injEq, hne_uv.symm]⟩
                · right; exact ⟨by simp [a1], by simp [Lit.mk.injEq]⟩)
          let st2 := st1.pushResolve (xorVarX u) iU st0.cfg.length
            (getElem?_append_pres _ _ hcU_get) (getElem?_append_last _ _)
            ((hcU_eqv _).mpr (by simp)) (by simp [a1])
            (or_clauseWidth_le_of_eqv hr1_eqv (by simp))
          -- Step 3: download `a2`
          let st3 := st2.pushDownload a2 (mem_pebORCNF_internal hpar' (by simp [pebORInternalClauses, a2]))
            (Nat.le_trans (clauseWidth_le_length a2) (by simp [a2]))
          -- Step 4: resolve `r1` with `a2` on `xorVarY u` -> `[¬x_w, x_v, y_v]`
          let r2 := exactResolvent r1 a2 (xorVarY u)
          have hr2_eqv : orClauseEqv r2
              [⟨xorVarX w, false⟩, ⟨xorVarX v, true⟩, ⟨xorVarY v, true⟩] :=
            or_exactResolvent_eqv
              (fun l hl => by
                have := (hr1_eqv l).mp hl
                simp only [List.mem_cons, List.not_mem_nil, or_false] at this ⊢
                rcases this with rfl | rfl | rfl | rfl <;> simp)
              (fun l hl => by
                simp only [a2, List.mem_cons, List.not_mem_nil, or_false] at hl ⊢
                rcases hl with rfl | rfl | rfl | rfl <;> simp)
              (fun l hl => by
                simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
                rcases hl with rfl | rfl | rfl
                · right; exact ⟨by simp [a2], by simp [Lit.mk.injEq]⟩
                · right; exact ⟨by simp [a2], by simp [Lit.mk.injEq]⟩
                · right; exact ⟨by simp [a2], by simp [Lit.mk.injEq, hne_uv.symm]⟩)
          let st4 := st3.pushResolve (xorVarY u) st1.cfg.length st2.cfg.length
            (getElem?_append_pres _ _ (getElem?_append_last _ _))
            (getElem?_append_last _ _)
            ((hr1_eqv _).mpr (by simp)) (by simp [a2])
            (or_clauseWidth_le_of_eqv hr2_eqv (by simp))
          -- Step 5: download `a3`
          let st5 := st4.pushDownload a3 (mem_pebORCNF_internal hpar' (by simp [pebORInternalClauses, a3]))
            (Nat.le_trans (clauseWidth_le_length a3) (by simp [a3]))
          -- Step 6: resolve `cU` with `a3` on `xorVarX u` -> `[y_u, ¬y_w, x_v, y_v]`
          let r3 := exactResolvent cU a3 (xorVarX u)
          have hr3_eqv : orClauseEqv r3
              [⟨xorVarY u, true⟩, ⟨xorVarY w, false⟩, ⟨xorVarX v, true⟩, ⟨xorVarY v, true⟩] :=
            or_exactResolvent_eqv
              (fun l hl => by
                have := (hcU_eqv l).mp hl
                simp only [List.mem_cons, List.not_mem_nil, or_false] at this ⊢
                rcases this with rfl | rfl <;> simp)
              (fun l hl => by
                simp only [a3, List.mem_cons, List.not_mem_nil, or_false] at hl ⊢
                rcases hl with rfl | rfl | rfl | rfl <;> simp)
              (fun l hl => by
                simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
                rcases hl with rfl | rfl | rfl | rfl
                · left; exact ⟨(hcU_eqv _).mpr (by simp), by simp [Lit.mk.injEq]⟩
                · right; exact ⟨by simp [a3], by simp [Lit.mk.injEq]⟩
                · right; exact ⟨by simp [a3], by simp [Lit.mk.injEq, hne_uv.symm]⟩
                · right; exact ⟨by simp [a3], by simp [Lit.mk.injEq]⟩)
          have hcU_st5 : st5.cfg[iU]? = some cU :=
            getElem?_append_pres _ _ (getElem?_append_pres _ _
              (getElem?_append_pres _ _ (getElem?_append_pres _ _
                (getElem?_append_pres _ _ hcU_get))))
          let st6 := st5.pushResolve (xorVarX u) iU st4.cfg.length
            hcU_st5 (getElem?_append_last _ _)
            ((hcU_eqv _).mpr (by simp)) (by simp [a3])
            (or_clauseWidth_le_of_eqv hr3_eqv (by simp))
          -- Step 7: download `a4`
          let st7 := st6.pushDownload a4 (mem_pebORCNF_internal hpar' (by simp [pebORInternalClauses, a4]))
            (Nat.le_trans (clauseWidth_le_length a4) (by simp [a4]))
          -- Step 8: resolve `r3` with `a4` on `xorVarY u` -> `[¬y_w, x_v, y_v]`
          let r4 := exactResolvent r3 a4 (xorVarY u)
          have hr4_eqv : orClauseEqv r4
              [⟨xorVarY w, false⟩, ⟨xorVarX v, true⟩, ⟨xorVarY v, true⟩] :=
            or_exactResolvent_eqv
              (fun l hl => by
                have := (hr3_eqv l).mp hl
                simp only [List.mem_cons, List.not_mem_nil, or_false] at this ⊢
                rcases this with rfl | rfl | rfl | rfl <;> simp)
              (fun l hl => by
                simp only [a4, List.mem_cons, List.not_mem_nil, or_false] at hl ⊢
                rcases hl with rfl | rfl | rfl | rfl <;> simp)
              (fun l hl => by
                simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
                rcases hl with rfl | rfl | rfl
                · right; exact ⟨by simp [a4], by simp [Lit.mk.injEq, hne_uw.symm]⟩
                · right; exact ⟨by simp [a4], by simp [Lit.mk.injEq]⟩
                · right; exact ⟨by simp [a4], by simp [Lit.mk.injEq, hne_uv.symm]⟩)
          let st8 := st7.pushResolve (xorVarY u) st5.cfg.length st6.cfg.length
            (getElem?_append_pres _ _ (getElem?_append_last _ _))
            (getElem?_append_last _ _)
            ((hr3_eqv _).mpr (by simp)) (by simp [a4])
            (or_clauseWidth_le_of_eqv hr4_eqv (by simp))
          -- Step 9: resolve `cW` with `r2` on `xorVarX w` -> `[y_w, x_v, y_v]`
          let r5 := exactResolvent cW r2 (xorVarX w)
          have hr5_eqv : orClauseEqv r5
              [⟨xorVarY w, true⟩, ⟨xorVarX v, true⟩, ⟨xorVarY v, true⟩] :=
            or_exactResolvent_eqv
              (fun l hl => by
                have := (hcW_eqv l).mp hl
                simp only [List.mem_cons, List.not_mem_nil, or_false] at this ⊢
                rcases this with rfl | rfl <;> simp)
              (fun l hl => by
                have := (hr2_eqv l).mp hl
                simp only [List.mem_cons, List.not_mem_nil, or_false] at this ⊢
                rcases this with rfl | rfl | rfl <;> simp)
              (fun l hl => by
                simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
                rcases hl with rfl | rfl | rfl
                · left; exact ⟨(hcW_eqv _).mpr (by simp), by simp [Lit.mk.injEq]⟩
                · right; exact ⟨(hr2_eqv _).mpr (by simp), by simp [Lit.mk.injEq, hne_wv.symm]⟩
                · right; exact ⟨(hr2_eqv _).mpr (by simp), by simp [Lit.mk.injEq]⟩)
          have hcW_st8 : st8.cfg[iW]? = some cW :=
            getElem?_append_pres _ _ (getElem?_append_pres _ _
              (getElem?_append_pres _ _ (getElem?_append_pres _ _
                (getElem?_append_pres _ _ (getElem?_append_pres _ _
                  (getElem?_append_pres _ _ (getElem?_append_pres _ _ hcW_get)))))))
          have hr2_st8 : st8.cfg[st3.cfg.length]? = some r2 :=
            getElem?_append_pres _ _ (getElem?_append_pres _ _
              (getElem?_append_pres _ _ (getElem?_append_pres _ _ (getElem?_append_last _ _))))
          let st9 := st8.pushResolve (xorVarX w) iW st3.cfg.length
            hcW_st8 hr2_st8 ((hcW_eqv _).mpr (by simp)) ((hr2_eqv _).mpr (by simp))
            (or_clauseWidth_le_of_eqv hr5_eqv (by simp))
          -- Step 10: resolve `r5` with `r4` on `xorVarY w` -> `[x_v, y_v]`
          let r6 := exactResolvent r5 r4 (xorVarY w)
          have hr6_eqv : orClauseEqv r6 [⟨xorVarX v, true⟩, ⟨xorVarY v, true⟩] :=
            or_exactResolvent_eqv
              (fun l hl => by
                have := (hr5_eqv l).mp hl
                simp only [List.mem_cons, List.not_mem_nil, or_false] at this ⊢
                rcases this with rfl | rfl | rfl <;> simp)
              (fun l hl => by
                have := (hr4_eqv l).mp hl
                simp only [List.mem_cons, List.not_mem_nil, or_false] at this ⊢
                rcases this with rfl | rfl | rfl <;> simp)
              (fun l hl => by
                simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
                rcases hl with rfl | rfl
                · right; exact ⟨(hr4_eqv _).mpr (by simp), by simp [Lit.mk.injEq]⟩
                · right; exact ⟨(hr4_eqv _).mpr (by simp), by simp [Lit.mk.injEq, hne_wv.symm]⟩)
          have hr4_st9 : st9.cfg[st7.cfg.length]? = some r4 :=
            getElem?_append_pres _ _ (getElem?_append_last _ _)
          let st10 := st9.pushResolve (xorVarY w) st8.cfg.length st7.cfg.length
            (getElem?_append_last _ _) hr4_st9
            ((hr5_eqv _).mpr (by simp)) ((hr4_eqv _).mpr (by simp))
            (or_clauseWidth_le_of_eqv hr6_eqv (by simp))
          refine ⟨st10, ?_, fun z hz => ?_⟩
          · have hprev : st0.steps.length ≤ 10 * k := prev.2.1
            simp only [st10, st9, st8, st7, st6, st5, st4, st3, st2, st1,
              ORDerState.pushDownload, ORDerState.pushResolve, List.length_append,
              List.length_singleton]
            omega
          · by_cases hzk : z.val < k
            · obtain ⟨i, c, hget, heqv⟩ := prev.2.2 z hzk
              refine ⟨i, c, ?_, heqv⟩
              exact getElem?_append_pres _ _ (getElem?_append_pres _ _
                (getElem?_append_pres _ _ (getElem?_append_pres _ _
                  (getElem?_append_pres _ _ (getElem?_append_pres _ _
                    (getElem?_append_pres _ _ (getElem?_append_pres _ _
                      (getElem?_append_pres _ _ (getElem?_append_pres _ _ hget)))))))))
            · have hzv : z = v := Fin.ext (by dsimp [v]; omega)
              subst hzv
              exact ⟨st9.cfg.length, r6, getElem?_append_last _ _, hr6_eqv⟩

/-- **Linear-Length Constant-Width `DAGRes` Upper Bound for `pebORCNF G`
(`pebORCNF_linear_dagRes_ub`):**
for every `G : PebDAG`, `pebORCNF G` admits a weakening-free `ResConfigProof` of length
`≤ 10 * G.numVerts + 4` and width `≤ 4` (and hence a `DAGResProof` of size `≤ 10 * G.numVerts + 5`
and width `≤ 4`). -/
theorem pebORCNF_linear_dagRes_ub (G : PebDAG) :
    (∃ π : ResConfigProof (pebORCNF G),
      π.length ≤ 10 * G.numVerts + 4 ∧ π.maxWidth ≤ 4) ∧
    (∃ π : DAGResProof (pebORCNF G),
      π.size ≤ 10 * G.numVerts + 5 ∧ π.width ≤ 4) := by
  let built := buildPebORVerts G G.numVerts le_rfl
  let st0 := built.1
  obtain ⟨iS, cS, hcS_get, hcS_eqv⟩ := built.2.2 G.sink G.sink.isLt
  let sx : Clause (2 * G.numVerts) := [⟨xorVarX G.sink, false⟩]
  let sy : Clause (2 * G.numVerts) := [⟨xorVarY G.sink, false⟩]
  have hsx_mem : sx ∈ pebORCNF G := by simp [pebORCNF, pebORSinkClauses, sx]
  have hsy_mem : sy ∈ pebORCNF G := by simp [pebORCNF, pebORSinkClauses, sy]
  let st1 := st0.pushDownload sx hsx_mem (Nat.le_trans (clauseWidth_le_length sx) (by simp [sx]))
  let r1 := exactResolvent cS sx (xorVarX G.sink)
  have hr1_eqv : orClauseEqv r1 [⟨xorVarY G.sink, true⟩] :=
    or_exactResolvent_eqv
      (fun l hl => by
        have := (hcS_eqv l).mp hl
        simp only [List.mem_cons, List.not_mem_nil, or_false] at this ⊢
        rcases this with rfl | rfl <;> simp)
      (fun l hl => by simp only [sx, List.mem_singleton] at hl; left; exact hl)
      (fun l hl => by
        simp only [List.mem_singleton] at hl; subst hl
        left; exact ⟨(hcS_eqv _).mpr (by simp), by simp [Lit.mk.injEq]⟩)
  let st2 := st1.pushResolve (xorVarX G.sink) iS st0.cfg.length
    (getElem?_append_pres _ _ hcS_get) (getElem?_append_last _ _)
    ((hcS_eqv _).mpr (by simp)) (by simp [sx])
    (or_clauseWidth_le_of_eqv hr1_eqv (by simp))
  let st3 := st2.pushDownload sy hsy_mem (Nat.le_trans (clauseWidth_le_length sy) (by simp [sy]))
  let r2 := exactResolvent r1 sy (xorVarY G.sink)
  have hr2_nil : r2 = [] := by
    by_contra hne
    obtain ⟨l, hl⟩ := List.exists_mem_of_ne_nil r2 hne
    rw [mem_exactResolvent] at hl
    rcases hl with ⟨h1, hne1⟩ | ⟨h2, hne2⟩
    · have := (hr1_eqv l).mp h1
      simp only [List.mem_singleton] at this
      exact hne1 this
    · simp only [sy, List.mem_singleton] at h2
      exact hne2 h2
  let st4 := st3.pushResolve (xorVarY G.sink) st1.cfg.length st2.cfg.length
    (getElem?_append_pres _ _ (getElem?_append_last _ _)) (getElem?_append_last _ _)
    ((hr1_eqv _).mpr (by simp)) (by simp [sy])
    (by change clauseWidth r2 ≤ 4; rw [hr2_nil]; exact Nat.le_trans (clauseWidth_le_length []) (by simp))
  let π : ResConfigProof (pebORCNF G) :=
    { steps := st4.steps
      valid := st4.hvalid
      derives_nil := by
        rw [st4.hrun]
        change [] ∈ st3.cfg ++ [r2]
        rw [hr2_nil]
        exact List.mem_append_right _ List.mem_cons_self }
  have hlen : π.length ≤ 10 * G.numVerts + 4 := by
    have hbuilt : st0.steps.length ≤ 10 * G.numVerts := built.2.1
    change st4.steps.length ≤ 10 * G.numVerts + 4
    simp only [st4, st3, st2, st1, ORDerState.pushDownload, ORDerState.pushResolve,
      List.length_append, List.length_singleton]
    omega
  have hw : π.maxWidth ≤ 4 := by
    change resConfigTraceMaxWidth [] st4.steps ≤ 4
    apply resConfigTraceMaxWidth_le
    intro m hm
    exact or_foldl_max_width_le m (st4.hwidth m hm)
  have hdag := resConfig_to_dagRes_spec π
  exact ⟨⟨π, hlen, hw⟩, ⟨resConfig_to_dagRes π, by omega, Nat.le_trans hdag.2 hw⟩⟩

end PebORDAGUB

/-- **Ben-Sasson (2009) Pyramid Pebbling `TreeRes` Space & Exponential Size Lower Bound
(`pebORCNF_pyr_treeRes_space_and_size_lb`):**
for every height `h ≥ 1`, `pebORCNF (pyrPebDAG h hh)` is an unsatisfiable `4`-CNF on `2 * tri h`
variables admitting a linear-length (`≤ 10 * tri h + 4`), constant-width (`≤ 4`) `DAGRes`
refutation, while every `TreeResProof` requires Strahler rank `≥ h` and leaf count `≥ 2 ^ (h - 1)`,
and every `TreeResBBProof` requires clause space `≥ h`. -/
theorem pebORCNF_pyr_treeRes_space_and_size_lb (h : Nat) (hh : 1 ≤ h) :
    let G := pyrPebDAG h hh
    cnfWidth (pebORCNF G) ≤ 4 ∧
    CNF.Unsatisfiable (pebORCNF G) ∧
    (∃ π : DAGResProof (pebORCNF G), π.size ≤ 10 * tri h + 5 ∧ π.width ≤ 4) ∧
    (∀ π : TreeResProof (pebORCNF G),
      h ≤ strahlerRank (treeResToBinTree π.tree) ∧ 2 ^ (h - 1) ≤ π.tree.leaves) ∧
    (∀ b : TreeResBBProof (pebORCNF G), h ≤ b.clauseSpace) := by
  intro G
  refine ⟨cnfWidth_pebORCNF_le_4 G, pebORCNF_unsat G,
    (pebORCNF_linear_dagRes_ub G).2, ?_, ?_⟩
  · intro π
    have hpeb := (treeRes_pebORCNF_to_blackPeb G).1 π
    have hlb : h ≤ strahlerRank (treeResToBinTree π.tree) := pyrPebDAG_blackPeb_lb h hh hpeb
    have hpow := two_pow_strahlerRank_sub_one_le_leaves (treeResToBinTree π.tree)
    rw [(treeResToBinTree_counts π.tree).1] at hpow
    have hmono : 2 ^ (h - 1) ≤ 2 ^ (strahlerRank (treeResToBinTree π.tree) - 1) :=
      Nat.pow_le_pow_right (by decide) (by omega)
    exact ⟨hlb, Nat.le_trans hmono hpow⟩
  · intro b
    exact pyrPebDAG_blackPeb_lb h hh ((treeRes_pebORCNF_to_blackPeb G).2 b)

/-- **Ben-Sasson (2009) Binary-Tree Pebbling `TreeRes` Space & Size Lower Bound
(`pebORCNF_tree_treeRes_space_and_size_lb`):**
for every height `h ≥ 1`, every `TreeResProof` of `pebORCNF (treePebDAG h hh)` requires Strahler
rank `≥ h` and leaf count `≥ 2 ^ (h - 1)`, and every `TreeResBBProof` requires clause space `≥ h`. -/
theorem pebORCNF_tree_treeRes_space_and_size_lb (h : Nat) (hh : 1 ≤ h) :
    let G := treePebDAG h hh
    (∀ π : TreeResProof (pebORCNF G),
      h ≤ strahlerRank (treeResToBinTree π.tree) ∧ 2 ^ (h - 1) ≤ π.tree.leaves) ∧
    (∀ b : TreeResBBProof (pebORCNF G), h ≤ b.clauseSpace) := by
  intro G
  refine ⟨fun π => ?_, fun b => treePebDAG_blackPeb_lb h hh ((treeRes_pebORCNF_to_blackPeb G).2 b)⟩
  have hlb : h ≤ strahlerRank (treeResToBinTree π.tree) :=
    treePebDAG_blackPeb_lb h hh ((treeRes_pebORCNF_to_blackPeb G).1 π)
  have hpow := two_pow_strahlerRank_sub_one_le_leaves (treeResToBinTree π.tree)
  rw [(treeResToBinTree_counts π.tree).1] at hpow
  have hmono : 2 ^ (h - 1) ≤ 2 ^ (strahlerRank (treeResToBinTree π.tree) - 1) :=
    Nat.pow_le_pow_right (by decide) (by omega)
  exact ⟨hlb, Nat.le_trans hmono hpow⟩

/-! ## Section 3: Strict Unconditional `TreeRes` vs. `DAGRes` Clause-Space Separation -/

section LineXorSeparation

private theorem lineVarX_inj {h : Nat} {i j : Fin (h + 1)} (heq : lineVarX h i = lineVarX h j) :
    i = j := by
  ext; have := congrArg Fin.val heq; simp [lineVarX] at this; omega

private theorem lineVarY_inj {h : Nat} {i j : Fin (h + 1)} (heq : lineVarY h i = lineVarY h j) :
    i = j := by
  ext; have := congrArg Fin.val heq; simp [lineVarY] at this; omega

private theorem lineVarX_ne_lineVarY {h : Nat} (i j : Fin (h + 1)) :
    lineVarX h i ≠ lineVarY h j := by
  intro heq; have := congrArg Fin.val heq; simp [lineVarX, lineVarY] at this; omega

private theorem lineVarY_ne_lineVarX {h : Nat} (i j : Fin (h + 1)) :
    lineVarY h i ≠ lineVarX h j :=
  fun heq => lineVarX_ne_lineVarY j i heq.symm

private theorem or_pushDownload_trace_le {n : Nat} {cnf : CNF n} (st : ORDerState cnf)
    (c : Clause n) (hc : c ∈ cnf) (hw : clauseWidth c ≤ 4) {m : List (Clause n)}
    (hm : m ∈ resConfigTrace [] (st.pushDownload c hc hw).steps) :
    m ∈ resConfigTrace [] st.steps ∨ m.length ≤ st.cfg.length + 1 := by
  rcases mem_resConfigTrace_append [] st.steps [.download c] hm with h1 | h2
  · exact Or.inl h1
  · rw [st.hrun] at h2
    simp only [resConfigTrace, ResConfigStep.next, List.mem_cons, List.not_mem_nil, or_false] at h2
    rcases h2 with rfl | rfl
    · exact Or.inl (st.hrun ▸ resConfigRun_mem_trace [] st.steps)
    · exact Or.inr (by simp)

private theorem or_pushResolve_trace_le {n : Nat} {cnf : CNF n} (st : ORDerState cnf)
    (v : Fin n) (iL iR : Nat) {cL cR : Clause n}
    (hL : st.cfg[iL]? = some cL) (hR : st.cfg[iR]? = some cR)
    (hvL : ⟨v, true⟩ ∈ cL) (hvR : ⟨v, false⟩ ∈ cR)
    (hw : clauseWidth (exactResolvent cL cR v) ≤ 4) {m : List (Clause n)}
    (hm : m ∈ resConfigTrace [] (st.pushResolve v iL iR hL hR hvL hvR hw).steps) :
    m ∈ resConfigTrace [] st.steps ∨ m.length ≤ st.cfg.length + 1 := by
  rcases mem_resConfigTrace_append [] st.steps [.resolve v iL iR] hm with h1 | h2
  · exact Or.inl h1
  · rw [st.hrun] at h2
    have h1 : st.cfg.getD iL [] = cL := by simp [List.getD, hL]
    have h2' : st.cfg.getD iR [] = cR := by simp [List.getD, hR]
    simp only [resConfigTrace, ResConfigStep.next, h1, h2',
      List.mem_cons, List.not_mem_nil, or_false] at h2
    rcases h2 with rfl | rfl
    · exact Or.inl (st.hrun ▸ resConfigRun_mem_trace [] st.steps)
    · exact Or.inr (by simp)

private theorem or_pushErase_trace_le {n : Nat} {cnf : CNF n} (st : ORDerState cnf)
    (keep : List Nat) (hnd : keep.Nodup) (hlt : ∀ i ∈ keep, i < st.cfg.length)
    {m : List (Clause n)} (hm : m ∈ resConfigTrace [] (st.pushErase keep hnd hlt).steps) :
    m ∈ resConfigTrace [] st.steps ∨ m.length ≤ keep.length := by
  rcases mem_resConfigTrace_append [] st.steps [.erase keep] hm with h1 | h2
  · exact Or.inl h1
  · rw [st.hrun] at h2
    simp only [resConfigTrace, ResConfigStep.next, List.mem_cons, List.not_mem_nil, or_false] at h2
    rcases h2 with rfl | rfl
    · exact Or.inl (st.hrun ▸ resConfigRun_mem_trace [] st.steps)
    · exact Or.inr (by simp)

private theorem deriveLineXorTarget (h : Nat) (u v : Fin (h + 1)) (huv : u ≠ v) (sign : Bool)
    (st0 : ORDerState (lineXorCNF h)) {cP cN : Clause (2 * (h + 1))}
    (hcP_get : st0.cfg[0]? = some cP) (hcN_get : st0.cfg[1]? = some cN)
    (hcP_eqv : orClauseEqv cP [⟨lineVarX h u, true⟩, ⟨lineVarY h u, true⟩])
    (hcN_eqv : orClauseEqv cN [⟨lineVarX h u, false⟩, ⟨lineVarY h u, false⟩])
    (ha1 : [⟨lineVarX h u, false⟩, ⟨lineVarY h u, true⟩,
            ⟨lineVarX h v, sign⟩, ⟨lineVarY h v, sign⟩] ∈ lineXorCNF h)
    (ha2 : [⟨lineVarX h u, true⟩, ⟨lineVarY h u, false⟩,
            ⟨lineVarX h v, sign⟩, ⟨lineVarY h v, sign⟩] ∈ lineXorCNF h) :
    ∃ st : ORDerState (lineXorCNF h),
      st.cfg.length = st0.cfg.length + 5 ∧
      st.steps.length = st0.steps.length + 5 ∧
      (∀ m ∈ resConfigTrace [] st.steps,
        m ∈ resConfigTrace [] st0.steps ∨ m.length ≤ st0.cfg.length + 5) ∧
      (∀ (i : Nat) (c : Clause (2 * (h + 1))), st0.cfg[i]? = some c → st.cfg[i]? = some c) ∧
      ∃ r, st.cfg[st0.cfg.length + 4]? = some r ∧
        orClauseEqv r [⟨lineVarX h v, sign⟩, ⟨lineVarY h v, sign⟩] := by
  let a1 : Clause (2 * (h + 1)) :=
    [⟨lineVarX h u, false⟩, ⟨lineVarY h u, true⟩, ⟨lineVarX h v, sign⟩, ⟨lineVarY h v, sign⟩]
  let a2 : Clause (2 * (h + 1)) :=
    [⟨lineVarX h u, true⟩, ⟨lineVarY h u, false⟩, ⟨lineVarX h v, sign⟩, ⟨lineVarY h v, sign⟩]
  let st1 := st0.pushDownload a1 ha1 (Nat.le_trans (clauseWidth_le_length a1) (by simp [a1]))
  have hl1 : st1.cfg.length = st0.cfg.length + 1 := by simp [st1, ORDerState.pushDownload]
  let r1 := exactResolvent cP a1 (lineVarX h u)
  have hr1_eqv : orClauseEqv r1
      [⟨lineVarY h u, true⟩, ⟨lineVarX h v, sign⟩, ⟨lineVarY h v, sign⟩] :=
    or_exactResolvent_eqv
      (fun l hl => by
        have := (hcP_eqv l).mp hl
        simp only [List.mem_cons, List.not_mem_nil, or_false] at this ⊢
        rcases this with rfl | rfl <;> simp)
      (fun l hl => by
        simp only [a1, List.mem_cons, List.not_mem_nil, or_false] at hl ⊢
        rcases hl with rfl | rfl | rfl | rfl <;> simp)
      (fun l hl => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
        rcases hl with rfl | rfl | rfl
        · left; exact ⟨(hcP_eqv _).mpr (by simp), by simp [Lit.mk.injEq, lineVarY_ne_lineVarX]⟩
        · right; exact ⟨by simp [a1], fun heq => huv (lineVarX_inj (Lit.mk.inj heq).1).symm⟩
        · right; exact ⟨by simp [a1], by simp [Lit.mk.injEq, lineVarY_ne_lineVarX]⟩)
  let st2 := st1.pushResolve (lineVarX h u) 0 st0.cfg.length
    (getElem?_append_pres _ _ hcP_get) (getElem?_append_last _ _)
    ((hcP_eqv _).mpr (by simp)) (by simp [a1])
    (or_clauseWidth_le_of_eqv hr1_eqv (by simp))
  have hl2 : st2.cfg.length = st0.cfg.length + 2 := by simp [st2, ORDerState.pushResolve, hl1]
  let st3 := st2.pushDownload a2 ha2 (Nat.le_trans (clauseWidth_le_length a2) (by simp [a2]))
  have hl3 : st3.cfg.length = st0.cfg.length + 3 := by simp [st3, ORDerState.pushDownload, hl2]
  let r2 := exactResolvent a2 cN (lineVarX h u)
  have hr2_eqv : orClauseEqv r2
      [⟨lineVarY h u, false⟩, ⟨lineVarX h v, sign⟩, ⟨lineVarY h v, sign⟩] :=
    or_exactResolvent_eqv
      (fun l hl => by
        simp only [a2, List.mem_cons, List.not_mem_nil, or_false] at hl ⊢
        rcases hl with rfl | rfl | rfl | rfl <;> simp)
      (fun l hl => by
        have := (hcN_eqv l).mp hl
        simp only [List.mem_cons, List.not_mem_nil, or_false] at this ⊢
        rcases this with rfl | rfl <;> simp)
      (fun l hl => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
        rcases hl with rfl | rfl | rfl
        · right; exact ⟨(hcN_eqv _).mpr (by simp), by simp [Lit.mk.injEq, lineVarY_ne_lineVarX]⟩
        · left; exact ⟨by simp [a2], fun heq => huv (lineVarX_inj (Lit.mk.inj heq).1).symm⟩
        · left; exact ⟨by simp [a2], by simp [Lit.mk.injEq, lineVarY_ne_lineVarX]⟩)
  let st4 := st3.pushResolve (lineVarX h u) st2.cfg.length 1
    (getElem?_append_last _ _)
    (getElem?_append_pres _ _ (getElem?_append_pres _ _ (getElem?_append_pres _ _ hcN_get)))
    (by simp [a2]) ((hcN_eqv _).mpr (by simp))
    (or_clauseWidth_le_of_eqv hr2_eqv (by simp))
  have hl4 : st4.cfg.length = st0.cfg.length + 4 := by simp [st4, ORDerState.pushResolve, hl3]
  let r := exactResolvent r1 r2 (lineVarY h u)
  have hr_eqv : orClauseEqv r [⟨lineVarX h v, sign⟩, ⟨lineVarY h v, sign⟩] :=
    or_exactResolvent_eqv
      (fun l hl => by
        have := (hr1_eqv l).mp hl
        simp only [List.mem_cons, List.not_mem_nil, or_false] at this ⊢
        rcases this with rfl | rfl | rfl <;> simp)
      (fun l hl => by
        have := (hr2_eqv l).mp hl
        simp only [List.mem_cons, List.not_mem_nil, or_false] at this ⊢
        rcases this with rfl | rfl | rfl <;> simp)
      (fun l hl => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
        rcases hl with rfl | rfl
        · left; exact ⟨(hr1_eqv _).mpr (by simp), by simp [Lit.mk.injEq, lineVarX_ne_lineVarY]⟩
        · left; exact ⟨(hr1_eqv _).mpr (by simp), fun heq => huv (lineVarY_inj (Lit.mk.inj heq).1).symm⟩)
  let st5 := st4.pushResolve (lineVarY h u) st1.cfg.length st3.cfg.length
    (getElem?_append_pres _ _ (getElem?_append_pres _ _ (getElem?_append_last _ _)))
    (getElem?_append_last _ _)
    ((hr1_eqv _).mpr (by simp)) ((hr2_eqv _).mpr (by simp))
    (or_clauseWidth_le_of_eqv hr_eqv (by simp))
  refine ⟨st5, by simp [st5, ORDerState.pushResolve, hl4], ?_, fun m hm => ?_,
    fun i c hget => getElem?_append_pres _ _ (getElem?_append_pres _ _
      (getElem?_append_pres _ _ (getElem?_append_pres _ _ (getElem?_append_pres _ _ hget)))),
    ⟨r, by rw [← hl4]; exact getElem?_append_last _ _, hr_eqv⟩⟩
  · simp [st5, st4, st3, st2, st1, ORDerState.pushDownload, ORDerState.pushResolve]
  · rcases or_pushResolve_trace_le st4 _ _ _ _ _ _ _ _ hm with hm | hm
    · rcases or_pushResolve_trace_le st3 _ _ _ _ _ _ _ _ hm with hm | hm
      · rcases or_pushDownload_trace_le st2 _ _ _ hm with hm | hm
        · rcases or_pushResolve_trace_le st1 _ _ _ _ _ _ _ _ hm with hm | hm
          · rcases or_pushDownload_trace_le st0 _ _ _ hm with hm | hm
            · exact Or.inl hm
            · exact Or.inr (by omega)
          · exact Or.inr (by omega)
        · exact Or.inr (by omega)
      · exact Or.inr (by omega)
    · exact Or.inr (by omega)

private theorem buildLineXorStage (h : Nat) :
    ∀ k (hk : k < h + 1),
      ∃ st : ORDerState (lineXorCNF h),
        st.cfg.length = 2 ∧
        st.steps.length = 12 * k + 2 ∧
        (∀ m ∈ resConfigTrace [] st.steps, m.length ≤ 8) ∧
        (∃ cP cN, st.cfg[0]? = some cP ∧ st.cfg[1]? = some cN ∧
          orClauseEqv cP [⟨lineVarX h ⟨k, hk⟩, true⟩, ⟨lineVarY h ⟨k, hk⟩, true⟩] ∧
          orClauseEqv cN [⟨lineVarX h ⟨k, hk⟩, false⟩, ⟨lineVarY h ⟨k, hk⟩, false⟩]) := by
  intro k
  induction k with
  | zero =>
      intro hk
      let v0 : Fin (h + 1) := ⟨0, hk⟩
      let cP : Clause (2 * (h + 1)) := [⟨lineVarX h v0, true⟩, ⟨lineVarY h v0, true⟩]
      let cN : Clause (2 * (h + 1)) := [⟨lineVarX h v0, false⟩, ⟨lineVarY h v0, false⟩]
      have hP : cP ∈ lineXorCNF h := by simp [lineXorCNF, lineXorSourceClauses, cP, v0]
      have hN : cN ∈ lineXorCNF h := by simp [lineXorCNF, lineXorSourceClauses, cN, v0]
      let st0 := ORDerState.init (lineXorCNF h)
      let st1 := st0.pushDownload cP hP (Nat.le_trans (clauseWidth_le_length cP) (by simp [cP]))
      let st2 := st1.pushDownload cN hN (Nat.le_trans (clauseWidth_le_length cN) (by simp [cN]))
      refine ⟨st2, rfl, rfl, fun m hm => ?_, ⟨cP, cN, rfl, rfl, fun _ => Iff.rfl, fun _ => Iff.rfl⟩⟩
      rcases or_pushDownload_trace_le st1 cN hN _ hm with h1 | h1
      · rcases or_pushDownload_trace_le st0 cP hP _ h1 with h0 | h0
        · simp only [st0, ORDerState.init, resConfigTrace, List.mem_singleton] at h0
          subst h0; simp
        · simp [st0, ORDerState.init] at h0; omega
      · simp [st1, st0, ORDerState.pushDownload, ORDerState.init] at h1; omega
  | succ k ih =>
      intro hk
      obtain ⟨st0, hlen0, hsteps0, htr0, cP, cN, hcP_get, hcN_get, hcP_eqv, hcN_eqv⟩ :=
        ih (by omega)
      let u : Fin (h + 1) := ⟨k, by omega⟩
      let v : Fin (h + 1) := ⟨k + 1, hk⟩
      have huv : u ≠ v := fun heq => by have := congrArg Fin.val heq; dsimp [u, v] at this; omega
      let i : Fin h := ⟨k, by omega⟩
      have hstep_mem : ∀ c ∈ lineXorStepClauses h i, c ∈ lineXorCNF h := fun c hc => by
        simp only [lineXorCNF, List.mem_append, List.mem_flatMap]
        left; right; exact ⟨i, List.mem_finRange i, hc⟩
      obtain ⟨stP, hdP_len0, hdP_steps0, hdP_tr, hdP_pres, rP, hrP_get, hrP_eqv⟩ :=
        deriveLineXorTarget h u v huv true st0 hcP_get hcN_get hcP_eqv hcN_eqv
          (hstep_mem _ (by simp [lineXorStepClauses, i, u, v]))
          (hstep_mem _ (by simp [lineXorStepClauses, i, u, v]))
      have hdP_len : stP.cfg.length = 7 := by omega
      have hdP_steps : stP.steps.length = 12 * k + 7 := by omega
      have hrP_get6 : stP.cfg[6]? = some rP := by simpa [hlen0] using hrP_get
      let stMid := stP.pushErase [0, 1, 6] (by decide) (fun j hj => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hj
        rcases hj with rfl | rfl | rfl <;> omega)
      have hMid_len : stMid.cfg.length = 3 := by simp [stMid, ORDerState.pushErase]
      have hMid_steps : stMid.steps.length = 12 * k + 8 := by
        simp [stMid, ORDerState.pushErase, hdP_steps]
      have hMid_get0 : stMid.cfg[0]? = some cP := by
        have hg := hdP_pres 0 cP hcP_get
        simp [stMid, ORDerState.pushErase, List.getD, hg]
      have hMid_get1 : stMid.cfg[1]? = some cN := by
        have hg := hdP_pres 1 cN hcN_get
        simp [stMid, ORDerState.pushErase, List.getD, hg]
      have hMid_get2 : stMid.cfg[2]? = some rP := by
        simp [stMid, ORDerState.pushErase, List.getD, hrP_get6]
      obtain ⟨stN, hdN_len0, hdN_steps0, hdN_tr, hdN_pres, rN, hrN_get, hrN_eqv⟩ :=
        deriveLineXorTarget h u v huv false stMid hMid_get0 hMid_get1 hcP_eqv hcN_eqv
          (hstep_mem _ (by simp [lineXorStepClauses, i, u, v]))
          (hstep_mem _ (by simp [lineXorStepClauses, i, u, v]))
      have hdN_len : stN.cfg.length = 8 := by omega
      have hdN_steps : stN.steps.length = 12 * k + 13 := by omega
      have hrN_get7 : stN.cfg[7]? = some rN := by simpa [hMid_len] using hrN_get
      let stEnd := stN.pushErase [2, 7] (by decide) (fun j hj => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hj
        rcases hj with rfl | rfl <;> omega)
      refine ⟨stEnd, by simp [stEnd, ORDerState.pushErase],
        by simp [stEnd, ORDerState.pushErase, hdN_steps]; omega, fun m hm => ?_, ?_⟩
      · rcases or_pushErase_trace_le stN _ _ _ hm with hm | hm
        · rcases hdN_tr m hm with hm | hm
          · rcases or_pushErase_trace_le stP _ _ _ hm with hm | hm
            · rcases hdP_tr m hm with hm | hm
              · exact htr0 m hm
              · omega
            · simp at hm; omega
          · omega
        · simp at hm; omega
      · have hP_dN := hdN_pres 2 rP hMid_get2
        exact ⟨rP, rN,
          by simp [stEnd, ORDerState.pushErase, List.getD, hP_dN],
          by simp [stEnd, ORDerState.pushErase, List.getD, hrN_get7],
          hrP_eqv, hrN_eqv⟩

/-- **Constant-Space Linear-Length `DAGRes` Upper Bound for `lineXorCNF h`
(`lineXorCNF_dagRes_const_space`):**
for every `h : Nat`, `lineXorCNF h` admits a weakening-free `ResConfigProof` (and hence a
`ResSpaceProof`) with **constant clause space `≤ 8`**, maximum clause width `≤ 4`, and linear
length `12 * h + 7`. -/
theorem lineXorCNF_dagRes_const_space (h : Nat) :
    (∃ π : ResConfigProof (lineXorCNF h),
      π.clauseSpace ≤ 8 ∧ π.maxWidth ≤ 4 ∧ π.length = 12 * h + 7) ∧
    (∃ π : ResSpaceProof (lineXorCNF h),
      resClauseSpace π ≤ 8 ∧ π.steps.length = 12 * h + 7) := by
  obtain ⟨st0, hlen0, hsteps0, htr0, cP0, cN0, hcP0, hcN0, hcP0_eqv, hcN0_eqv⟩ :=
    buildLineXorStage h h (Nat.lt_succ_self h)
  let vh : Fin (h + 1) := ⟨h, Nat.lt_succ_self h⟩
  have h0_lt : 0 < st0.cfg.length := by omega
  have h1_lt : 1 < st0.cfg.length := by omega
  let cP := st0.cfg[0]'h0_lt
  let cN := st0.cfg[1]'h1_lt
  have hst0_cfg : st0.cfg = [cP, cN] := by
    cases hcfg : st0.cfg with
    | nil => simp [hcfg] at hlen0
    | cons a l1 =>
        cases l1 with
        | nil => simp [hcfg] at hlen0
        | cons b l2 =>
            cases l2 with
            | nil => simp [cP, cN, hcfg]
            | cons _ _ => simp [hcfg] at hlen0
  have hPN_eqv : orClauseEqv cP [⟨lineVarX h vh, true⟩, ⟨lineVarY h vh, true⟩] ∧
      orClauseEqv cN [⟨lineVarX h vh, false⟩, ⟨lineVarY h vh, false⟩] := by
    rw [hst0_cfg] at hcP0 hcN0; simp at hcP0 hcN0
    exact ⟨hcP0 ▸ hcP0_eqv, hcN0 ▸ hcN0_eqv⟩
  let s1 : Clause (2 * (h + 1)) := [⟨lineVarX h vh, true⟩, ⟨lineVarY h vh, false⟩]
  let s2 : Clause (2 * (h + 1)) := [⟨lineVarX h vh, false⟩, ⟨lineVarY h vh, true⟩]
  have hs1_mem : s1 ∈ lineXorCNF h := by simp [lineXorCNF, lineXorSinkClauses, s1, vh]
  have hs2_mem : s2 ∈ lineXorCNF h := by simp [lineXorCNF, lineXorSinkClauses, s2, vh]
  let st1 := st0.pushDownload s1 hs1_mem (Nat.le_trans (clauseWidth_le_length s1) (by simp [s1]))
  let r1 := exactResolvent s1 cN (lineVarX h vh)
  have hr1_eqv : orClauseEqv r1 [⟨lineVarY h vh, false⟩] :=
    or_exactResolvent_eqv
      (fun l hl => by
        simp only [s1, List.mem_cons, List.not_mem_nil, or_false] at hl ⊢
        rcases hl with rfl | rfl <;> simp)
      (fun l hl => by
        have := (hPN_eqv.2 l).mp hl
        simp only [List.mem_cons, List.not_mem_nil, or_false] at this ⊢
        rcases this with rfl | rfl <;> simp)
      (fun l hl => by
        simp only [List.mem_singleton] at hl; subst hl
        left; exact ⟨by simp [s1], by simp [Lit.mk.injEq, lineVarY_ne_lineVarX]⟩)
  let st2 := st1.pushResolve (lineVarX h vh) 2 1
    (by simp [st1, ORDerState.pushDownload, hst0_cfg])
    (by simp [st1, ORDerState.pushDownload, hst0_cfg])
    (by simp [s1]) ((hPN_eqv.2 _).mpr (by simp))
    (or_clauseWidth_le_of_eqv hr1_eqv (by simp))
  let st3 := st2.pushDownload s2 hs2_mem (Nat.le_trans (clauseWidth_le_length s2) (by simp [s2]))
  let r2 := exactResolvent cP s2 (lineVarX h vh)
  have hr2_eqv : orClauseEqv r2 [⟨lineVarY h vh, true⟩] :=
    or_exactResolvent_eqv
      (fun l hl => by
        have := (hPN_eqv.1 l).mp hl
        simp only [List.mem_cons, List.not_mem_nil, or_false] at this ⊢
        rcases this with rfl | rfl <;> simp)
      (fun l hl => by
        simp only [s2, List.mem_cons, List.not_mem_nil, or_false] at hl ⊢
        rcases hl with rfl | rfl <;> simp)
      (fun l hl => by
        simp only [List.mem_singleton] at hl; subst hl
        left; exact ⟨(hPN_eqv.1 _).mpr (by simp), by simp [Lit.mk.injEq, lineVarY_ne_lineVarX]⟩)
  have hst3_cfg : st3.cfg = [cP, cN, s1, r1, s2] := by
    simp [st3, st2, st1, ORDerState.pushDownload, ORDerState.pushResolve, hst0_cfg, r1]
  let st4 := st3.pushResolve (lineVarX h vh) 0 4
    (by rw [hst3_cfg]; rfl) (by rw [hst3_cfg]; rfl)
    ((hPN_eqv.1 _).mpr (by simp)) (by simp [s2])
    (or_clauseWidth_le_of_eqv hr2_eqv (by simp))
  let rBot := exactResolvent r2 r1 (lineVarY h vh)
  have hrBot_nil : rBot = [] := by
    by_contra hne
    obtain ⟨l, hl⟩ := List.exists_mem_of_ne_nil rBot hne
    rw [mem_exactResolvent] at hl
    rcases hl with ⟨h1, hne1⟩ | ⟨h2, hne2⟩
    · exact hne1 (List.mem_singleton.mp ((hr2_eqv l).mp h1))
    · exact hne2 (List.mem_singleton.mp ((hr1_eqv l).mp h2))
  have hst4_cfg : st4.cfg = [cP, cN, s1, r1, s2, r2] := by
    simp [st4, ORDerState.pushResolve, hst3_cfg, r2]
  let st5 := st4.pushResolve (lineVarY h vh) 5 3
    (by rw [hst4_cfg]; rfl) (by rw [hst4_cfg]; rfl)
    ((hr2_eqv _).mpr (by simp)) ((hr1_eqv _).mpr (by simp))
    (by change clauseWidth rBot ≤ 4; rw [hrBot_nil]; exact Nat.le_trans (clauseWidth_le_length []) (by simp))
  let π : ResConfigProof (lineXorCNF h) :=
    { steps := st5.steps
      valid := st5.hvalid
      derives_nil := by
        rw [st5.hrun]
        change [] ∈ st4.cfg ++ [rBot]
        rw [hrBot_nil]
        exact List.mem_append_right _ List.mem_cons_self }
  have hlen : π.length = 12 * h + 7 := by
    change st5.steps.length = 12 * h + 7
    simp only [st5, st4, st3, st2, st1, ORDerState.pushDownload, ORDerState.pushResolve,
      List.length_append, List.length_singleton]
    omega
  have hsp : π.clauseSpace ≤ 8 := by
    change resConfigTraceClauseSpace [] st5.steps ≤ 8
    apply resConfigTraceClauseSpace_le
    intro m hm
    have hmlen : m.length ≤ 8 := by
      rcases or_pushResolve_trace_le st4 _ _ _ _ _ _ _ _ hm with hm | hm
      · rcases or_pushResolve_trace_le st3 _ _ _ _ _ _ _ _ hm with hm | hm
        · rcases or_pushDownload_trace_le st2 _ _ _ hm with hm | hm
          · rcases or_pushResolve_trace_le st1 _ _ _ _ _ _ _ _ hm with hm | hm
            · rcases or_pushDownload_trace_le st0 _ _ _ hm with hm | hm
              · exact htr0 m hm
              · omega
            · simp [st1, ORDerState.pushDownload, hlen0] at hm; omega
          · simp [st2, st1, ORDerState.pushDownload, ORDerState.pushResolve, hlen0] at hm; omega
        · rw [hst3_cfg] at hm; simp at hm; omega
      · rw [hst4_cfg] at hm; simp at hm; omega
    exact Nat.le_trans (cfgResClauseSpace_le_length m) hmlen
  have hw : π.maxWidth ≤ 4 := by
    change resConfigTraceMaxWidth [] st5.steps ≤ 4
    apply resConfigTraceMaxWidth_le
    intro m hm
    exact or_foldl_max_width_le m (st5.hwidth m hm)
  have hsp2 := resConfig_toResSpace_preserves π
  have hlen_steps : π.steps.length = 12 * h + 7 := hlen
  exact ⟨⟨π, hsp, hw, hlen⟩, ⟨π.toResSpace, by omega, by omega⟩⟩

/-! ### `Ω(log N)` `TreeRes` Clause-Space Lower Bound on `lineXorCNF h` -/

/-- Interval-clean partial assignment predicate for `lineXorCNF h` over `[lo, hi]`:
every vertex strictly inside `(lo, hi)` is completely unassigned, every vertex `≤ lo` is either
completely unassigned (only when `lo = 0`) or assigned with `x_i ⊕ y_i = true`, and every vertex
`≥ hi` is either completely unassigned (only when `hi = h`) or assigned with `x_i ⊕ y_i = false`. -/
private def lineClean (h lo hi : Nat) (σ : PartialAssign (2 * (h + 1))) : Prop :=
  lo < hi ∧ hi ≤ h ∧
  (∀ i : Fin (h + 1), lo < i.val → i.val < hi →
    σ (lineVarX h i) = none ∧ σ (lineVarY h i) = none) ∧
  (∀ i : Fin (h + 1), i.val ≤ lo →
    (∃ bx by_, σ (lineVarX h i) = some bx ∧ σ (lineVarY h i) = some by_ ∧ (bx != by_) = true) ∨
    (i.val = 0 ∧ lo = 0 ∧ σ (lineVarX h i) = none ∧ σ (lineVarY h i) = none)) ∧
  (∀ i : Fin (h + 1), hi ≤ i.val →
    (∃ bx by_, σ (lineVarX h i) = some bx ∧ σ (lineVarY h i) = some by_ ∧ (bx != by_) = false) ∨
    (i.val = h ∧ hi = h ∧ σ (lineVarX h i) = none ∧ σ (lineVarY h i) = none))

private theorem lineClean_no_falsified_clause {h lo hi : Nat} {σ : PartialAssign (2 * (h + 1))}
    (hcl : lineClean h lo hi σ) (hgap : 2 ≤ hi - lo)
    {c : Clause (2 * (h + 1))} (hc : c ∈ lineXorCNF h) :
    c.falsifiedBy σ = false := by
  by_contra hne
  have hf : c.falsifiedBy σ = true := by cases hc' : c.falsifiedBy σ <;> simp_all
  have hfal := (Clause.falsifiedBy_iff σ c).mp hf
  obtain ⟨hlohi, hhih, hmid, hlo, hhi⟩ := hcl
  simp only [lineXorCNF, List.mem_append, List.mem_flatMap] at hc
  rcases hc with (hsrc | ⟨j, _, hst⟩) | hsink
  · let v0 : Fin (h + 1) := ⟨0, Nat.succ_pos h⟩
    have h0 := hlo v0 (Nat.zero_le lo)
    simp only [lineXorSourceClauses, List.mem_cons, List.not_mem_nil, or_false] at hsrc
    rcases hsrc with rfl | rfl
    · have hx := hfal ⟨lineVarX h v0, true⟩ (by simp [v0])
      have hy := hfal ⟨lineVarY h v0, true⟩ (by simp [v0])
      rcases h0 with ⟨bx, by_, h1, h2, hxor⟩ | ⟨_, _, h1, _⟩
      · rw [hx] at h1; rw [hy] at h2; injection h1 with h1'; injection h2 with h2'
        subst h1'; subst h2'; cases hxor
      · rw [hx] at h1; cases h1
    · have hx := hfal ⟨lineVarX h v0, false⟩ (by simp [v0])
      have hy := hfal ⟨lineVarY h v0, false⟩ (by simp [v0])
      rcases h0 with ⟨bx, by_, h1, h2, hxor⟩ | ⟨_, _, h1, _⟩
      · rw [hx] at h1; rw [hy] at h2; injection h1 with h1'; injection h2 with h2'
        subst h1'; subst h2'; cases hxor
      · rw [hx] at h1; cases h1
  · let u : Fin (h + 1) := ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩
    let v : Fin (h + 1) := ⟨j.val + 1, Nat.succ_lt_succ j.isLt⟩
    have hst_vals :
        (∃ bx by_, σ (lineVarX h u) = some bx ∧ σ (lineVarY h u) = some by_ ∧
          (bx != by_) = true) ∧
        (∃ bx' by_', σ (lineVarX h v) = some bx' ∧ σ (lineVarY h v) = some by_' ∧
          (bx' != by_') = false) := by
      simp only [lineXorStepClauses, List.mem_cons, List.not_mem_nil, or_false] at hst
      rcases hst with rfl | rfl | rfl | rfl
      · exact ⟨⟨true, false, hfal ⟨lineVarX h u, false⟩ (by simp [u]),
                  hfal ⟨lineVarY h u, true⟩ (by simp [u]), rfl⟩,
               ⟨false, false, hfal ⟨lineVarX h v, true⟩ (by simp [v]),
                  hfal ⟨lineVarY h v, true⟩ (by simp [v]), rfl⟩⟩
      · exact ⟨⟨true, false, hfal ⟨lineVarX h u, false⟩ (by simp [u]),
                  hfal ⟨lineVarY h u, true⟩ (by simp [u]), rfl⟩,
               ⟨true, true, hfal ⟨lineVarX h v, false⟩ (by simp [v]),
                  hfal ⟨lineVarY h v, false⟩ (by simp [v]), rfl⟩⟩
      · exact ⟨⟨false, true, hfal ⟨lineVarX h u, true⟩ (by simp [u]),
                  hfal ⟨lineVarY h u, false⟩ (by simp [u]), rfl⟩,
               ⟨false, false, hfal ⟨lineVarX h v, true⟩ (by simp [v]),
                  hfal ⟨lineVarY h v, true⟩ (by simp [v]), rfl⟩⟩
      · exact ⟨⟨false, true, hfal ⟨lineVarX h u, true⟩ (by simp [u]),
                  hfal ⟨lineVarY h u, false⟩ (by simp [u]), rfl⟩,
               ⟨true, true, hfal ⟨lineVarX h v, false⟩ (by simp [v]),
                  hfal ⟨lineVarY h v, false⟩ (by simp [v]), rfl⟩⟩
    obtain ⟨⟨bxu, byu, hux, huy, huxor⟩, ⟨bxv, byv, hvx, hvy, hvxor⟩⟩ := hst_vals
    by_cases h1 : j.val + 1 ≤ lo
    · rcases hlo v h1 with ⟨bx', by_', h1', h2', hxor'⟩ | ⟨h0, _, _, _⟩
      · rw [hvx] at h1'; rw [hvy] at h2'; injection h1' with a; injection h2' with b
        subst a; subst b; rw [hvxor] at hxor'; cases hxor'
      · dsimp [v] at h0; omega
    · by_cases h2 : hi ≤ j.val
      · rcases hhi u h2 with ⟨bx', by_', h1', h2', hxor'⟩ | ⟨hh, _, _, _⟩
        · rw [hux] at h1'; rw [huy] at h2'; injection h1' with a; injection h2' with b
          subst a; subst b; rw [huxor] at hxor'; cases hxor'
        · dsimp [u] at hh; have := j.isLt; omega
      · by_cases h3 : lo < j.val
        · have hm := hmid u h3 (by dsimp [u]; omega)
          rw [hux] at hm; cases hm.1
        · have hm := hmid v (by dsimp [v]; omega) (by dsimp [v]; omega)
          rw [hvx] at hm; cases hm.1
  · let vh : Fin (h + 1) := ⟨h, Nat.lt_succ_self h⟩
    have hh := hhi vh hhih
    simp only [lineXorSinkClauses, List.mem_cons, List.not_mem_nil, or_false] at hsink
    rcases hsink with rfl | rfl
    · have hx := hfal ⟨lineVarX h vh, true⟩ (by simp [vh])
      have hy := hfal ⟨lineVarY h vh, false⟩ (by simp [vh])
      rcases hh with ⟨bx, by_, h1, h2, hxor⟩ | ⟨_, _, h1, _⟩
      · rw [hx] at h1; rw [hy] at h2; injection h1 with h1'; injection h2 with h2'
        subst h1'; subst h2'; cases hxor
      · rw [hx] at h1; cases h1
    · have hx := hfal ⟨lineVarX h vh, false⟩ (by simp [vh])
      have hy := hfal ⟨lineVarY h vh, true⟩ (by simp [vh])
      rcases hh with ⟨bx, by_, h1, h2, hxor⟩ | ⟨_, _, h1, _⟩
      · rw [hx] at h1; rw [hy] at h2; injection h1 with h1'; injection h2 with h2'
        subst h1'; subst h2'; cases hxor
      · rw [hx] at h1; cases h1

private theorem lineClean_set_pair {h lo hi : Nat} {σ : PartialAssign (2 * (h + 1))}
    (hcl : lineClean h lo hi σ) (m : Fin (h + 1)) (bx by_ : Bool) :
    let σ' := assignSet (assignSet σ (lineVarX h m) bx) (lineVarY h m) by_
    (m.val = 0 ∧ lo = 0 ∧ (bx != by_) = true → lineClean h lo hi σ') ∧
    (m.val = h ∧ hi = h ∧ (bx != by_) = false → lineClean h lo hi σ') := by
  intro σ'
  obtain ⟨hlohi, hhih, hmid, hlo, hhi⟩ := hcl
  have hx_m : σ' (lineVarX h m) = some bx := by
    dsimp only [σ']; rw [assignSet_ne _ (lineVarX_ne_lineVarY m m), assignSet_self]
  have hy_m : σ' (lineVarY h m) = some by_ := by
    dsimp only [σ']; rw [assignSet_self]
  have hoth : ∀ i : Fin (h + 1), i ≠ m →
      σ' (lineVarX h i) = σ (lineVarX h i) ∧ σ' (lineVarY h i) = σ (lineVarY h i) := by
    intro i him
    dsimp only [σ']
    exact ⟨by rw [assignSet_ne _ (lineVarX_ne_lineVarY i m),
                  assignSet_ne _ (fun heq => him (lineVarX_inj heq))],
           by rw [assignSet_ne _ (fun heq => him (lineVarY_inj heq)),
                  assignSet_ne _ (lineVarY_ne_lineVarX i m)]⟩
  constructor
  · -- Fix `m = 0` to `true` (`lo = 0`)
    rintro ⟨hm0, hlo0, hxor⟩
    refine ⟨hlohi, hhih, fun i h1 h2 => ?_, fun i h1 => ?_, fun i h1 => ?_⟩
    · have him : i ≠ m := fun heq => by subst heq; omega
      obtain ⟨e1, e2⟩ := hoth i him; rw [e1, e2]; exact hmid i h1 h2
    · have him : i = m := Fin.ext (by omega)
      subst him; exact Or.inl ⟨bx, by_, hx_m, hy_m, hxor⟩
    · have him : i ≠ m := fun heq => by subst heq; omega
      obtain ⟨e1, e2⟩ := hoth i him; rw [e1, e2]; exact hhi i h1
  · -- Fix `m = h` to `false` (`hi = h`)
    rintro ⟨hmh, hh_eq, hxor⟩
    refine ⟨hlohi, hhih, fun i h1 h2 => ?_, fun i h1 => ?_, fun i h1 => ?_⟩
    · have him : i ≠ m := fun heq => by subst heq; omega
      obtain ⟨e1, e2⟩ := hoth i him; rw [e1, e2]; exact hmid i h1 h2
    · have him : i ≠ m := fun heq => by subst heq; omega
      obtain ⟨e1, e2⟩ := hoth i him; rw [e1, e2]; exact hlo i h1
    · have him : i = m := Fin.ext (by omega)
      subst him; exact Or.inl ⟨bx, by_, hx_m, hy_m, hxor⟩

private def lineFillRight (h : Nat) (σ : PartialAssign (2 * (h + 1))) (m : Fin (h + 1))
    (bx by_ : Bool) : PartialAssign (2 * (h + 1)) :=
  fun w =>
    let idx : Nat := w.val / 2
    if idx = m.val then some (if w.val % 2 = 0 then bx else by_)
    else if m.val < idx then
      match σ w with
      | some b => some b
      | none => some false
    else σ w

private def lineFillLeft (h : Nat) (σ : PartialAssign (2 * (h + 1))) (m : Fin (h + 1))
    (bx by_ : Bool) : PartialAssign (2 * (h + 1)) :=
  fun w =>
    let idx : Nat := w.val / 2
    if idx = m.val then some (if w.val % 2 = 0 then bx else by_)
    else if idx < m.val then
      match σ w with
      | some b => some b
      | none => some (if w.val % 2 = 0 then true else false)
    else σ w

private theorem lineFillRight_spec {h lo hi : Nat} {σ : PartialAssign (2 * (h + 1))}
    (hcl : lineClean h lo hi σ) (m : Fin (h + 1)) (hlm : lo < m.val) (hmh : m.val < hi)
    (bx by_ : Bool) (hxor : (bx != by_) = false)
    {u : Fin (2 * (h + 1))} {b : Bool}
    (hu : u = lineVarX h m ∨ u = lineVarY h m)
    (hbx : u = lineVarX h m → bx = b) (hby : u = lineVarY h m → by_ = b) :
    lineClean h lo m.val (lineFillRight h σ m bx by_) ∧
    (∀ w bw, assignSet σ u b w = some bw → lineFillRight h σ m bx by_ w = some bw) := by
  obtain ⟨hlohi, hhih, hmid, hlo, hhi⟩ := hcl
  have hm_free := hmid m hlm hmh
  have hvalX : ∀ i : Fin (h + 1), (lineVarX h i).val / 2 = i.val ∧ (lineVarX h i).val % 2 = 0 :=
    fun i => by simp [lineVarX]
  have hvalY : ∀ i : Fin (h + 1), (lineVarY h i).val / 2 = i.val ∧ (lineVarY h i).val % 2 = 1 :=
    fun i => by simp [lineVarY]; omega
  constructor
  · refine ⟨hlm, by omega, fun i h1 h2 => ?_, fun i h1 => ?_, fun i h1 => ?_⟩
    · have hx := hvalX i; have hy := hvalY i
      have hne : ¬ (i.val = m.val) := by omega
      have hng : ¬ (m.val < i.val) := by omega
      simpa [lineFillRight, hx.1, hy.1, hne, hng] using hmid i h1 (by omega)
    · have hx := hvalX i; have hy := hvalY i
      have hne : ¬ (i.val = m.val) := by omega
      have hng : ¬ (m.val < i.val) := by omega
      simpa [lineFillRight, hx.1, hy.1, hne, hng] using hlo i h1
    · have hx := hvalX i; have hy := hvalY i
      by_cases him : i.val = m.val
      · left; exact ⟨bx, by_, by simp [lineFillRight, hx.1, hx.2, him],
          by simp [lineFillRight, hy.1, hy.2, him], hxor⟩
      · have hgt : m.val < i.val := by omega
        by_cases hlt_hi : i.val < hi
        · have hf := hmid i (by omega) hlt_hi
          left; exact ⟨false, false, by simp [lineFillRight, hx.1, him, hgt, hf.1],
            by simp [lineFillRight, hy.1, him, hgt, hf.2], rfl⟩
        · rcases hhi i (by omega) with ⟨bx', by_', h1', h2', hxor'⟩ | ⟨_, _, hnx, hny⟩
          · left; exact ⟨bx', by_', by simp [lineFillRight, hx.1, him, hgt, h1'],
              by simp [lineFillRight, hy.1, him, hgt, h2'], hxor'⟩
          · left; exact ⟨false, false, by simp [lineFillRight, hx.1, him, hgt, hnx],
              by simp [lineFillRight, hy.1, him, hgt, hny], rfl⟩
  · intro w bw hw
    by_cases hwu : w = u
    · subst hwu; simp only [assignSet_self, Option.some.injEq] at hw; subst hw
      rcases hu with rfl | rfl
      · have hx := hvalX m; simp [lineFillRight, hx.1, hx.2, hbx rfl]
      · have hy := hvalY m; simp [lineFillRight, hy.1, hy.2, hby rfl]
    · rw [assignSet_ne σ hwu] at hw
      have hne_idx : w.val / 2 ≠ m.val := by
        intro heq
        by_cases hev : w.val % 2 = 0
        · have hwx : w = lineVarX h m := Fin.ext (by simp [lineVarX]; omega)
          rw [hwx, hm_free.1] at hw; cases hw
        · have hwy : w = lineVarY h m := Fin.ext (by simp [lineVarY]; omega)
          rw [hwy, hm_free.2] at hw; cases hw
      dsimp only [lineFillRight]
      simp only [hne_idx, ↓reduceIte]
      split_ifs <;> simp [hw]

private theorem lineFillLeft_spec {h lo hi : Nat} {σ : PartialAssign (2 * (h + 1))}
    (hcl : lineClean h lo hi σ) (m : Fin (h + 1)) (hlm : lo < m.val) (hmh : m.val < hi)
    (bx by_ : Bool) (hxor : (bx != by_) = true)
    {u : Fin (2 * (h + 1))} {b : Bool}
    (hu : u = lineVarX h m ∨ u = lineVarY h m)
    (hbx : u = lineVarX h m → bx = b) (hby : u = lineVarY h m → by_ = b) :
    lineClean h m.val hi (lineFillLeft h σ m bx by_) ∧
    (∀ w bw, assignSet σ u b w = some bw → lineFillLeft h σ m bx by_ w = some bw) := by
  obtain ⟨hlohi, hhih, hmid, hlo, hhi⟩ := hcl
  have hm_free := hmid m hlm hmh
  have hvalX : ∀ i : Fin (h + 1), (lineVarX h i).val / 2 = i.val ∧ (lineVarX h i).val % 2 = 0 :=
    fun i => by simp [lineVarX]
  have hvalY : ∀ i : Fin (h + 1), (lineVarY h i).val / 2 = i.val ∧ (lineVarY h i).val % 2 = 1 :=
    fun i => by simp [lineVarY]; omega
  constructor
  · refine ⟨hmh, hhih, fun i h1 h2 => ?_, fun i h1 => ?_, fun i h1 => ?_⟩
    · have hx := hvalX i; have hy := hvalY i
      have hne : ¬ (i.val = m.val) := by omega
      have hnl : ¬ (i.val < m.val) := by omega
      simpa [lineFillLeft, hx.1, hy.1, hne, hnl] using hmid i (by omega) h2
    · have hx := hvalX i; have hy := hvalY i
      by_cases him : i.val = m.val
      · left; exact ⟨bx, by_, by simp [lineFillLeft, hx.1, hx.2, him],
          by simp [lineFillLeft, hy.1, hy.2, him], hxor⟩
      · have hlt : i.val < m.val := by omega
        by_cases hgt_lo : lo < i.val
        · have hf := hmid i hgt_lo (by omega)
          left; exact ⟨true, false, by simp [lineFillLeft, hx.1, hx.2, him, hlt, hf.1],
            by simp [lineFillLeft, hy.1, hy.2, him, hlt, hf.2], rfl⟩
        · rcases hlo i (by omega) with ⟨bx', by_', h1', h2', hxor'⟩ | ⟨_, _, hnx, hny⟩
          · left; exact ⟨bx', by_', by simp [lineFillLeft, hx.1, him, hlt, h1'],
              by simp [lineFillLeft, hy.1, him, hlt, h2'], hxor'⟩
          · left; exact ⟨true, false, by simp [lineFillLeft, hx.1, hx.2, him, hlt, hnx],
              by simp [lineFillLeft, hy.1, hy.2, him, hlt, hny], rfl⟩
    · have hx := hvalX i; have hy := hvalY i
      have hne : ¬ (i.val = m.val) := by omega
      have hnl : ¬ (i.val < m.val) := by omega
      simpa [lineFillLeft, hx.1, hy.1, hne, hnl] using hhi i h1
  · intro w bw hw
    by_cases hwu : w = u
    · subst hwu; simp only [assignSet_self, Option.some.injEq] at hw; subst hw
      rcases hu with rfl | rfl
      · have hx := hvalX m; simp [lineFillLeft, hx.1, hx.2, hbx rfl]
      · have hy := hvalY m; simp [lineFillLeft, hy.1, hy.2, hby rfl]
    · rw [assignSet_ne σ hwu] at hw
      have hne_idx : w.val / 2 ≠ m.val := by
        intro heq
        by_cases hev : w.val % 2 = 0
        · have hwx : w = lineVarX h m := Fin.ext (by simp [lineVarX]; omega)
          rw [hwx, hm_free.1] at hw; cases hw
        · have hwy : w = lineVarY h m := Fin.ext (by simp [lineVarY]; omega)
          rw [hwy, hm_free.2] at hw; cases hw
      dsimp only [lineFillLeft]
      simp only [hne_idx, ↓reduceIte]
      split_ifs <;> simp [hw]

private theorem dpll_lineXorCNF_interval_lb {h : Nat} :
    ∀ (sz : Nat) (d : DPLLTree (2 * (h + 1))), d.size ≤ sz →
    ∀ {lo hi : Nat} {σ : PartialAssign (2 * (h + 1))},
      lineClean h lo hi σ →
      d.isValid (lineXorCNF h) σ = true →
      hi - lo ≤ 2 ^ (dpllStrahler d - 1) := by
  intro sz
  induction sz with
  | zero =>
      intro d hsz
      have hpos : 1 ≤ d.size := Nat.le_trans d.one_le_leaves d.leaves_le_size
      omega
  | succ sz ih =>
      intro d hsz lo hi σ hcl hval
      by_cases hgap1 : hi - lo ≤ 1
      · have h1 : 1 ≤ 2 ^ (dpllStrahler d - 1) := Nat.one_le_two_pow
        omega
      · have hgap2 : 2 ≤ hi - lo := by omega
        cases d with
        | falsified c =>
            simp only [DPLLTree.isValid, Bool.and_eq_true, decide_eq_true_eq] at hval
            have hnf := lineClean_no_falsified_clause hcl hgap2 hval.1
            rw [hval.2] at hnf; cases hnf
        | branch u l r =>
            simp only [DPLLTree.isValid, Bool.and_eq_true, Option.isNone_iff_eq_none] at hval
            obtain ⟨⟨hu_none, hlv⟩, hrv⟩ := hval
            have hl_sz : l.size ≤ sz := by simp only [DPLLTree.size] at hsz; omega
            have hr_sz : r.size ≤ sz := by simp only [DPLLTree.size] at hsz; omega
            let m : Fin (h + 1) := ⟨u.val / 2, by omega⟩
            have hu_var : u = lineVarX h m ∨ u = lineVarY h m := by
              by_cases hev : u.val % 2 = 0
              · left; ext; simp [m, lineVarX]; omega
              · right; ext; simp [m, lineVarY]; omega
            have hrl_le : dpllStrahler l ≤ dpllStrahler (.branch u l r) := by
              dsimp only [dpllStrahler]; split <;> omega
            have hrr_le : dpllStrahler r ≤ dpllStrahler (.branch u l r) := by
              dsimp only [dpllStrahler]; split <;> omega
            by_cases hmid_m : lo < m.val ∧ m.val < hi
            · have hbranch : ∀ (b : Bool) (child : DPLLTree (2 * (h + 1))),
                  child.size ≤ sz →
                  child.isValid (lineXorCNF h) (assignSet σ u b) = true →
                  m.val - lo ≤ 2 ^ (dpllStrahler child - 1) ∧
                  hi - m.val ≤ 2 ^ (dpllStrahler child - 1) := by
                intro b child hcsz hcval
                constructor
                · obtain ⟨hclL, hextL⟩ := lineFillRight_spec hcl m hmid_m.1 hmid_m.2 b b
                    (by cases b <;> rfl) hu_var (fun _ => rfl) (fun _ => rfl)
                  let σL := lineFillRight h σ m b b
                  have hle := ih (restrictDPLL child σL)
                    (Nat.le_trans (restrictDPLL_size_le child σL) hcsz) hclL
                    (restrictDPLL_valid child hcval hextL)
                  have hstr := restrictDPLL_strahler_le child σL
                  exact Nat.le_trans hle (Nat.pow_le_pow_right (by decide) (by omega))
                · rcases hu_var with hu_eq | hu_eq
                  · obtain ⟨hclR, hextR⟩ := lineFillLeft_spec hcl m hmid_m.1 hmid_m.2 b (!b)
                      (by cases b <;> rfl) (Or.inl hu_eq) (fun _ => rfl)
                      (fun h' => absurd (hu_eq.symm.trans h') (lineVarX_ne_lineVarY m m))
                    let σR := lineFillLeft h σ m b (!b)
                    have hle := ih (restrictDPLL child σR)
                      (Nat.le_trans (restrictDPLL_size_le child σR) hcsz) hclR
                      (restrictDPLL_valid child hcval hextR)
                    have hstr := restrictDPLL_strahler_le child σR
                    exact Nat.le_trans hle (Nat.pow_le_pow_right (by decide) (by omega))
                  · obtain ⟨hclR, hextR⟩ := lineFillLeft_spec hcl m hmid_m.1 hmid_m.2 (!b) b
                      (by cases b <;> rfl) (Or.inr hu_eq)
                      (fun h' => absurd (hu_eq.symm.trans h') (lineVarY_ne_lineVarX m m)) (fun _ => rfl)
                    let σR := lineFillLeft h σ m (!b) b
                    have hle := ih (restrictDPLL child σR)
                      (Nat.le_trans (restrictDPLL_size_le child σR) hcsz) hclR
                      (restrictDPLL_valid child hcval hextR)
                    have hstr := restrictDPLL_strahler_le child σR
                    exact Nat.le_trans hle (Nat.pow_le_pow_right (by decide) (by omega))
              obtain ⟨hL1, hL2⟩ := hbranch false l hl_sz hlv
              obtain ⟨hR1, hR2⟩ := hbranch true r hr_sz hrv
              have hrl_pos := dpllStrahler_pos l
              have hrr_pos := dpllStrahler_pos r
              have hmin_lt : min (dpllStrahler l) (dpllStrahler r) + 1 ≤
                  dpllStrahler (.branch u l r) := by
                dsimp only [dpllStrahler]; split <;> omega
              have hpow_min : 2 * 2 ^ (min (dpllStrahler l) (dpllStrahler r) - 1) ≤
                  2 ^ (dpllStrahler (.branch u l r) - 1) := by
                have h1 : 2 * 2 ^ (min (dpllStrahler l) (dpllStrahler r) - 1) =
                    2 ^ (min (dpllStrahler l) (dpllStrahler r)) := by
                  have hsub : min (dpllStrahler l) (dpllStrahler r) =
                      (min (dpllStrahler l) (dpllStrahler r) - 1) + 1 := by omega
                  conv_rhs => rw [hsub, Nat.pow_succ, Nat.mul_comm]
                rw [h1]
                exact Nat.pow_le_pow_right (by decide) (by omega)
              by_cases hle : dpllStrahler l ≤ dpllStrahler r
              · rw [Nat.min_eq_left hle] at hpow_min; omega
              · rw [Nat.min_eq_right (Nat.le_of_not_ge hle)] at hpow_min; omega
            · -- Outside `(lo, hi)`: since `σ u = none`, either `m = 0` (`lo = 0`) or `m = h` (`hi = h`).
              by_cases hle_lo : m.val ≤ lo
              · rcases hcl.2.2.2.1 m hle_lo with ⟨bx, by_, h1, h2, _⟩ | ⟨hm0, hlo0, hnx, hny⟩
                · exfalso
                  rcases hu_var with hu_eq | hu_eq
                  · rw [← hu_eq, hu_none] at h1; cases h1
                  · rw [← hu_eq, hu_none] at h2; cases h2
                · rcases hu_var with hu_eq | hu_eq
                  · let σ' := assignSet (assignSet σ (lineVarX h m) false) (lineVarY h m) true
                    have hcl' := (lineClean_set_pair hcl m false true).1 ⟨hm0, hlo0, rfl⟩
                    have hext : ∀ w bw, assignSet σ u false w = some bw → σ' w = some bw := by
                      intro w bw hw; rw [hu_eq] at hw
                      by_cases hwx : w = lineVarX h m
                      · subst hwx; simp only [assignSet_self, Option.some.injEq] at hw; subst hw
                        dsimp only [σ']; rw [assignSet_ne _ (lineVarX_ne_lineVarY m m), assignSet_self]
                      · rw [assignSet_ne σ hwx] at hw
                        have hwy : w ≠ lineVarY h m := fun h' => by subst h'; rw [hny] at hw; cases hw
                        dsimp only [σ']; rw [assignSet_ne _ hwy, assignSet_ne _ hwx]; exact hw
                    have hle := ih (restrictDPLL l σ')
                      (Nat.le_trans (restrictDPLL_size_le l σ') hl_sz) hcl'
                      (restrictDPLL_valid l hlv hext)
                    have hstr := restrictDPLL_strahler_le l σ'
                    exact Nat.le_trans hle (Nat.pow_le_pow_right (by decide) (by omega))
                  · let σ' := assignSet (assignSet σ (lineVarX h m) true) (lineVarY h m) false
                    have hcl' := (lineClean_set_pair hcl m true false).1 ⟨hm0, hlo0, rfl⟩
                    have hext : ∀ w bw, assignSet σ u false w = some bw → σ' w = some bw := by
                      intro w bw hw; rw [hu_eq] at hw
                      by_cases hwy : w = lineVarY h m
                      · subst hwy; simp only [assignSet_self, Option.some.injEq] at hw; subst hw
                        dsimp only [σ']; rw [assignSet_self]
                      · rw [assignSet_ne σ hwy] at hw
                        have hwx : w ≠ lineVarX h m := fun h' => by subst h'; rw [hnx] at hw; cases hw
                        dsimp only [σ']; rw [assignSet_ne _ hwy, assignSet_ne _ hwx]; exact hw
                    have hle := ih (restrictDPLL l σ')
                      (Nat.le_trans (restrictDPLL_size_le l σ') hl_sz) hcl'
                      (restrictDPLL_valid l hlv hext)
                    have hstr := restrictDPLL_strahler_le l σ'
                    exact Nat.le_trans hle (Nat.pow_le_pow_right (by decide) (by omega))
              · have hge_hi : hi ≤ m.val := by omega
                rcases hcl.2.2.2.2 m hge_hi with ⟨bx, by_, h1, h2, _⟩ | ⟨hmh, hh_eq, hnx, hny⟩
                · exfalso
                  rcases hu_var with hu_eq | hu_eq
                  · rw [← hu_eq, hu_none] at h1; cases h1
                  · rw [← hu_eq, hu_none] at h2; cases h2
                · let σ' := assignSet (assignSet σ (lineVarX h m) false) (lineVarY h m) false
                  have hcl' := (lineClean_set_pair hcl m false false).2 ⟨hmh, hh_eq, rfl⟩
                  have hext : ∀ w bw, assignSet σ u false w = some bw → σ' w = some bw := by
                    intro w bw hw
                    by_cases hwu : w = u
                    · subst hwu; simp only [assignSet_self, Option.some.injEq] at hw; subst hw
                      rcases hu_var with hu_eq | hu_eq
                      · rw [hu_eq]; dsimp only [σ']
                        rw [assignSet_ne _ (lineVarX_ne_lineVarY m m), assignSet_self]
                      · rw [hu_eq]; dsimp only [σ']; rw [assignSet_self]
                    · rw [assignSet_ne σ hwu] at hw
                      have hwx : w ≠ lineVarX h m := fun h' => by subst h'; rw [hnx] at hw; cases hw
                      have hwy : w ≠ lineVarY h m := fun h' => by subst h'; rw [hny] at hw; cases hw
                      dsimp only [σ']; rw [assignSet_ne _ hwy, assignSet_ne _ hwx]; exact hw
                  have hle := ih (restrictDPLL l σ')
                    (Nat.le_trans (restrictDPLL_size_le l σ') hl_sz) hcl'
                    (restrictDPLL_valid l hlv hext)
                  have hstr := restrictDPLL_strahler_le l σ'
                  exact Nat.le_trans hle (Nat.pow_le_pow_right (by decide) (by omega))

/-- **Logarithmic `TreeRes` Clause-Space Lower Bound for `lineXorCNF h`
(`lineXorCNF_treeRes_space_lb`):**
for every `h ≥ 1`, every `TreeResProof` of `lineXorCNF h` satisfies
`h ≤ 2 ^ (strahlerRank - 1)` (hence `Nat.clog 2 h + 1 ≤ strahlerRank` and `h ≤ leaves`), and every
`TreeResBBProof` of `lineXorCNF h` satisfies `h ≤ 2 ^ (b.clauseSpace - 1)` (hence
`Nat.clog 2 h + 1 ≤ b.clauseSpace`). -/
theorem lineXorCNF_treeRes_space_lb (h : Nat) (hh : 1 ≤ h) :
    (∀ π : TreeResProof (lineXorCNF h),
      h ≤ 2 ^ (strahlerRank (treeResToBinTree π.tree) - 1) ∧
      Nat.clog 2 h + 1 ≤ strahlerRank (treeResToBinTree π.tree) ∧
      h ≤ π.tree.leaves) ∧
    (∀ b : TreeResBBProof (lineXorCNF h),
      h ≤ 2 ^ (b.clauseSpace - 1) ∧
      Nat.clog 2 h + 1 ≤ b.clauseSpace) := by
  have hclog : ∀ (s : Nat), 1 ≤ s → h ≤ 2 ^ (s - 1) → Nat.clog 2 h + 1 ≤ s := by
    intro s hs hpow
    have h1 : Nat.clog 2 h ≤ s - 1 := Nat.clog_le_of_le_pow hpow
    omega
  have htree : ∀ π : TreeResProof (lineXorCNF h),
      h ≤ 2 ^ (strahlerRank (treeResToBinTree π.tree) - 1) ∧
      Nat.clog 2 h + 1 ≤ strahlerRank (treeResToBinTree π.tree) ∧
      h ≤ π.tree.leaves := by
    intro π
    let d := π.toDPLL.tree
    have hcl : lineClean h 0 h (emptyAssign (2 * (h + 1))) := by
      refine ⟨by omega, le_rfl, fun _ _ _ => ⟨rfl, rfl⟩,
        fun i hi => Or.inr ⟨by omega, rfl, rfl, rfl⟩,
        fun i hi => Or.inr ⟨by have := i.isLt; omega, rfl, rfl, rfl⟩⟩
    have hlb := dpll_lineXorCNF_interval_lb d.size d le_rfl hcl π.toDPLL.valid
    simp only [Nat.sub_zero] at hlb
    have hstr : dpllStrahler d ≤ strahlerRank (treeResToBinTree π.tree) :=
      dpllStrahler_treeResToDPLL_le π.tree (emptyAssign (2 * (h + 1)))
    have hpow : h ≤ 2 ^ (strahlerRank (treeResToBinTree π.tree) - 1) :=
      Nat.le_trans hlb (Nat.pow_le_pow_right (by decide) (by omega))
    have hleaves := two_pow_strahlerRank_sub_one_le_leaves (treeResToBinTree π.tree)
    rw [(treeResToBinTree_counts π.tree).1] at hleaves
    exact ⟨hpow, hclog _ (strahlerRank_pos _) hpow, Nat.le_trans hpow hleaves⟩
  refine ⟨htree, fun b => ?_⟩
  obtain ⟨π, hstr, _⟩ := (treeRes_clauseSpace_eq_strahler (lineXorCNF h)).2 b
  obtain ⟨hpow, _, _⟩ := htree π
  have hb_pos : 1 ≤ b.clauseSpace := Nat.le_trans (strahlerRank_pos _) hstr
  have hb_pow : h ≤ 2 ^ (b.clauseSpace - 1) :=
    Nat.le_trans hpow (Nat.pow_le_pow_right (by decide) (by omega))
  exact ⟨hb_pow, hclog _ hb_pos hb_pow⟩

/-- **Strict Unconditional `TreeRes` vs. `DAGRes` Clause-Space Separation
(`treeRes_vs_dagRes_clauseSpace_separation`):**
for every target space threshold `K : Nat`, `lineXorCNF (2 ^ K)` is an unsatisfiable `4`-CNF
over `2 * (2 ^ K + 1)` variables admitting a weakening-free `ResConfigProof` (and `ResSpaceProof`)
with **constant clause space `≤ 8`**, width `≤ 4`, and linear length `12 * 2 ^ K + 7`, yet every
`TreeResBBProof` and every `TreeResProof` requires tree-like clause space strictly greater than `K`. -/
theorem treeRes_vs_dagRes_clauseSpace_separation (K : Nat) :
    let h := 2 ^ K
    cnfWidth (lineXorCNF h) ≤ 4 ∧
    CNF.Unsatisfiable (lineXorCNF h) ∧
    (∃ π : ResConfigProof (lineXorCNF h),
      π.clauseSpace ≤ 8 ∧ π.maxWidth ≤ 4 ∧ π.length = 12 * h + 7) ∧
    (∃ π : ResSpaceProof (lineXorCNF h),
      resClauseSpace π ≤ 8 ∧ π.steps.length = 12 * h + 7) ∧
    (∀ b : TreeResBBProof (lineXorCNF h), K < b.clauseSpace) ∧
    (∀ π : TreeResProof (lineXorCNF h), K < strahlerRank (treeResToBinTree π.tree)) := by
  intro h
  have hh : 1 ≤ h := Nat.one_le_two_pow
  obtain ⟨hcfg, hsp⟩ := lineXorCNF_dagRes_const_space h
  obtain ⟨htree, hbb⟩ := lineXorCNF_treeRes_space_lb h hh
  have hclog_pow : Nat.clog 2 (2 ^ K) = K := Nat.clog_pow 2 K (by decide)
  refine ⟨cnfWidth_lineXorCNF_le_4 h, lineXorCNF_unsat h, hcfg, hsp, ?_, ?_⟩
  · intro b
    have h1 := (hbb b).2
    dsimp only [h] at h1
    rw [hclog_pow] at h1
    omega
  · intro π
    have h1 := (htree π).2.1
    dsimp only [h] at h1
    rw [hclog_pow] at h1
    omega

end LineXorSeparation

/-! ## Section 4: Unconditional `TreeRes` Size–Space Trade-Offs -/

/-- **Universal `TreeRes` Space–Size Relation (`treeRes_space_size_universal`):**
for every `CNF n` and every `TreeResProof cnf` `π`, its exact tree-like clause space
`s = strahlerRank (treeResToBinTree π.tree)` satisfies `s ≤ Nat.log2 π.tree.leaves + 1`,
`s ≤ Nat.log2 π.tree.size + 1`, `2 ^ (s - 1) ≤ π.tree.leaves ≤ π.tree.size`, and `π` compiles
into a `ResSpaceProof` and `ResConfigProof` of clause space `≤ s + 1 ≤ Nat.log2 leaves + 2` and
length `≤ 2 * π.tree.size`. -/
theorem treeRes_space_size_universal {n : Nat} {cnf : CNF n} (π : TreeResProof cnf) :
    let s := strahlerRank (treeResToBinTree π.tree)
    s ≤ Nat.log2 π.tree.leaves + 1 ∧
    s ≤ Nat.log2 π.tree.size + 1 ∧
    2 ^ (s - 1) ≤ π.tree.leaves ∧
    π.tree.leaves ≤ π.tree.size ∧
    (∃ b : ResSpaceProof cnf, resClauseSpace b ≤ s + 1 ∧ b.steps.length ≤ 2 * π.tree.size) ∧
    (∃ p : ResConfigProof cnf, p.clauseSpace ≤ s + 1 ∧ p.length ≤ 2 * π.tree.size) := by
  intro s
  have hcnt := treeResToBinTree_counts π.tree
  have h1 : s ≤ Nat.log2 π.tree.leaves + 1 := by
    rw [← hcnt.1]; exact strahlerRank_le_log2_leaves (treeResToBinTree π.tree)
  have h2 : s ≤ Nat.log2 π.tree.size + 1 := by
    rw [← hcnt.2]; exact strahlerRank_le_log2_nodeCount (treeResToBinTree π.tree)
  have h3 : 2 ^ (s - 1) ≤ π.tree.leaves := by
    rw [← hcnt.1]; exact two_pow_strahlerRank_sub_one_le_leaves (treeResToBinTree π.tree)
  let r := treeRes_space_le_log_size π
  let p := resSpace_to_resConfig r.1
  have hp := resSpace_to_resConfig_preserves r.1
  exact ⟨h1, h2, h3, π.tree.leaves_le_size,
    ⟨r.1, r.2.1, r.2.2.2.2⟩,
    ⟨p, Nat.le_trans hp.2.1 r.2.1, Nat.le_trans hp.1 r.2.2.2.2⟩⟩

/-- **Unconditional `TreeRes` Size–Space Trade-Off on `pebXorCNF (csTradeoffDAG k L m)`
(`treeRes_size_space_tradeoff_cs`):**
for every `k ≥ 2`, `L ≥ 1`, `m ≥ 1`, every `TreeResProof` `π` of `pebXorCNF (csTradeoffDAG k L m)`
with tree-like space `s = strahlerRank (treeResToBinTree π.tree)` satisfies: whenever
`q * (2 * (s + 1)) < m`, its size obeys `q * ((k - 2 * (s + 1)) * L - 1) < 2 * π.tree.size`. -/
theorem treeRes_size_space_tradeoff_cs (k L m : Nat) (hk : 2 ≤ k) (hL : 1 ≤ L) (hm : 1 ≤ m)
    (π : TreeResProof (pebXorCNF (csTradeoffDAG k L m hk hL hm))) (q : Nat)
    (hq : q * (2 * (strahlerRank (treeResToBinTree π.tree) + 1)) < m) :
    q * ((k - 2 * (strahlerRank (treeResToBinTree π.tree) + 1)) * L - 1) < 2 * π.tree.size := by
  obtain ⟨_, _, _, _, _, ⟨p, hsp, hlen⟩⟩ := treeRes_space_size_universal π
  have htrade := (pebbling_resolution_time_space_tradeoff k L m hk hL hm).2.2.2.2 p q
  have hq' : q * (2 * p.clauseSpace) < m := by
    have hmul : q * (2 * p.clauseSpace) ≤
        q * (2 * (strahlerRank (treeResToBinTree π.tree) + 1)) :=
      Nat.mul_le_mul_left q (Nat.mul_le_mul_left 2 hsp)
    omega
  have hlb := htrade hq'
  have hsub : k - 2 * (strahlerRank (treeResToBinTree π.tree) + 1) ≤ k - 2 * p.clauseSpace := by
    omega
  have hmulL : (k - 2 * (strahlerRank (treeResToBinTree π.tree) + 1)) * L ≤
      (k - 2 * p.clauseSpace) * L := Nat.mul_le_mul_right L hsub
  have hmulq : q * ((k - 2 * (strahlerRank (treeResToBinTree π.tree) + 1)) * L - 1) ≤
      q * ((k - 2 * p.clauseSpace) * L - 1) :=
    Nat.mul_le_mul_left q (Nat.sub_le_sub_right hmulL 1)
  exact Nat.lt_of_le_of_lt hmulq (Nat.lt_of_lt_of_le hlb hlen)

end PNP.BenSassonTreeSpaceLowerBounds
