/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.BISIndependentSetCNFCore
import PNP.BISRandomGraphExtensionCore
import PNP.BSWWidthSizeAndExpanderRes
import PNP.BISIndependentSetWidthAndSizeLB
import PNP.BISRandomGraphIndSetConcentration

/-!
# Beame–Impagliazzo–Sabharwal Resolution Lower Bounds for Independent Set, Clique, & Vertex Cover

Proves unconditional `TreeRes` and `DAGRes` width and size lower bounds for `indSetCNF G k`,
`cliqueCNF Gᶜ k`, `vertexCoverDualCNF G (n - k)`, and `vertexCoverCNF G (n - k)` following
Beame, Impagliazzo, and Sabharwal (*CCC 2001* / *Computational Complexity* 16(3):245–297, 2007):

1. **Theorem 1 — Unconditional Prover–Delayer `TreeRes` Lower Bounds (`Section 1`):**
   - For any graph `G` satisfying `HasIndSetExtension G s t` (`1 ≤ s`) and any `k : Nat`, every
     `TreeResProof (indSetCNF G k)` has at least `Nat.choose (t + (s - 1)) (s - 1)` leaves
     (`bis_treeRes_indSet_choose_lb`), yielding both `2 ^ (s - 1)` (when `s - 1 ≤ t`) and
     `(t / (s - 1) + 1) ^ (s - 1)` (when `2 ≤ s`) leaf and node lower bounds
     (`bis_treeRes_indSet_lb`, `bis_treeRes_clique_lb`).
   - Instantiated on dense Ramsey `G(n, 1/2)` graphs (`exists_ramsey_bis_graph_half`) at
     `k = 2 ⌊log₂ n⌋ + 4` (`bis_ramsey_half_treeRes_lb`), yielding simultaneous `TreeRes` lower
     bounds on both `indSetCNF G k` and `cliqueCNF G k`.

2. **Theorem 2 — Unconditional `DAGRes` Extension Width & Exponential Size Lower Bounds
   (`Section 2`):**
   - Proves the direct extension-adversary `DAGRes` width lower bound
     (`bis_dagRes_extension_width_lb`): for every graph `G` with `HasIndSetExtension G s t`
     (`1 ≤ s`), every `DAGResProof` of `indSetCNF G k`, `indSetFuncCNF G k`, or
     `cliqueCNF (complGraph G) k` has width at least `min s (t + 1)` — proved via exact
     partial-assignment footprint shrinking and resolution back-propagation.
   - Combines `exists_sparse_bis_graph_erProb` (`G(n, d/n)` over `UGraph n`) with the BIS
     partial-independent-set bottleneck restriction engine (`bis_indSet_dagRes_exp_lb`) to prove
     **`bis_dagRes_width_and_size_lb`**: for every `d ≥ 64`, `Δ = 512 * d`, `n ≥ 8192 * Δ`, and
     `k = bisSparseK n d`, with probability `≥ 1 / 2` in `G(n, d/n)` (hence unconditionally
     `∃ G : UGraph n`), both `indSetCNF G k` and `cliqueCNF Gᶜ k` are unsatisfiable, every
     `DAGResProof` has width `≥ n / (512 * Δ) + 1`, and every `DAGResProof` and `TreeResProof` has
     size `≥ 2 ^ (n / (134217728 * Δ ^ 2))`.

3. **Theorem 3 — Vertex-Cover Dual Lower Bound (`Section 3`):**
   - Proves **`bis_vertexCover_dual_lb`**: dualizes cleanly to both `vertexCoverDualCNF G (n - k)`
     (preserving exact width `≥ min s (t + 1)` and `2 ^ (n / (134217728 * Δ ^ 2))` size) and the
     explicit monotone edge-cover + cardinality encoding `vertexCoverCNF G (n - k)`
     (`2 ^ (n / (268435456 * Δ ^ 2))` `DAGRes` and `TreeRes` size) on `G(n, d/n)` graphs.

## References

- Paul Beame, Russell Impagliazzo, and Ashish Sabharwal (2007), *"The Resolution Complexity of
  Independent Sets and Vertex Covers in Random Graphs"*, *Computational Complexity*
  16(3):245–297 (`doi:10.1007/s00037-007-0230-0`; conf. *CCC 2001*,
  `doi:10.1109/ccc.2001.933872`).
- Eli Ben-Sasson and Avi Wigderson (2001), *"Short proofs are narrow — resolution made simple"*,
  *J. ACM* 48(2):149–169 (`doi:10.1145/375827.375835`).
-/

set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

namespace PNP.BISResolutionCliqueAndISLowerBounds

open PNP.FiniteSearch (Assignment)
open PNP.PigeonholeTreeResolution hiding Word nodup_length_le_of_subset
open PNP.DAGResolutionWidthSize
open PNP.GraphOrderingPrincipleCore
open PNP.GraphKColoringCNFCore hiding HasClique
open PNP.IndependentSetAndVertexCoverCNFCore
open PNP.BISIndependentSetWidthAndSizeLB
open PNP.BISRandomGraphIndSetConcentration
open PNP.RossmanThresholdGraphPatternCore
open PNP.BSWWidthSizeAndExpanderRes
open PNP.BISIndependentSetCNFCore
open PNP.BISRandomGraphExtensionCore

/-! ## Section 1: Prover–Delayer Semantics & Unconditional `TreeRes` Lower Bounds -/

/-- Empty partial independent-set assignment mapping every slot to `none`. -/
def emptyPartialIS {n : Nat} (G : SimpleGraphSpec n) (k : Nat) : PartialISAssign G k where
  assign := fun _ => none
  valid := fun _ _ _ _ h => by cases h

/-- Domain of `emptyPartialIS` is empty. -/
@[simp] theorem emptyPartialIS_dom {n k : Nat} (G : SimpleGraphSpec n) :
    (emptyPartialIS G k).dom = ∅ := by
  ext i
  simp [emptyPartialIS, PartialISAssign.dom]

/-- Image of `emptyPartialIS` is empty. -/
@[simp] theorem emptyPartialIS_img {n k : Nat} (G : SimpleGraphSpec n) :
    (emptyPartialIS G k).img = ∅ := by
  ext v
  simp [emptyPartialIS, PartialISAssign.img]

/-- Extend a `PartialISAssign G k` by assigning `slot ↦ some v` when `slot` is unassigned and
`v ∉ closedNbrs G ρ.img`. -/
def extendPartialIS {n k : Nat} {G : SimpleGraphSpec n} (ρ : PartialISAssign G k)
    (slot : Fin k) (v : Fin n) (_hnone : ρ.assign slot = none)
    (hfree : v ∉ closedNbrs G ρ.img) : PartialISAssign G k where
  assign := fun j => if j = slot then some v else ρ.assign j
  valid := by
    intro i j u w hi hj hij
    by_cases his : i = slot <;> by_cases hjs : j = slot
    · exact False.elim (hij (his.trans hjs.symm))
    · simp only [his, hjs, ↓reduceIte] at hi hj
      have hu : v = u := Option.some.inj hi
      subst hu
      have hwImg : w ∈ ρ.img := by simp [PartialISAssign.img]; exact ⟨j, hj⟩
      have hne : v ≠ w := fun heq =>
        hfree ((mem_closedNbrs_iff G ρ.img v).mpr (Or.inl (heq ▸ hwImg)))
      have hadj : G.adj v w = false := by
        cases h : G.adj w v with
        | false => rw [G.symm]; exact h
        | true =>
            exact False.elim (hfree ((mem_closedNbrs_iff G ρ.img v).mpr (Or.inr ⟨w, hwImg, h⟩)))
      exact ⟨hne, hadj⟩
    · simp only [his, hjs, ↓reduceIte] at hi hj
      have hw : v = w := Option.some.inj hj
      subst hw
      have huImg : u ∈ ρ.img := by simp [PartialISAssign.img]; exact ⟨i, hi⟩
      have hne : u ≠ v := fun heq =>
        hfree ((mem_closedNbrs_iff G ρ.img v).mpr (Or.inl (heq ▸ huImg)))
      have hadj : G.adj u v = false := by
        cases h : G.adj u v with
        | false => rfl
        | true =>
            exact False.elim (hfree ((mem_closedNbrs_iff G ρ.img v).mpr (Or.inr ⟨u, huImg, h⟩)))
      exact ⟨hne, hadj⟩
    · simp only [his, hjs, ↓reduceIte] at hi hj
      exact ρ.valid i j u w hi hj hij

/-- Domain of `extendPartialIS` inserts `slot` into `ρ.dom`. -/
theorem extendPartialIS_dom {n k : Nat} {G : SimpleGraphSpec n} (ρ : PartialISAssign G k)
    (slot : Fin k) (v : Fin n) (hnone : ρ.assign slot = none)
    (hfree : v ∉ closedNbrs G ρ.img) :
    (extendPartialIS ρ slot v hnone hfree).dom = insert slot ρ.dom := by
  ext j
  unfold PartialISAssign.dom extendPartialIS
  rw [Finset.mem_insert, Finset.mem_filter, Finset.mem_filter]
  by_cases hjs : j = slot
  · subst hjs; simp
  · simp [hjs]

/-- Cardinality of `(extendPartialIS ...).dom` increases by `1`. -/
theorem extendPartialIS_dom_card {n k : Nat} {G : SimpleGraphSpec n} (ρ : PartialISAssign G k)
    (slot : Fin k) (v : Fin n) (hnone : ρ.assign slot = none)
    (hfree : v ∉ closedNbrs G ρ.img) :
    (extendPartialIS ρ slot v hnone hfree).dom.card = ρ.dom.card + 1 := by
  rw [extendPartialIS_dom, Finset.card_insert_of_notMem]
  simp [PartialISAssign.dom, hnone]

/-- Image of `ρ` is contained in the image of `extendPartialIS`. -/
theorem img_subset_extendPartialIS_img {n k : Nat} {G : SimpleGraphSpec n} (ρ : PartialISAssign G k)
    (slot : Fin k) (v : Fin n) (hnone : ρ.assign slot = none)
    (hfree : v ∉ closedNbrs G ρ.img) :
    ρ.img ⊆ (extendPartialIS ρ slot v hnone hfree).img := by
  intro u hu
  simp only [PartialISAssign.img, Finset.mem_filter, Finset.mem_univ, true_and] at hu ⊢
  obtain ⟨j, hj⟩ := hu
  have hne : j ≠ slot := fun heq => by rw [heq, hnone] at hj; cases hj
  exact ⟨j, by simp [extendPartialIS, hne, hj]⟩

/-- A literal `lt : Lit (k * n)` is falsified by `(ρ, F)` when:
- negative `¬x_{i, v}` has `ρ.assign i = some v`;
- positive `+x_{i, v}` either has `ρ.assign i = some u` with `u ≠ v`, or has `ρ.assign i = none`
  and `v ∈ closedNbrs G ρ.img ∪ F`. -/
def LitFalsified {n k : Nat} (G : SimpleGraphSpec n) (ρ : PartialISAssign G k)
    (F : Finset (Fin n)) (lt : Lit (k * n)) : Prop :=
  let p := decodeIndVar lt.var
  match lt.sign with
  | false => ρ.assign p.1 = some p.2
  | true =>
      (∃ u : Fin n, ρ.assign p.1 = some u ∧ u ≠ p.2) ∨
      (ρ.assign p.1 = none ∧ p.2 ∈ closedNbrs G ρ.img ∪ F)

/-- A clause `c : Clause (k * n)` is falsified by `(ρ, F)` when every literal in `c` is falsified. -/
def ClauseFalsified {n k : Nat} (G : SimpleGraphSpec n) (ρ : PartialISAssign G k)
    (F : Finset (Fin n)) (c : Clause (k * n)) : Prop :=
  ∀ lt ∈ c, LitFalsified G ρ F lt

/-- Every literal falsified by `(ρ, F)` remains falsified when `F` is enlarged to `F' ⊇ F`. -/
private theorem litFalsified_mono_F {n k : Nat} {G : SimpleGraphSpec n} {ρ : PartialISAssign G k}
    {F F' : Finset (Fin n)} (hsub : F ⊆ F') {lt : Lit (k * n)}
    (h : LitFalsified G ρ F lt) : LitFalsified G ρ F' lt := by
  unfold LitFalsified at h ⊢
  cases hpol : lt.sign
  · simpa [hpol] using h
  · simp only [hpol] at h ⊢
    rcases h with hsome | ⟨hnone, hmem⟩
    · exact Or.inl hsome
    · exact Or.inr ⟨hnone, Finset.union_subset_union_right hsub hmem⟩

/-- Helper: `decodeIndVar (indVar n i v) = (i, v)`. -/
private theorem decodeIndVar_indVar_eq {n k : Nat} (i : Fin k) (v : Fin n) :
    decodeIndVar (indVar n i v) = (i, v) := by
  have hn : 0 < n := Nat.pos_of_ne_zero (fun h0 => by subst h0; exact Fin.elim0 v)
  apply Prod.ext
  · apply Fin.ext
    dsimp only [decodeIndVar, indVar]
    rw [Nat.mul_comm, Nat.mul_add_div hn, Nat.div_eq_of_lt v.isLt, Nat.add_zero]
  · apply Fin.ext
    dsimp only [decodeIndVar, indVar]
    rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt v.isLt]

/-- No axiom clause of `indSetFuncCNF G k` (and hence none of `indSetCNF G k`) is falsified by
`(ρ, F)` when `G` satisfies `HasIndSetExtension G s t`, `ρ.dom.card < s`, and `F.card ≤ t`. -/
private theorem not_clauseFalsified_of_mem_indSetFuncCNF {n k s t : Nat} {G : SimpleGraphSpec n}
    (hext : HasIndSetExtension G s t) {ρ : PartialISAssign G k} {F : Finset (Fin n)}
    (hdom : ρ.dom.card < s) (hF : F.card ≤ t) {c : Clause (k * n)}
    (hc : c ∈ indSetFuncCNF G k) : ¬ ClauseFalsified G ρ F c := by
  intro hfals
  rcases (mem_indSetFuncCNF_iff G c).mp hc with hcBase | ⟨i, u, v, huv, rfl⟩
  · rcases (mem_indSetCNF_iff G c).mp hcBase with
      ⟨i, rfl⟩ | ⟨i, j, u, v, hij, hconf, rfl⟩
    · cases hval : ρ.assign i with
      | some v =>
          have hlt := hfals ⟨indVar n i v, true⟩ (by
            unfold indTotalityClause
            exact List.mem_map.mpr ⟨v, List.mem_finRange v, rfl⟩)
          unfold LitFalsified at hlt
          simp only [decodeIndVar_indVar_eq] at hlt
          rcases hlt with ⟨u, hu, hne⟩ | ⟨hnone, _⟩
          · rw [hval] at hu; exact hne (Option.some.inj hu.symm)
          · rw [hval] at hnone; cases hnone
      | none =>
          have himg_lt : ρ.img.card < s := by rw [ρ.card_img_eq_card_dom]; exact hdom
          obtain ⟨v, hvNotImg, hvNotF, hnoAdj⟩ := hext ρ.img F ρ.isIndSet_img himg_lt hF
          have hlt := hfals ⟨indVar n i v, true⟩ (by
            unfold indTotalityClause
            exact List.mem_map.mpr ⟨v, List.mem_finRange v, rfl⟩)
          unfold LitFalsified at hlt
          simp only [decodeIndVar_indVar_eq] at hlt
          rcases hlt with ⟨u, hu, _⟩ | ⟨_, hmem⟩
          · rw [hval] at hu; cases hu
          · rcases Finset.mem_union.mp hmem with hcl | hvF
            · rcases (mem_closedNbrs_iff G ρ.img v).mp hcl with hvI | ⟨w, hwI, hadj⟩
              · exact hvNotImg hvI
              · have hf := hnoAdj w hwI; rw [hadj] at hf; cases hf
            · exact hvNotF hvF
    · have h1 := hfals ⟨indVar n i u, false⟩ (by simp [indConflictClause])
      have h2 := hfals ⟨indVar n j v, false⟩ (by simp [indConflictClause])
      unfold LitFalsified at h1 h2
      simp only [decodeIndVar_indVar_eq] at h1 h2
      have hne : i ≠ j := fun heq => Nat.ne_of_lt hij (congrArg Fin.val heq)
      have hv := ρ.valid i j u v h1 h2 hne
      rcases hconf with rfl | hadj
      · exact hv.1 rfl
      · rw [hadj] at hv; cases hv.2
  · have h1 := hfals ⟨indVar n i u, false⟩ (by simp [indAtMostOneClause])
    have h2 := hfals ⟨indVar n i v, false⟩ (by simp [indAtMostOneClause])
    unfold LitFalsified at h1 h2
    simp only [decodeIndVar_indVar_eq] at h1 h2
    rw [h1] at h2
    exact Nat.ne_of_lt huv (congrArg Fin.val (Option.some.inj h2))

/-- Core Prover–Delayer Pascal-triangle induction on `TreeResTree (k * n)` over `indSetFuncCNF G k`. -/
private theorem treeRes_pascal_lb_aux {n k s t : Nat} {G : SimpleGraphSpec n}
    (hext : HasIndSetExtension G s t) (_hs : 1 ≤ s) :
    ∀ (tr : TreeResTree (k * n)),
      tr.isValid (indSetFuncCNF G k) = true →
      ∀ (ρ : PartialISAssign G k) (F : Finset (Fin n)),
        ρ.dom.card < s → F.card ≤ t → ClauseFalsified G ρ F tr.rootClause →
        Nat.choose ((t - F.card) + (s - 1 - ρ.dom.card)) (s - 1 - ρ.dom.card) ≤ tr.leaves := by
  intro tr
  induction tr with
  | leaf c =>
      intro hv ρ F hdom hF hfals
      have hmem : c ∈ indSetFuncCNF G k := of_decide_eq_true hv
      exact False.elim (not_clauseFalsified_of_mem_indSetFuncCNF hext hdom hF hmem hfals)
  | resolve piv c l r ihL ihR =>
      intro hv ρ F hdom hF hfals
      simp only [TreeResTree.isValid, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
        Bool.or_eq_true] at hv
      obtain ⟨⟨⟨⟨⟨hlv, hrv⟩, _⟩, _⟩, hsubL⟩, hsubR⟩ := hv
      have hfalsC : ClauseFalsified G ρ F c := hfals
      let p := decodeIndVar piv
      have hpiv_eq : indVar n p.1 p.2 = piv := by
        have hn : 0 < n := by
          by_contra h0
          have hn0 : n = 0 := by omega
          subst hn0
          simp only [Nat.mul_zero] at piv
          exact Fin.elim0 piv
        apply Fin.ext
        dsimp only [p, indVar, decodeIndVar]
        have hdiv := Nat.div_add_mod piv.val n
        linarith
      cases hval : ρ.assign p.1 with
      | some u =>
          by_cases huw : u = p.2
          · subst huw
            have hfalsR : ClauseFalsified G ρ F r.rootClause := by
              intro lt hlt
              rcases hsubR lt hlt with rfl | hinc
              · unfold LitFalsified; simpa [p] using hval
              · exact hfalsC lt hinc
            calc Nat.choose ((t - F.card) + (s - 1 - ρ.dom.card)) (s - 1 - ρ.dom.card)
                ≤ r.leaves := ihR hrv ρ F hdom hF hfalsR
              _ ≤ l.leaves + r.leaves := Nat.le_add_left _ _
          · have hfalsL : ClauseFalsified G ρ F l.rootClause := by
              intro lt hlt
              rcases hsubL lt hlt with rfl | hinc
              · unfold LitFalsified; exact Or.inl ⟨u, hval, huw⟩
              · exact hfalsC lt hinc
            calc Nat.choose ((t - F.card) + (s - 1 - ρ.dom.card)) (s - 1 - ρ.dom.card)
                ≤ l.leaves := ihL hlv ρ F hdom hF hfalsL
              _ ≤ l.leaves + r.leaves := Nat.le_add_right _ _
      | none =>
          by_cases hblock : p.2 ∈ closedNbrs G ρ.img ∪ F
          · have hfalsL : ClauseFalsified G ρ F l.rootClause := by
              intro lt hlt
              rcases hsubL lt hlt with rfl | hinc
              · unfold LitFalsified; exact Or.inr ⟨hval, hblock⟩
              · exact hfalsC lt hinc
            calc Nat.choose ((t - F.card) + (s - 1 - ρ.dom.card)) (s - 1 - ρ.dom.card)
                ≤ l.leaves := ihL hlv ρ F hdom hF hfalsL
              _ ≤ l.leaves + r.leaves := Nat.le_add_right _ _
          · -- Unblocked pivot: split into left (`F' = insert p.2 F`) and right (`ρ' = extendPartialIS`)!
            have hnotNbr : p.2 ∉ closedNbrs G ρ.img :=
              fun h => hblock (Finset.mem_union_left _ h)
            have hnotF : p.2 ∉ F :=
              fun h => hblock (Finset.mem_union_right _ h)
            by_cases ha0 : s - 1 - ρ.dom.card = 0
            · rw [ha0, Nat.choose_zero_right]
              exact (TreeResTree.resolve piv c l r).one_le_leaves
            · by_cases hb0 : t - F.card = 0
              · rw [hb0, Nat.zero_add, Nat.choose_self]
                exact (TreeResTree.resolve piv c l r).one_le_leaves
              · let F' : Finset (Fin n) := insert p.2 F
                have hF'_card : F'.card = F.card + 1 := Finset.card_insert_of_notMem hnotF
                have hF'_le : F'.card ≤ t := by omega
                have hfalsL : ClauseFalsified G ρ F' l.rootClause := by
                  intro lt hlt
                  rcases hsubL lt hlt with rfl | hinc
                  · unfold LitFalsified
                    exact Or.inr ⟨hval, Finset.mem_union_right _ (Finset.mem_insert_self _ _)⟩
                  · exact litFalsified_mono_F (Finset.subset_insert _ _) (hfalsC lt hinc)
                let ρ' : PartialISAssign G k := extendPartialIS ρ p.1 p.2 hval hnotNbr
                have hρ'_dom : ρ'.dom.card = ρ.dom.card + 1 :=
                  extendPartialIS_dom_card ρ p.1 p.2 hval hnotNbr
                have hρ'_lt : ρ'.dom.card < s := by omega
                have hfalsR : ClauseFalsified G ρ' F r.rootClause := by
                  intro lt hlt
                  rcases hsubR lt hlt with rfl | hinc
                  · unfold LitFalsified
                    simp [ρ', extendPartialIS, p]
                  · have hltC := hfalsC lt hinc
                    unfold LitFalsified at hltC ⊢
                    cases hpol : lt.sign
                    · simp only [hpol] at hltC ⊢
                      have hne : (decodeIndVar lt.var).1 ≠ p.1 := by
                        intro heq; rw [heq, hval] at hltC; cases hltC
                      simp [ρ', extendPartialIS, hne, hltC]
                    · simp only [hpol] at hltC ⊢
                      by_cases hslot : (decodeIndVar lt.var).1 = p.1
                      · rcases hltC with ⟨u, hu, _⟩ | ⟨_, hmem⟩
                        · rw [hslot, hval] at hu; cases hu
                        · have hne2 : p.2 ≠ (decodeIndVar lt.var).2 :=
                            fun heq => hblock (heq ▸ hmem)
                          exact Or.inl ⟨p.2, by simp [ρ', extendPartialIS, hslot], hne2⟩
                      · rcases hltC with ⟨u, hu, hne⟩ | ⟨hnone, hmem⟩
                        · exact Or.inl ⟨u, by simp [ρ', extendPartialIS, hslot, hu], hne⟩
                        · refine Or.inr ⟨by simp [ρ', extendPartialIS, hslot, hnone], ?_⟩
                          have hcl_sub : closedNbrs G ρ.img ⊆ closedNbrs G ρ'.img :=
                            closedNbrs_mono G (img_subset_extendPartialIS_img ρ p.1 p.2 hval hnotNbr)
                          exact Finset.union_subset_union_left hcl_sub hmem
                have hL := ihL hlv ρ F' hdom hF'_le hfalsL
                have hR := ihR hrv ρ' F hρ'_lt hF hfalsR
                rw [hF'_card] at hL
                rw [hρ'_dom] at hR
                set a : Nat := s - 1 - ρ.dom.card
                set b : Nat := t - F.card
                have ha1 : 1 ≤ a := by omega
                have hb1 : 1 ≤ b := by omega
                have hsubA : s - 1 - (ρ.dom.card + 1) = a - 1 := by omega
                have hsubB : t - (F.card + 1) = b - 1 := by omega
                rw [hsubB] at hL
                rw [hsubA] at hR
                have hpas : Nat.choose (b + a) a =
                    Nat.choose (b - 1 + a) a + Nat.choose (b + (a - 1)) (a - 1) := by
                  cases haEq : a with
                  | zero => omega
                  | succ a' =>
                      cases hbEq : b with
                      | zero => omega
                      | succ b' =>
                          simp only [Nat.add_sub_cancel]
                          have h1 : b' + 1 + (a' + 1) = (b' + a' + 1) + 1 := by omega
                          have h2 : b' + (a' + 1) = b' + a' + 1 := by omega
                          have h3 : b' + 1 + a' = b' + a' + 1 := by omega
                          rw [h1, h2, h3, Nat.choose_succ_succ, Nat.add_comm]
                simp only [TreeResTree.leaves]
                omega

/-- Helper: `2 ^ r ≤ Nat.choose (2 * r) r` for all `r : Nat` (via Pascal's identity). -/
private theorem two_pow_le_choose_two_mul (r : Nat) : 2 ^ r ≤ Nat.choose (2 * r) r := by
  induction r with
  | zero => simp
  | succ r ih =>
      have h1 : 2 * (r + 1) = (2 * r + 1) + 1 := by omega
      rw [h1, Nat.choose_succ_succ, Nat.choose_succ_succ]
      have hmono : Nat.choose (2 * r) r ≤ Nat.choose (2 * r + 1) r :=
        Nat.choose_le_choose r (by omega)
      rw [Nat.pow_succ]
      omega

/-- **Theorem 1a — Exact Binomial `TreeRes` Lower Bound (`bis_treeRes_indSet_choose_lb`):**
for EVERY graph `G` satisfying `HasIndSetExtension G s t` (`1 ≤ s`) and EVERY `k : Nat`,
every `TreeResProof` of `indSetFuncCNF G k` or `indSetCNF G k` has at least
`Nat.choose (t + (s - 1)) (s - 1)` leaves. -/
theorem bis_treeRes_indSet_choose_lb {n k s t : Nat} (G : SimpleGraphSpec n)
    (hs : 1 ≤ s) (hext : HasIndSetExtension G s t) :
    (∀ tr : TreeResProof (indSetFuncCNF G k),
      Nat.choose (t + (s - 1)) (s - 1) ≤ tr.tree.leaves) ∧
    (∀ tr : TreeResProof (indSetCNF G k),
      Nat.choose (t + (s - 1)) (s - 1) ≤ tr.tree.leaves) := by
  have hfunc : ∀ tr : TreeResProof (indSetFuncCNF G k),
      Nat.choose (t + (s - 1)) (s - 1) ≤ tr.tree.leaves := by
    intro tr
    have h0 := treeRes_pascal_lb_aux hext hs tr.tree tr.valid (emptyPartialIS G k) ∅
      (by simp; omega) (by simp) (by rw [tr.root_nil]; intro _ h; cases h)
    simpa using h0
  refine ⟨hfunc, fun tr => ?_⟩
  have hsub : ∀ c ∈ indSetCNF G k, c ∈ indSetFuncCNF G k := fun c hc =>
    List.mem_append_left _ hc
  have hvalid : tr.tree.isValid (indSetFuncCNF G k) = true := by
    have hmono : ∀ t0 : TreeResTree (k * n),
        t0.isValid (indSetCNF G k) = true → t0.isValid (indSetFuncCNF G k) = true := by
      intro t0
      induction t0 with
      | leaf c =>
          intro h; exact decide_eq_true (hsub c (of_decide_eq_true h))
      | resolve piv c l r ihL ihR =>
          intro h
          simp only [TreeResTree.isValid, Bool.and_eq_true] at h ⊢
          exact ⟨⟨⟨⟨⟨ihL h.1.1.1.1.1, ihR h.1.1.1.1.2⟩, h.1.1.1.2⟩, h.1.1.2⟩, h.1.2⟩, h.2⟩
    exact hmono tr.tree tr.valid
  exact hfunc ⟨tr.tree, hvalid, tr.root_nil⟩

/-- **Theorem 1 — Unconditional `TreeRes` Lower Bound for `indSetCNF G k`
(`bis_treeRes_indSet_lb`):**
for EVERY graph `G` satisfying `HasIndSetExtension G s t` (`1 ≤ s`) and EVERY `k : Nat`,
every `TreeResProof (indSetCNF G k)` satisfies:
1. `Nat.choose (t + (s - 1)) (s - 1) ≤ tr.tree.leaves ≤ tr.tree.size`;
2. Exponential bound: if `s - 1 ≤ t`, then `2 ^ (s - 1) ≤ tr.tree.leaves ≤ tr.tree.size`;
3. Super-polynomial / `t ^ Ω(s)` bound: if `2 ≤ s`, then
   `(t / (s - 1) + 1) ^ (s - 1) ≤ tr.tree.leaves ≤ tr.tree.size`. -/
theorem bis_treeRes_indSet_lb {n k s t : Nat} (G : SimpleGraphSpec n)
    (hs : 1 ≤ s) (hext : HasIndSetExtension G s t) (tr : TreeResProof (indSetCNF G k)) :
    (Nat.choose (t + (s - 1)) (s - 1) ≤ tr.tree.leaves ∧ tr.tree.leaves ≤ tr.tree.size) ∧
    (s - 1 ≤ t → 2 ^ (s - 1) ≤ tr.tree.leaves ∧ 2 ^ (s - 1) ≤ tr.tree.size) ∧
    (2 ≤ s → (t / (s - 1) + 1) ^ (s - 1) ≤ tr.tree.leaves ∧
      (t / (s - 1) + 1) ^ (s - 1) ≤ tr.tree.size) := by
  have hch := (bis_treeRes_indSet_choose_lb G hs hext).2 tr
  have hls := tr.tree.leaves_le_size
  refine ⟨⟨hch, hls⟩, ?_, ?_⟩
  · intro hst
    have h2 : 2 ^ (s - 1) ≤ Nat.choose (t + (s - 1)) (s - 1) := by
      calc 2 ^ (s - 1) ≤ Nat.choose (2 * (s - 1)) (s - 1) := two_pow_le_choose_two_mul (s - 1)
        _ ≤ Nat.choose (t + (s - 1)) (s - 1) := Nat.choose_le_choose (s - 1) (by omega)
    exact ⟨le_trans h2 hch, le_trans h2 (le_trans hch hls)⟩
  · intro hs2
    have hpow : (t / (s - 1) + 1) ^ (s - 1) ≤ Nat.choose (t + (s - 1)) (s - 1) :=
      div_add_one_pow_le_choose t (s - 1) (by omega)
    exact ⟨le_trans hpow hch, le_trans hpow (le_trans hch hls)⟩

/-- **Theorem 1 (Clique Counterpart) — Unconditional `TreeRes` Lower Bound for `cliqueCNF G k`
(`bis_treeRes_clique_lb`):**
for EVERY graph `G` satisfying `HasCliqueExtension G s t` (`1 ≤ s`) and EVERY `k : Nat`,
every `TreeResProof (cliqueCNF G k)` satisfies the exact matching binomial, `2 ^ (s - 1)`, and
`(t / (s - 1) + 1) ^ (s - 1)` lower bounds. -/
theorem bis_treeRes_clique_lb {n k s t : Nat} (G : SimpleGraphSpec n)
    (hs : 1 ≤ s) (hext : HasCliqueExtension G s t) (tr : TreeResProof (cliqueCNF G k)) :
    (Nat.choose (t + (s - 1)) (s - 1) ≤ tr.tree.leaves ∧ tr.tree.leaves ≤ tr.tree.size) ∧
    (s - 1 ≤ t → 2 ^ (s - 1) ≤ tr.tree.leaves ∧ 2 ^ (s - 1) ≤ tr.tree.size) ∧
    (2 ≤ s → (t / (s - 1) + 1) ^ (s - 1) ≤ tr.tree.leaves ∧
      (t / (s - 1) + 1) ^ (s - 1) ≤ tr.tree.size) := by
  have hextI : HasIndSetExtension (complGraph G) s t :=
    (hasCliqueExtension_iff_hasIndSetExtension_compl G).mp hext
  exact bis_treeRes_indSet_lb (complGraph G) hs hextI (treeRes_clique_to_indSet_compl tr)

/-- **Dense Ramsey `G(n, 1/2)` `TreeRes` Lower Bound (`bis_ramsey_half_treeRes_lb`):**
for every `n ≥ 16`, `k = 2 * Nat.log2 n + 4`, `s ≥ 2`, `t ≥ 1` in the Ramsey extension window,
there exists `G : UGraph n` with BOTH `NoKIndSet G k` and `NoKClique G k` such that every
`TreeResProof` of `indSetCNF G k` or `cliqueCNF G k` has size at least
`(t / (s - 1) + 1) ^ (s - 1)` (giving `n ^ Ω(log n) = n ^ Ω(k)` when `s = Θ(log n)`, `t = Θ(√n)`). -/
theorem bis_ramsey_half_treeRes_lb {n s t : Nat} (hn : 16 ≤ n) (hs : 2 ≤ s) (ht : 1 ≤ t)
    (hsum : s - 1 + t ≤ n)
    (hreg : 2 ^ (s - 1) * ((s + t) * (Nat.log2 n + 2) + 4) ≤ n - (s - 1) - t) :
    let k := 2 * Nat.log2 n + 4
    ∃ G : UGraph n,
      NoKIndSet (uGraphToSimple G) k ∧
      NoKClique (uGraphToSimple G) k ∧
      (∀ tr : TreeResProof (indSetCNF (uGraphToSimple G) k),
        (t / (s - 1) + 1) ^ (s - 1) ≤ tr.tree.size) ∧
      (∀ tr : TreeResProof (cliqueCNF (uGraphToSimple G) k),
        (t / (s - 1) + 1) ^ (s - 1) ≤ tr.tree.size) := by
  intro k
  obtain ⟨_, G, hnoI, hnoC, hextI, hextC⟩ := exists_ramsey_bis_graph_half hn hs ht hsum hreg
  refine ⟨G, hnoI, hnoC, ?_, ?_⟩
  · intro tr
    exact ((bis_treeRes_indSet_lb (uGraphToSimple G) (by omega) hextI tr).2.2 hs).2
  · intro tr
    exact ((bis_treeRes_clique_lb (uGraphToSimple G) (by omega) hextC tr).2.2 hs).2

/-! ## Section 2: Direct `(s, t)`-Extension `DAGRes` Width LB & Exponential `DAGRes` Size LBs -/

/-- Footprint shrinking of `(ρ, F)` onto a clause `c`: if `ClauseFalsified G ρ F c`, then there
exist `ρ'` and `F'` falsifying `c` with `ρ'.dom.card ≤ clauseWidth c` and
`F'.card ≤ clauseWidth c`. -/
private theorem clauseFalsified_shrink {n k : Nat} {G : SimpleGraphSpec n}
    {ρ : PartialISAssign G k} {F : Finset (Fin n)} {c : Clause (k * n)}
    (hfals : ClauseFalsified G ρ F c) :
    ∃ (ρ' : PartialISAssign G k) (F' : Finset (Fin n)),
      ρ'.dom.card ≤ clauseWidth c ∧
      F'.card ≤ clauseWidth c ∧
      ClauseFalsified G ρ' F' c := by
  classical
  let activeSlot : Fin k → Prop := fun i => ∃ v : Fin n, ⟨indVar n i v, false⟩ ∈ c
  let ρ' : PartialISAssign G k :=
    { assign := fun i => if activeSlot i then ρ.assign i else none
      valid := by
        intro i j u w hi hj hij
        by_cases hai : activeSlot i <;> by_cases haj : activeSlot j
        · simp only [hai, haj, ↓reduceIte] at hi hj
          exact ρ.valid i j u w hi hj hij
        · simp only [haj, ↓reduceIte] at hj; cases hj
        · simp only [hai, ↓reduceIte] at hi; cases hi
        · simp only [hai, ↓reduceIte] at hi; cases hi }
  let F' : Finset (Fin n) :=
    Finset.univ.filter fun u => ∃ i : Fin k, ⟨indVar n i u, true⟩ ∈ c ∧ ρ'.assign i = none
  have hρ'_dom_le : ρ'.dom.card ≤ clauseWidth c := by
    have hsub : ρ'.dom ⊆ (dedupLits c).toFinset.image (fun lt => (decodeIndVar lt.var).1) := by
      intro i hi
      simp only [PartialISAssign.dom, Finset.mem_filter, Finset.mem_univ, true_and] at hi
      have hai : activeSlot i := by
        by_contra hnot
        simp [ρ', hnot] at hi
      obtain ⟨v, hv⟩ := hai
      refine Finset.mem_image.mpr
        ⟨⟨indVar n i v, false⟩, List.mem_toFinset.mpr (mem_dedupLits.mpr hv), ?_⟩
      simp [decodeIndVar_indVar_eq]
    calc ρ'.dom.card
        ≤ ((dedupLits c).toFinset.image (fun lt => (decodeIndVar lt.var).1)).card :=
          Finset.card_le_card hsub
      _ ≤ (dedupLits c).toFinset.card := Finset.card_image_le
      _ = (dedupLits c).length := List.toFinset_card_of_nodup (nodup_dedupLits c)
      _ = clauseWidth c := rfl
  have hF'_card_le : F'.card ≤ clauseWidth c := by
    have hsub : F' ⊆ (dedupLits c).toFinset.image (fun lt => (decodeIndVar lt.var).2) := by
      intro u hu
      simp only [F', Finset.mem_filter, Finset.mem_univ, true_and] at hu
      obtain ⟨i, hi, _⟩ := hu
      refine Finset.mem_image.mpr
        ⟨⟨indVar n i u, true⟩, List.mem_toFinset.mpr (mem_dedupLits.mpr hi), ?_⟩
      simp [decodeIndVar_indVar_eq]
    calc F'.card
        ≤ ((dedupLits c).toFinset.image (fun lt => (decodeIndVar lt.var).2)).card :=
          Finset.card_le_card hsub
      _ ≤ (dedupLits c).toFinset.card := Finset.card_image_le
      _ = (dedupLits c).length := List.toFinset_card_of_nodup (nodup_dedupLits c)
      _ = clauseWidth c := rfl
  have hfals' : ClauseFalsified G ρ' F' c := by
    intro lt hlt
    have horig := hfals lt hlt
    have hdec_eq : indVar n (decodeIndVar lt.var).1 (decodeIndVar lt.var).2 = lt.var := by
      have hn : 0 < n := by
        by_contra h0
        have hn0 : n = 0 := by omega
        subst hn0
        have hv := lt.var
        simp only [Nat.mul_zero] at hv
        exact Fin.elim0 hv
      apply Fin.ext
      dsimp only [indVar, decodeIndVar]
      have hdiv := Nat.div_add_mod lt.var.val n
      linarith
    unfold LitFalsified at horig ⊢
    cases hpol : lt.sign
    · simp only [hpol] at horig ⊢
      have hact : activeSlot (decodeIndVar lt.var).1 := by
        refine ⟨(decodeIndVar lt.var).2, ?_⟩
        have hlt_eq : (⟨indVar n (decodeIndVar lt.var).1 (decodeIndVar lt.var).2, false⟩ :
            Lit (k * n)) = lt := by
          cases lt with
          | mk var sign =>
              dsimp at hpol hdec_eq
              subst hpol
              exact congrArg (fun x => Lit.mk x false) hdec_eq
        rwa [hlt_eq]
      simp [ρ', hact, horig]
    · simp only [hpol] at horig ⊢
      by_cases hact : activeSlot (decodeIndVar lt.var).1
      · cases hval : ρ'.assign (decodeIndVar lt.var).1 with
        | some u =>
            have hρu : ρ.assign (decodeIndVar lt.var).1 = some u := by
              simpa [ρ', hact] using hval
            rcases horig with ⟨u', hu', hne⟩ | ⟨hnone, _⟩
            · rw [hρu] at hu'
              have heq : u = u' := Option.some.inj hu'
              exact Or.inl ⟨u, rfl, heq ▸ hne⟩
            · rw [hρu] at hnone; cases hnone
        | none =>
            refine Or.inr ⟨rfl, Finset.mem_union_right _ ?_⟩
            simp only [F', Finset.mem_filter, Finset.mem_univ, true_and]
            refine ⟨(decodeIndVar lt.var).1, ?_, hval⟩
            have hlt_eq : (⟨indVar n (decodeIndVar lt.var).1 (decodeIndVar lt.var).2, true⟩ :
                Lit (k * n)) = lt := by
              cases lt with
              | mk var sign =>
                  dsimp at hpol hdec_eq
                  subst hpol
                  exact congrArg (fun x => Lit.mk x true) hdec_eq
            rwa [hlt_eq]
      · have hnone' : ρ'.assign (decodeIndVar lt.var).1 = none := by simp [ρ', hact]
        refine Or.inr ⟨hnone', Finset.mem_union_right _ ?_⟩
        simp only [F', Finset.mem_filter, Finset.mem_univ, true_and]
        refine ⟨(decodeIndVar lt.var).1, ?_, hnone'⟩
        have hlt_eq : (⟨indVar n (decodeIndVar lt.var).1 (decodeIndVar lt.var).2, true⟩ :
            Lit (k * n)) = lt := by
          cases lt with
          | mk var sign =>
              dsimp at hpol hdec_eq
              subst hpol
              exact congrArg (fun x => Lit.mk x true) hdec_eq
        rwa [hlt_eq]
  exact ⟨ρ', F', hρ'_dom_le, hF'_card_le, hfals'⟩

/-- A clause `c` is `(s, t)`-adversarially falsifiable if some valid partial independent set `ρ`
(`|dom ρ| < s`) and forbidden vertex set `F` (`|F| ≤ t`) falsify `c`. -/
def GoodWidthClause {n k : Nat} (G : SimpleGraphSpec n) (s t : Nat) (c : Clause (k * n)) : Prop :=
  ∃ (ρ : PartialISAssign G k) (F : Finset (Fin n)),
    ρ.dom.card < s ∧ F.card ≤ t ∧ ClauseFalsified G ρ F c

/-- Back-propagation of `GoodWidthClause` across a valid resolution step when both premises have
width strictly below `s` and at most `t`. -/
private theorem goodWidthClause_resolve_pred {n k s t : Nat} {G : SimpleGraphSpec n}
    {piv : Fin (k * n)} {cL cR c : Clause (k * n)}
    (hwL_s : clauseWidth cL < s) (hwL_t : clauseWidth cL ≤ t)
    (hwR_s : clauseWidth cR < s) (hwR_t : clauseWidth cR ≤ t)
    (hsubL : ∀ lt ∈ cL, lt = ⟨piv, true⟩ ∨ lt ∈ c)
    (hsubR : ∀ lt ∈ cR, lt = ⟨piv, false⟩ ∨ lt ∈ c)
    (hgood : GoodWidthClause G s t c) :
    GoodWidthClause G s t cL ∨ GoodWidthClause G s t cR := by
  obtain ⟨ρ, F, _, _, hfalsC⟩ := hgood
  let p := decodeIndVar piv
  cases hval : ρ.assign p.1 with
  | some u =>
      by_cases huw : u = p.2
      · subst huw
        have hfalsR : ClauseFalsified G ρ F cR := by
          intro lt hlt
          rcases hsubR lt hlt with rfl | hinc
          · unfold LitFalsified; simpa [p] using hval
          · exact hfalsC lt hinc
        obtain ⟨ρ₂, F₂, hdom₂, hF₂, hf₂⟩ := clauseFalsified_shrink hfalsR
        exact Or.inr ⟨ρ₂, F₂, lt_of_le_of_lt hdom₂ hwR_s, le_trans hF₂ hwR_t, hf₂⟩
      · have hfalsL : ClauseFalsified G ρ F cL := by
          intro lt hlt
          rcases hsubL lt hlt with rfl | hinc
          · unfold LitFalsified; exact Or.inl ⟨u, hval, huw⟩
          · exact hfalsC lt hinc
        obtain ⟨ρ₁, F₁, hdom₁, hF₁, hf₁⟩ := clauseFalsified_shrink hfalsL
        exact Or.inl ⟨ρ₁, F₁, lt_of_le_of_lt hdom₁ hwL_s, le_trans hF₁ hwL_t, hf₁⟩
  | none =>
      by_cases hblock : p.2 ∈ closedNbrs G ρ.img ∪ F
      · have hfalsL : ClauseFalsified G ρ F cL := by
          intro lt hlt
          rcases hsubL lt hlt with rfl | hinc
          · unfold LitFalsified; exact Or.inr ⟨hval, hblock⟩
          · exact hfalsC lt hinc
        obtain ⟨ρ₁, F₁, hdom₁, hF₁, hf₁⟩ := clauseFalsified_shrink hfalsL
        exact Or.inl ⟨ρ₁, F₁, lt_of_le_of_lt hdom₁ hwL_s, le_trans hF₁ hwL_t, hf₁⟩
      · have hnotNbr : p.2 ∉ closedNbrs G ρ.img :=
          fun h => hblock (Finset.mem_union_left _ h)
        let ρ' : PartialISAssign G k := extendPartialIS ρ p.1 p.2 hval hnotNbr
        have hfalsR : ClauseFalsified G ρ' F cR := by
          intro lt hlt
          rcases hsubR lt hlt with rfl | hinc
          · unfold LitFalsified; simp [ρ', extendPartialIS, p]
          · have hltC := hfalsC lt hinc
            unfold LitFalsified at hltC ⊢
            cases hpol : lt.sign
            · simp only [hpol] at hltC ⊢
              have hne : (decodeIndVar lt.var).1 ≠ p.1 := by
                intro heq; rw [heq, hval] at hltC; cases hltC
              simp [ρ', extendPartialIS, hne, hltC]
            · simp only [hpol] at hltC ⊢
              by_cases hslot : (decodeIndVar lt.var).1 = p.1
              · rcases hltC with ⟨u, hu, _⟩ | ⟨_, hmem⟩
                · rw [hslot, hval] at hu; cases hu
                · have hne2 : p.2 ≠ (decodeIndVar lt.var).2 :=
                    fun heq => hblock (heq ▸ hmem)
                  exact Or.inl ⟨p.2, by simp [ρ', extendPartialIS, hslot], hne2⟩
              · rcases hltC with ⟨u, hu, hne⟩ | ⟨hnone, hmem⟩
                · exact Or.inl ⟨u, by simp [ρ', extendPartialIS, hslot, hu], hne⟩
                · refine Or.inr ⟨by simp [ρ', extendPartialIS, hslot, hnone], ?_⟩
                  have hcl_sub : closedNbrs G ρ.img ⊆ closedNbrs G ρ'.img :=
                    closedNbrs_mono G (img_subset_extendPartialIS_img ρ p.1 p.2 hval hnotNbr)
                  exact Finset.union_subset_union_left hcl_sub hmem
        obtain ⟨ρ₂, F₂, hdom₂, hF₂, hf₂⟩ := clauseFalsified_shrink hfalsR
        exact Or.inr ⟨ρ₂, F₂, lt_of_le_of_lt hdom₂ hwR_s, le_trans hF₂ hwR_t, hf₂⟩

/-- Inductive invariance along `dagStepsValid`: if `prev` has no `GoodWidthClause` and every clause
in `prev` and `steps` has width `< min s (t + 1)`, then no derived clause in `steps` is
`GoodWidthClause`. -/
private theorem dagSteps_no_goodWidthClause {n k s t : Nat} {G : SimpleGraphSpec n}
    (hext : HasIndSetExtension G s t) :
    ∀ (steps : List (DAGResStep (k * n))) (prev : List (Clause (k * n))),
      dagStepsValid (indSetFuncCNF G k) prev steps = true →
      (∀ c ∈ prev, ¬ GoodWidthClause G s t c ∧ clauseWidth c < s ∧ clauseWidth c ≤ t) →
      (∀ st ∈ steps, clauseWidth st.clause < s ∧ clauseWidth st.clause ≤ t) →
      ∀ st ∈ steps, ¬ GoodWidthClause G s t st.clause := by
  intro steps
  induction steps with
  | nil => intro _ _ _ _ _ hs; cases hs
  | cons st ss ih =>
      intro prev hval hprev hsteps
      simp only [dagStepsValid, Bool.and_eq_true] at hval
      obtain ⟨hst_val, hss_val⟩ := hval
      have hst_not : ¬ GoodWidthClause G s t st.clause := by
        cases st with
        | axiomClause c =>
            simp only [DAGResStep.isValid, decide_eq_true_eq] at hst_val
            rintro ⟨ρ, F, hdom, hF, hfals⟩
            exact not_clauseFalsified_of_mem_indSetFuncCNF hext hdom hF hst_val hfals
        | weaken idx c =>
            simp only [DAGResStep.isValid] at hst_val
            cases hget : prev[idx]? with
            | none => rw [hget] at hst_val; cases hst_val
            | some c₀ =>
                rw [hget] at hst_val
                simp only [List.all_eq_true, decide_eq_true_eq] at hst_val
                have hc₀_mem : c₀ ∈ prev := List.mem_of_getElem? hget
                rintro ⟨ρ, F, hdom, hF, hfals⟩
                exact (hprev c₀ hc₀_mem).1 ⟨ρ, F, hdom, hF, fun lt hlt => hfals lt (hst_val lt hlt)⟩
        | resolve piv iL iR c =>
            simp only [DAGResStep.isValid] at hst_val
            cases hL : prev[iL]? with
            | none => rw [hL] at hst_val; cases hst_val
            | some cL =>
                cases hR : prev[iR]? with
                | none => rw [hL, hR] at hst_val; cases hst_val
                | some cR =>
                    rw [hL, hR] at hst_val
                    simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
                      Bool.or_eq_true] at hst_val
                    obtain ⟨⟨⟨_, _⟩, hsubL⟩, hsubR⟩ := hst_val
                    have hL_info := hprev cL (List.mem_of_getElem? hL)
                    have hR_info := hprev cR (List.mem_of_getElem? hR)
                    intro hgood
                    rcases goodWidthClause_resolve_pred hL_info.2.1 hL_info.2.2
                        hR_info.2.1 hR_info.2.2 hsubL hsubR hgood with hbadL | hbadR
                    · exact hL_info.1 hbadL
                    · exact hR_info.1 hbadR
      have hprev' : ∀ c ∈ prev ++ [st.clause],
          ¬ GoodWidthClause G s t c ∧ clauseWidth c < s ∧ clauseWidth c ≤ t := by
        intro c hc
        rcases List.mem_append.mp hc with hp | hs1
        · exact hprev c hp
        · simp only [List.mem_singleton] at hs1
          subst hs1
          exact ⟨hst_not, hsteps st List.mem_cons_self⟩
      have hss_w : ∀ x ∈ ss, clauseWidth x.clause < s ∧ clauseWidth x.clause ≤ t :=
        fun x hx => hsteps x (List.mem_cons_of_mem st hx)
      have hss_not := ih (prev ++ [st.clause]) hss_val hprev' hss_w
      intro x hx
      rcases List.mem_cons.mp hx with rfl | hxs
      · exact hst_not
      · exact hss_not x hxs

/-- **Theorem 2a — Unconditional `(s, t)`-Extension `DAGRes` Width Lower Bound
(`bis_dagRes_extension_width_lb`):**
for EVERY graph `G` satisfying `HasIndSetExtension G s t` (`1 ≤ s`) and EVERY `k : Nat`, every
`DAGResProof` of `indSetFuncCNF G k`, `indSetCNF G k`, or `cliqueCNF (complGraph G) k` has width
at least `min s (t + 1)`. -/
theorem bis_dagRes_extension_width_lb {n k s t : Nat} (G : SimpleGraphSpec n)
    (hs : 1 ≤ s) (hext : HasIndSetExtension G s t) :
    (∀ π : DAGResProof (indSetFuncCNF G k), min s (t + 1) ≤ π.width) ∧
    (∀ π : DAGResProof (indSetCNF G k), min s (t + 1) ≤ π.width) ∧
    (∀ π : DAGResProof (cliqueCNF (complGraph G) k), min s (t + 1) ≤ π.width) := by
  have hfunc : ∀ π : DAGResProof (indSetFuncCNF G k), min s (t + 1) ≤ π.width := by
    intro π
    by_contra hlt
    have hw_s : π.width < s := by omega
    have hw_t : π.width ≤ t := by omega
    have hall_w : ∀ st ∈ π.steps, clauseWidth st.clause < s ∧ clauseWidth st.clause ≤ t := by
      intro st hst
      have hle := clauseWidth_le_dagStepsWidth hst
      exact ⟨lt_of_le_of_lt hle hw_s, le_trans hle hw_t⟩
    have hno := dagSteps_no_goodWidthClause hext π.steps [] π.valid
      (fun _ h => by cases h) hall_w
    have hlast_not := hno (π.steps.getLast π.nonempty) (List.getLast_mem π.nonempty)
    rw [π.last_nil] at hlast_not
    apply hlast_not
    exact ⟨emptyPartialIS G k, ∅, by simp; omega, by simp, fun _ h => by cases h⟩
  have hind : ∀ π : DAGResProof (indSetCNF G k), min s (t + 1) ≤ π.width := by
    intro π
    have hbd := dagResProof_indSet_to_func_bounds π
    have hlb := hfunc (dagResProof_indSet_to_func π)
    omega
  refine ⟨hfunc, hind, fun π => ?_⟩
  exact hind (dagRes_clique_compl_to_indSet π)

/-- **Theorem 2 — Unconditional `G(n, d/n)` `DAGRes` Width & Exponential Size Lower Bound
(`bis_dagRes_width_and_size_lb`):**
for every `d ≥ 64`, `Δ = 512 * d`, `n ≥ 8192 * Δ`, `k = bisSparseK n d`, and `p = d / n`:
with probability at least `1 / 2` in `G(n, p)` over `UGraph n` (hence unconditionally
`∃ G : UGraph n`), `G` satisfies BOTH `NoKIndSet (uGraphToSimple G) k` and
`NoKClique (uGraphToSimple (uGraphCompl G)) k`, AND:
1. **Linear `DAGRes` width LB:** every `DAGResProof` of `indSetCNF (uGraphToSimple G) k` or
   `cliqueCNF (uGraphToSimple (uGraphCompl G)) k` has width `≥ n / (512 * Δ) + 1`;
2. **Exponential `DAGRes` & `TreeRes` size LB:** every `DAGResProof` and `TreeResProof` of
   `indSetCNF (uGraphToSimple G) k` or `cliqueCNF (uGraphToSimple (uGraphCompl G)) k` has size
   `≥ 2 ^ (n / (134217728 * Δ ^ 2))` (`2 ^ Ω(n / d ^ 2)`). -/
theorem bis_dagRes_width_and_size_lb {n d : Nat} (hd : 64 ≤ d) (hn : 8192 * (512 * d) ≤ n) :
    let Δ := 512 * d
    let k := bisSparseK n d
    let p : ℝ := (d : ℝ) / (n : ℝ)
    let Good : UGraph n → Prop := fun G =>
      NoKIndSet (uGraphToSimple G) k ∧
      NoKClique (uGraphToSimple (uGraphCompl G)) k ∧
      (∀ π : DAGResProof (indSetCNF (uGraphToSimple G) k),
        n / (512 * Δ) + 1 ≤ π.width ∧ 2 ^ (n / (134217728 * Δ ^ 2)) ≤ π.size) ∧
      (∀ π : DAGResProof (cliqueCNF (uGraphToSimple (uGraphCompl G)) k),
        n / (512 * Δ) + 1 ≤ π.width ∧ 2 ^ (n / (134217728 * Δ ^ 2)) ≤ π.size) ∧
      (∀ tr : TreeResProof (indSetCNF (uGraphToSimple G) k),
        2 ^ (n / (134217728 * Δ ^ 2)) ≤ tr.tree.size) ∧
      (∀ tr : TreeResProof (cliqueCNF (uGraphToSimple (uGraphCompl G)) k),
        2 ^ (n / (134217728 * Δ ^ 2)) ≤ tr.tree.size)
    (1 / 2 : ℝ) ≤ erProb n p Good ∧ ∃ G : UGraph n, Good G := by
  intro Δ k p Good
  obtain ⟨hk_lo, hk_hi, hprob_base, _⟩ := exists_sparse_bis_graph_erProb hd hn
  have hΔ : 1 ≤ Δ := by omega
  have hp0 : 0 ≤ p := by positivity
  have hn_posR : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  have hp1 : p ≤ 1 := by
    dsimp only [p]; rw [div_le_one hn_posR]; exact_mod_cast (show d ≤ n by omega)
  have hmin : min (n / (512 * Δ) + 1) (n / 2 + 1) = n / (512 * Δ) + 1 := by
    have hdiv : n / (512 * Δ) ≤ n / 2 := Nat.div_le_div_left (by omega) (by omega)
    omega
  have himp : ∀ G : UGraph n,
      (NoKIndSet (uGraphToSimple G) k ∧
       edgeCount (uGraphToSimple G) ≤ Δ * n ∧
       IsBISSparseGraph (uGraphToSimple G) (n / (512 * Δ)) 1 4 ∧
       HasIndSetExtension (uGraphToSimple G) (n / (512 * Δ) + 1) (n / 2)) →
      Good G := by
    intro G ⟨hnoI, hedge, hsp, hext⟩
    have hnoC : NoKClique (uGraphToSimple (uGraphCompl G)) k := by
      rw [uGraphToSimple_compl, noKClique_iff_noKIndSet_compl, complGraph_complGraph]
      exact hnoI
    have hwid := bis_dagRes_extension_width_lb (k := k) (uGraphToSimple G) (Nat.succ_pos _) hext
    have hexp := bis_indSet_dagRes_exp_lb (uGraphToSimple G) hΔ hn hedge hsp hk_lo hk_hi
    refine ⟨hnoI, hnoC, ?_, ?_, hexp.2.2.2, ?_⟩
    · intro π
      exact ⟨hmin ▸ hwid.2.1 π, hexp.2.1 π⟩
    · intro π
      let hcast : DAGResProof (cliqueCNF (complGraph (uGraphToSimple G)) k) :=
        ⟨π.steps, (congrArg (fun H => cliqueCNF H k) (uGraphToSimple_compl G)) ▸ π.valid,
          π.nonempty, π.last_nil⟩
      have h1 : n / (512 * Δ) + 1 ≤ hcast.width := hmin ▸ hwid.2.2 hcast
      have h2 : 2 ^ (n / (134217728 * Δ ^ 2)) ≤ hcast.size :=
        hexp.2.1 (dagRes_clique_compl_to_indSet hcast)
      exact ⟨h1, h2⟩
    · intro tr
      let hcast : TreeResProof (cliqueCNF (complGraph (uGraphToSimple G)) k) :=
        ⟨tr.tree, (congrArg (fun H => cliqueCNF H k) (uGraphToSimple_compl G)) ▸ tr.valid,
          tr.root_nil⟩
      exact hexp.2.2.2 (treeRes_clique_compl_to_indSet hcast)
  have hprob : (1 / 2 : ℝ) ≤ erProb n p Good :=
    le_trans hprob_base (bernoulliProb_mono hp0 hp1 himp)
  exact ⟨hprob, exists_of_erProb_pos (by linarith)⟩

/-- **BSW Size–Width Bridge on `indSetCNF G k` and `cliqueCNF Gᶜ k`:**
records the general Ben-Sasson–Wigderson size–width tradeoff alongside the width lower bound
`min s (t + 1) ≤ minDAGResWidth (indSetCNF G k)` (noting honestly that because
`cnfWidth (indSetCNF G k) ≤ n`, vanilla BSW alone does not imply exponential size on the
wide-totality encoding, which is precisely why `bis_dagRes_width_and_size_lb` uses the BIS
partial-independent-set bottleneck restriction). -/
theorem bis_bsw_width_bridge {n k s t : Nat} (G : SimpleGraphSpec n)
    (hs : 1 ≤ s) (hext : HasIndSetExtension G s t)
    (hne : Nonempty (DAGResProof (indSetCNF G k))) :
    min s (t + 1) ≤ minDAGResWidth (indSetCNF G k) ∧
    (∀ π : DAGResProof (indSetCNF G k),
      2 ^ ((minDAGResWidth (indSetCNF G k) - cnfWidth (indSetCNF G k)) ^ 2 / (8 * (k * n))) ≤
        π.size) := by
  classical
  refine ⟨?_, (bsw_general_width_size_tradeoff (indSetCNF G k)).2.1⟩
  obtain ⟨π₀⟩ := hne
  have hex : ∃ w : Nat, ∃ π : DAGResProof (indSetCNF G k), π.width = w := ⟨π₀.width, π₀, rfl⟩
  have hdef : minDAGResWidth (indSetCNF G k) = Nat.find hex := by
    dsimp only [minDAGResWidth]; simp only [hex, ↓reduceDIte]
  obtain ⟨πStar, hπStar⟩ := Nat.find_spec hex
  rw [hdef, ← hπStar]
  exact (bis_dagRes_extension_width_lb G hs hext).2.1 πStar

/-! ## Section 3: Theorem 3 — Vertex-Cover Dual Lower Bounds (`bis_vertexCover_dual_lb`) -/

/-- **Theorem 3a — Deterministic Vertex-Cover Dual Width & `TreeRes` Lower Bound:**
for any graph `G` with `HasIndSetExtension G s t` (`1 ≤ s`) and `k ≤ n`:
1. `NoKIndSet G k ↔ ¬ HasVertexCover G (n - k)`;
2. Every `DAGResProof (vertexCoverDualCNF G (n - k))` has width `≥ min s (t + 1)`;
3. Every `TreeResProof (vertexCoverDualCNF G (n - k))` has at least
   `Nat.choose (t + (s - 1)) (s - 1)` leaves. -/
theorem bis_vertexCover_extension_lb {n k s t : Nat} (G : SimpleGraphSpec n)
    (hs : 1 ≤ s) (hk : k ≤ n) (hext : HasIndSetExtension G s t) :
    (NoKIndSet G k ↔ ¬ HasVertexCover G (n - k)) ∧
    (∀ π : DAGResProof (vertexCoverDualCNF G (n - k)), min s (t + 1) ≤ π.width) ∧
    (∀ tr : TreeResProof (vertexCoverDualCNF G (n - k)),
      Nat.choose (t + (s - 1)) (s - 1) ≤ tr.tree.leaves) := by
  refine ⟨not_congr (hasVertexCover_iff_hasIndSet_complement G hk), ?_, ?_⟩
  · intro π
    have hbd := dagResProof_vertexCoverDual_to_indSet_bounds hk π
    have hlb := (bis_dagRes_extension_width_lb (k := k) G hs hext).2.1
      (dagResProof_vertexCoverDual_to_indSet hk π)
    omega
  · intro tr
    have hsub : n - (n - k) = k := by omega
    have hflip_eq : flipCNF (flipCNF (indSetCNF G k)) = indSetCNF G k := flipCNF_flipCNF _
    let trFlip : TreeResProof (flipCNF (vertexCoverDualCNF G (n - k))) := treeResProof_flip tr
    have htrFlip_leaves : trFlip.tree.leaves = tr.tree.leaves :=
      (treeResProof_flip_bounds tr).2.1
    have htr_ind : ∃ trInd : TreeResProof (indSetCNF G k), trInd.tree.leaves = trFlip.tree.leaves := by
      have haux : ∀ (m : Nat) (hm : m = k)
          (t0 : TreeResProof (flipCNF (flipCNF (indSetCNF G m)))),
          ∃ trInd : TreeResProof (indSetCNF G k), trInd.tree.leaves = t0.tree.leaves := by
        intro m hm t0
        subst hm
        rcases t0 with ⟨trRaw, hvalid0, hnil0⟩
        rw [hflip_eq] at hvalid0
        exact ⟨⟨trRaw, hvalid0, hnil0⟩, rfl⟩
      exact haux (n - (n - k)) hsub trFlip
    obtain ⟨trInd, htrInd_leaves⟩ := htr_ind
    have hlb := (bis_treeRes_indSet_choose_lb (k := k) G hs hext).2 trInd
    omega

/-- **Theorem 3 — Unconditional `G(n, d/n)` Vertex-Cover Dual `DAGRes` & `TreeRes` Lower Bound
(`bis_vertexCover_dual_lb`):**
for every `d ≥ 64`, `Δ = 512 * d`, `n ≥ 8192 * Δ`, `k = bisSparseK n d`, and `p = d / n`:
with probability at least `1 / 2` in `G(n, p)` over `UGraph n` (hence unconditionally
`∃ G : UGraph n`), `G` has no `(n - k)`-vertex cover (so both `vertexCoverDualCNF G (n - k)` and
`vertexCoverCNF G (n - k)` are unsatisfiable), AND:
1. Every `DAGResProof (vertexCoverDualCNF (uGraphToSimple G) (n - k))` has width
   `≥ n / (512 * Δ) + 1` and size `≥ 2 ^ (n / (134217728 * Δ ^ 2))`;
2. Every `DAGResProof` and `TreeResProof` of the explicit monotone edge-cover + cardinality
   encoding `vertexCoverCNF (uGraphToSimple G) (n - k)` has size
   `≥ 2 ^ (n / (268435456 * Δ ^ 2))`. -/
theorem bis_vertexCover_dual_lb {n d : Nat} (hd : 64 ≤ d) (hn : 8192 * (512 * d) ≤ n) :
    let Δ := 512 * d
    let k := bisSparseK n d
    let p : ℝ := (d : ℝ) / (n : ℝ)
    let GoodVC : UGraph n → Prop := fun G =>
      ¬ HasVertexCover (uGraphToSimple G) (n - k) ∧
      (∀ π : DAGResProof (vertexCoverDualCNF (uGraphToSimple G) (n - k)),
        n / (512 * Δ) + 1 ≤ π.width ∧ 2 ^ (n / (134217728 * Δ ^ 2)) ≤ π.size) ∧
      (∀ π : DAGResProof (vertexCoverCNF (uGraphToSimple G) (n - k)),
        2 ^ (n / (268435456 * Δ ^ 2)) ≤ π.size) ∧
      (∀ tr : TreeResProof (vertexCoverCNF (uGraphToSimple G) (n - k)),
        2 ^ (n / (268435456 * Δ ^ 2)) ≤ tr.tree.size)
    (1 / 2 : ℝ) ≤ erProb n p GoodVC ∧ ∃ G : UGraph n, GoodVC G := by
  intro Δ k p GoodVC
  obtain ⟨hk_lo, hk_hi, hprob_base, _⟩ := exists_sparse_bis_graph_erProb hd hn
  have hΔ : 1 ≤ Δ := by omega
  have hp0 : 0 ≤ p := by positivity
  have hn_posR : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  have hp1 : p ≤ 1 := by
    dsimp only [p]; rw [div_le_one hn_posR]; exact_mod_cast (show d ≤ n by omega)
  have hmin : min (n / (512 * Δ) + 1) (n / 2 + 1) = n / (512 * Δ) + 1 := by
    have hdiv : n / (512 * Δ) ≤ n / 2 := Nat.div_le_div_left (by omega) (by omega)
    omega
  have himp : ∀ G : UGraph n,
      (NoKIndSet (uGraphToSimple G) k ∧
       edgeCount (uGraphToSimple G) ≤ Δ * n ∧
       IsBISSparseGraph (uGraphToSimple G) (n / (512 * Δ)) 1 4 ∧
       HasIndSetExtension (uGraphToSimple G) (n / (512 * Δ) + 1) (n / 2)) →
      GoodVC G := by
    intro G ⟨hnoI, hedge, hsp, hext⟩
    have hvcExt := bis_vertexCover_extension_lb (uGraphToSimple G) (Nat.succ_pos _) hk_hi hext
    have hexpIS := bis_indSet_dagRes_exp_lb (uGraphToSimple G) hΔ hn hedge hsp hk_lo hk_hi
    have hexpVC := bis_vertexCover_dagRes_exp_lb (uGraphToSimple G) hΔ hn hedge hsp hk_lo hk_hi
    refine ⟨hvcExt.1.mp hnoI, ?_, hexpVC.1, hexpVC.2⟩
    intro π
    exact ⟨hmin ▸ hvcExt.2.1 π, hexpIS.2.2.1 π⟩
  have hprob : (1 / 2 : ℝ) ≤ erProb n p GoodVC :=
    le_trans hprob_base (bernoulliProb_mono hp0 hp1 himp)
  exact ⟨hprob, exists_of_erProb_pos (by linarith)⟩

end PNP.BISResolutionCliqueAndISLowerBounds

