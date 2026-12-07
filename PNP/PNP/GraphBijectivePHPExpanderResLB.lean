/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.OntoAndBijectivePHPCore
import PNP.BSWWidthSizeAndExpanderRes
import PNP.AlgebraicProofSimulations
import PNP.AlekhnovichRazborovExpanderPC

/-!
# Expander Graph Bijective PHP: BSW `2^{Ω(n)}` `DAGRes` Lower Bound & All-Field Algebraic Separation

Formalizes the Ben-Sasson–Wigderson (*J. ACM* 48(2):149–169, 2001, `doi:10.1145/375827.375835`)
resolution width and exponential `DAGRes` size lower bounds for bounded-degree bipartite expander
graph bijective Pigeonhole Principle formulas (`graphBijectivePHPCNF G`), explicit choice-free
construction of two-sided bounded-degree (`Δ ≤ 10`) bipartite `(n / 160000, 2)`-boundary expanders,
and unconditional all-field exponential separations between `DAGRes` and `{NS_F, AlgNS_F, PC_F, PCR_F}`:

1. **Staircase-Spine Local Satisfiability & `ValidRowBlockSystem` Width/Size Engine (`Section 1`):**
   - For any bipartite graph `G : BipartitePHPGraph (n + 1) n` carrying a staircase spine
     `HasStaircaseSpine G` (`G.adj j j = G.adj (j + 1) j = true`), constructs an explicit perfect
     matching `staircaseMatchAssign G iFree` avoiding any chosen pigeon `iFree : Fin (n + 1)`.
   - Packages `graphBijectivePHPCNF G` into `ValidRowBlockSystem G.numEdges (n + 1) n` with
     `blameDeg = 1` whenever `G` is an `(r, cExp)`-boundary expander (`r ≤ n`, `1 ≤ cExp`), proving
     the unique-neighbor 1-hole matching repair `graphBijective_unique_flip_repair`.
   - Applies `bsw_expander_width_lb` and `bsw_general_width_size_tradeoff` to prove
     `w(graphBijectivePHPCNF G ⊢ ⊥) ≥ cExp * (r / 2 + 1)` and exponential `DAGResProof` size
     lower bounds `2 ^ ((cExp * (r / 2 + 1) - max Δ 2) ^ 2 / (8 * (Δ * (n + 1)))) ≤ π.size`.

2. **Permutation Enumeration & Bounded-Degree Two-Sided Expander Construction (`Section 2`):**
   - Formalizes duplicate-free `k`-permutation prefix enumeration `allNodupTuples` (`|·| = n^{\underline{k}}`)
     and position-rearrangement counting `count_bad_perms_single`, showing that for `d = 8`
     permutations on `Fin (n + 1)` (`157464 * s ≤ n + 1`), the fraction of `(n / 160000, 6)`-non-expanding
     `8`-tuples sums strictly below `1`.
   - Extracts computably (`List.find?`, zero `Classical.choice`) `explicitExpanderBipartiteGraph n`
     combining the staircase spine with `8` permutations (bounded two-sided degree `G.MaxDegree 10`,
     `(n / 160000, 2)`-boundary expansion for `320000 ≤ n`).

3. **Unconditional `2^{Ω(n)}` `DAGRes` LB & Constant-Degree All-Field Algebraic Collapse (`Section 3`):**
   - Proves `explicitExpanderGraphPHP_dagRes_exp_lb` (`2 ^ (n / C_res) ≤ π.size`) alongside
     linear-size constant-degree (`≤ 10`) `NS_F`, `AlgNS_F`, `PC_F`, and `PCR_F` refutations across
     every `[Field F]` (`explicitExpanderGraphPHP_ns_pc_collapse`).

4. **All-Field `DAGRes` vs. `{NS_F, AlgNS_F, PC_F, PCR_F}` Separations & Incomparability (`Section 4`):**
   - Proves `dagRes_cannot_p_simulate_algebraic_all_fields` (`DAGRes ≱_p NS_F, AlgNS_F, PC_F, PCR_F`),
     constructs `wideDisjCNF n` (linear `O(n)` `DAGRes` refutation vs. `2^n - 1` multilinearized
     monomial lower bound in `NS_R`, `AlgNS_R`, and `PC_R` over every nontrivial ring `R`), and
     deduces `PIncomparable (nsCNFSystem F) dagResSystem`, `PIncomparable (algNSCNFSystem F) dagResSystem`,
     and `PIncomparable (pcCNFSystem F) dagResSystem` across every `[Field F]`.
-/

set_option maxHeartbeats 1600000

namespace PNP.GraphBijectivePHPExpanderResLB

open PNP.FiniteSearch
open PNP.PigeonholeTreeResolution hiding Word
open PNP.DAGResolutionWidthSize
open PNP.BoundedDepthFregeAndInterpolation (CNFProofSystem dagResSystem)
open PNP.BussFregePHP (PSimulates cnfSize cnfSize_le)
open PNP.ExtendedFregeTFNPWitnessing (F2Matrix)
open PNP.AC02FregeWRPBarrier (rowSupport)
open PNP.ABSRWGenerator
open PNP.BSWWidthSizeAndExpanderRes
open PNP.AlgebraicProofCore (polySize polySize_add_le polySize_mul_le polySize_C_le polySize_X_le
  litPoly clausePoly boolAssign AlgNSRefutation PCProof PCStep pcLines
  pcCNFSystem pcrCNFSystem algNSCNFSystem pc_p_simulates_algNS)
open PNP.AlgebraicProofSimulations (ns_to_algNS ns_to_algNS_size_le
  pcr_p_simulates_pc pcr_p_simulates_algNS sparseToMvPoly eval₂Hom_sparseToMvPoly
  polySize_sparseToMvPoly_le)
open PNP.AlekhnovichRazborovExpanderPC (PIncomparable not_pSimulates_of_poly_and_exp)
open PNP.IdealProofSystem (NSProof nsCNFSystem cnfToPolySystem
  sparsePolyToCircuit_spec evalHom_clauseToCircuit)
open PNP.OntoAndBijectivePHPCore

/-! ## Section 1: Staircase Spine, Matching Repair, & `ValidRowBlockSystem` Width/Size Engine -/

/-- Incidence matrix `Fin L → Fin R → Bool` associated with `G : BipartitePHPGraph L R`. -/
def bipartiteGraphMat {L R : Nat} (G : BipartitePHPGraph L R) : F2Matrix L R :=
  fun i j => G.adj i j

/-- Staircase matching spine: every hole `j : Fin n` is adjacent to both pigeon `j` and pigeon `j + 1`. -/
def HasStaircaseSpine {n : Nat} (G : BipartitePHPGraph (n + 1) n) : Prop :=
  ∀ j : Fin n,
    G.adj ⟨j.val, Nat.lt_trans j.isLt (Nat.lt_succ_self n)⟩ j = true ∧
    G.adj ⟨j.val + 1, Nat.succ_lt_succ j.isLt⟩ j = true

/-- Explicit matching assignment in `G : BipartitePHPGraph (n + 1) n` matching all `n` holes
onto `Fin (n + 1) \ {iFree}` along the staircase spine. -/
def staircaseMatchAssign {n : Nat} (G : BipartitePHPGraph (n + 1) n)
    (iFree : Fin (n + 1)) : Assignment G.numEdges :=
  fun e =>
    let i := G.src e
    let j := G.dst e
    (decide (j.val < iFree.val) && decide (i.val = j.val)) ||
    (decide (iFree.val ≤ j.val) && decide (i.val = j.val + 1))

private theorem list_filter_eq_singleton_of_nodup_unique {α : Type} [DecidableEq α]
    {xs : List α} (hnd : xs.Nodup) (p : α → Bool) {x₀ : α}
    (hx₀ : x₀ ∈ xs) (hp₀ : p x₀ = true)
    (huniq : ∀ y ∈ xs, p y = true → y = x₀) :
    xs.filter p = [x₀] := by
  have hmem : ∀ y, y ∈ xs.filter p ↔ y = x₀ := fun y => by
    constructor
    · intro hy
      obtain ⟨hyx, hyp⟩ := List.mem_filter.mp hy
      exact huniq y hyx hyp
    · rintro rfl
      exact List.mem_filter.mpr ⟨hx₀, hp₀⟩
  have hfnd : (xs.filter p).Nodup := hnd.filter p
  cases hf : xs.filter p with
  | nil =>
      have hcontra := (hmem x₀).mpr rfl
      rw [hf] at hcontra
      cases hcontra
  | cons a rest =>
      have ha : a = x₀ := (hmem a).mp (by rw [hf]; exact List.mem_cons_self)
      subst ha
      have hrest : rest = [] := by
        cases rest with
        | nil => rfl
        | cons b bs =>
            rw [hf] at hfnd
            obtain ⟨han, _⟩ := List.nodup_cons.mp hfnd
            have hb : b = a := (hmem b).mp (by rw [hf]; exact List.mem_cons_of_mem _ List.mem_cons_self)
            subst hb
            exact False.elim (han List.mem_cons_self)
      rw [hrest]

private theorem list_filter_eq_nil_of_all_false {α : Type} {xs : List α} {p : α → Bool}
    (hall : ∀ x ∈ xs, p x = false) : xs.filter p = [] := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
      rw [List.filter_cons, hall x List.mem_cons_self]
      exact ih fun y hy => hall y (List.mem_cons_of_mem _ hy)

private theorem staircaseMatchAssign_target_eq {n : Nat} {G : BipartitePHPGraph (n + 1) n}
    (iFree : Fin (n + 1)) (e : Fin G.numEdges) :
    staircaseMatchAssign G iFree e = true ↔
      G.src e = if (G.dst e).val < iFree.val then
          ⟨(G.dst e).val, Nat.lt_trans (G.dst e).isLt (Nat.lt_succ_self n)⟩
        else ⟨(G.dst e).val + 1, Nat.succ_lt_succ (G.dst e).isLt⟩ := by
  dsimp only [staircaseMatchAssign]
  by_cases hlt : (G.dst e).val < iFree.val
  · have hle : ¬ iFree.val ≤ (G.dst e).val := by omega
    simp only [hlt, hle, decide_true, decide_false, Bool.true_and, Bool.false_and,
      Bool.or_false, decide_eq_true_eq, ↓reduceIte]
    exact ⟨fun h => Fin.ext h, fun h => congrArg Fin.val h⟩
  · have hle : iFree.val ≤ (G.dst e).val := by omega
    simp only [hlt, hle, decide_false, decide_true, Bool.false_and, Bool.true_and,
      Bool.false_or, decide_eq_true_eq, ↓reduceIte]
    exact ⟨fun h => Fin.ext h, fun h => congrArg Fin.val h⟩

/-- Under `HasStaircaseSpine G`, every hole `j : Fin n` has exact true-edge count `1` in
`staircaseMatchAssign G iFree`. -/
theorem staircaseMatchAssign_hole_count {n : Nat} {G : BipartitePHPGraph (n + 1) n}
    (hspine : HasStaircaseSpine G) (iFree : Fin (n + 1)) (j : Fin n) :
    ((G.holeEdges j).filter (staircaseMatchAssign G iFree)).length = 1 := by
  let tgt : Fin (n + 1) :=
    if j.val < iFree.val then ⟨j.val, Nat.lt_trans j.isLt (Nat.lt_succ_self n)⟩
    else ⟨j.val + 1, Nat.succ_lt_succ j.isLt⟩
  have hadj : G.adj tgt j = true := by
    by_cases hlt : j.val < iFree.val
    · simpa only [tgt, hlt, ↓reduceIte] using (hspine j).1
    · simpa only [tgt, hlt, ↓reduceIte] using (hspine j).2
  obtain ⟨e₀, he₀_eq⟩ := G.exists_edgeOf_of_adj hadj
  obtain ⟨hsrc₀, hdst₀⟩ := (G.edgeOf_some_iff tgt j e₀).mp he₀_eq
  have he₀_mem : e₀ ∈ G.holeEdges j := (G.mem_holeEdges_iff j e₀).mpr hdst₀
  have hp₀ : staircaseMatchAssign G iFree e₀ = true := by
    rw [staircaseMatchAssign_target_eq]
    simpa only [hdst₀, tgt] using hsrc₀
  have huniq : ∀ e ∈ G.holeEdges j, staircaseMatchAssign G iFree e = true → e = e₀ := by
    intro e he hst
    have hdst : G.dst e = j := (G.mem_holeEdges_iff j e).mp he
    have hsrc : G.src e = tgt := by
      rw [staircaseMatchAssign_target_eq] at hst
      simpa only [hdst, tgt] using hst
    exact G.src_dst_inj (hsrc.trans hsrc₀.symm) (hdst.trans hdst₀.symm)
  rw [list_filter_eq_singleton_of_nodup_unique (G.holeEdges_nodup j) _ he₀_mem hp₀ huniq]
  rfl

/-- Under `HasStaircaseSpine G`, every pigeon `i : Fin (n + 1)` has at most one true incident edge in
`staircaseMatchAssign G iFree`, and every pigeon `i ≠ iFree` has exact count `1`. -/
theorem staircaseMatchAssign_pigeon_count {n : Nat} {G : BipartitePHPGraph (n + 1) n}
    (hspine : HasStaircaseSpine G) (iFree i : Fin (n + 1)) :
    ((G.pigeonEdges i).filter (staircaseMatchAssign G iFree)).length ≤ 1 ∧
    (i ≠ iFree → 1 ≤ ((G.pigeonEdges i).filter (staircaseMatchAssign G iFree)).length) := by
  have hle : ∀ e₁ ∈ G.pigeonEdges i, ∀ e₂ ∈ G.pigeonEdges i,
      staircaseMatchAssign G iFree e₁ = true → staircaseMatchAssign G iFree e₂ = true → e₁ = e₂ := by
    intro e₁ he₁ e₂ he₂ hs₁ hs₂
    have hsrc₁ : G.src e₁ = i := (G.mem_pigeonEdges_iff i e₁).mp he₁
    have hsrc₂ : G.src e₂ = i := (G.mem_pigeonEdges_iff i e₂).mp he₂
    rw [staircaseMatchAssign_target_eq] at hs₁ hs₂
    have hdst_eq : G.dst e₁ = G.dst e₂ := by
      apply Fin.ext
      by_cases h1 : (G.dst e₁).val < iFree.val <;> by_cases h2 : (G.dst e₂).val < iFree.val
      · simp only [h1, h2, ↓reduceIte] at hs₁ hs₂
        have v1 := congrArg Fin.val hs₁; have v2 := congrArg Fin.val hs₂
        dsimp only at v1 v2; rw [hsrc₁] at v1; rw [hsrc₂] at v2; omega
      · simp only [h1, h2, ↓reduceIte] at hs₁ hs₂
        have v1 := congrArg Fin.val hs₁; have v2 := congrArg Fin.val hs₂
        dsimp only at v1 v2; rw [hsrc₁] at v1; rw [hsrc₂] at v2; omega
      · simp only [h1, h2, ↓reduceIte] at hs₁ hs₂
        have v1 := congrArg Fin.val hs₁; have v2 := congrArg Fin.val hs₂
        dsimp only at v1 v2; rw [hsrc₁] at v1; rw [hsrc₂] at v2; omega
      · simp only [h1, h2, ↓reduceIte] at hs₁ hs₂
        have v1 := congrArg Fin.val hs₁; have v2 := congrArg Fin.val hs₂
        dsimp only at v1 v2; rw [hsrc₁] at v1; rw [hsrc₂] at v2; omega
    exact G.src_dst_inj (hsrc₁.trans hsrc₂.symm) hdst_eq
  refine ⟨?_, ?_⟩
  · cases hf : (G.pigeonEdges i).filter (staircaseMatchAssign G iFree) with
    | nil => simp
    | cons e₁ rest =>
        have hnd : ((G.pigeonEdges i).filter (staircaseMatchAssign G iFree)).Nodup :=
          (G.pigeonEdges_nodup i).filter _
        cases rest with
        | nil => simp
        | cons e₂ bs =>
            rw [hf] at hnd
            have h1 := List.mem_filter.mp (by rw [hf]; exact List.mem_cons_self)
            have h2 := List.mem_filter.mp (by rw [hf]; exact List.mem_cons_of_mem _ List.mem_cons_self)
            have heq := hle e₁ h1.1 e₂ h2.1 h1.2 h2.2
            subst heq
            exact False.elim ((List.nodup_cons.mp hnd).1 List.mem_cons_self)
  · intro hne
    have hlt_or_gt : i.val < iFree.val ∨ iFree.val < i.val := by
      have : i.val ≠ iFree.val := fun h => hne (Fin.ext h)
      omega
    rcases hlt_or_gt with hlt | hgt
    · let j : Fin n := ⟨i.val, by omega⟩
      have hadj : G.adj i j = true := by
        simpa [j] using (hspine j).1
      obtain ⟨e₀, he₀⟩ := G.exists_edgeOf_of_adj hadj
      obtain ⟨hsrc₀, hdst₀⟩ := (G.edgeOf_some_iff i j e₀).mp he₀
      have he₀_mem : e₀ ∈ G.pigeonEdges i := (G.mem_pigeonEdges_iff i e₀).mpr hsrc₀
      have hst : staircaseMatchAssign G iFree e₀ = true := by
        rw [staircaseMatchAssign_target_eq, hdst₀, hsrc₀]
        simp only [j, hlt, ↓reduceIte]
      exact List.length_pos_of_mem (List.mem_filter.mpr ⟨he₀_mem, hst⟩)
    · let j : Fin n := ⟨i.val - 1, by have := i.isLt; omega⟩
      have hadj : G.adj i j = true := by
        have hi_eq : (⟨j.val + 1, Nat.succ_lt_succ j.isLt⟩ : Fin (n + 1)) = i := by
          apply Fin.ext; dsimp [j]; omega
        simpa [hi_eq] using (hspine j).2
      obtain ⟨e₀, he₀⟩ := G.exists_edgeOf_of_adj hadj
      obtain ⟨hsrc₀, hdst₀⟩ := (G.edgeOf_some_iff i j e₀).mp he₀
      have he₀_mem : e₀ ∈ G.pigeonEdges i := (G.mem_pigeonEdges_iff i e₀).mpr hsrc₀
      have hst : staircaseMatchAssign G iFree e₀ = true := by
        rw [staircaseMatchAssign_target_eq, hdst₀, hsrc₀]
        have hnlt : ¬ j.val < iFree.val := by dsimp [j]; omega
        simp only [hnlt, ↓reduceIte]
        apply Fin.ext; dsimp [j]; omega
      exact List.length_pos_of_mem (List.mem_filter.mpr ⟨he₀_mem, hst⟩)

/-- Valid `n`-hole partial-matching state for `graphBijectivePHPCNF G`: every hole `j : Fin n` has
exact true-edge count `1`, and every pigeon `i : Fin (n + 1)` has true-edge count at most `1`. -/
def GraphBijectiveValid {n : Nat} (G : BipartitePHPGraph (n + 1) n)
    (a : Assignment G.numEdges) : Prop :=
  (∀ j : Fin n, ((G.holeEdges j).filter a).length = 1) ∧
  (∀ i : Fin (n + 1), ((G.pigeonEdges i).filter a).length ≤ 1)

/-- Pigeon `i : Fin (n + 1)` is matched under `a` when at least one incident edge is set to `true`. -/
def GraphPigeonMatched {n : Nat} (G : BipartitePHPGraph (n + 1) n)
    (i : Fin (n + 1)) (a : Assignment G.numEdges) : Prop :=
  1 ≤ ((G.pigeonEdges i).filter a).length

private theorem pairwiseNegClauses_eval_of_filter_le_one {m : Nat} (a : Assignment m)
    {xs : List (Fin m)} (hnd : xs.Nodup) (hle : (xs.filter a).length ≤ 1) :
    (pairwiseNegClauses xs).eval a = true := by
  induction xs with
  | nil => rfl
  | cons u us ih =>
      obtain ⟨hu_nin, hus_nd⟩ := List.nodup_cons.mp hnd
      have hle_us : (us.filter a).length ≤ 1 := by
        rw [List.filter_cons] at hle
        cases hau : a u <;> simp only [hau, Bool.false_eq_true, ↓reduceIte] at hle
        · exact hle
        · rw [List.length_cons] at hle; omega
      rw [pairwiseNegClauses]
      unfold CNF.eval
      rw [List.all_append, Bool.and_eq_true]
      refine ⟨?_, ih hus_nd hle_us⟩
      change CNF.eval (us.map fun v => [⟨u, false⟩, ⟨v, false⟩]) a = true
      rw [CNF.eval_eq_true_iff]
      intro c hc
      obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hc
      dsimp only [Clause.eval, Lit.eval]
      simp only [List.any_cons, List.any_nil, Bool.or_false, Bool.or_eq_true]
      by_cases hau : a u = true
      · right
        cases hav : a v with
        | false => rfl
        | true =>
            exfalso
            simp only [List.filter_cons, hau, ↓reduceIte, List.length_cons] at hle
            have hvis : v ∈ us.filter a := List.mem_filter.mpr ⟨hv, hav⟩
            have hlen_pos : 1 ≤ (us.filter a).length := List.length_pos_of_mem hvis
            omega
      · left; simp [hau]

private theorem exists_missing_fin_of_nodup_le {n r : Nat} (hr : r ≤ n)
    (I : List (Fin (n + 1))) (_hnd : I.Nodup) (hlen : I.length ≤ r) :
    ∃ iFree : Fin (n + 1), iFree ∉ I := by
  by_contra hall
  push Not at hall
  have hsub : ∀ i ∈ List.finRange (n + 1), i ∈ I := fun i _ => hall i
  have hcard := nodup_length_le_of_subset (List.finRange (n + 1)) I (List.nodup_finRange (n + 1)) hsub
  rw [List.length_finRange] at hcard
  omega

/-- **Sub-Critical Local Satisfiability (`graphBijective_local_sat`):**
when `HasStaircaseSpine G` and `r ≤ n`, every subset `I` of at most `r` pigeons extends to a valid
`n`-hole matching `a` (`GraphBijectiveValid G a`) matching every pigeon in `I`. -/
theorem graphBijective_local_sat {n r : Nat} (G : BipartitePHPGraph (n + 1) n)
    (hspine : HasStaircaseSpine G) (hr : r ≤ n)
    (I : List (Fin (n + 1))) (hnd : I.Nodup) (hlen : I.length ≤ r) :
    ∃ a : Assignment G.numEdges,
      GraphBijectiveValid G a ∧ ∀ i ∈ I, GraphPigeonMatched G i a := by
  obtain ⟨iFree, hiFree⟩ := exists_missing_fin_of_nodup_le hr I hnd hlen
  refine ⟨staircaseMatchAssign G iFree, ⟨staircaseMatchAssign_hole_count hspine iFree, ?_⟩, ?_⟩
  · intro i; exact (staircaseMatchAssign_pigeon_count hspine iFree i).1
  · intro i hi
    have hne : i ≠ iFree := fun h => hiFree (h ▸ hi)
    exact (staircaseMatchAssign_pigeon_count hspine iFree i).2 hne

private theorem mem_filter_singleton_extract {α : Type} {xs : List α} {p : α → Bool}
    (hlen : (xs.filter p).length = 1) :
    ∃ x ∈ xs, p x = true ∧ ∀ y ∈ xs, p y = true → y = x := by
  cases hf : xs.filter p with
  | nil => rw [hf] at hlen; cases hlen
  | cons x rest =>
      rw [hf, List.length_cons] at hlen
      have hr : rest = [] := List.length_eq_zero_iff.mp (Nat.succ.inj hlen)
      subst hr
      have hx := List.mem_filter.mp (by rw [hf]; exact List.mem_cons_self)
      refine ⟨x, hx.1, hx.2, fun y hy hpy => ?_⟩
      have hyf : y ∈ xs.filter p := List.mem_filter.mpr ⟨hy, hpy⟩
      rw [hf, List.mem_singleton] at hyf
      exact hyf

private theorem filter_length_swap_one {α : Type} [DecidableEq α] (xs : List α)
    (hnd : xs.Nodup) (a a' : α → Bool) (eOn eOff : α)
    (hne : eOn ≠ eOff)
    (hOn : eOn ∈ xs) (hOff : eOff ∈ xs)
    (hOn_a : a eOn = false) (hOff_a : a eOff = true)
    (ha' : ∀ e, a' e = if e = eOn then true else if e = eOff then false else a e) :
    (xs.filter a').length = (xs.filter a).length := by
  have hswap : ∀ ys : List α, ys.Nodup →
      (∀ e ∈ ys, a' e = if e = eOn then true else if e = eOff then false else a e) →
      (ys.filter a').length + (if eOff ∈ ys ∧ a eOff = true then 1 else 0) =
      (ys.filter a).length + (if eOn ∈ ys ∧ a eOn = false then 1 else 0) := by
    intro ys hnd_y hspec
    induction ys with
    | nil => simp
    | cons y ys ih =>
        obtain ⟨hy_nin, hys_nd⟩ := List.nodup_cons.mp hnd_y
        have ih' := ih hys_nd (fun e he => hspec e (List.mem_cons_of_mem _ he))
        have hy_eq := hspec y List.mem_cons_self
        rw [List.filter_cons, List.filter_cons]
        by_cases hye1 : y = eOn
        · subst hye1
          have ha'_y : a' y = true := by simp only [hy_eq, ↓reduceIte]
          have hmem2 : (eOff ∈ y :: ys) ↔ (eOff ∈ ys) := by simp [List.mem_cons, Ne.symm hne]
          simp only [ha'_y, hOn_a, List.mem_cons_self, true_and, hmem2, hy_nin, false_and,
            Bool.false_eq_true, ↓reduceIte, List.length_cons] at ih' ⊢
          omega
        · by_cases hye2 : y = eOff
          · subst hye2
            have ha'_y : a' y = false := by simp only [hy_eq, hye1, ↓reduceIte]
            have hmem1 : (eOn ∈ y :: ys) ↔ (eOn ∈ ys) := by simp [List.mem_cons, Ne.symm hye1]
            simp only [ha'_y, hOff_a, List.mem_cons_self, true_and, hmem1, hy_nin, false_and,
              Bool.false_eq_true, ↓reduceIte, List.length_cons] at ih' ⊢
            omega
          · have hstay : a' y = a y := by simp only [hy_eq, hye1, hye2, ↓reduceIte]
            have hmem1 : (eOn ∈ y :: ys) ↔ (eOn ∈ ys) := by
              simp [List.mem_cons, Ne.symm hye1]
            have hmem2 : (eOff ∈ y :: ys) ↔ (eOff ∈ ys) := by
              simp [List.mem_cons, Ne.symm hye2]
            rw [hstay]
            cases hay : a y <;>
              simp only [hmem1, hmem2, Bool.false_eq_true, ↓reduceIte, List.length_cons] at ih' ⊢ <;>
              omega
  have hmain := hswap xs hnd fun e _ => ha' e
  simp only [hOn, hOff, hOn_a, hOff_a, and_self, ↓reduceIte] at hmain
  omega

private theorem filter_congr_eq_of {α : Type} (xs : List α) {p q : α → Bool}
    (h : ∀ x ∈ xs, p x = q x) : xs.filter p = xs.filter q := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
      rw [List.filter_cons, List.filter_cons, h x List.mem_cons_self,
        ih fun y hy => h y (List.mem_cons_of_mem _ hy)]

/-- **Unique-Neighbor 1-Hole Edge-Swap Repair (`graphBijective_unique_flip_repair`):**
given `I` (`|I| ≤ r`), unique neighbor `j ∈ uniqueNeighbors G.mat I` (`i₀ ∈ I`), valid `n`-hole
matching `a` covering `I \ {i₀}`, flipping at most two edges incident to hole `j` repairs `i₀`
while keeping `GraphBijectiveValid` and preserving every other pigeon in `I`. -/
theorem graphBijective_unique_flip_repair {n : Nat} (G : BipartitePHPGraph (n + 1) n)
    (I : List (Fin (n + 1))) (j : Fin n) (i₀ : Fin (n + 1)) (_hi₀ : i₀ ∈ I)
    (hAdj0 : bipartiteGraphMat G i₀ j = true)
    (huniq : ∀ i ∈ I, i ≠ i₀ → bipartiteGraphMat G i j = false)
    (a : Assignment G.numEdges) (hval : GraphBijectiveValid G a)
    (ha_other : ∀ i ∈ I, i ≠ i₀ → GraphPigeonMatched G i a) :
    ∃ a' : Assignment G.numEdges,
      GraphBijectiveValid G a' ∧
      (∀ i ∈ I, GraphPigeonMatched G i a') ∧
      ∀ e : Fin G.numEdges, a e ≠ a' e → j ∈ ([G.dst e] : List (Fin n)) := by
  by_cases hi₀_sat : GraphPigeonMatched G i₀ a
  · refine ⟨a, hval, fun i hi => ?_, fun e hne => False.elim (hne rfl)⟩
    by_cases heq : i = i₀
    · exact heq ▸ hi₀_sat
    · exact ha_other i hi heq
  · obtain ⟨e₀, he₀_eq⟩ := G.exists_edgeOf_of_adj hAdj0
    obtain ⟨hsrc₀, hdst₀⟩ := (G.edgeOf_some_iff i₀ j e₀).mp he₀_eq
    have he₀_p : e₀ ∈ G.pigeonEdges i₀ := (G.mem_pigeonEdges_iff i₀ e₀).mpr hsrc₀
    have he₀_h : e₀ ∈ G.holeEdges j := (G.mem_holeEdges_iff j e₀).mpr hdst₀
    have he₀_f : a e₀ = false := by
      cases hae : a e₀ with
      | false => rfl
      | true =>
          exfalso
          exact hi₀_sat (List.length_pos_of_mem (List.mem_filter.mpr ⟨he₀_p, hae⟩))
    obtain ⟨eOld, heOld_h, heOld_t, _⟩ := mem_filter_singleton_extract (hval.1 j)
    have hdstOld : G.dst eOld = j := (G.mem_holeEdges_iff j eOld).mp heOld_h
    let iOld := G.src eOld
    have heOld_ne : e₀ ≠ eOld := by
      intro h; subst h; rw [he₀_f] at heOld_t; cases heOld_t
    have hiOld_ne : iOld ≠ i₀ := by
      intro heq
      have heOld_p : eOld ∈ G.pigeonEdges i₀ := (G.mem_pigeonEdges_iff i₀ eOld).mpr heq
      exact hi₀_sat (List.length_pos_of_mem (List.mem_filter.mpr ⟨heOld_p, heOld_t⟩))
    have hiOld_nin : iOld ∉ I := by
      intro hmem
      have hfalse := huniq iOld hmem hiOld_ne
      have htrue : bipartiteGraphMat G iOld j = true := by
        dsimp only [bipartiteGraphMat, iOld]
        simpa [hdstOld] using G.adj_src_dst eOld
      rw [hfalse] at htrue; cases htrue
    let a' : Assignment G.numEdges :=
      fun e => if e = e₀ then true else if e = eOld then false else a e
    have hvalid' : GraphBijectiveValid G a' := by
      refine ⟨?_, ?_⟩
      · intro j'
        by_cases hj' : j' = j
        · rw [hj']
          rw [filter_length_swap_one (G.holeEdges j) (G.holeEdges_nodup j) a a' e₀ eOld
            heOld_ne he₀_h heOld_h he₀_f heOld_t (fun _ => rfl)]
          exact hval.1 j
        · have hcongr : (G.holeEdges j').filter a' = (G.holeEdges j').filter a := by
            refine filter_congr_eq_of _ fun e he => ?_
            have hde : G.dst e = j' := (G.mem_holeEdges_iff j' e).mp he
            have h1 : e ≠ e₀ := fun h => hj' (by rw [← hde, h, hdst₀])
            have h2 : e ≠ eOld := fun h => hj' (by rw [← hde, h, hdstOld])
            simp only [a', h1, h2, ↓reduceIte]
          rw [hcongr]; exact hval.1 j'
      · intro i
        by_cases hi₀_eq : i = i₀
        · subst hi₀_eq
          have hall : ∀ e ∈ G.pigeonEdges i, a e = false := fun e he => by
            cases hae : a e with
            | false => rfl
            | true =>
                exfalso
                exact hi₀_sat (List.length_pos_of_mem (List.mem_filter.mpr ⟨he, hae⟩))
          have hf' : ∀ e ∈ G.pigeonEdges i, a' e = decide (e = e₀) := fun e he => by
            by_cases h1 : e = e₀
            · subst h1; simp [a']
            · have h2 : e ≠ eOld := fun h => hiOld_ne (by
                have := (G.mem_pigeonEdges_iff i e).mp he
                dsimp only [iOld]; rw [← h, this])
              simp only [a', h1, h2, ↓reduceIte]
              exact hall e he
          rw [filter_congr_eq_of (G.pigeonEdges i) hf']
          rw [list_filter_eq_singleton_of_nodup_unique (G.pigeonEdges_nodup i) _ he₀_p
            (decide_eq_true rfl) (fun _ _ hy => of_decide_eq_true hy)]
          exact le_refl 1
        · by_cases hiOld_eq : i = iOld
          · have hcongr : ((G.pigeonEdges i).filter a').length ≤ ((G.pigeonEdges i).filter a).length := by
              have hsub : ∀ e ∈ (G.pigeonEdges i).filter a', e ∈ (G.pigeonEdges i).filter a := by
                intro e he
                obtain ⟨hep, hap⟩ := List.mem_filter.mp he
                have h1 : e ≠ e₀ := fun h => hi₀_eq (by
                  have := (G.mem_pigeonEdges_iff i e).mp hep
                  rw [← this, h, hsrc₀])
                by_cases h2 : e = eOld
                · have hne_old0 : eOld ≠ e₀ := Ne.symm heOld_ne
                  simp only [a', h2, hne_old0, ↓reduceIte] at hap
                  cases hap
                · simp only [a', h1, h2, ↓reduceIte] at hap
                  exact List.mem_filter.mpr ⟨hep, hap⟩
              exact nodup_length_le_of_subset _ _ ((G.pigeonEdges_nodup i).filter a') hsub
            exact le_trans hcongr (hval.2 i)
          · have hcongr : (G.pigeonEdges i).filter a' = (G.pigeonEdges i).filter a := by
              refine filter_congr_eq_of _ fun e he => ?_
              have hse : G.src e = i := (G.mem_pigeonEdges_iff i e).mp he
              have h1 : e ≠ e₀ := fun h => hi₀_eq (by rw [← hse, h, hsrc₀])
              have h2 : e ≠ eOld := fun h => hiOld_eq (by rw [← hse, h])
              simp only [a', h1, h2, ↓reduceIte]
            rw [hcongr]; exact hval.2 i
    refine ⟨a', hvalid', fun i hi => ?_, fun e hne => ?_⟩
    · by_cases heq : i = i₀
      · subst heq
        exact List.length_pos_of_mem (List.mem_filter.mpr ⟨he₀_p, by simp [a']⟩)
      · have hne_old : i ≠ iOld := fun h => hiOld_nin (h ▸ hi)
        have hcongr : (G.pigeonEdges i).filter a' = (G.pigeonEdges i).filter a := by
          refine filter_congr_eq_of _ fun e he => ?_
          have hse : G.src e = i := (G.mem_pigeonEdges_iff i e).mp he
          have h1 : e ≠ e₀ := fun h => heq (by rw [← hse, h, hsrc₀])
          have h2 : e ≠ eOld := fun h => hne_old (by rw [← hse, h])
          simp only [a', h1, h2, ↓reduceIte]
        dsimp only [GraphPigeonMatched]
        rw [hcongr]
        exact ha_other i hi heq
    · by_cases h1 : e = e₀
      · subst h1; exact List.mem_singleton.mpr hdst₀.symm
      · by_cases h2 : e = eOld
        · subst h2; exact List.mem_singleton.mpr hdstOld.symm
        · exfalso; apply hne; simp only [a', h1, h2, ↓reduceIte]

/-- Construct the `ValidRowBlockSystem` witnessing Ben-Sasson–Wigderson resolution width
lower bounds for any staircase-spined bipartite boundary-expander `graphBijectivePHPCNF G`. -/
def graphBijectivePHP_validRowBlockSystem {n r cExp : Nat}
    (G : BipartitePHPGraph (n + 1) n) (hspine : HasStaircaseSpine G)
    (hr : r ≤ n) (hexp : IsBoundaryExpander (bipartiteGraphMat G) r cExp) :
    ValidRowBlockSystem G.numEdges (n + 1) n (graphBijectivePHPCNF G) where
  Valid := GraphBijectiveValid G
  RowSat := fun i a => GraphPigeonMatched G i a
  mat := bipartiteGraphMat G
  r := r
  cExp := cExp
  blameDeg := 1
  blameCols := fun e => [G.dst e]
  blameDeg_le := fun _ => Nat.le_refl 1
  boundary_exp := hexp
  axiom_covered := fun cl hcl => by
    dsimp only [graphBijectivePHPCNF] at hcl
    rcases List.mem_append.mp hcl with hleft | honto
    · rcases List.mem_append.mp hleft with htot_inj | hfunc
      · rcases List.mem_append.mp htot_inj with htot | hinj
        · right
          dsimp only [graphTotalityClauses] at htot
          obtain ⟨i, _, rfl⟩ := List.mem_map.mp htot
          refine ⟨i, fun a _ ha => ?_⟩
          have hmat : GraphPigeonMatched G i a := ha i List.mem_cons_self
          dsimp only [GraphPigeonMatched] at hmat
          cases hf : (G.pigeonEdges i).filter a with
          | nil => rw [hf, List.length_nil] at hmat; omega
          | cons e _ =>
              have he_mem := List.mem_filter.mp (by rw [hf]; exact List.mem_cons_self)
              dsimp only [Clause.eval]
              exact List.any_eq_true.mpr
                ⟨⟨e, true⟩, List.mem_map.mpr ⟨e, he_mem.1, rfl⟩, by simpa [Lit.eval] using he_mem.2⟩
        · left
          dsimp only [graphHoleInjClauses] at hinj
          obtain ⟨j, _, hcl_j⟩ := List.mem_flatMap.mp hinj
          intro a hval _
          have hall := pairwiseNegClauses_eval_of_filter_le_one a (G.holeEdges_nodup j)
            (le_of_eq (hval.1 j))
          exact (CNF.eval_eq_true_iff _ a).mp hall cl hcl_j
      · left
        dsimp only [graphFuncClauses] at hfunc
        obtain ⟨i, _, hcl_i⟩ := List.mem_flatMap.mp hfunc
        intro a hval _
        have hall := pairwiseNegClauses_eval_of_filter_le_one a (G.pigeonEdges_nodup i) (hval.2 i)
        exact (CNF.eval_eq_true_iff _ a).mp hall cl hcl_i
    · left
      dsimp only [graphOntoClauses] at honto
      obtain ⟨j, _, rfl⟩ := List.mem_map.mp honto
      intro a hval _
      obtain ⟨e, he_mem, hae, _⟩ := mem_filter_singleton_extract (hval.1 j)
      dsimp only [Clause.eval]
      exact List.any_eq_true.mpr
        ⟨⟨e, true⟩, List.mem_map.mpr ⟨e, he_mem, rfl⟩, by simpa [Lit.eval] using hae⟩
  local_sat := fun I hnd hlen => graphBijective_local_sat G hspine hr I hnd hlen
  unique_flip_repair := fun I j i₀ hi₀ hA0 huniq a hval ha_other =>
    graphBijective_unique_flip_repair G I j i₀ hi₀ hA0 huniq a hval ha_other

/-- **Ben-Sasson–Wigderson Width & Exponential `DAGRes` Size Lower Bound on `graphBijectivePHPCNF G`:**
for any bipartite graph `G : BipartitePHPGraph (n + 1) n` with `HasStaircaseSpine G`,
`G.MaxDegree Δ`, and `(r, cExp)`-boundary expansion (`2 ≤ r ≤ n`, `1 ≤ cExp`), every `DAGResProof`
refuting `graphBijectivePHPCNF G` has width at least `cExp * (r / 2 + 1)` and size at least
`2 ^ ((cExp * (r / 2 + 1) - max Δ 2) ^ 2 / (8 * (Δ * (n + 1))))`. -/
theorem graphBijectivePHPCNF_bsw_width_and_dagRes_lb {n r cExp Δ : Nat}
    (G : BipartitePHPGraph (n + 1) n) (hspine : HasStaircaseSpine G)
    (hdeg : G.MaxDegree Δ) (hr2 : 2 ≤ r) (hrn : r ≤ n)
    (hexp : IsBoundaryExpander (bipartiteGraphMat G) r cExp) :
    (∀ π : DAGResProof (graphBijectivePHPCNF G), cExp * (r / 2 + 1) ≤ π.width) ∧
    (∀ π : DAGResProof (graphBijectivePHPCNF G),
      2 ^ ((cExp * (r / 2 + 1) - max Δ 2) ^ 2 / (8 * (Δ * (n + 1)))) ≤ π.size) := by
  let S := graphBijectivePHP_validRowBlockSystem G hspine hrn hexp
  have hw : ∀ π : DAGResProof (graphBijectivePHPCNF G), cExp * (r / 2 + 1) ≤ π.width := by
    intro π
    have h := bsw_expander_width_lb S hr2 π
    change cExp * (r / 2 + 1) ≤ 1 * π.width at h
    rwa [Nat.one_mul] at h
  refine ⟨hw, fun π => ?_⟩
  have htr := (bsw_general_width_size_tradeoff (graphBijectivePHPCNF G)).2.2.2
    (cExp * (r / 2 + 1)) hw π
  have hc_w : cnfWidth (graphBijectivePHPCNF G) ≤ max Δ 2 :=
    cnfWidth_le_of_all fun cl hcl =>
      le_trans (length_dedupLits_le cl) (graphBijectivePHPCNF_width_le hdeg cl hcl)
  have hne : 8 * G.numEdges ≤ 8 * (Δ * (n + 1)) := by
    rw [Nat.mul_comm Δ (n + 1)]
    exact Nat.mul_le_mul_left 8 (G.numEdges_le hdeg.1)
  have hsub : cExp * (r / 2 + 1) - max Δ 2 ≤
      cExp * (r / 2 + 1) - cnfWidth (graphBijectivePHPCNF G) := by omega
  have hsq : (cExp * (r / 2 + 1) - max Δ 2) ^ 2 ≤
      (cExp * (r / 2 + 1) - cnfWidth (graphBijectivePHPCNF G)) ^ 2 :=
    Nat.pow_le_pow_left hsub 2
  have hdiv :
      (cExp * (r / 2 + 1) - max Δ 2) ^ 2 / (8 * (Δ * (n + 1))) ≤
      (cExp * (r / 2 + 1) - cnfWidth (graphBijectivePHPCNF G)) ^ 2 / (8 * G.numEdges) := by
    let j0 : Fin n := ⟨0, by omega⟩
    obtain ⟨e0, _⟩ := G.exists_edgeOf_of_adj (hspine j0).1
    have he_pos : 0 < 8 * G.numEdges := Nat.mul_pos (by decide) (Nat.zero_lt_of_lt e0.isLt)
    have h1 : (cExp * (r / 2 + 1) - max Δ 2) ^ 2 / (8 * (Δ * (n + 1))) ≤
        (cExp * (r / 2 + 1) - max Δ 2) ^ 2 / (8 * G.numEdges) :=
      Nat.div_le_div_left hne he_pos
    exact le_trans h1 (Nat.div_le_div_right hsq)
  exact le_trans (Nat.pow_le_pow_right Nat.two_pos hdiv) htr

/-! ## Section 2: Finite Permutation Enumeration & Bounded-Degree Two-Sided Expanders -/

/-- Choice-free enumeration of all duplicate-free length-`k` lists with elements drawn from `univ`. -/
def allNodupTuples {α : Type} [DecidableEq α] (univ : List α) : Nat → List (List α)
  | 0 => [[]]
  | k + 1 => (allNodupTuples univ k).flatMap fun t =>
      (univ.filter fun x => !memBool x t).map (· :: t)

private theorem memBool_iff_mem_here {α : Type} [DecidableEq α] {x : α} {xs : List α} :
    memBool x xs = true ↔ x ∈ xs := by
  induction xs with
  | nil => exact ⟨(fun h => by cases h), (fun h => by cases h)⟩
  | cons y ys ih =>
      dsimp only [memBool, List.any_cons]
      constructor
      · intro h
        rcases (Bool.or_eq_true _ _).mp h with h1 | h2
        · exact (of_decide_eq_true h1) ▸ List.mem_cons_self
        · exact List.mem_cons_of_mem _ (ih.mp h2)
      · intro h
        rcases List.mem_cons.mp h with rfl | h2
        · exact (Bool.or_eq_true _ _).mpr (Or.inl (decide_eq_true rfl))
        · exact (Bool.or_eq_true _ _).mpr (Or.inr (ih.mpr h2))

/-- Exact membership characterization of `allNodupTuples univ k`. -/
theorem mem_allNodupTuples_iff {α : Type} [DecidableEq α] {univ : List α} :
    ∀ (k : Nat) (t : List α),
      t ∈ allNodupTuples univ k ↔ t.length = k ∧ t.Nodup ∧ ∀ x ∈ t, x ∈ univ
  | 0, t => by
      simp only [allNodupTuples, List.mem_singleton]
      constructor
      · rintro rfl; exact ⟨rfl, List.nodup_nil, fun _ h => False.elim (by cases h)⟩
      · rintro ⟨hlen, _⟩; exact List.length_eq_zero_iff.mp hlen
  | k + 1, t => by
      simp only [allNodupTuples, List.mem_flatMap, List.mem_map, List.mem_filter, Bool.not_eq_true']
      constructor
      · rintro ⟨ts, hts, x, ⟨hx_u, hx_nb⟩, rfl⟩
        obtain ⟨htl, htnd, htu⟩ := (mem_allNodupTuples_iff k ts).mp hts
        have hx_nin : x ∉ ts := fun hm => by
          have : memBool x ts = true := memBool_iff_mem_here.mpr hm
          rw [this] at hx_nb; cases hx_nb
        refine ⟨by simp [htl], List.nodup_cons.mpr ⟨hx_nin, htnd⟩, fun z hz => ?_⟩
        rcases List.mem_cons.mp hz with rfl | hrest
        · exact hx_u
        · exact htu z hrest
      · rintro ⟨hlen, hnd, htu⟩
        cases t with
        | nil => cases hlen
        | cons x xs =>
            obtain ⟨hx_nin, hxs_nd⟩ := List.nodup_cons.mp hnd
            refine ⟨xs, (mem_allNodupTuples_iff k xs).mpr ⟨Nat.succ.inj hlen, hxs_nd,
              fun z hz => htu z (List.mem_cons_of_mem _ hz)⟩, x,
              ⟨htu x List.mem_cons_self, Bool.eq_false_iff.mpr fun hm =>
                hx_nin (memBool_iff_mem_here.mp hm)⟩, rfl⟩

/-- `allNodupTuples univ k` is duplicate-free whenever `univ` is duplicate-free. -/
theorem allNodupTuples_nodup {α : Type} [DecidableEq α] {univ : List α} (hnd : univ.Nodup) :
    ∀ (k : Nat), (allNodupTuples univ k).Nodup
  | 0 => List.nodup_singleton []
  | k + 1 => by
      have ih := allNodupTuples_nodup hnd k
      have hflat : ∀ (ts : List (List α)), ts.Nodup →
          (ts.flatMap fun t => (univ.filter fun x => !memBool x t).map (· :: t)).Nodup := by
        intro ts hts
        induction ts with
        | nil => exact List.nodup_nil
        | cons t rest ihr =>
            obtain ⟨ht_nin, hrest_nd⟩ := List.nodup_cons.mp hts
            rw [List.flatMap_cons]
            refine List.nodup_append.mpr
              ⟨((hnd.filter _).map fun _ _ h => (List.cons.inj h).1), ihr hrest_nd,
                fun a ha b hb hab => ?_⟩
            obtain ⟨x₁, _, rfl⟩ := List.mem_map.mp ha
            obtain ⟨t₂, ht₂, hb'⟩ := List.mem_flatMap.mp hb
            obtain ⟨x₂, _, rfl⟩ := List.mem_map.mp hb'
            have hteq : t = t₂ := (List.cons.inj hab).2
            exact ht_nin (hteq ▸ ht₂)
      exact hflat (allNodupTuples univ k) ih

private theorem list_filter_compl_len {α : Type} (xs : List α) (p : α → Bool) :
    (xs.filter p).length + (xs.filter fun x => !p x).length = xs.length := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
      rw [List.filter_cons, List.filter_cons]
      cases hpx : p x <;>
        simp only [Bool.not_true, Bool.not_false, Bool.false_eq_true, ↓reduceIte,
          List.length_cons] <;> omega

private theorem filter_not_mem_length_eq {α : Type} [DecidableEq α] {univ t : List α}
    (hu : univ.Nodup) (ht : t.Nodup) (hsub : ∀ x ∈ t, x ∈ univ) :
    (univ.filter fun x => !memBool x t).length = univ.length - t.length := by
  have heq : (univ.filter fun x => memBool x t).length = t.length := by
    apply Nat.le_antisymm
    · refine nodup_length_le_of_subset _ _ (hu.filter _) fun x hx => ?_
      exact memBool_iff_mem_here.mp (List.mem_filter.mp hx).2
    · refine nodup_length_le_of_subset _ _ ht fun x hx => ?_
      exact List.mem_filter.mpr ⟨hsub x hx, memBool_iff_mem_here.mpr hx⟩
  have hsum := list_filter_compl_len univ (fun x => memBool x t)
  omega

private theorem length_flatMap_const_eq {α β : Type} (xs : List α) (f : α → List β) (c : Nat)
    (h : ∀ x ∈ xs, (f x).length = c) : (xs.flatMap f).length = xs.length * c := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
      rw [List.flatMap_cons, List.length_append, h x List.mem_cons_self,
        ih (fun y hy => h y (List.mem_cons_of_mem _ hy)), List.length_cons, Nat.succ_mul,
        Nat.add_comm]

/-- `allNodupTuples univ k` has exact length `fallPow univ.length k`. -/
theorem allNodupTuples_length {α : Type} [DecidableEq α] {univ : List α} (hnd : univ.Nodup) :
    ∀ k : Nat, (allNodupTuples univ k).length = fallPow univ.length k
  | 0 => rfl
  | k + 1 => by
      rw [allNodupTuples, fallPow, length_flatMap_const_eq _ _ (univ.length - k) (fun t ht => by
        obtain ⟨htl, htnd, htu⟩ := (mem_allNodupTuples_iff k t).mp ht
        rw [List.length_map, filter_not_mem_length_eq hnd htnd htu, htl])]
      rw [allNodupTuples_length hnd k]

private theorem fallPow_mono_left {a b k : Nat} (hab : a ≤ b) : fallPow a k ≤ fallPow b k := by
  induction k with
  | zero => exact Nat.le_refl 1
  | succ k ih =>
      rw [fallPow, fallPow]
      exact Nat.mul_le_mul ih (Nat.sub_le_sub_right hab k)

private theorem fallPow_self_eq_fact (k : Nat) : fallPow k k = Nat.factorial k := by
  rw [fallPow_eq_fact_mul_choose, Nat.choose_self, Nat.mul_one]

private theorem filter_flatMap_list {α β : Type} (xs : List α) (f : α → List β) (q : β → Bool) :
    (xs.flatMap f).filter q = xs.flatMap fun x => (f x).filter q := by
  induction xs with
  | nil => rfl
  | cons x xs ih => rw [List.flatMap_cons, List.filter_append, ih, List.flatMap_cons]

private theorem length_flatMap_ite_le {α β : Type} (xs : List α) (f : α → List β)
    (q : α → Bool) (B : Nat)
    (hB : ∀ x ∈ xs, (f x).length ≤ if q x = true then B else 0) :
    (xs.flatMap f).length ≤ (xs.filter q).length * B := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
      rw [List.flatMap_cons, List.length_append, List.filter_cons]
      have hx := hB x List.mem_cons_self
      have hxs := ih fun y hy => hB y (List.mem_cons_of_mem _ hy)
      cases hqx : q x with
      | false =>
          simp only [hqx, Bool.false_eq_true, ↓reduceIte, Nat.le_zero_eq] at hx ⊢
          omega
      | true =>
          simp only [hqx, ↓reduceIte, List.length_cons, Nat.succ_mul] at hx ⊢
          omega

/-- Number of length-`s + k` duplicate-free tuples whose `k`-tail lies entirely in `p`. -/
theorem count_allNodupTuples_suffix_in {α : Type} [DecidableEq α] {univ : List α}
    (hnd : univ.Nodup) (p : α → Bool) (s : Nat) :
    ∀ k : Nat,
      ((allNodupTuples univ (s + k)).filter fun t => (t.drop k).all p).length ≤
        fallPow (univ.filter p).length s * fallPow (univ.length - s) k
  | 0 => by
      simp only [Nat.add_zero, List.drop_zero, fallPow, Nat.mul_one]
      have hsub : ∀ t ∈ (allNodupTuples univ s).filter fun t => t.all p,
          t ∈ allNodupTuples (univ.filter p) s := by
        intro t ht
        obtain ⟨ht_in, ht_all⟩ := List.mem_filter.mp ht
        obtain ⟨htl, htnd, htu⟩ := (mem_allNodupTuples_iff s t).mp ht_in
        refine (mem_allNodupTuples_iff s t).mpr ⟨htl, htnd, fun x hx => ?_⟩
        exact List.mem_filter.mpr ⟨htu x hx, List.all_eq_true.mp ht_all x hx⟩
      have hle := nodup_length_le_of_subset _ _ ((allNodupTuples_nodup hnd s).filter _) hsub
      rw [allNodupTuples_length (hnd.filter p) s] at hle
      exact hle
  | k + 1 => by
      have ih := count_allNodupTuples_suffix_in hnd p s k
      change ((allNodupTuples univ (s + k + 1)).filter fun t => (t.drop (k + 1)).all p).length ≤ _
      rw [allNodupTuples, filter_flatMap_list]
      have hstep : ((allNodupTuples univ (s + k)).flatMap fun t =>
            ((univ.filter fun x => !memBool x t).map (· :: t)).filter
              fun t' => (t'.drop (k + 1)).all p).length ≤
          ((allNodupTuples univ (s + k)).filter fun t => (t.drop k).all p).length *
            (univ.length - (s + k)) := by
        refine length_flatMap_ite_le _ _ (fun t : List α => (t.drop k).all p) (univ.length - (s + k)) ?_
        intro t ht
        obtain ⟨htl, htnd, htu⟩ := (mem_allNodupTuples_iff (s + k) t).mp ht
        have hlen_t : ((univ.filter fun x => !memBool x t).map (· :: t)).length =
            univ.length - (s + k) := by
          rw [List.length_map, filter_not_mem_length_eq hnd htnd htu, htl]
        cases hpk : (t.drop k).all p with
        | true =>
            simp only [↓reduceIte]
            exact le_trans (List.length_filter_le _ _) (le_of_eq hlen_t)
        | false =>
            simp only [Bool.false_eq_true, ↓reduceIte, Nat.le_zero_eq]
            rw [List.filter_map]
            have hnil : (univ.filter fun x => !memBool x t).filter
                ((fun t' : List α => (t'.drop (k + 1)).all p) ∘ (· :: t)) = [] := by
              refine list_filter_eq_nil_of_all_false fun x _ => ?_
              simp only [Function.comp_def, List.drop_succ_cons, hpk]
            rw [hnil, List.map_nil, List.length_nil]
      refine le_trans hstep ?_
      rw [fallPow, Nat.sub_sub]
      calc ((allNodupTuples univ (s + k)).filter fun t => (t.drop k).all p).length *
              (univ.length - (s + k))
          ≤ (fallPow (univ.filter p).length s * fallPow (univ.length - s) k) *
              (univ.length - (s + k)) := Nat.mul_le_mul_right _ ih
        _ = fallPow (univ.filter p).length s *
              (fallPow (univ.length - s) k * (univ.length - (s + k))) := by ring

/-- Upper bound on the number of length-`m` permutations sending every index in `I` into `T`. -/
theorem count_bad_perms_single (m : Nat) (I T : List (Fin m))
    (hI_nd : I.Nodup) (hIm : I.length ≤ m) :
    ((allNodupTuples (List.finRange m) m).filter fun π =>
      I.all fun i => memBool (π.getD i.val ⟨0, Nat.zero_lt_of_lt i.isLt⟩) T).length ≤
      fallPow T.length I.length * Nat.factorial (m - I.length) := by
  rcases Nat.eq_zero_or_pos m with rfl | hm_pos
  · have hI0 : I = [] := List.length_eq_zero_iff.mp (Nat.eq_zero_of_le_zero hIm)
    subst hI0; simp [allNodupTuples, fallPow]
  let s := I.length
  let d0 : Fin m := ⟨0, hm_pos⟩
  let rest := (List.finRange m).filter fun i => !memBool i I
  let order := rest ++ I
  have hrest_len : rest.length = m - s := by
    have h := filter_not_mem_length_eq (List.nodup_finRange m) hI_nd (fun i _ => List.mem_finRange i)
    simpa only [rest, s, List.length_finRange] using h
  have hord_len : order.length = m := by
    rw [List.length_append, hrest_len]; omega
  have hord_nd : order.Nodup := by
    refine List.nodup_append.mpr ⟨(List.nodup_finRange m).filter _, hI_nd, ?_⟩
    intro x hx1 x' hx2 heq
    cases heq
    have hx1_f := (List.mem_filter.mp hx1).2
    simp only [Bool.not_eq_true'] at hx1_f
    exact Bool.false_ne_true (hx1_f ▸ memBool_iff_mem_here.mpr hx2)
  have hord_cov : ∀ i : Fin m, i ∈ order := fun i => by
    rw [List.mem_append]
    by_cases hm : memBool i I = true
    · exact Or.inr (memBool_iff_mem_here.mp hm)
    · exact Or.inl (List.mem_filter.mpr ⟨List.mem_finRange i, by simp [hm]⟩)
  let applyOrd : List (Fin m) → List (Fin m) := fun π => order.map fun idx => π.getD idx.val d0
  have hmaps : ∀ π ∈ (allNodupTuples (List.finRange m) m).filter
        (fun π => I.all fun i => memBool (π.getD i.val d0) T),
      applyOrd π ∈ (allNodupTuples (List.finRange m) m).filter
        fun t => (t.drop (m - s)).all (fun x => memBool x T) := by
    intro π hπ
    obtain ⟨hπ_in, hπ_all⟩ := List.mem_filter.mp hπ
    obtain ⟨hπ_len, hπ_nd, _⟩ := (mem_allNodupTuples_iff m π).mp hπ_in
    refine List.mem_filter.mpr ⟨(mem_allNodupTuples_iff m (applyOrd π)).mpr
      ⟨by rw [List.length_map, hord_len], ?_, fun _ _ => List.mem_finRange _⟩, ?_⟩
    · refine List.Nodup.map_on (fun i₁ _ i₂ _ heq => ?_) hord_nd
      have h1 : i₁.val < π.length := by rw [hπ_len]; exact i₁.isLt
      have h2 : i₂.val < π.length := by rw [hπ_len]; exact i₂.isLt
      have he1 : π.getD i₁.val d0 = π[i₁.val] := List.getD_eq_getElem π d0 h1
      have he2 : π.getD i₂.val d0 = π[i₂.val] := List.getD_eq_getElem π d0 h2
      rw [he1, he2] at heq
      have hfin : (⟨i₁.val, h1⟩ : Fin π.length) = ⟨i₂.val, h2⟩ :=
        (List.nodup_iff_injective_getElem.mp hπ_nd) (by simpa using heq)
      exact Fin.ext (congrArg (Fin.val : Fin π.length → Nat) hfin)
    · have hlen_map : (rest.map fun idx => π.getD idx.val d0).length = m - s := by
        rw [List.length_map, hrest_len]
      have hdrop : (applyOrd π).drop (m - s) = I.map fun idx => π.getD idx.val d0 := by
        dsimp only [applyOrd, order]
        rw [List.map_append, List.drop_left' hlen_map]
      rw [hdrop, List.all_map]
      exact hπ_all
  let src := (allNodupTuples (List.finRange m) m).filter
    (fun π => I.all fun i => memBool (π.getD i.val d0) T)
  have hinj : ∀ p₁, p₁ ∈ src → ∀ p₂, p₂ ∈ src →
      applyOrd p₁ = applyOrd p₂ → p₁ = p₂ := by
    intro p₁ h₁ p₂ h₂ heq
    have hl₁ := ((mem_allNodupTuples_iff m p₁).mp (List.mem_filter.mp h₁).1).1
    have hl₂ := ((mem_allNodupTuples_iff m p₂).mp (List.mem_filter.mp h₂).1).1
    refine List.ext_getElem (by omega) fun k hk₁ hk₂ => ?_
    let idx : Fin m := ⟨k, by rw [← hl₁]; exact hk₁⟩
    obtain ⟨p, hp, hpe⟩ := List.getElem_of_mem (hord_cov idx)
    have h1 := congrArg (fun l => l[p]?) heq
    simp only [applyOrd, List.getElem?_map, List.getElem?_eq_getElem hp, Option.map_some, hpe,
      Option.some.injEq] at h1
    rw [List.getD_eq_getElem p₁ d0 hk₁, List.getD_eq_getElem p₂ d0 hk₂] at h1
    exact h1
  have hsub_len : src.length ≤
      ((allNodupTuples (List.finRange m) m).filter
        fun t => (t.drop (m - s)).all (fun x => memBool x T)).length := by
    have hmap_nd : (src.map applyOrd).Nodup :=
      List.Nodup.map_on hinj ((allNodupTuples_nodup (List.nodup_finRange m) m).filter _)
    have hle := nodup_length_le_of_subset _ _ hmap_nd fun y hy => by
      obtain ⟨π, hπ, rfl⟩ := List.mem_map.mp hy
      exact hmaps π hπ
    rwa [List.length_map] at hle
  have hcnt := count_allNodupTuples_suffix_in (List.nodup_finRange m) (fun x => memBool x T) s (m - s)
  have hms : s + (m - s) = m := Nat.add_sub_cancel' hIm
  rw [hms] at hcnt
  have hT_le : ((List.finRange m).filter fun x => memBool x T).length ≤ T.length := by
    exact nodup_length_le_of_subset _ _ ((List.nodup_finRange m).filter _) fun x hx =>
      memBool_iff_mem_here.mp (List.mem_filter.mp hx).2
  have hfp := fallPow_mono_left (k := s) hT_le
  have hfac : fallPow ((List.finRange m).length - s) (m - s) = Nat.factorial (m - s) := by
    rw [List.length_finRange]; exact fallPow_self_eq_fact (m - s)
  rw [hfac] at hcnt
  exact le_trans (le_trans hsub_len hcnt) (Nat.mul_le_mul_right _ hfp)

/-- Permutation-tuple single-level union-bound inequality for `d = 8`, `c_v = 6`, and
`157464 * s ≤ n + 1`. -/
theorem permExpander_counting_step_bound {n s : Nat} (hs : 1 ≤ s) (hr : 157464 * s ≤ n + 1) :
    2 ^ s * Nat.choose (n + 1) s * Nat.choose (n + 1) (6 * s) * (Nat.choose (6 * s) s) ^ 8 ≤
      (Nat.choose (n + 1) s) ^ 8 := by
  have h6s : 6 * s ≤ n + 1 := by omega
  have hpos : 0 < (n + 1) ^ (8 * s) * s ^ s * (6 * s) ^ (6 * s) :=
    Nat.mul_pos (Nat.mul_pos (Nat.pow_pos (Nat.succ_pos n)) (Nat.pow_pos hs))
      (Nat.pow_pos (by omega))
  have hratio : (Nat.choose (6 * s) s) ^ 8 * (n + 1) ^ (8 * s) ≤
      (6 * s) ^ (8 * s) * (Nat.choose (n + 1) s) ^ 8 := by
    have hbase := choose_mul_pow_le_choose h6s s
    have hp := Nat.pow_le_pow_left hbase 8
    rw [Nat.mul_pow, Nat.mul_pow, ← Nat.pow_mul, ← Nat.pow_mul, Nat.mul_comm s 8] at hp
    exact hp
  have hc1 := choose_mul_self_pow_le (n + 1) s
  have hc2 := choose_mul_self_pow_le (n + 1) (6 * s)
  have hbase_step : 2 * 3 ^ 7 * 6 ^ 8 * (n + 1) ^ 7 * s ^ 8 ≤ 6 ^ 6 * (n + 1) ^ 8 * s ^ 7 := by
    have hconst : 157464 * s ≤ n + 1 := hr
    have hL : 2 * 3 ^ 7 * 6 ^ 8 * (n + 1) ^ 7 * s ^ 8 =
        (157464 * s) * (6 ^ 6 * (n + 1) ^ 7 * s ^ 7) := by ring
    have hR : 6 ^ 6 * (n + 1) ^ 8 * s ^ 7 = (n + 1) * (6 ^ 6 * (n + 1) ^ 7 * s ^ 7) := by ring
    rw [hL, hR]
    exact Nat.mul_le_mul_right _ hconst
  have hpow_step := Nat.pow_le_pow_left hbase_step s
  have hL_pow : 2 ^ s * (3 * (n + 1)) ^ s * (3 * (n + 1)) ^ (6 * s) * (6 * s) ^ (8 * s) =
      (2 * 3 ^ 7 * 6 ^ 8 * (n + 1) ^ 7 * s ^ 8) ^ s := by
    have h3 : (3 * (n + 1)) ^ (6 * s) = ((3 * (n + 1)) ^ 6) ^ s := Nat.pow_mul _ 6 s
    have h6 : (6 * s) ^ (8 * s) = ((6 * s) ^ 8) ^ s := Nat.pow_mul _ 8 s
    rw [h3, h6, ← Nat.mul_pow, ← Nat.mul_pow, ← Nat.mul_pow]
    congr 1; ring
  have hR_pow : (6 ^ 6 * (n + 1) ^ 8 * s ^ 7) ^ s =
      (n + 1) ^ (8 * s) * s ^ s * (6 * s) ^ (6 * s) := by
    have hn : (n + 1) ^ (8 * s) = ((n + 1) ^ 8) ^ s := Nat.pow_mul (n + 1) 8 s
    have h6 : (6 * s) ^ (6 * s) = ((6 * s) ^ 6) ^ s := Nat.pow_mul (6 * s) 6 s
    rw [hn, h6, ← Nat.mul_pow, ← Nat.mul_pow]
    congr 1; ring
  have hfull :
      (2 ^ s * Nat.choose (n + 1) s * Nat.choose (n + 1) (6 * s) * (Nat.choose (6 * s) s) ^ 8) *
        ((n + 1) ^ (8 * s) * s ^ s * (6 * s) ^ (6 * s)) ≤
      (Nat.choose (n + 1) s) ^ 8 * ((n + 1) ^ (8 * s) * s ^ s * (6 * s) ^ (6 * s)) := by
    calc (2 ^ s * Nat.choose (n + 1) s * Nat.choose (n + 1) (6 * s) * (Nat.choose (6 * s) s) ^ 8) *
            ((n + 1) ^ (8 * s) * s ^ s * (6 * s) ^ (6 * s))
        = 2 ^ s * (Nat.choose (n + 1) s * s ^ s) *
            (Nat.choose (n + 1) (6 * s) * (6 * s) ^ (6 * s)) *
            ((Nat.choose (6 * s) s) ^ 8 * (n + 1) ^ (8 * s)) := by ring
      _ ≤ 2 ^ s * (3 * (n + 1)) ^ s * (3 * (n + 1)) ^ (6 * s) *
            ((6 * s) ^ (8 * s) * (Nat.choose (n + 1) s) ^ 8) := by
          apply Nat.mul_le_mul
          · exact Nat.mul_le_mul (Nat.mul_le_mul_left _ hc1) hc2
          · exact hratio
      _ = (2 * 3 ^ 7 * 6 ^ 8 * (n + 1) ^ 7 * s ^ 8) ^ s * (Nat.choose (n + 1) s) ^ 8 := by
          rw [← hL_pow]; ring
      _ ≤ (6 ^ 6 * (n + 1) ^ 8 * s ^ 7) ^ s * (Nat.choose (n + 1) s) ^ 8 :=
          Nat.mul_le_mul_right _ hpow_step
      _ = (Nat.choose (n + 1) s) ^ 8 * ((n + 1) ^ (8 * s) * s ^ s * (6 * s) ^ (6 * s)) := by
          rw [hR_pow, Nat.mul_comm]
  exact Nat.le_of_mul_le_mul_right hfull hpos

/-- Geometric series bound for union summing: if `∀ s ∈ 1..r, 2 ^ s * f s ≤ M`, then
`(∑_{s ∈ 1..r} f s) < M` whenever `1 ≤ M`. -/
theorem geom_sum_half_lt (M : Nat) (hM : 1 ≤ M) (f : Nat → Nat) (r : Nat)
    (hf : ∀ s, 1 ≤ s → s ≤ r → 2 ^ s * f s ≤ M) :
    (((List.range r).map (· + 1)).map f).sum < M := by
  have hscaled : ∀ k : Nat, k ≤ r →
      2 ^ k * (((List.range k).map (· + 1)).map f).sum ≤ (2 ^ k - 1) * M := by
    intro k hk
    induction k with
    | zero => simp
    | succ k ih =>
        have hk_le : k ≤ r := Nat.le_of_lt hk
        have ih' := ih hk_le
        rw [List.range_succ, List.map_append, List.map_append, List.sum_append,
          List.map_singleton, List.map_singleton, List.sum_singleton, Nat.mul_add]
        have hstep := hf (k + 1) (Nat.succ_pos k) hk
        have h2k : 1 ≤ 2 ^ k := Nat.two_pow_pos k
        have h2k1 : 2 ^ (k + 1) = 2 * 2 ^ k := by rw [Nat.pow_succ, Nat.mul_comm]
        rw [h2k1]
        calc 2 * 2 ^ k * (((List.range k).map (· + 1)).map f).sum + 2 * 2 ^ k * f (k + 1)
            = 2 * (2 ^ k * (((List.range k).map (· + 1)).map f).sum) + 2 ^ (k + 1) * f (k + 1) := by
              rw [h2k1]; ring
          _ ≤ 2 * ((2 ^ k - 1) * M) + M := Nat.add_le_add (Nat.mul_le_mul_left 2 ih') hstep
          _ = (2 * 2 ^ k - 1) * M := by
              have : 2 * (2 ^ k - 1) + 1 = 2 * 2 ^ k - 1 := by omega
              rw [← this, Nat.add_mul, Nat.one_mul]; ring
  have htop := hscaled r (le_refl r)
  have hlt : 2 ^ r * (((List.range r).map (· + 1)).map f).sum < 2 ^ r * M := by
    have h1 : (2 ^ r - 1) * M < 2 ^ r * M := by
      have hp : 2 ^ r - 1 < 2 ^ r := Nat.sub_lt (Nat.two_pow_pos r) Nat.one_pos
      exact Nat.mul_lt_mul_of_pos_right hp hM
    exact lt_of_le_of_lt htop h1
  exact Nat.lt_of_mul_lt_mul_left hlt

/-- Adjacency predicate built from staircase spine plus a list of permutations on `Fin (n + 1)`
(restricted onto holes `Fin n`). -/
def adjOfPerms (n : Nat) (perms : List (List (Fin (n + 1))))
    (i : Fin (n + 1)) (j : Fin n) : Bool :=
  decide (i.val = j.val) || decide (i.val = j.val + 1) ||
  perms.any fun π => decide ((π.getD i.val ⟨0, Nat.succ_pos n⟩).val = j.val)

/-- Bipartite graph on `(n + 1, n)` constructed from staircase spine and permutation tuple `perms`. -/
def graphOfPerms (n : Nat) (perms : List (List (Fin (n + 1)))) : BipartitePHPGraph (n + 1) n where
  adj := adjOfPerms n perms

/-- Every graph `graphOfPerms n perms` satisfies `HasStaircaseSpine`. -/
theorem graphOfPerms_hasStaircaseSpine (n : Nat) (perms : List (List (Fin (n + 1)))) :
    HasStaircaseSpine (graphOfPerms n perms) := by
  intro j
  simp [graphOfPerms, adjOfPerms]

private theorem nodup_filter_length_le_one {α : Type} (xs : List α) (hnd : xs.Nodup) (p : α → Bool)
    (huniq : ∀ x ∈ xs, ∀ y ∈ xs, p x = true → p y = true → x = y) :
    (xs.filter p).length ≤ 1 := by
  cases hf : xs.filter p with
  | nil => simp
  | cons x rest =>
      have hfnd : (xs.filter p).Nodup := hnd.filter p
      cases rest with
      | nil => simp
      | cons y bs =>
          rw [hf] at hfnd
          have hx := List.mem_filter.mp (by rw [hf]; exact List.mem_cons_self)
          have hy := List.mem_filter.mp (by rw [hf]; exact List.mem_cons_of_mem _ List.mem_cons_self)
          have heq := huniq x hx.1 y hy.1 hx.2 hy.2
          subst heq
          exact False.elim ((List.nodup_cons.mp hfnd).1 List.mem_cons_self)

private theorem filter_or_le {α : Type} (xs : List α) (p q : α → Bool) :
    (xs.filter fun x => p x || q x).length ≤ (xs.filter p).length + (xs.filter q).length := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
      rw [List.filter_cons, List.filter_cons, List.filter_cons]
      cases p x <;> cases q x <;> simp <;> omega

private theorem filter_any_le_sum {α β : Type} (xs : List α) (ps : List β) (f : β → α → Bool) :
    (xs.filter fun x => ps.any (fun p => f p x)).length ≤
      (ps.map fun p => (xs.filter (f p)).length).sum := by
  induction ps with
  | nil =>
      simp only [List.any_nil, List.map_nil, List.sum_nil]
      rw [list_filter_eq_nil_of_all_false fun _ _ => rfl]
      exact le_refl 0
  | cons p ps ih =>
      simp only [List.any_cons, List.map_cons, List.sum_cons]
      exact le_trans (filter_or_le xs (f p) (fun x => ps.any (fun q => f q x)))
        (Nat.add_le_add_left ih _)

private theorem sum_map_le_const {α : Type} (xs : List α) (f : α → Nat) (c : Nat)
    (hc : ∀ x ∈ xs, f x ≤ c) : (xs.map f).sum ≤ xs.length * c := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
      have h1 := hc x List.mem_cons_self
      have h2 := ih fun y hy => hc y (List.mem_cons_of_mem _ hy)
      simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.succ_mul]
      omega

private theorem pigeonEdges_length_eq_filter {L R : Nat} (G : BipartitePHPGraph L R) (i : Fin L) :
    (G.pigeonEdges i).length = ((List.finRange R).filter (G.adj i)).length := by
  have hinj : ∀ e₁ ∈ G.pigeonEdges i, ∀ e₂ ∈ G.pigeonEdges i, G.dst e₁ = G.dst e₂ → e₁ = e₂ := by
    intro e₁ he₁ e₂ he₂ hd
    exact G.src_dst_inj (((G.mem_pigeonEdges_iff i e₁).mp he₁).trans
      ((G.mem_pigeonEdges_iff i e₂).mp he₂).symm) hd
  have hmap_nd : ((G.pigeonEdges i).map G.dst).Nodup :=
    List.Nodup.map_on hinj (G.pigeonEdges_nodup i)
  apply Nat.le_antisymm
  · rw [← List.length_map (f := G.dst)]
    refine nodup_length_le_of_subset _ _ hmap_nd fun j hj => ?_
    obtain ⟨e, he, rfl⟩ := List.mem_map.mp hj
    have hs := (G.mem_pigeonEdges_iff i e).mp he
    refine List.mem_filter.mpr ⟨List.mem_finRange _, ?_⟩
    simpa only [hs] using G.adj_src_dst e
  · rw [← List.length_map (f := G.dst)]
    refine nodup_length_le_of_subset _ _ ((List.nodup_finRange R).filter _) fun j hj => ?_
    have hadj := (List.mem_filter.mp hj).2
    obtain ⟨e, he⟩ := G.exists_edgeOf_of_adj hadj
    obtain ⟨hs, hd⟩ := (G.edgeOf_some_iff i j e).mp he
    exact List.mem_map.mpr ⟨e, (G.mem_pigeonEdges_iff i e).mpr hs, hd⟩

private theorem holeEdges_length_eq_filter {L R : Nat} (G : BipartitePHPGraph L R) (j : Fin R) :
    (G.holeEdges j).length = ((List.finRange L).filter fun i => G.adj i j).length := by
  have hinj : ∀ e₁ ∈ G.holeEdges j, ∀ e₂ ∈ G.holeEdges j, G.src e₁ = G.src e₂ → e₁ = e₂ := by
    intro e₁ he₁ e₂ he₂ hs
    exact G.src_dst_inj hs (((G.mem_holeEdges_iff j e₁).mp he₁).trans
      ((G.mem_holeEdges_iff j e₂).mp he₂).symm)
  have hmap_nd : ((G.holeEdges j).map G.src).Nodup :=
    List.Nodup.map_on hinj (G.holeEdges_nodup j)
  apply Nat.le_antisymm
  · rw [← List.length_map (f := G.src)]
    refine nodup_length_le_of_subset _ _ hmap_nd fun i hi => ?_
    obtain ⟨e, he, rfl⟩ := List.mem_map.mp hi
    have hd := (G.mem_holeEdges_iff j e).mp he
    refine List.mem_filter.mpr ⟨List.mem_finRange _, ?_⟩
    simpa only [hd] using G.adj_src_dst e
  · rw [← List.length_map (f := G.src)]
    refine nodup_length_le_of_subset _ _ ((List.nodup_finRange L).filter _) fun i hi => ?_
    have hadj := (List.mem_filter.mp hi).2
    obtain ⟨e, he⟩ := G.exists_edgeOf_of_adj hadj
    obtain ⟨hs, hd⟩ := (G.edgeOf_some_iff i j e).mp he
    exact List.mem_map.mpr ⟨e, (G.mem_holeEdges_iff j e).mpr hd, hs⟩

/-- Every `perms` whose entries are all permutations in `allNodupTuples (List.finRange (n + 1)) (n + 1)`
gives `graphOfPerms n perms` bounded two-sided degree `perms.length + 2`. -/
theorem graphOfPerms_maxDegree {n : Nat} (perms : List (List (Fin (n + 1))))
    (hperms : ∀ π ∈ perms, π ∈ allNodupTuples (List.finRange (n + 1)) (n + 1)) :
    (graphOfPerms n perms).MaxDegree (perms.length + 2) := by
  refine ⟨fun i => ?_, fun j => ?_⟩
  · have h1 := filter_or_le (List.finRange n) (fun j => decide (i.val = j.val) || decide (i.val = j.val + 1))
      (fun j => perms.any fun π => decide ((π.getD i.val ⟨0, Nat.succ_pos n⟩).val = j.val))
    have hst1 := nodup_filter_length_le_one (List.finRange n) (List.nodup_finRange n)
      (fun j : Fin n => decide (i.val = j.val)) (fun a _ b _ ha hb => by
        exact Fin.ext (by
          have ha' := of_decide_eq_true ha; have hb' := of_decide_eq_true hb; omega))
    have hst2 := nodup_filter_length_le_one (List.finRange n) (List.nodup_finRange n)
      (fun j : Fin n => decide (i.val = j.val + 1)) (fun a _ b _ ha hb => by
        exact Fin.ext (by
          have ha' := of_decide_eq_true ha; have hb' := of_decide_eq_true hb; omega))
    have hst_sum := le_trans (filter_or_le (List.finRange n) (fun j : Fin n => decide (i.val = j.val))
      (fun j : Fin n => decide (i.val = j.val + 1))) (Nat.add_le_add hst1 hst2)
    have hpm := filter_any_le_sum (List.finRange n) perms
      (fun π (j : Fin n) => decide ((π.getD i.val ⟨0, Nat.succ_pos n⟩).val = j.val))
    have hpm1 : (perms.map fun π => ((List.finRange n).filter fun j : Fin n =>
        decide ((π.getD i.val ⟨0, Nat.succ_pos n⟩).val = j.val)).length).sum ≤ perms.length := by
      have h := sum_map_le_const perms (fun π => ((List.finRange n).filter fun j : Fin n =>
        decide ((π.getD i.val ⟨0, Nat.succ_pos n⟩).val = j.val)).length) 1 (fun π _ =>
        nodup_filter_length_le_one (List.finRange n) (List.nodup_finRange n) _ fun a _ b _ ha hb =>
          Fin.ext (by have ha' := of_decide_eq_true ha; have hb' := of_decide_eq_true hb; omega))
      simpa using h
    rw [pigeonEdges_length_eq_filter]
    dsimp only [graphOfPerms]
    calc ((List.finRange n).filter (adjOfPerms n perms i)).length
        ≤ ((List.finRange n).filter (fun j => decide (i.val = j.val) || decide (i.val = j.val + 1))).length +
          ((List.finRange n).filter (fun j => perms.any fun π =>
            decide ((π.getD i.val ⟨0, Nat.succ_pos n⟩).val = j.val))).length := h1
      _ ≤ 2 + perms.length := Nat.add_le_add hst_sum (le_trans hpm hpm1)
      _ = perms.length + 2 := Nat.add_comm 2 _
  · have h1 := filter_or_le (List.finRange (n + 1))
      (fun i : Fin (n + 1) => decide (i.val = j.val) || decide (i.val = j.val + 1))
      (fun i : Fin (n + 1) => perms.any fun π =>
        decide ((π.getD i.val ⟨0, Nat.succ_pos n⟩).val = j.val))
    have hst1 := nodup_filter_length_le_one (List.finRange (n + 1)) (List.nodup_finRange (n + 1))
      (fun i : Fin (n + 1) => decide (i.val = j.val)) (fun a _ b _ ha hb => by
        exact Fin.ext (by
          have ha' := of_decide_eq_true ha; have hb' := of_decide_eq_true hb; omega))
    have hst2 := nodup_filter_length_le_one (List.finRange (n + 1)) (List.nodup_finRange (n + 1))
      (fun i : Fin (n + 1) => decide (i.val = j.val + 1)) (fun a _ b _ ha hb => by
        exact Fin.ext (by
          have ha' := of_decide_eq_true ha; have hb' := of_decide_eq_true hb; omega))
    have hst_sum := le_trans (filter_or_le (List.finRange (n + 1))
      (fun i : Fin (n + 1) => decide (i.val = j.val))
      (fun i : Fin (n + 1) => decide (i.val = j.val + 1))) (Nat.add_le_add hst1 hst2)
    have hpm := filter_any_le_sum (List.finRange (n + 1)) perms
      (fun π (i : Fin (n + 1)) => decide ((π.getD i.val ⟨0, Nat.succ_pos n⟩).val = j.val))
    have hpm1 : (perms.map fun π => ((List.finRange (n + 1)).filter fun i : Fin (n + 1) =>
        decide ((π.getD i.val ⟨0, Nat.succ_pos n⟩).val = j.val)).length).sum ≤ perms.length := by
      have h := sum_map_le_const perms (fun π => ((List.finRange (n + 1)).filter fun i : Fin (n + 1) =>
        decide ((π.getD i.val ⟨0, Nat.succ_pos n⟩).val = j.val)).length) 1 (fun π hπ => by
        obtain ⟨hpl, hpnd, _⟩ := (mem_allNodupTuples_iff (n + 1) π).mp (hperms π hπ)
        refine nodup_filter_length_le_one (List.finRange (n + 1)) (List.nodup_finRange (n + 1)) _
          fun a _ b _ ha hb => ?_
        have ha' : (π.getD a.val ⟨0, Nat.succ_pos n⟩).val = j.val := of_decide_eq_true ha
        have hb' : (π.getD b.val ⟨0, Nat.succ_pos n⟩).val = j.val := of_decide_eq_true hb
        have hpa : π.getD a.val ⟨0, Nat.succ_pos n⟩ = π[a.val]'(by omega) :=
          List.getD_eq_getElem π _ (by omega)
        have hpb : π.getD b.val ⟨0, Nat.succ_pos n⟩ = π[b.val]'(by omega) :=
          List.getD_eq_getElem π _ (by omega)
        have heq_idx : π[a.val]'(by omega) = π[b.val]'(by omega) := Fin.ext (by rw [← hpa, ← hpb, ha', hb'])
        have hfin : (⟨a.val, by omega⟩ : Fin π.length) = ⟨b.val, by omega⟩ :=
          (List.nodup_iff_injective_getElem.mp hpnd) (by simpa using heq_idx)
        exact Fin.ext (congrArg (Fin.val : Fin π.length → Nat) hfin))
      simpa using h
    rw [holeEdges_length_eq_filter]
    dsimp only [graphOfPerms]
    calc ((List.finRange (n + 1)).filter (fun i => adjOfPerms n perms i j)).length
        ≤ ((List.finRange (n + 1)).filter
            (fun i : Fin (n + 1) => decide (i.val = j.val) || decide (i.val = j.val + 1))).length +
          ((List.finRange (n + 1)).filter (fun i : Fin (n + 1) =>
            perms.any fun π => decide ((π.getD i.val ⟨0, Nat.succ_pos n⟩).val = j.val))).length := h1
      _ ≤ 2 + perms.length := Nat.add_le_add hst_sum (le_trans hpm hpm1)
      _ = perms.length + 2 := Nat.add_comm 2 _

/-- Boolean check that permutation `π` sends every index in `I` into target set `T`. -/
def permMapsInto (n : Nat) (I T π : List (Fin (n + 1))) : Bool :=
  I.all fun i => memBool (π.getD i.val ⟨0, Nat.succ_pos n⟩) T

/-- Boolean check that an `8`-tuple `perms` fails `(6)`-vertex expansion at some `(I, T)` of level `s`. -/
def isBadPermTupleAt (n s : Nat) (perms : List (List (Fin (n + 1)))) : Bool :=
  (subsetsOfLen s (List.finRange (n + 1))).any fun I =>
    (subsetsOfLen (6 * s) (List.finRange (n + 1))).any fun T =>
      perms.all fun π => permMapsInto n I T π

/-- Boolean check that an `8`-tuple `perms` is a valid `(n / 160000, 6)` permutation expander. -/
def isGoodPermTuple (n : Nat) (perms : List (List (Fin (n + 1)))) : Bool :=
  !(((List.range (n / 160000)).map (· + 1)).any fun s => isBadPermTupleAt n s perms)

private theorem length_filter_any_le {α β : Type} (xs : List α) (ys : List β) (f : β → α → Bool) :
    (xs.filter fun x => ys.any fun y => f y x).length ≤
      (ys.map fun y => (xs.filter (f y)).length).sum :=
  filter_any_le_sum xs ys f

/-- For `320000 ≤ n`, there exists an `8`-tuple `perms` of permutations on `Fin (n + 1)`
satisfying `isGoodPermTuple n perms = true`. -/
theorem exists_good_perm_tuple {n : Nat} (hn : 320000 ≤ n) :
    ∃ perms ∈ allTuples (allNodupTuples (List.finRange (n + 1)) (n + 1)) 8,
      isGoodPermTuple n perms = true := by
  let U := allNodupTuples (List.finRange (n + 1)) (n + 1)
  let Univ := allTuples U 8
  let r := n / 160000
  have hr_ge : 2 ≤ r := by dsimp only [r]; omega
  have hU_nd : U.Nodup := allNodupTuples_nodup (List.nodup_finRange (n + 1)) (n + 1)
  have hU_len : U.length = Nat.factorial (n + 1) := by
    rw [allNodupTuples_length (List.nodup_finRange (n + 1)), List.length_finRange]
    exact fallPow_self_eq_fact (n + 1)
  have hUniv_len : Univ.length = (Nat.factorial (n + 1)) ^ 8 := by
    rw [allTuples_length, hU_len]
  have hUniv_pos : 1 ≤ Univ.length := by
    rw [hUniv_len]; exact Nat.pow_pos (Nat.factorial_pos (n + 1))
  have hbad_s : ∀ s, 1 ≤ s → s ≤ r →
      2 ^ s * (Univ.filter (isBadPermTupleAt n s)).length ≤ Univ.length := by
    intro s hs1 hsr
    have h157 : 157464 * s ≤ n + 1 := by
      have : s ≤ n / 160000 := hsr
      have : 160000 * (n / 160000) ≤ n := Nat.mul_div_le n 160000
      omega
    let pairs := (subsetsOfLen s (List.finRange (n + 1))).flatMap fun I =>
      (subsetsOfLen (6 * s) (List.finRange (n + 1))).map fun T => (I, T)
    have hbad_eq : ∀ perms : List (List (Fin (n + 1))),
        isBadPermTupleAt n s perms = pairs.any fun p => perms.all fun π => permMapsInto n p.1 p.2 π := by
      intro perms
      dsimp only [isBadPermTupleAt, pairs]
      simp [List.any_flatMap, List.any_map, Function.comp_def]
    have hfilt : Univ.filter (isBadPermTupleAt n s) =
        Univ.filter fun perms => pairs.any fun p => perms.all fun π => permMapsInto n p.1 p.2 π :=
      filter_congr_eq_of _ fun perms _ => hbad_eq perms
    rw [hfilt]
    have hpair_bd : ∀ p ∈ pairs,
        (Univ.filter fun perms => perms.all fun π => permMapsInto n p.1 p.2 π).length ≤
          (Nat.choose (6 * s) s * Nat.factorial s * Nat.factorial (n + 1 - s)) ^ 8 := by
      intro p hp
      rcases List.mem_flatMap.mp hp with ⟨I, hI, h2⟩
      rcases List.mem_map.mp h2 with ⟨T, hT, rfl⟩
      obtain ⟨hI_len, hI_sub⟩ := (mem_subsetsOfLen_iff s (List.finRange (n + 1)) I).mp hI
      obtain ⟨hT_len, _⟩ := (mem_subsetsOfLen_iff (6 * s) (List.finRange (n + 1)) T).mp hT
      have hI_nd : I.Nodup := hI_sub.nodup (List.nodup_finRange (n + 1))
      have hIm : I.length ≤ n + 1 := by rw [hI_len]; omega
      have hsing := count_bad_perms_single (n + 1) I T hI_nd hIm
      rw [hI_len, hT_len, fallPow_eq_fact_mul_choose, Nat.mul_comm (Nat.factorial s) _,
        Nat.mul_assoc] at hsing
      have hctr := count_tuples_restricted U (permMapsInto n I T) 8 (fun _ => true)
      have hallpos : ∀ perms : List (List (Fin (n + 1))), perms ∈ Univ →
          (perms.all fun π => permMapsInto n I T π) = allPosOk (permMapsInto n I T) 8 (fun _ => true) perms := by
        intro perms hpm
        obtain ⟨hpl, _⟩ := (mem_allTuples_iff U 8 perms).mp hpm
        have haux : ∀ (k : Nat) (xs : List (List (Fin (n + 1)))), xs.length = k →
            xs.all (permMapsInto n I T) = allPosOk (permMapsInto n I T) k (fun _ => true) xs := by
          intro k xs
          induction k generalizing xs with
          | zero => intro h; cases xs with | nil => rfl | cons _ _ => cases h
          | succ k ih =>
              intro h; cases xs with
              | nil => cases h
              | cons x xs =>
                  simp only [List.all_cons, allPosOk, ↓reduceIte]
                  rw [ih xs (Nat.succ.inj h)]
        exact haux 8 perms hpl
      rw [filter_congr_eq_of Univ hallpos, hctr]
      have hcm8 : countMask 8 (fun _ => true) = 8 := rfl
      rw [hcm8, Nat.sub_self, Nat.pow_zero, Nat.mul_one]
      have hsing' : (U.filter (permMapsInto n I T)).length ≤
          Nat.choose (6 * s) s * Nat.factorial s * Nat.factorial (n + 1 - s) := by
        rw [← Nat.mul_assoc] at hsing
        exact hsing
      exact Nat.pow_le_pow_left hsing' 8
    have hsum := le_trans (length_filter_any_le Univ pairs fun p perms => perms.all fun π =>
        permMapsInto n p.1 p.2 π)
      (sum_map_le_const pairs _ _ hpair_bd)
    have hpairs_len : pairs.length = Nat.choose (n + 1) s * Nat.choose (n + 1) (6 * s) := by
      dsimp only [pairs]
      rw [length_flatMap_const_eq _ _ (Nat.choose (n + 1) (6 * s)) (fun _ _ => by
        rw [List.length_map, subsetsOfLen_length, List.length_finRange])]
      rw [subsetsOfLen_length, List.length_finRange]
    rw [hpairs_len] at hsum
    have hstep := permExpander_counting_step_bound hs1 h157
    have hfac_eq : Nat.choose (n + 1) s * (Nat.factorial s * Nat.factorial (n + 1 - s)) =
        Nat.factorial (n + 1) := by
      rw [← Nat.mul_assoc]
      exact Nat.choose_mul_factorial_mul_factorial (by omega : s ≤ n + 1)
    have hRHS_eq : (Nat.choose (n + 1) s) ^ 8 * (Nat.factorial s * Nat.factorial (n + 1 - s)) ^ 8 =
        Univ.length := by
      rw [← Nat.mul_pow, hfac_eq, hUniv_len]
    calc 2 ^ s * (Univ.filter fun perms => pairs.any fun p =>
            perms.all fun π => permMapsInto n p.1 p.2 π).length
        ≤ 2 ^ s * (Nat.choose (n + 1) s * Nat.choose (n + 1) (6 * s) *
            (Nat.choose (6 * s) s * Nat.factorial s * Nat.factorial (n + 1 - s)) ^ 8) :=
          Nat.mul_le_mul_left _ hsum
      _ = (2 ^ s * Nat.choose (n + 1) s * Nat.choose (n + 1) (6 * s) *
            (Nat.choose (6 * s) s) ^ 8) *
            (Nat.factorial s * Nat.factorial (n + 1 - s)) ^ 8 := by
          have hpow : (Nat.choose (6 * s) s * Nat.factorial s * Nat.factorial (n + 1 - s)) ^ 8 =
              (Nat.choose (6 * s) s) ^ 8 * (Nat.factorial s * Nat.factorial (n + 1 - s)) ^ 8 := by
            rw [Nat.mul_assoc, Nat.mul_pow]
          rw [hpow]; ring
      _ ≤ (Nat.choose (n + 1) s) ^ 8 * (Nat.factorial s * Nat.factorial (n + 1 - s)) ^ 8 :=
          Nat.mul_le_mul_right _ hstep
      _ = Univ.length := hRHS_eq
  have hbad_all : (Univ.filter fun perms => !isGoodPermTuple n perms).length < Univ.length := by
    have hcompl : ∀ perms : List (List (Fin (n + 1))),
        (!isGoodPermTuple n perms) = ((List.range r).map (· + 1)).any fun s => isBadPermTupleAt n s perms := by
      intro perms; simp [isGoodPermTuple, r]
    rw [filter_congr_eq_of Univ fun p _ => hcompl p]
    have hle := length_filter_any_le Univ ((List.range r).map (· + 1)) (fun s p => isBadPermTupleAt n s p)
    have hgeom := geom_sum_half_lt Univ.length hUniv_pos
      (fun s => (Univ.filter (isBadPermTupleAt n s)).length) r hbad_s
    simpa only [List.map_map, Function.comp_def] using lt_of_le_of_lt hle hgeom
  have hpos_good : 0 < (Univ.filter (isGoodPermTuple n)).length := by
    have hsum := list_filter_compl_len Univ (isGoodPermTuple n)
    omega
  cases hfg : Univ.filter (isGoodPermTuple n) with
  | nil => rw [hfg, List.length_nil] at hpos_good; cases hpos_good
  | cons perms _ =>
      have hmem := List.mem_filter.mp (by rw [hfg]; exact List.mem_cons_self)
      exact ⟨perms, hmem.1, hmem.2⟩

/-- Computable canonical `8`-tuple of permutations for `n ≥ 320000` (and `[]` below threshold). -/
def explicitExpanderPerms (n : Nat) : List (List (Fin (n + 1))) :=
  if 320000 ≤ n then
    ((allTuples (allNodupTuples (List.finRange (n + 1)) (n + 1)) 8).find?
      (isGoodPermTuple n)).getD []
  else []

/-- Explicit choice-free bounded-degree (`Δ ≤ 10`) two-sided bipartite expander on `(n + 1, n)`
carrying a staircase spine. -/
def explicitExpanderBipartiteGraph (n : Nat) : BipartitePHPGraph (n + 1) n :=
  graphOfPerms n (explicitExpanderPerms n)

/-- Every `explicitExpanderBipartiteGraph n` carries a staircase matching spine. -/
theorem explicitExpanderBipartiteGraph_spine (n : Nat) :
    HasStaircaseSpine (explicitExpanderBipartiteGraph n) :=
  graphOfPerms_hasStaircaseSpine n (explicitExpanderPerms n)

private theorem explicitExpanderPerms_spec {n : Nat} (hn : 320000 ≤ n) :
    explicitExpanderPerms n ∈ allTuples (allNodupTuples (List.finRange (n + 1)) (n + 1)) 8 ∧
    isGoodPermTuple n (explicitExpanderPerms n) = true := by
  let Univ := allTuples (allNodupTuples (List.finRange (n + 1)) (n + 1)) 8
  obtain ⟨p, hp_in, hp_good⟩ := exists_good_perm_tuple hn
  have hex : (Univ.find? (isGoodPermTuple n)).isSome = true :=
    List.find?_isSome.mpr ⟨p, hp_in, hp_good⟩
  cases hf : Univ.find? (isGoodPermTuple n) with
  | none => rw [hf] at hex; cases hex
  | some q =>
      have hq_in : q ∈ Univ := List.mem_of_find?_eq_some hf
      have hq_good : isGoodPermTuple n q = true := List.find?_some hf
      dsimp only [explicitExpanderPerms]
      simp only [hn, ↓reduceIte]
      change (Univ.find? (isGoodPermTuple n)).getD [] ∈ Univ ∧
        isGoodPermTuple n ((Univ.find? (isGoodPermTuple n)).getD []) = true
      rw [hf]
      exact ⟨hq_in, hq_good⟩

/-- Every `explicitExpanderBipartiteGraph n` has two-sided bounded degree `≤ 10`. -/
theorem explicitExpanderBipartiteGraph_maxDegree (n : Nat) :
    (explicitExpanderBipartiteGraph n).MaxDegree 10 := by
  by_cases hn : 320000 ≤ n
  · obtain ⟨hp_in, _⟩ := explicitExpanderPerms_spec hn
    obtain ⟨hpl, hpu⟩ := (mem_allTuples_iff _ 8 _).mp hp_in
    have hm := graphOfPerms_maxDegree (explicitExpanderPerms n) hpu
    simpa only [explicitExpanderBipartiteGraph, hpl] using hm
  · have hm := graphOfPerms_maxDegree (n := n) [] (fun _ h => by cases h)
    have hdeg : (graphOfPerms n (explicitExpanderPerms n)).MaxDegree 2 := by
      simpa only [explicitExpanderPerms, hn, ↓reduceIte, List.length_nil] using hm
    exact ⟨fun i => le_trans (hdeg.1 i) (by decide), fun j => le_trans (hdeg.2 j) (by decide)⟩

private theorem pad_sublist_of_sublist_len_le {α : Type} [DecidableEq α] :
    ∀ (univ : List α), univ.Nodup →
      ∀ (S : List α) (k : Nat), S.Sublist univ → S.length ≤ k → k ≤ univ.length →
        ∃ T : List α, T.Sublist univ ∧ T.length = k ∧ ∀ x ∈ S, x ∈ T := by
  intro univ hnd
  have hgen : ∀ (u : List α), u.Nodup →
      ∀ (S : List α) (k : Nat), S.Sublist u → S.length ≤ k → k ≤ u.length →
        ∃ T : List α, T.Sublist u ∧ T.length = k ∧ ∀ x ∈ S, x ∈ T := by
    intro u hndu
    induction u with
    | nil =>
        intro S k hsub hle hk
        cases hsub
        have hk0 : k = 0 := by simp at hk; exact hk
        subst hk0; exact ⟨[], List.Sublist.refl _, rfl, fun _ h => by cases h⟩
    | cons a as ih =>
        intro S k hsub hle hk
        obtain ⟨_, has_nd⟩ := List.nodup_cons.mp hndu
        cases hsub with
        | cons _ hsub' =>
            by_cases hk_lt : k ≤ as.length
            · obtain ⟨T, hTsub, hTlen, hTin⟩ := ih has_nd S k hsub' hle hk_lt
              exact ⟨T, List.Sublist.cons a hTsub, hTlen, hTin⟩
            · have hk_eq : k = as.length + 1 := by simp at hk; omega
              obtain ⟨T, hTsub, hTlen, hTin⟩ := ih has_nd S as.length hsub' hsub'.length_le (le_refl _)
              exact ⟨a :: T, List.Sublist.cons_cons a hTsub, by simp [hTlen, hk_eq],
                fun x hx => List.mem_cons_of_mem a (hTin x hx)⟩
        | cons_cons _ hsub' =>
            rcases Nat.eq_zero_or_pos k with rfl | hkpos
            · simp at hle
            · obtain ⟨T, hTsub, hTlen, hTin⟩ :=
                ih has_nd _ (k - 1) hsub' (by simp at hle; omega) (by simp at hk; omega)
              refine ⟨a :: T, List.Sublist.cons_cons a hTsub, by simp [hTlen]; omega, fun x hx => ?_⟩
              rcases List.mem_cons.mp hx with rfl | hx'
              · exact List.mem_cons_self
              · exact List.mem_cons_of_mem a (hTin x hx')
  exact hgen univ hnd

/-- For `320000 ≤ n`, `explicitExpanderBipartiteGraph n` is an `(n / 160000, 6)`-vertex expander
and therefore an `(n / 160000, 2)`-boundary expander. -/
theorem explicitExpanderBipartiteGraph_boundary_expander {n : Nat} (hn : 320000 ≤ n) :
    IsVertexExpander (bipartiteGraphMat (explicitExpanderBipartiteGraph n)) (n / 160000) 6 ∧
    IsBoundaryExpander (bipartiteGraphMat (explicitExpanderBipartiteGraph n)) (n / 160000) 2 := by
  let G := explicitExpanderBipartiteGraph n
  have hv : IsVertexExpander (bipartiteGraphMat G) (n / 160000) 6 := by
    intro I hInd hIlen
    rcases Nat.eq_zero_or_pos I.length with hs0 | hspos
    · rw [hs0]; simp
    · obtain ⟨hp_in, hp_good⟩ := explicitExpanderPerms_spec hn
      have h6s_le : 6 * I.length ≤ n + 1 := by
        have : I.length ≤ n / 160000 := hIlen
        have : 160000 * (n / 160000) ≤ n := Nat.mul_div_le n 160000
        omega
      let I' := (List.finRange (n + 1)).filter fun i => memBool i I
      have hI'_sub : I'.Sublist (List.finRange (n + 1)) := List.filter_sublist
      have hI'_nd : I'.Nodup := (List.nodup_finRange (n + 1)).filter _
      have hI'_mem : ∀ i, i ∈ I' ↔ i ∈ I := fun i => by
        simp [I', List.mem_filter, List.mem_finRange, memBool_iff_mem_here]
      have hI'_len : I'.length = I.length := by
        apply Nat.le_antisymm
        · exact nodup_length_le_of_subset _ _ hI'_nd fun x hx => (hI'_mem x).mp hx
        · exact nodup_length_le_of_subset _ _ hInd fun x hx => (hI'_mem x).mpr hx
      have hI'_in : I' ∈ subsetsOfLen I.length (List.finRange (n + 1)) :=
        (mem_subsetsOfLen_iff I.length (List.finRange (n + 1)) I').mpr ⟨hI'_len, hI'_sub⟩
      by_contra hlt
      have hN_lt : (neighbors (bipartiteGraphMat G) I).length ≤ 6 * I.length - 1 := by omega
      let S₀ := Fin.last n :: (neighbors (bipartiteGraphMat G) I).map Fin.castSucc
      let T₀ := (List.finRange (n + 1)).filter fun v => memBool v S₀
      have hT₀_sub : T₀.Sublist (List.finRange (n + 1)) := List.filter_sublist
      have hT₀_len : T₀.length ≤ 6 * I.length := by
        have h1 : T₀.length ≤ S₀.length :=
          nodup_length_le_of_subset _ _ ((List.nodup_finRange (n + 1)).filter _) fun x hx =>
            memBool_iff_mem_here.mp (List.mem_filter.mp hx).2
        have hS₀_len : S₀.length ≤ 6 * I.length := by
          dsimp only [S₀]; rw [List.length_cons, List.length_map]; omega
        exact le_trans h1 hS₀_len
      obtain ⟨T, hT_sub, hT_len, hT_cov⟩ := pad_sublist_of_sublist_len_le (List.finRange (n + 1))
        (List.nodup_finRange (n + 1)) T₀ (6 * I.length) hT₀_sub hT₀_len
        (by rw [List.length_finRange]; exact h6s_le)
      have hT_in : T ∈ subsetsOfLen (6 * I.length) (List.finRange (n + 1)) :=
        (mem_subsetsOfLen_iff (6 * I.length) (List.finRange (n + 1)) T).mpr ⟨hT_len, hT_sub⟩
      have hbad_mem : ∀ π ∈ explicitExpanderPerms n, permMapsInto n I' T π = true := by
        intro π hπ
        rw [permMapsInto, List.all_eq_true]
        intro i hi
        rw [memBool_iff_mem_here]
        let v := π.getD i.val ⟨0, Nat.succ_pos n⟩
        have hv_in_S₀ : v ∈ S₀ := by
          by_cases hvn : v.val < n
          · right
            refine List.mem_map.mpr ⟨⟨v.val, hvn⟩, ?_, Fin.ext rfl⟩
            refine (mem_neighbors_iff (bipartiteGraphMat G) I ⟨v.val, hvn⟩).mpr
              ⟨i, (hI'_mem i).mp hi, ?_⟩
            dsimp only [bipartiteGraphMat, G, explicitExpanderBipartiteGraph, graphOfPerms, adjOfPerms]
            simp only [Bool.or_eq_true]
            right
            exact List.any_eq_true.mpr ⟨π, hπ, decide_eq_true rfl⟩
          · have hv_eq : v = Fin.last n := Fin.ext (by simp [Fin.last]; have := v.isLt; omega)
            dsimp only [S₀]
            rw [hv_eq]
            exact List.mem_cons_self
        exact hT_cov v (List.mem_filter.mpr ⟨List.mem_finRange v, memBool_iff_mem_here.mpr hv_in_S₀⟩)
      have hbad_s : isBadPermTupleAt n I.length (explicitExpanderPerms n) = true := by
        dsimp only [isBadPermTupleAt]
        exact List.any_eq_true.mpr ⟨I', hI'_in,
          List.any_eq_true.mpr ⟨T, hT_in, List.all_eq_true.mpr hbad_mem⟩⟩
      have hnotgood : isGoodPermTuple n (explicitExpanderPerms n) = false := by
        dsimp only [isGoodPermTuple]
        rw [Bool.not_eq_false']
        refine List.any_eq_true.mpr ⟨I.length, ?_, hbad_s⟩
        refine List.mem_map.mpr ⟨I.length - 1, List.mem_range.mpr (by omega), by omega⟩
      rw [hp_good] at hnotgood
      cases hnotgood
  have hwt : HasBoundedRowWeight (bipartiteGraphMat G) 10 := fun i => by
    have hd := (explicitExpanderBipartiteGraph_maxDegree n).1 i
    have hrow : rowSupport (bipartiteGraphMat G) i = (List.finRange n).filter (G.adj i) := rfl
    rw [hrow, ← pigeonEdges_length_eq_filter G i]
    exact hd
  exact ⟨hv, by simpa using vertexExpander_to_boundaryExpander (bipartiteGraphMat G) hwt hv⟩

/-! ## Section 3: Exponential `DAGRes` LB & Constant-Degree All-Field Algebraic Collapse -/

/-- Explicit exponential lower bound constant `150000000000000` (`≥ 160 * 9 * 320000 ^ 2`) for
`explicitExpanderGraphPHP_dagRes_exp_lb`. -/
def expGraphResConst : Nat := 150000000000000

/-- **Unconditional `2^{Ω(n)}` `DAGRes` Lower Bound on `graphBijectivePHPCNF (explicitExpanderBipartiteGraph n)`:**
for every `6400000 ≤ n`, every `DAGRes` refutation has width at least `2 * ((n / 160000) / 2 + 1)`
and size at least `2 ^ (n / 150000000000000)`. -/
theorem explicitExpanderGraphPHP_dagRes_exp_lb {n : Nat} (hn : 6400000 ≤ n) :
    (∀ π : DAGResProof (graphBijectivePHPCNF (explicitExpanderBipartiteGraph n)),
      2 * ((n / 160000) / 2 + 1) ≤ π.width) ∧
    (∀ π : DAGResProof (graphBijectivePHPCNF (explicitExpanderBipartiteGraph n)),
      2 ^ (n / expGraphResConst) ≤ π.size) := by
  have hn32 : 320000 ≤ n := by omega
  have hexp := (explicitExpanderBipartiteGraph_boundary_expander hn32).2
  have hr2 : 2 ≤ n / 160000 := by omega
  have hrn : n / 160000 ≤ n := Nat.div_le_self n 160000
  obtain ⟨hw, hsz⟩ := graphBijectivePHPCNF_bsw_width_and_dagRes_lb
    (explicitExpanderBipartiteGraph n) (explicitExpanderBipartiteGraph_spine n)
    (explicitExpanderBipartiteGraph_maxDegree n) hr2 hrn hexp
  refine ⟨hw, fun π => ?_⟩
  have hpi := hsz π
  have hmax : max 10 2 = 10 := by decide
  rw [hmax] at hpi
  have hdiv_le : n / expGraphResConst ≤
      (2 * ((n / 160000) / 2 + 1) - 10) ^ 2 / (8 * (10 * (n + 1))) := by
    have hnum : n / 320000 ≤ 2 * ((n / 160000) / 2 + 1) - 10 := by
      have h1 : n - 160000 < 160000 * (n / 160000) + 1 := by
        have := Nat.div_add_mod n 160000; have := Nat.mod_lt n (by decide : 0 < 160000); omega
      have h2 : n / 160000 ≤ 2 * ((n / 160000) / 2 + 1) := by omega
      have h3 : 20 ≤ n / 160000 := by omega
      omega
    have hden : 8 * (10 * (n + 1)) ≤ 160 * n := by omega
    have hcore : (n / expGraphResConst) * (160 * n) ≤ (n / 320000) ^ 2 := by
      have hdiv_s : (n / expGraphResConst) * expGraphResConst ≤ n :=
        Nat.div_mul_le_self n expGraphResConst
      have hn_eq : 320000 * (n / 320000) ≤ n := Nat.mul_div_le n 320000
      have hn_sub : n - 320000 ≤ 320000 * (n / 320000) := by
        have := Nat.div_add_mod n 320000; have := Nat.mod_lt n (by decide : 0 < 320000); omega
      have hhalf : n ≤ 3 * (320000 * (n / 320000)) := by omega
      have h1 : (n / expGraphResConst) * (160 * 9 * (320000 ^ 2)) ≤ n := by
        have hc : 160 * 9 * 320000 ^ 2 ≤ expGraphResConst := by decide
        exact le_trans (Nat.mul_le_mul_left _ hc) hdiv_s
      have h1' : (n / expGraphResConst) * (160 * n) * (9 * 320000 ^ 2) ≤ n * n := by
        calc (n / expGraphResConst) * (160 * n) * (9 * 320000 ^ 2)
            = ((n / expGraphResConst) * (160 * 9 * 320000 ^ 2)) * n := by ring
          _ ≤ n * n := Nat.mul_le_mul_right n h1
      have h9 : n * n ≤ (n / 320000) ^ 2 * (9 * 320000 ^ 2) := by
        calc n * n ≤ (3 * (320000 * (n / 320000))) * (3 * (320000 * (n / 320000))) :=
              Nat.mul_le_mul hhalf hhalf
          _ = (n / 320000) ^ 2 * (9 * 320000 ^ 2) := by ring
      exact Nat.le_of_mul_le_mul_right (le_trans h1' h9) (by decide : 0 < 9 * 320000 ^ 2)
    have hnum_sq : (n / 320000) ^ 2 ≤ (2 * ((n / 160000) / 2 + 1) - 10) ^ 2 :=
      Nat.pow_le_pow_left hnum 2
    have hden_pos : 0 < 8 * (10 * (n + 1)) := by omega
    exact (Nat.le_div_iff_mul_le hden_pos).mpr
      (le_trans (Nat.mul_le_mul_left _ hden) (le_trans hcore hnum_sq))
  exact le_trans (Nat.pow_le_pow_right Nat.two_pos hdiv_le) hpi

/-- **Polynomial-Size Proof Transfer Across `PSimulates` (`poly_proof_of_pSimulates_fam`):**
if `S` `p`-simulates `T` and `T` refutes CNF family `F_fam n` in polynomial size `≤ C_T * (n + 2) ^ d`,
then `S` refutes `F_fam n` in polynomial size `≤ C_S * (n + 2) ^ d_S`. -/
theorem poly_proof_of_pSimulates_fam {S T : CNFProofSystem} (hsim : PSimulates S T)
    (V : Nat → Nat) (F_fam : (n : Nat) → CNF (V n))
    {C_v C_s C_T d : Nat} (hd : 1 ≤ d)
    (hV : ∀ n, V n ≤ C_v * (n + 2))
    (hcs : ∀ n, cnfSize (F_fam n) ≤ C_s * (n + 2))
    (hpoly : ∀ n, ∃ π : T.Proof (F_fam n), T.size π ≤ C_T * (n + 2) ^ d) :
    ∃ C_S d_S : Nat, 1 ≤ d_S ∧
      ∀ n, ∃ π' : S.Proof (F_fam n), S.size π' ≤ C_S * (n + 2) ^ d_S := by
  obtain ⟨c, k, htr⟩ := hsim
  let K := max 1 k
  let A := C_T + C_s + C_v + 1
  refine ⟨c * A ^ K, d * K, Nat.mul_pos hd (by dsimp only [K]; omega), fun n => ?_⟩
  obtain ⟨π, hπ⟩ := hpoly n
  obtain ⟨π', hπ'⟩ := htr π
  refine ⟨π', ?_⟩
  have h1_pow : n + 2 ≤ (n + 2) ^ d := Nat.le_self_pow (by omega) (n + 2)
  have hcs' : cnfSize (F_fam n) ≤ C_s * (n + 2) ^ d :=
    le_trans (hcs n) (Nat.mul_le_mul_left C_s h1_pow)
  have hV' : V n ≤ C_v * (n + 2) ^ d :=
    le_trans (hV n) (Nat.mul_le_mul_left C_v h1_pow)
  have hZ : T.size π + cnfSize (F_fam n) + V n + 2 ≤ A * (n + 2) ^ d := by
    have h2 : 2 ≤ 1 * (n + 2) ^ d := by rw [Nat.one_mul]; omega
    calc T.size π + cnfSize (F_fam n) + V n + 2
        ≤ C_T * (n + 2) ^ d + C_s * (n + 2) ^ d + C_v * (n + 2) ^ d + 1 * (n + 2) ^ d := by omega
      _ = A * (n + 2) ^ d := by dsimp only [A]; ring
  have hZ1 : 1 ≤ T.size π + cnfSize (F_fam n) + V n + 2 := by omega
  have hZk : (T.size π + cnfSize (F_fam n) + V n + 2) ^ k ≤
      (T.size π + cnfSize (F_fam n) + V n + 2) ^ K :=
    Nat.pow_le_pow_right hZ1 (le_max_right 1 k)
  calc S.size π' ≤ c * (T.size π + cnfSize (F_fam n) + V n + 2) ^ k := hπ'
    _ ≤ c * (T.size π + cnfSize (F_fam n) + V n + 2) ^ K := Nat.mul_le_mul_left c hZk
    _ ≤ c * (A * (n + 2) ^ d) ^ K := Nat.mul_le_mul_left c (Nat.pow_le_pow_left hZ K)
    _ = (c * A ^ K) * (n + 2) ^ (d * K) := by rw [Nat.mul_pow, ← Nat.pow_mul, Nat.mul_assoc]

/-- **All-Ring Linear-Size Constant-Degree Collapse of `explicitExpanderBipartiteGraph n`:**
over *every* nontrivial commutative ring `R`, `graphBijectivePHPCNF (explicitExpanderBipartiteGraph n)`
has width `≤ 10`, linear CNF size `≤ 2222 * (n + 2)`, linear-size degree-`≤ 10` `NSProof R`,
and linear-size `AlgNSRefutation R` certificates. -/
theorem explicitExpanderGraphPHP_ns_pc_collapse (R : Type) [CommRing R] [Nontrivial R] (n : Nat) :
    let cnf := graphBijectivePHPCNF (explicitExpanderBipartiteGraph n)
    cnf.Unsatisfiable ∧
    (∀ c ∈ cnf, c.length ≤ 10) ∧
    cnfSize cnf ≤ 2222 * (n + 2) ∧
    (∃ π_NS : (nsCNFSystem R).Proof cnf, (nsCNFSystem R).size π_NS ≤ 2500000 * (n + 2)) ∧
    (∃ π_ANS : (algNSCNFSystem R).Proof cnf, (algNSCNFSystem R).size π_ANS ≤ 2600000000 * (n + 2)) := by
  intro cnf
  have hcol := graphBijectivePHPCNF_ns_and_pc_collapse R (explicitExpanderBipartiteGraph n)
    (explicitExpanderBipartiteGraph_maxDegree n)
  have hmax : max 10 2 = 10 := by decide
  rw [hmax] at hcol
  obtain ⟨hu, hw, hcs, ⟨π_NS, _, hns_sz⟩, _⟩ := hcol
  have hcs' : cnfSize cnf ≤ 2222 * (n + 2) := by
    have : (2 * n + 1) * (1 + 10 * 10) * (10 + 1) ≤ 2222 * (n + 2) := by omega
    exact le_trans hcs this
  have hns' : (nsCNFSystem R).size π_NS ≤ 2500000 * (n + 2) := by
    have hval : 3 + 2 * 10 + 10 * 10 * (10 + 2) * 2 ^ 10 = 1228823 := by decide
    have hns_sz' : π_NS.size ≤ (2 * n + 1) * 1228823 := by simpa only [hval] using hns_sz
    have : (2 * n + 1) * 1228823 ≤ 2500000 * (n + 2) := by omega
    exact le_trans hns_sz' this
  have hans_bd := ns_to_algNS_size_le π_NS 10 hw
  have hans' : (algNSCNFSystem R).size (ns_to_algNS π_NS) ≤ 2600000000 * (n + 2) := by
    calc (algNSCNFSystem R).size (ns_to_algNS π_NS)
        ≤ (2 ^ 10 + 2) * π_NS.size := hans_bd
      _ = 1026 * π_NS.size := by rfl
      _ ≤ 1026 * (2500000 * (n + 2)) := Nat.mul_le_mul_left 1026 hns'
      _ ≤ 2600000000 * (n + 2) := by omega
  exact ⟨hu, hw, hcs', ⟨π_NS, hns'⟩, ⟨ns_to_algNS π_NS, hans'⟩⟩

/-- Uniform polynomial-size algebraic refutation family on `graphBijectivePHPCNF (explicitExpanderBipartiteGraph n)`
across `NS_R`, `AlgNS_R`, `PC_R`, and `PCR_R` over *every* nontrivial commutative ring `R`. -/
theorem explicitExpanderGraphPHP_algebraic_poly_all_rings (R : Type) [CommRing R] [Nontrivial R] :
    (∀ n, ∃ π : (nsCNFSystem R).Proof (graphBijectivePHPCNF (explicitExpanderBipartiteGraph n)),
      (nsCNFSystem R).size π ≤ 2500000 * (n + 2) ^ 1) ∧
    (∀ n, ∃ π : (algNSCNFSystem R).Proof (graphBijectivePHPCNF (explicitExpanderBipartiteGraph n)),
      (algNSCNFSystem R).size π ≤ 2600000000 * (n + 2) ^ 1) ∧
    (∃ C d : Nat, 1 ≤ d ∧ ∀ n,
      ∃ π : (pcCNFSystem R).Proof (graphBijectivePHPCNF (explicitExpanderBipartiteGraph n)),
        (pcCNFSystem R).size π ≤ C * (n + 2) ^ d) ∧
    (∃ C d : Nat, 1 ≤ d ∧ ∀ n,
      ∃ π : (pcrCNFSystem R).Proof (graphBijectivePHPCNF (explicitExpanderBipartiteGraph n)),
        (pcrCNFSystem R).size π ≤ C * (n + 2) ^ d) := by
  let V : Nat → Nat := fun n => (explicitExpanderBipartiteGraph n).numEdges
  let F_fam : (n : Nat) → CNF (V n) := fun n =>
    graphBijectivePHPCNF (explicitExpanderBipartiteGraph n)
  have hV : ∀ n, V n ≤ 10 * (n + 2) := fun n => by
    have h1 := (explicitExpanderBipartiteGraph n).numEdges_le (explicitExpanderBipartiteGraph_maxDegree n).1
    dsimp only [V]
    omega
  have hcs : ∀ n, cnfSize (F_fam n) ≤ 2222 * (n + 2) := fun n =>
    (explicitExpanderGraphPHP_ns_pc_collapse R n).2.2.1
  have hns : ∀ n, ∃ π : (nsCNFSystem R).Proof (F_fam n),
      (nsCNFSystem R).size π ≤ 2500000 * (n + 2) ^ 1 := fun n => by
    simpa only [Nat.pow_one] using (explicitExpanderGraphPHP_ns_pc_collapse R n).2.2.2.1
  have hans : ∀ n, ∃ π : (algNSCNFSystem R).Proof (F_fam n),
      (algNSCNFSystem R).size π ≤ 2600000000 * (n + 2) ^ 1 := fun n => by
    simpa only [Nat.pow_one] using (explicitExpanderGraphPHP_ns_pc_collapse R n).2.2.2.2
  exact ⟨hns, hans,
    poly_proof_of_pSimulates_fam (pc_p_simulates_algNS R) V F_fam (by decide) hV hcs hans,
    poly_proof_of_pSimulates_fam (pcr_p_simulates_algNS R) V F_fam (by decide) hV hcs hans⟩

/-! ## Section 4: `wideDisjCNF` & All-Field `DAGRes` vs. `{NS_F, AlgNS_F, PC_F, PCR_F}` Separations -/

/-- Wide positive disjunction clause `x_0 ∨ x_1 ∨ ... ∨ x_{n - 1}` over `n` variables. -/
def widePosClause (n : Nat) : Clause n :=
  (List.finRange n).map fun v => ⟨v, true⟩

/-- Wide-disjunction unsatisfiable CNF `(x_0 ∨ ... ∨ x_{n-1}) ∧ ∧_v ¬x_v` (`n + 1` clauses). -/
def wideDisjCNF (n : Nat) : CNF n :=
  widePosClause n :: (List.finRange n).map fun v => [⟨v, false⟩]

/-- `wideDisjCNF n` has linear syntactic size `≤ 4 * (n + 2)`. -/
theorem wideDisjCNF_cnfSize_le (n : Nat) : cnfSize (wideDisjCNF n) ≤ 4 * (n + 2) := by
  have hmap : ∀ xs : List (Fin n),
      cnfSize (xs.map fun v => ([⟨v, false⟩] : Clause n)) = 2 * xs.length := by
    intro xs
    induction xs with
    | nil => rfl
    | cons _ _ ih => simp [cnfSize, ih]; omega
  dsimp only [wideDisjCNF, cnfSize, widePosClause]
  rw [hmap, List.length_map, List.length_finRange]
  omega

private def wideSuffixClause (n k : Nat) : Clause n :=
  ((List.finRange n).filter fun v => decide (k ≤ v.val)).map fun v => ⟨v, true⟩

private def wideChainSteps (n : Nat) : Nat → List (DAGResStep n)
  | 0 => [.axiomClause (widePosClause n)]
  | k + 1 =>
      if hk : k < n then
        wideChainSteps n k ++
          [.axiomClause [⟨⟨k, hk⟩, false⟩],
           .resolve ⟨k, hk⟩ (2 * k) (2 * k + 1) (wideSuffixClause n (k + 1))]
      else wideChainSteps n k

private theorem wideChainSteps_spec (n : Nat) :
    ∀ k ≤ n,
      let steps := wideChainSteps n k
      dagStepsValid (wideDisjCNF n) [] steps = true ∧
      steps.length = 2 * k + 1 ∧
      (steps.map DAGResStep.clause).getLast? = some (wideSuffixClause n k)
  | 0, _ => by
      have h0 : widePosClause n = wideSuffixClause n 0 := by
        dsimp only [widePosClause, wideSuffixClause]
        rw [List.filter_eq_self.mpr fun _ _ => decide_eq_true (Nat.zero_le _)]
      have hmem : widePosClause n ∈ wideDisjCNF n := List.mem_cons_self
      rw [← h0]
      simp [wideChainSteps, dagStepsValid, DAGResStep.isValid, DAGResStep.clause, hmem]
  | k + 1, hk => by
      have hkn : k < n := by omega
      obtain ⟨ih_v, ih_l, ih_last⟩ := wideChainSteps_spec n k (by omega)
      let steps := wideChainSteps n k
      let cl := wideSuffixClause n k
      let cl' := wideSuffixClause n (k + 1)
      let prev := steps.map DAGResStep.clause
      have hprev_len : prev.length = 2 * k + 1 := by
        dsimp only [prev]; rw [List.length_map]; exact ih_l
      have h2k_eq : prev[2 * k]? = some cl := by
        rw [List.getLast?_eq_getElem? (l := prev)] at ih_last
        simpa only [hprev_len, Nat.add_sub_cancel] using ih_last
      let v : Fin n := ⟨k, hkn⟩
      let s1 : DAGResStep n := .axiomClause [⟨v, false⟩]
      let s2 : DAGResStep n := .resolve v (2 * k) (2 * k + 1) cl'
      have hs1_mem : ([⟨v, false⟩] : Clause n) ∈ wideDisjCNF n :=
        List.mem_cons_of_mem _ (List.mem_map.mpr ⟨v, List.mem_finRange v, rfl⟩)
      have hs1_v : s1.isValid (wideDisjCNF n) prev = true := by
        simp [s1, DAGResStep.isValid, hs1_mem]
      let nextPrev := prev ++ [s1.clause]
      have h2k_in : nextPrev[2 * k]? = some cl := by
        dsimp only [nextPrev]
        rw [List.getElem?_append_left (by omega), h2k_eq]
      have h2k1_in : nextPrev[2 * k + 1]? = some [⟨v, false⟩] := by
        dsimp only [nextPrev]
        rw [List.getElem?_append_right (by omega), hprev_len, Nat.sub_self]
        rfl
      have hv_cl : (⟨v, true⟩ : Lit n) ∈ cl := by
        dsimp only [cl, wideSuffixClause]
        exact List.mem_map.mpr ⟨v, List.mem_filter.mpr ⟨List.mem_finRange v, decide_eq_true (le_refl k)⟩, rfl⟩
      have hcl_sub : cl.all (fun lt => decide (lt = ⟨v, true⟩) || decide (lt ∈ cl')) = true := by
        rw [List.all_eq_true]
        intro lt hlt
        obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hlt
        have huk : k ≤ u.val := of_decide_eq_true (List.mem_filter.mp hu).2
        simp only [Bool.or_eq_true, decide_eq_true_eq]
        by_cases heq : u.val = k
        · left; exact congrArg (fun x => (⟨x, true⟩ : Lit n)) (Fin.ext heq)
        · right
          refine List.mem_map.mpr ⟨u, List.mem_filter.mpr ⟨List.mem_finRange u, ?_⟩, rfl⟩
          exact decide_eq_true (by omega)
      have hs2_v : s2.isValid (wideDisjCNF n) nextPrev = true := by
        simp [s2, DAGResStep.isValid, h2k_in, h2k1_in, hv_cl, hcl_sub]
      have hv_all : dagStepsValid (wideDisjCNF n) [] (steps ++ [s1, s2]) = true := by
        rw [dagStepsValid_append_eq, Bool.and_eq_true]
        refine ⟨ih_v, ?_⟩
        dsimp only [dagStepsValid]
        rw [List.nil_append, Bool.and_eq_true, Bool.and_eq_true]
        exact ⟨hs1_v, hs2_v, rfl⟩
      have hdef : wideChainSteps n (k + 1) = steps ++ [s1, s2] := by
        dsimp only [wideChainSteps]; split_ifs; rfl
      rw [hdef]
      refine ⟨hv_all, ?_, ?_⟩
      · simp [steps, ih_l]; omega
      · dsimp only [s2, cl']; simp [List.getLast?_append, DAGResStep.clause]
where
  dagStepsValid_append_eq {m : Nat} (cnf : CNF m) (s₁ s₂ : List (DAGResStep m))
      (prev : List (Clause m)) :
      dagStepsValid cnf prev (s₁ ++ s₂) =
        (dagStepsValid cnf prev s₁ && dagStepsValid cnf (prev ++ s₁.map DAGResStep.clause) s₂) := by
    induction s₁ generalizing prev with
    | nil => simp [dagStepsValid]
    | cons s ss ih =>
        simp only [List.cons_append, dagStepsValid, List.map_cons, ih, List.append_assoc,
          List.nil_append, Bool.and_assoc]

/-- **Linear-Size `DAGRes` Refutation of `wideDisjCNF n`:**
`wideDisjCNF n` has an explicit `DAGResProof` of size `2 * n + 1 ≤ 2 * (n + 2)`. -/
theorem wideDisjCNF_dagRes_linear (n : Nat) :
    ∃ π : DAGResProof (wideDisjCNF n), π.size ≤ 2 * (n + 2) := by
  obtain ⟨hv, hl, hlast⟩ := wideChainSteps_spec n n (le_refl n)
  have hne : wideChainSteps n n ≠ [] := by intro h; rw [h, List.length_nil] at hl; omega
  have hnil : wideSuffixClause n n = [] := by
    dsimp only [wideSuffixClause]
    rw [list_filter_eq_nil_of_all_false fun v _ => decide_eq_false (by omega)]
    rfl
  have hlast' : ((wideChainSteps n n).getLast hne).clause = [] := by
    have hmap : ((wideChainSteps n n).map DAGResStep.clause).getLast? =
        some ((wideChainSteps n n).getLast hne).clause := by
      rw [List.getLast?_eq_some_getLast (by simp [hne]), List.getLast_map]
    rw [hlast] at hmap
    exact (Option.some.inj hmap).symm.trans hnil
  exact ⟨⟨wideChainSteps n n, hv, hne, hlast'⟩, by dsimp only [DAGResProof.size]; omega⟩

private noncomputable def monoOfFinset {n : Nat} (t : Finset (Fin n)) : Fin n →₀ Nat :=
  ∑ i ∈ t, Finsupp.single i (1 : Nat)

private theorem monoOfFinset_apply {n : Nat} (t : Finset (Fin n)) (i : Fin n) :
    monoOfFinset t i = if i ∈ t then 1 else 0 := by
  dsimp only [monoOfFinset]
  induction t using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
      rw [Finset.sum_insert ha, Finsupp.add_apply, Finsupp.single_apply, ih]
      by_cases hia : i = a
      · subst hia; simp [ha]
      · simp [hia, Ne.symm hia]

private theorem monoOfFinset_inj {n : Nat} {t₁ t₂ : Finset (Fin n)}
    (h : monoOfFinset t₁ = monoOfFinset t₂) : t₁ = t₂ := by
  ext i
  have hi := congrArg (fun f => f i) h
  rw [monoOfFinset_apply, monoOfFinset_apply] at hi
  by_cases h1 : i ∈ t₁ <;> by_cases h2 : i ∈ t₂ <;> simp_all

private theorem mvMonomial_neg {R : Type} [CommRing R] {σ : Type} (e : σ →₀ Nat) (r : R) :
    -MvPolynomial.monomial e r = MvPolynomial.monomial e (-r) :=
  (map_neg (MvPolynomial.monomial e) r).symm

private theorem prod_one_sub_X_expansion {R : Type} [CommRing R] {n : Nat}
    (s : Finset (Fin n)) :
    ∏ i ∈ s, ((1 : MvPolynomial (Fin n) R) - MvPolynomial.X i) =
      ∑ t ∈ s.powerset, MvPolynomial.monomial (monoOfFinset t) ((-1 : R) ^ t.card) := by
  induction s using Finset.induction_on with
  | empty => simp [monoOfFinset, MvPolynomial.monomial_zero']
  | @insert a s ha ih =>
      rw [Finset.prod_insert ha, ih, sub_mul, one_mul, Finset.mul_sum]
      have hpow : (insert a s).powerset = s.powerset ∪ s.powerset.image (insert a) :=
        Finset.powerset_insert s a
      have hdisj : Disjoint s.powerset (s.powerset.image (insert a)) := by
        rw [Finset.disjoint_left]
        intro t ht him
        obtain ⟨u, _, rfl⟩ := Finset.mem_image.mp him
        exact ha (Finset.mem_powerset.mp ht (Finset.mem_insert_self a u))
      rw [hpow, Finset.sum_union hdisj, sub_eq_add_neg, ← Finset.sum_neg_distrib]
      congr 1
      rw [Finset.sum_image (fun t₁ ht₁ t₂ ht₂ heq => by
        have ha1 : a ∉ t₁ := fun h => ha (Finset.mem_powerset.mp ht₁ h)
        have ha2 : a ∉ t₂ := fun h => ha (Finset.mem_powerset.mp ht₂ h)
        exact Finset.erase_insert ha1 ▸ Finset.erase_insert ha2 ▸ congrArg (fun u => u.erase a) heq)]
      refine Finset.sum_congr rfl fun t ht => ?_
      have hat : a ∉ t := fun h => ha (Finset.mem_powerset.mp ht h)
      rw [← pow_one (MvPolynomial.X a : MvPolynomial (Fin n) R), MvPolynomial.X_pow_eq_monomial,
        MvPolynomial.monomial_mul_monomial, one_mul, Finset.card_insert_of_notMem hat,
        pow_succ, mul_neg_one, mvMonomial_neg]
      congr 1
      dsimp only [monoOfFinset]
      rw [Finset.sum_insert hat]

private theorem neg_one_pow_ne_zero {R : Type} [CommRing R] [Nontrivial R] (k : Nat) :
    (-1 : R) ^ k ≠ 0 := by
  intro h
  have h1 : ((-1 : R) ^ k) ^ 2 = (1 : R) := by
    rw [← pow_mul, mul_comm k 2, pow_mul]; simp
  rw [h] at h1
  simp at h1

private theorem finset_mono_sum_support {R : Type} [CommRing R] {n : Nat}
    (S : Finset (Finset (Fin n))) (f : Finset (Fin n) → R) (hf : ∀ t ∈ S, f t ≠ 0) :
    (∑ t ∈ S, MvPolynomial.monomial (monoOfFinset t) (f t)).support = S.image monoOfFinset := by
  ext μ
  rw [MvPolynomial.mem_support_iff, Finset.mem_image]
  constructor
  · intro hne
    rw [MvPolynomial.coeff_sum] at hne
    by_contra hnin
    apply hne
    apply Finset.sum_eq_zero
    intro t ht
    rw [MvPolynomial.coeff_monomial]
    split_ifs with heq
    · exact False.elim (hnin ⟨t, ht, heq⟩)
    · rfl
  · rintro ⟨t, ht, rfl⟩
    rw [MvPolynomial.coeff_sum, Finset.sum_eq_single t]
    · simp [MvPolynomial.coeff_monomial, hf t ht]
    · intro u _ hne
      rw [MvPolynomial.coeff_monomial]
      split_ifs with heq
      · exact False.elim (hne (monoOfFinset_inj heq))
      · rfl
    · intro hnin; exact False.elim (hnin ht)

private theorem prod_one_sub_X_support_card {R : Type} [CommRing R] [Nontrivial R] (n : Nat) :
    (∏ i : Fin n, ((1 : MvPolynomial (Fin n) R) - MvPolynomial.X i)).support.card = 2 ^ n ∧
    ((1 : MvPolynomial (Fin n) R) -
      ∏ i : Fin n, ((1 : MvPolynomial (Fin n) R) - MvPolynomial.X i)).support.card = 2 ^ n - 1 ∧
    ∀ μ ∈ ((1 : MvPolynomial (Fin n) R) -
      ∏ i : Fin n, ((1 : MvPolynomial (Fin n) R) - MvPolynomial.X i)).support, ∀ i : Fin n, μ i ≤ 1 := by
  let U : Finset (Finset (Fin n)) := Finset.univ.powerset
  have hprod : ∏ i : Fin n, ((1 : MvPolynomial (Fin n) R) - MvPolynomial.X i) =
      ∑ t ∈ U, MvPolynomial.monomial (monoOfFinset t) ((-1 : R) ^ t.card) :=
    prod_one_sub_X_expansion Finset.univ
  have hsupp_prod : (∏ i : Fin n, ((1 : MvPolynomial (Fin n) R) - MvPolynomial.X i)).support =
      U.image monoOfFinset := by
    rw [hprod]
    exact finset_mono_sum_support U (fun t => (-1 : R) ^ t.card) fun t _ => neg_one_pow_ne_zero t.card
  have hcard1 : (∏ i : Fin n, ((1 : MvPolynomial (Fin n) R) - MvPolynomial.X i)).support.card = 2 ^ n := by
    rw [hsupp_prod, Finset.card_image_of_injective _ (fun _ _ h => monoOfFinset_inj h)]
    simp [U]
  have hsub_eq : (1 : MvPolynomial (Fin n) R) -
      ∏ i : Fin n, ((1 : MvPolynomial (Fin n) R) - MvPolynomial.X i) =
      ∑ t ∈ U.erase ∅, MvPolynomial.monomial (monoOfFinset t) (-((-1 : R) ^ t.card)) := by
    rw [hprod]
    have h0U : (∅ : Finset (Fin n)) ∈ U := Finset.mem_powerset.mpr (Finset.empty_subset _)
    have hsum := Finset.add_sum_erase U (fun t => MvPolynomial.monomial (monoOfFinset t) ((-1 : R) ^ t.card)) h0U
    have hm0 : MvPolynomial.monomial (monoOfFinset (∅ : Finset (Fin n))) ((-1 : R) ^ (∅ : Finset (Fin n)).card) =
        (1 : MvPolynomial (Fin n) R) := by
      simp [monoOfFinset, MvPolynomial.monomial_zero']
    rw [← hsum, hm0, sub_add_eq_sub_sub, sub_self, zero_sub, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun t _ => mvMonomial_neg _ _
  have hsupp_sub : ((1 : MvPolynomial (Fin n) R) -
      ∏ i : Fin n, ((1 : MvPolynomial (Fin n) R) - MvPolynomial.X i)).support =
      (U.erase ∅).image monoOfFinset := by
    rw [hsub_eq]
    exact finset_mono_sum_support (U.erase ∅) (fun t => -((-1 : R) ^ t.card))
      fun t _ => neg_ne_zero.mpr (neg_one_pow_ne_zero t.card)
  have hcard2 : ((1 : MvPolynomial (Fin n) R) -
      ∏ i : Fin n, ((1 : MvPolynomial (Fin n) R) - MvPolynomial.X i)).support.card = 2 ^ n - 1 := by
    rw [hsupp_sub, Finset.card_image_of_injective _ (fun _ _ h => monoOfFinset_inj h)]
    have h0U : (∅ : Finset (Fin n)) ∈ U := Finset.mem_powerset.mpr (Finset.empty_subset _)
    rw [Finset.card_erase_of_mem h0U]
    simp [U]
  have hml : ∀ μ ∈ ((1 : MvPolynomial (Fin n) R) -
      ∏ i : Fin n, ((1 : MvPolynomial (Fin n) R) - MvPolynomial.X i)).support, ∀ i : Fin n, μ i ≤ 1 := by
    intro μ hμ i
    rw [hsupp_sub] at hμ
    obtain ⟨t, _, rfl⟩ := Finset.mem_image.mp hμ
    rw [monoOfFinset_apply]
    split_ifs <;> omega
  exact ⟨hcard1, hcard2, hml⟩

private theorem clausePoly_widePosClause {R : Type} [CommRing R] (n : Nat) :
    clausePoly R (widePosClause n) = ∏ i : Fin n, ((1 : MvPolynomial (Fin n) R) - MvPolynomial.X i) := by
  dsimp only [clausePoly, widePosClause]
  rw [List.map_map]
  have hcongr : (List.finRange n).map (litPoly R ∘ fun v : Fin n => (⟨v, true⟩ : Lit n)) =
      (List.finRange n).map fun i => (1 : MvPolynomial (Fin n) R) - MvPolynomial.X i :=
    List.map_congr_left fun i _ => by simp [litPoly]
  rw [hcongr]
  have hlen : (List.finRange n).map (fun i : Fin n => (1 : MvPolynomial (Fin n) R) - MvPolynomial.X i) =
      (List.ofFn fun i : Fin n => (1 : MvPolynomial (Fin n) R) - MvPolynomial.X i) := by
    simp [List.ofFn_eq_map]
  rw [hlen, List.prod_ofFn]

/-- **Exponential `PC_R` Monomial-Size Lower Bound on `wideDisjCNF n`:**
over *every* nontrivial commutative ring `R`, every `PCProof R ((wideDisjCNF n).map (clausePoly R))`
has monomial size at least `2 ^ n`. -/
theorem wideDisjCNF_pc_exp_lb (R : Type) [CommRing R] [Nontrivial R] (n : Nat)
    (π : PCProof R ((wideDisjCNF n).map (clausePoly R))) : 2 ^ n ≤ π.size := by
  let axioms := (wideDisjCNF n).map (clausePoly R)
  by_cases hax0 : PCStep.axiomStep 0 ∈ π.steps
  · have hmem : axioms[0]'(by simp [axioms, wideDisjCNF]) ∈ pcLines axioms π.steps := by
      have haux : ∀ (ss : List (PCStep R n)) (prev : List (MvPolynomial (Fin n) R)),
          PCStep.axiomStep 0 ∈ ss →
          axioms[0]'(by simp [axioms, wideDisjCNF]) ∈ PNP.AlgebraicProofCore.pcLinesAux axioms prev ss := by
        intro ss
        induction ss with
        | nil => intro _ h; cases h
        | cons s ss ih =>
            intro prev hmem
            rcases List.mem_cons.mp hmem with rfl | hrest
            · rw [PNP.AlgebraicProofCore.pcLinesAux]
              have hax0_eq : PNP.AlgebraicProofCore.pcEvalStep axioms prev (.axiomStep 0) =
                  axioms[0]'(by simp [axioms, wideDisjCNF]) := by
                dsimp only [PNP.AlgebraicProofCore.pcEvalStep]
                rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem]
                rfl
              rw [← hax0_eq]
              exact PNP.AlgebraicProofCore.pcLinesAux_prefix_mem axioms _ ss _
                (List.mem_append_right _ List.mem_cons_self)
            · rw [PNP.AlgebraicProofCore.pcLinesAux]
              exact ih _ hrest
      exact haux π.steps [] hax0
    have hmem_le : ∀ (f : MvPolynomial (Fin n) R → Nat) (q : MvPolynomial (Fin n) R)
        (qs : List (MvPolynomial (Fin n) R)), q ∈ qs → f q ≤ (qs.map f).sum := by
      intro f q qs hq
      induction qs with
      | nil => cases hq
      | cons y ys ih =>
          rw [List.map_cons, List.sum_cons]
          rcases List.mem_cons.mp hq with rfl | hr
          · exact Nat.le_add_right _ _
          · exact le_trans (ih hr) (Nat.le_add_left _ _)
    have hle := hmem_le polySize _ _ hmem
    have hax_eq : axioms[0]'(by simp [axioms, wideDisjCNF]) =
        ∏ i : Fin n, ((1 : MvPolynomial (Fin n) R) - MvPolynomial.X i) := by
      simp [axioms, wideDisjCNF, clausePoly_widePosClause]
    have hcard := (prod_one_sub_X_support_card (R := R) n).1
    dsimp only [axioms] at hle
    dsimp only [PCProof.size, polySize] at hle ⊢
    rw [hax_eq] at hle
    omega
  · exfalso
    let x₀ : Fin n → R := fun _ => 0
    have hzero : ∀ p ∈ pcLines axioms π.steps, MvPolynomial.eval x₀ p = 0 := by
      have haux : ∀ (ss : List (PCStep R n)) (prev : List (MvPolynomial (Fin n) R)),
          PCStep.axiomStep 0 ∉ ss →
          (∀ p ∈ prev, MvPolynomial.eval x₀ p = 0) →
          ∀ p ∈ PNP.AlgebraicProofCore.pcLinesAux axioms prev ss, MvPolynomial.eval x₀ p = 0 := by
        intro ss
        induction ss with
        | nil => intro prev _ hp; exact hp
        | cons s ss ih =>
            intro prev hnin hp
            rw [PNP.AlgebraicProofCore.pcLinesAux]
            refine ih _ (fun hm => hnin (List.mem_cons_of_mem _ hm)) fun q hq => ?_
            rcases List.mem_append.mp hq with hqp | hqs
            · exact hp q hqp
            · rw [List.mem_singleton] at hqs
              subst hqs
              cases s with
              | axiomStep j =>
                  by_cases hj0 : j = 0
                  · subst hj0; exact False.elim (hnin List.mem_cons_self)
                  · by_cases hjl : j < axioms.length
                    · let tail := (List.finRange n).map fun v : Fin n => clausePoly R [⟨v, false⟩]
                      have htail : axioms[j]'hjl ∈ tail := by
                        cases j with
                        | zero => exact False.elim (hj0 rfl)
                        | succ k =>
                            have hget : k < tail.length := by
                              dsimp only [axioms, wideDisjCNF, tail] at hjl ⊢
                              simp at hjl ⊢; omega
                            have hax_k : axioms[k + 1]'hjl = tail[k]'hget := by
                              simp only [axioms, wideDisjCNF, tail, List.map_cons, List.map_map,
                                List.getElem_cons_succ]
                              rfl
                            rw [hax_k]
                            exact List.getElem_mem hget
                      obtain ⟨v, _, hv⟩ := List.mem_map.mp htail
                      dsimp only [PNP.AlgebraicProofCore.pcEvalStep]
                      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hjl]
                      dsimp only [Option.getD]
                      rw [← hv]
                      simp [clausePoly, litPoly, x₀]
                    · simp [PNP.AlgebraicProofCore.pcEvalStep, List.getD_eq_getElem?_getD,
                        List.getElem?_eq_none (by omega : axioms.length ≤ j)]
              | boolStep i => simp [PNP.AlgebraicProofCore.pcEvalStep, x₀]
              | lincomb a idx₁ b idx₂ =>
                  have h1 : MvPolynomial.eval x₀ (prev.getD idx₁ 0) = 0 := by
                    rw [List.getD_eq_getElem?_getD]
                    cases hget : prev[idx₁]? with
                    | none => simp
                    | some q => exact hp q (List.mem_of_getElem? hget)
                  have h2 : MvPolynomial.eval x₀ (prev.getD idx₂ 0) = 0 := by
                    rw [List.getD_eq_getElem?_getD]
                    cases hget : prev[idx₂]? with
                    | none => simp
                    | some q => exact hp q (List.mem_of_getElem? hget)
                  dsimp only [PNP.AlgebraicProofCore.pcEvalStep]
                  rw [Algebra.smul_def, Algebra.smul_def, map_add, map_mul, map_mul,
                    h1, h2, mul_zero, mul_zero, add_zero]
              | mulVar idx v =>
                  have h1 : MvPolynomial.eval x₀ (prev.getD idx 0) = 0 := by
                    rw [List.getD_eq_getElem?_getD]
                    cases hget : prev[idx]? with
                    | none => simp
                    | some q => exact hp q (List.mem_of_getElem? hget)
                  dsimp only [PNP.AlgebraicProofCore.pcEvalStep]
                  rw [map_mul, h1, mul_zero]
      exact haux π.steps [] hax0 fun _ h => by cases h
    have h1 := hzero 1 (List.mem_of_getLast? π.last_one)
    simp at h1

/-- **Exponential `AlgNS_R` Monomial-Size Lower Bound on `wideDisjCNF n`:**
over *every* nontrivial commutative ring `R`, every `AlgNSRefutation R ((wideDisjCNF n).map (clausePoly R))`
has monomial size at least `2 ^ n`. -/
theorem wideDisjCNF_algNS_exp_lb (R : Type) [CommRing R] [Nontrivial R] (n : Nat)
    (π : AlgNSRefutation R ((wideDisjCNF n).map (clausePoly R))) : 2 ^ n ≤ π.size := by
  let axioms := (wideDisjCNF n).map (clausePoly R)
  let x₀ : Fin n → R := fun _ => 0
  have hsum := congrArg (MvPolynomial.eval x₀) π.sum_eq_one
  have hbool_zero : MvPolynomial.eval x₀
      (∑ i : Fin n, π.boolPolys i * (MvPolynomial.X i ^ 2 - MvPolynomial.X i)) = 0 := by
    rw [map_sum]
    refine Finset.sum_eq_zero fun i _ => by simp [x₀]
  rw [map_add, map_one, hbool_zero, add_zero, map_sum] at hsum
  have h0_lt : 0 < axioms.length := by simp [axioms, wideDisjCNF]
  have hp0_lt : 0 < π.axPolys.length := by rw [π.axLen]; exact h0_lt
  let idx0 : Fin axioms.length := ⟨0, h0_lt⟩
  have hsingle : ∀ j : Fin axioms.length,
      MvPolynomial.eval x₀ ((π.axPolys[j.val]'(by rw [π.axLen]; exact j.isLt)) * axioms[j.val]) =
      if j = idx0 then MvPolynomial.eval x₀ (π.axPolys[0]) else 0 := by
    intro j
    rw [map_mul]
    by_cases hj : j = idx0
    · subst hj
      have hax0 : MvPolynomial.eval x₀ (axioms[0]) = 1 := by
        simp [axioms, wideDisjCNF, clausePoly_widePosClause, x₀]
      simp only [↓reduceIte, idx0]
      rw [hax0, mul_one]
    · have hj_pos : 0 < j.val := Nat.pos_of_ne_zero (fun h => hj (Fin.ext h))
      have hax_tail : MvPolynomial.eval x₀ (axioms[j.val]) = 0 := by
        let tail := (List.finRange n).map fun v : Fin n => clausePoly R [⟨v, false⟩]
        let consList := clausePoly R (widePosClause n) :: tail
        have hax_eq : axioms = consList := by
          dsimp only [axioms, wideDisjCNF, consList, tail]
          rw [List.map_cons, List.map_map]
          rfl
        have hget : j.val - 1 < tail.length := by
          have := j.isLt; simp [axioms, wideDisjCNF, tail] at this ⊢; omega
        have hsub_eq : j.val = (j.val - 1) + 1 := by omega
        have hlt_cons : (j.val - 1) + 1 < consList.length := by
          rw [← hax_eq, ← hsub_eq]; exact j.isLt
        have hax_k : axioms[j.val] = tail[j.val - 1]'hget := by
          have h1 : axioms[j.val] = consList[(j.val - 1) + 1]'hlt_cons := by
            simp only [hax_eq]; congr 1
          rw [h1]
          rfl
        have hmem : axioms[j.val] ∈ tail := by rw [hax_k]; exact List.getElem_mem hget
        obtain ⟨v, _, hv⟩ := List.mem_map.mp hmem
        rw [← hv]; simp [clausePoly, litPoly, x₀]
      simp only [hj, ↓reduceIte, hax_tail, mul_zero]
  have hnonzero : π.axPolys[0] ≠ 0 := by
    intro hz
    rw [Finset.sum_congr rfl fun j _ => hsingle j, Finset.sum_ite_eq'] at hsum
    simp only [Finset.mem_univ, ↓reduceIte, hz, map_zero] at hsum
    exact one_ne_zero hsum.symm
  have hp_pos : 1 ≤ polySize (π.axPolys[0]) :=
    Finset.card_pos.mpr (MvPolynomial.support_nonempty.mpr hnonzero)
  have hterm_le : polySize (π.axPolys[0]) * polySize (axioms[0]) ≤ π.size := by
    have hs1 := Finset.single_le_sum (f := fun j : Fin axioms.length =>
        polySize (π.axPolys[j.val]'(by rw [π.axLen]; exact j.isLt)) * polySize axioms[j.val])
      (fun _ _ => Nat.zero_le _) (Finset.mem_univ idx0)
    have hs2 : (∑ j : Fin axioms.length,
        polySize (π.axPolys[j.val]'(by rw [π.axLen]; exact j.isLt)) * polySize axioms[j.val]) ≤ π.size := by
      dsimp only [axioms, PNP.AlgebraicProofCore.AlgNSRefutation.size]
      exact le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _)
    dsimp only [idx0, axioms] at hs1
    exact le_trans hs1 hs2
  have hax_eq : polySize (axioms[0]) = 2 ^ n := by
    have h0 : axioms[0] = ∏ i : Fin n, ((1 : MvPolynomial (Fin n) R) - MvPolynomial.X i) := by
      simp [axioms, wideDisjCNF, clausePoly_widePosClause]
    dsimp only [polySize]; rw [h0]; exact (prod_one_sub_X_support_card (R := R) n).1
  rw [hax_eq] at hterm_le
  exact le_trans (by simpa using Nat.mul_le_mul_right (2 ^ n) hp_pos) hterm_le

private noncomputable def mlExp {n : Nat} (e : Fin n →₀ Nat) : Fin n →₀ Nat :=
  e.mapRange (fun k => if k = 0 then 0 else 1) (by simp)

private noncomputable def mlMapDomain {R : Type} [CommRing R] {n : Nat}
    (p : MvPolynomial (Fin n) R) : MvPolynomial (Fin n) R :=
  ∑ e ∈ p.support, MvPolynomial.monomial (mlExp e) (p.coeff e)

private theorem mlMapDomain_support_sub {R : Type} [CommRing R] {n : Nat}
    (p : MvPolynomial (Fin n) R) :
    (mlMapDomain p).support ⊆ p.support.image mlExp := by
  intro μ hμ
  rw [MvPolynomial.mem_support_iff, mlMapDomain, MvPolynomial.coeff_sum] at hμ
  by_contra hnin
  apply hμ
  refine Finset.sum_eq_zero fun e he => ?_
  rw [MvPolynomial.coeff_monomial]
  split_ifs with heq
  · exact False.elim (hnin (Finset.mem_image.mpr ⟨e, he, heq⟩))
  · rfl

private theorem mlMapDomain_isMultilinear {R : Type} [CommRing R] {n : Nat}
    (p : MvPolynomial (Fin n) R) :
    ∀ μ ∈ (mlMapDomain p).support, ∀ i : Fin n, μ i ≤ 1 := by
  intro μ hμ i
  obtain ⟨e, _, rfl⟩ := Finset.mem_image.mp (mlMapDomain_support_sub p hμ)
  simp only [mlExp, Finsupp.mapRange_apply]
  split_ifs <;> omega

private theorem mlMapDomain_support_card_le {R : Type} [CommRing R] {n : Nat}
    (p : MvPolynomial (Fin n) R) :
    (mlMapDomain p).support.card ≤ p.support.card :=
  le_trans (Finset.card_le_card (mlMapDomain_support_sub p)) Finset.card_image_le

private theorem mlMapDomain_eval_bool {R : Type} [CommRing R] {n : Nat}
    (p : MvPolynomial (Fin n) R) (β : Fin n → Bool) :
    MvPolynomial.eval (boolAssign R β) (mlMapDomain p) = MvPolynomial.eval (boolAssign R β) p := by
  dsimp only [mlMapDomain]
  conv_rhs => rw [MvPolynomial.as_sum p]
  rw [map_sum, map_sum]
  refine Finset.sum_congr rfl fun e _ => ?_
  rw [MvPolynomial.eval_monomial, MvPolynomial.eval_monomial]
  congr 1
  dsimp only [Finsupp.prod]
  have hsup : (mlExp e).support = e.support := by
    ext i; simp [mlExp, Finsupp.mem_support_iff, Finsupp.mapRange_apply]
  rw [hsup]
  refine Finset.prod_congr rfl fun i hi => ?_
  have hne : e i ≠ 0 := Finsupp.mem_support_iff.mp hi
  simp only [mlExp, Finsupp.mapRange_apply, hne, ↓reduceIte, pow_one, boolAssign]
  cases β i
  · simp [zero_pow hne]
  · simp

private theorem multilinear_eq_zero_of_eval_bool {R : Type} [CommRing R] {n : Nat}
    (P : MvPolynomial (Fin n) R)
    (hml : ∀ μ ∈ P.support, ∀ i : Fin n, μ i ≤ 1)
    (hzero : ∀ β : Fin n → Bool, MvPolynomial.eval (boolAssign R β) P = 0) :
    P = 0 := by
  have hcard : ∀ (k : Nat) (μ : Fin n →₀ Nat), μ.support.card ≤ k →
      (∀ i : Fin n, μ i ≤ 1) → P.coeff μ = 0 := by
    intro k
    induction k with
    | zero =>
        intro μ hk hμ1
        have hμ0 : μ = 0 := by
          ext i
          have hsup : μ.support = ∅ := Finset.card_eq_zero.mp (Nat.le_zero.mp hk)
          have := Finset.notMem_empty i
          rw [← hsup, Finsupp.mem_support_iff, not_not] at this
          exact this
        subst hμ0
        have hev := hzero (fun _ => false)
        have heval0 : MvPolynomial.eval (boolAssign R (fun _ => false)) P = P.coeff 0 := by
          change MvPolynomial.eval (0 : Fin n → R) P = P.coeff 0
          rw [MvPolynomial.eval_zero, MvPolynomial.constantCoeff_eq]
        rw [← heval0, hev]
    | succ k ih =>
        intro μ hk hμ1
        let β : Fin n → Bool := fun i => decide (i ∈ μ.support)
        have hev := hzero β
        rw [MvPolynomial.eval_eq'] at hev
        have hsum : ∑ ν ∈ P.support, P.coeff ν * (∏ i : Fin n, boolAssign R β i ^ ν i) =
            P.coeff μ := by
          by_cases hμ_in : μ ∈ P.support
          · rw [Finset.sum_eq_single μ]
            · have hprod : ∏ i : Fin n, boolAssign R β i ^ μ i = 1 := by
                refine Finset.prod_eq_one fun i _ => ?_
                by_cases hi : i ∈ μ.support
                · have hbi : boolAssign R β i = 1 := by
                    simp only [β, boolAssign, decide_eq_true hi, ↓reduceIte]
                  rw [hbi, one_pow]
                · rw [Finsupp.notMem_support_iff.mp hi, pow_zero]
              rw [hprod, mul_one]
            · intro ν hν hne
              by_cases hsub : ν.support ⊆ μ.support
              · by_cases heq_sup : ν.support = μ.support
                · exfalso
                  apply hne
                  ext i
                  by_cases hi : i ∈ μ.support
                  · have hiν : i ∈ ν.support := heq_sup ▸ hi
                    have h1 := hml ν hν i; have h2 := hμ1 i
                    have p1 : 0 < ν i := Finsupp.mem_support_iff.mp hiν |> Nat.pos_of_ne_zero
                    have p2 : 0 < μ i := Finsupp.mem_support_iff.mp hi |> Nat.pos_of_ne_zero
                    omega
                  · have hiν : i ∉ ν.support := fun h => hi (heq_sup ▸ h)
                    rw [Finsupp.notMem_support_iff.mp hiν, Finsupp.notMem_support_iff.mp hi]
                · have hss : ν.support ⊂ μ.support := Finset.ssubset_iff_subset_ne.mpr ⟨hsub, heq_sup⟩
                  have hlt : ν.support.card < μ.support.card := Finset.card_lt_card hss
                  rw [ih ν (by omega) (hml ν hν), zero_mul]
              · obtain ⟨i₀, hi₀ν, hi₀n⟩ := Finset.not_subset.mp hsub
                have hzero_i : boolAssign R β i₀ ^ ν i₀ = 0 := by
                  have hne0 : ν i₀ ≠ 0 := Finsupp.mem_support_iff.mp hi₀ν
                  have hbi : boolAssign R β i₀ = 0 := by
                    simp only [β, boolAssign, decide_eq_false hi₀n, Bool.false_eq_true, ↓reduceIte]
                  rw [hbi, zero_pow hne0]
                rw [Finset.prod_eq_zero (Finset.mem_univ i₀) hzero_i, mul_zero]
            · intro hnin; rw [MvPolynomial.notMem_support_iff.mp hnin, zero_mul]
          · have hz_sum : ∑ ν ∈ P.support, P.coeff ν * (∏ i : Fin n, boolAssign R β i ^ ν i) = 0 := by
              refine Finset.sum_eq_zero fun ν hν => ?_
              by_cases hsub : ν.support ⊆ μ.support
              · have hne : ν ≠ μ := fun h => hμ_in (h ▸ hν)
                have hne_sup : ν.support ≠ μ.support := by
                  intro heq_sup
                  apply hne
                  ext i
                  by_cases hi : i ∈ μ.support
                  · have hiν : i ∈ ν.support := heq_sup ▸ hi
                    have h1 := hml ν hν i; have h2 := hμ1 i
                    have p1 : 0 < ν i := Finsupp.mem_support_iff.mp hiν |> Nat.pos_of_ne_zero
                    have p2 : 0 < μ i := Finsupp.mem_support_iff.mp hi |> Nat.pos_of_ne_zero
                    omega
                  · have hiν : i ∉ ν.support := fun h => hi (heq_sup ▸ h)
                    rw [Finsupp.notMem_support_iff.mp hiν, Finsupp.notMem_support_iff.mp hi]
                have hlt : ν.support.card < μ.support.card :=
                  Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨hsub, hne_sup⟩)
                rw [ih ν (by omega) (hml ν hν), zero_mul]
              · obtain ⟨i₀, hi₀ν, hi₀n⟩ := Finset.not_subset.mp hsub
                have hzero_i : boolAssign R β i₀ ^ ν i₀ = 0 := by
                  have hne0 : ν i₀ ≠ 0 := Finsupp.mem_support_iff.mp hi₀ν
                  have hbi : boolAssign R β i₀ = 0 := by
                    simp only [β, boolAssign, decide_eq_false hi₀n, Bool.false_eq_true, ↓reduceIte]
                  rw [hbi, zero_pow hne0]
                rw [Finset.prod_eq_zero (Finset.mem_univ i₀) hzero_i, mul_zero]
            rw [hz_sum, MvPolynomial.notMem_support_iff.mp hμ_in]
        rw [← hsum]
        exact hev
  ext μ
  by_cases hμ : μ ∈ P.support
  · exact hcard μ.support.card μ (le_refl _) (hml μ hμ)
  · exact MvPolynomial.notMem_support_iff.mp hμ

/-- **Exponential `NS_R` Symbol-Size Lower Bound on `wideDisjCNF n`:**
over *every* nontrivial commutative ring `R`, every `NSProof R (cnfToPolySystem R (wideDisjCNF n))`
has size at least `2 ^ n - 1`. -/
theorem wideDisjCNF_ns_exp_lb (R : Type) [CommRing R] [Nontrivial R] (n : Nat)
    (π : NSProof R (cnfToPolySystem R (wideDisjCNF n))) : 2 ^ n - 1 ≤ π.size := by
  let axioms := cnfToPolySystem R (wideDisjCNF n)
  let Q : MvPolynomial (Fin n) R :=
    ∑ j : Fin n,
      sparseToMvPoly (π.axPolys[j.val + 1]'(by
        rw [π.axLen]; simp [cnfToPolySystem, wideDisjCNF])) * MvPolynomial.X j
  let T : MvPolynomial (Fin n) R :=
    1 - ∏ i : Fin n, ((1 : MvPolynomial (Fin n) R) - MvPolynomial.X i)
  have hT_props := prod_one_sub_X_support_card (R := R) n
  have hml_eq : mlMapDomain Q = T := by
    have hdiff_ml : ∀ μ ∈ (mlMapDomain Q - T).support, ∀ i : Fin n, μ i ≤ 1 := by
      intro μ hμ i
      have hsub : μ ∈ (mlMapDomain Q).support ∨ μ ∈ T.support := by
        by_contra hnin
        rw [not_or] at hnin
        have hneg : (-T).coeff μ = -(T.coeff μ) := by
          have h0 : (-T + T).coeff μ = 0 := by
            rw [neg_add_cancel]
            simpa only [Finsupp.zero_apply] using congrArg (fun f => f μ)
              (AddMonoidAlgebra.coeff_zero (R := R) (M := Fin n →₀ Nat))
          have ha : (-T + T).coeff μ = (-T).coeff μ + T.coeff μ := by
            simpa only [Finsupp.add_apply] using congrArg (fun f => f μ)
              (AddMonoidAlgebra.coeff_add (-T) T)
          rw [← add_eq_zero_iff_eq_neg, ← ha, h0]
        have hadd : (mlMapDomain Q + -T).coeff μ = (mlMapDomain Q).coeff μ + (-T).coeff μ := by
          simpa only [Finsupp.add_apply] using congrArg (fun f => f μ)
            (AddMonoidAlgebra.coeff_add (mlMapDomain Q) (-T))
        rw [MvPolynomial.mem_support_iff, sub_eq_add_neg, hadd, hneg,
          MvPolynomial.notMem_support_iff.mp hnin.1,
          MvPolynomial.notMem_support_iff.mp hnin.2, neg_zero, add_zero] at hμ
        exact hμ rfl
      rcases hsub with h1 | h2
      · exact mlMapDomain_isMultilinear Q μ h1 i
      · exact hT_props.2.2 μ h2 i
    have hdiff_zero : ∀ β : Fin n → Bool, MvPolynomial.eval (boolAssign R β) (mlMapDomain Q - T) = 0 := by
      intro β
      rw [map_sub, mlMapDomain_eval_bool, sub_eq_zero]
      have hsum := π.sum_eq_one (RingHom.id R) (boolAssign R β)
      have hbool_z : ((List.finRange n).map fun i =>
          (π.boolPolys i).evalHom (RingHom.id R) (boolAssign R β) *
            (boolAssign R β i ^ 2 - boolAssign R β i)).sum = 0 := by
        refine List.sum_eq_zero fun x hx => ?_
        obtain ⟨i, _, rfl⟩ := List.mem_map.mp hx
        cases hbi : β i <;> simp [boolAssign, hbi]
      rw [hbool_z, add_zero] at hsum
      have hax_len : (cnfToPolySystem R (wideDisjCNF n)).length = n + 1 := by
        simp [cnfToPolySystem, wideDisjCNF]
      have hax0_eval : (axioms[0]'(by simp [axioms, cnfToPolySystem, wideDisjCNF])).evalHom
          (RingHom.id R) (boolAssign R β) =
          ∏ i : Fin n, (1 - boolAssign R β i) := by
        simp only [axioms, cnfToPolySystem, wideDisjCNF, List.map_cons, List.getElem_cons_zero]
        simp only [evalHom_clauseToCircuit]
        dsimp only [widePosClause]
        rw [List.map_map]
        have hcongr : (List.finRange n).map ((fun l : Lit n =>
            if l.sign = true then 1 - boolAssign R β l.var else boolAssign R β l.var) ∘
              fun v : Fin n => (⟨v, true⟩ : Lit n)) =
            (List.finRange n).map fun i => 1 - boolAssign R β i :=
          List.map_congr_left fun i _ => rfl
        rw [hcongr]
        have hofn : (List.finRange n).map (fun i : Fin n => 1 - boolAssign R β i) =
            List.ofFn fun i : Fin n => 1 - boolAssign R β i := by simp [List.ofFn_eq_map]
        rw [hofn, List.prod_ofFn]
      have hax_tail_eval : ∀ j : Fin n,
          (axioms[j.val + 1]'(by simp [axioms, cnfToPolySystem, wideDisjCNF])).evalHom
            (RingHom.id R) (boolAssign R β) = boolAssign R β j := by
        intro j
        simp only [axioms, cnfToPolySystem, wideDisjCNF, List.map_cons, List.map_map,
          List.getElem_cons_succ, List.getElem_map, List.getElem_finRange]
        dsimp only [Function.comp_def]
        rw [evalHom_clauseToCircuit]
        simp
      have hsplit :
          ((List.finRange (cnfToPolySystem R (wideDisjCNF n)).length).map fun j =>
            (π.axPolys[j.val]'(by rw [π.axLen]; exact j.isLt)).evalHom (RingHom.id R) (boolAssign R β) *
              (axioms[j.val]'j.isLt).evalHom (RingHom.id R) (boolAssign R β)).sum =
          (π.axPolys[0]'(by rw [π.axLen]; simp [cnfToPolySystem, wideDisjCNF])).evalHom
              (RingHom.id R) (boolAssign R β) * (∏ i : Fin n, (1 - boolAssign R β i)) +
          MvPolynomial.eval (boolAssign R β) Q := by
        have hcast : ∀ (k : Nat) (hk : k = n + 1) (f : Fin k → R),
            ((List.finRange k).map f).sum =
            f ⟨0, by omega⟩ + ((List.finRange n).map fun j : Fin n => f ⟨j.val + 1, by omega⟩).sum := by
          intro k hk f; subst hk; rw [List.finRange_succ, List.map_cons, List.sum_cons, List.map_map]
          rfl
        rw [hcast _ hax_len, hax0_eval]
        congr 1
        dsimp only [Q]
        rw [map_sum, Fin.sum_univ_def]
        have heq_map : (List.finRange n).map (fun j : Fin n =>
            (π.axPolys[j.val + 1]'(by rw [π.axLen]; simp [cnfToPolySystem, wideDisjCNF])).evalHom
              (RingHom.id R) (boolAssign R β) *
              (axioms[j.val + 1]'(by simp [axioms, cnfToPolySystem, wideDisjCNF])).evalHom
                (RingHom.id R) (boolAssign R β)) =
            (List.finRange n).map (fun j : Fin n =>
              MvPolynomial.eval (boolAssign R β)
                (sparseToMvPoly (π.axPolys[j.val + 1]'(by
                  rw [π.axLen]; simp [cnfToPolySystem, wideDisjCNF])) * MvPolynomial.X j)) := by
          refine List.map_congr_left fun j _ => ?_
          rw [hax_tail_eval j, map_mul, MvPolynomial.eval_X]
          congr 1
          change _ = MvPolynomial.eval₂ (RingHom.id R) (boolAssign R β) (sparseToMvPoly _)
          rw [← eval₂Hom_sparseToMvPoly (RingHom.id R) (boolAssign R β)]
          rfl
        exact congrArg List.sum heq_map
      change _ = _ at hsum
      have hQ_eval : (π.axPolys[0]'(by rw [π.axLen]; simp [cnfToPolySystem, wideDisjCNF])).evalHom
            (RingHom.id R) (boolAssign R β) * (∏ i : Fin n, (1 - boolAssign R β i)) +
          MvPolynomial.eval (boolAssign R β) Q = 1 := by
        rw [← hsplit]; exact hsum
      by_cases hzero_all : ∀ i : Fin n, β i = false
      · have hprod1 : (∏ i : Fin n, (1 - boolAssign R β i)) = 1 := by
          refine Finset.prod_eq_one fun i _ => by simp [boolAssign, hzero_all i]
        have hQ0 : MvPolynomial.eval (boolAssign R β) Q = 0 := by
          dsimp only [Q]; rw [map_sum]
          refine Finset.sum_eq_zero fun j _ => by simp [boolAssign, hzero_all j]
        have hT0 : MvPolynomial.eval (boolAssign R β) T = 0 := by
          dsimp only [T]; rw [map_sub, map_one, map_prod]
          have : (∏ i : Fin n, MvPolynomial.eval (boolAssign R β) (1 - MvPolynomial.X i)) = 1 :=
            Finset.prod_eq_one fun i _ => by simp [boolAssign, hzero_all i]
          rw [this, sub_self]
        rw [hQ0, hT0]
      · push Not at hzero_all
        obtain ⟨i₀, hi₀⟩ := hzero_all
        have hi₀t : β i₀ = true := Bool.eq_true_of_not_eq_false hi₀
        have hprod0 : (∏ i : Fin n, (1 - boolAssign R β i)) = 0 := by
          refine Finset.prod_eq_zero (Finset.mem_univ i₀) ?_
          simp [boolAssign, hi₀t]
        rw [hprod0, mul_zero, zero_add] at hQ_eval
        have hT1 : MvPolynomial.eval (boolAssign R β) T = 1 := by
          dsimp only [T]; rw [map_sub, map_one, map_prod]
          have : (∏ i : Fin n, MvPolynomial.eval (boolAssign R β) (1 - MvPolynomial.X i)) = 0 :=
            Finset.prod_eq_zero (Finset.mem_univ i₀) (by simp [boolAssign, hi₀t])
          rw [this, sub_zero]
        rw [hQ_eval, hT1]
    exact sub_eq_zero.mp (multilinear_eq_zero_of_eval_bool _ hdiff_ml hdiff_zero)
  have hQ_supp : Q.support.card ≤ ∑ j : Fin n,
      (sparseToMvPoly (π.axPolys[j.val + 1]'(by
        rw [π.axLen]; simp [cnfToPolySystem, wideDisjCNF]))).support.card := by
    have hsum_card : ∀ (s : Finset (Fin n)) (f : Fin n → MvPolynomial (Fin n) R),
        (∑ j ∈ s, f j).support.card ≤ ∑ j ∈ s, (f j).support.card := by
      intro s f
      induction s using Finset.induction_on with
      | empty => simp
      | @insert a s ha ih =>
          rw [Finset.sum_insert ha, Finset.sum_insert ha]
          exact le_trans (Finset.card_le_card (MvPolynomial.support_add))
            (le_trans (Finset.card_union_le _ _) (Nat.add_le_add_left ih _))
    refine le_trans (hsum_card Finset.univ _) (Finset.sum_le_sum fun j _ => ?_)
    have hmul_X : ∀ (p : MvPolynomial (Fin n) R),
        (p * MvPolynomial.X j).support.card ≤ p.support.card := by
      intro p
      have hsub : (p * MvPolynomial.X j).support ⊆ p.support.image (· + Finsupp.single j 1) := by
        intro ν hν
        rcases Finset.mem_add.mp (MvPolynomial.support_mul _ _ hν) with ⟨μ₁, h1, μ₂, h2, rfl⟩
        have h2' : μ₂ = Finsupp.single j 1 := by
          rw [MvPolynomial.mem_support_iff, MvPolynomial.coeff_X] at h2
          split_ifs at h2 with heq
          · exact heq.symm
          · exact False.elim (h2 rfl)
        subst h2'
        exact Finset.mem_image.mpr ⟨μ₁, h1, rfl⟩
      exact le_trans (Finset.card_le_card hsub) Finset.card_image_le
    exact hmul_X _
  have hsym_le : ∑ j : Fin n,
      (sparseToMvPoly (π.axPolys[j.val + 1]'(by
        rw [π.axLen]; simp [cnfToPolySystem, wideDisjCNF]))).support.card ≤ π.size := by
    have h1 : ∑ j : Fin n,
        (sparseToMvPoly (π.axPolys[j.val + 1]'(by
          rw [π.axLen]; simp [cnfToPolySystem, wideDisjCNF]))).support.card ≤
        ∑ j : Fin n, (π.axPolys[j.val + 1]'(by
          rw [π.axLen]; simp [cnfToPolySystem, wideDisjCNF])).symbolSize :=
      Finset.sum_le_sum fun j _ => polySize_sparseToMvPoly_le _
    have h2 : ∑ j : Fin n, (π.axPolys[j.val + 1]'(by
          rw [π.axLen]; simp [cnfToPolySystem, wideDisjCNF])).symbolSize ≤
        (π.axPolys.map PNP.IdealProofSystem.SparsePoly.symbolSize).sum := by
      have hlen : π.axPolys.length = n + 1 := by
        rw [π.axLen]; simp [cnfToPolySystem, wideDisjCNF]
      have hfin : (π.axPolys.map PNP.IdealProofSystem.SparsePoly.symbolSize).sum =
          ∑ k : Fin (n + 1), (π.axPolys[k.val]'(by omega)).symbolSize := by
        rw [Fin.sum_univ_def]
        have heq : (π.axPolys.map PNP.IdealProofSystem.SparsePoly.symbolSize) =
            (List.finRange (n + 1)).map fun k : Fin (n + 1) =>
              (π.axPolys[k.val]'(by omega)).symbolSize := by
          refine List.ext_getElem (by simp [hlen]) fun k hk1 hk2 => ?_
          simp only [List.getElem_map, List.getElem_finRange]
          rfl
        exact congrArg List.sum heq
      rw [hfin, Fin.sum_univ_succ]
      exact Nat.le_add_left _ _
    dsimp only [PNP.IdealProofSystem.NSProof.size]
    omega
  calc 2 ^ n - 1 = T.support.card := hT_props.2.1.symm
    _ = (mlMapDomain Q).support.card := by rw [hml_eq]
    _ ≤ Q.support.card := mlMapDomain_support_card_le Q
    _ ≤ _ := hQ_supp
    _ ≤ π.size := hsym_le

/-- **No All-Field `DAGRes` Simulation of Algebraic Systems (`dagRes_cannot_p_simulate_algebraic_all_fields`):**
over *every* `[Field F]` (`[CommRing R] [Nontrivial R]`), `dagResSystem` fails to `p`-simulate
`nsCNFSystem F`, `algNSCNFSystem F`, `pcCNFSystem F`, and `pcrCNFSystem F`, witnessed uniformly by
`graphBijectivePHPCNF (explicitExpanderBipartiteGraph n)`. -/
theorem dagRes_cannot_p_simulate_algebraic_all_fields (F : Type) [Field F] :
    ¬ PSimulates dagResSystem (nsCNFSystem F) ∧
    ¬ PSimulates dagResSystem (algNSCNFSystem F) ∧
    ¬ PSimulates dagResSystem (pcCNFSystem F) ∧
    ¬ PSimulates dagResSystem (pcrCNFSystem F) := by
  let V : Nat → Nat := fun n => (explicitExpanderBipartiteGraph n).numEdges
  let F_fam : (n : Nat) → CNF (V n) := fun n =>
    graphBijectivePHPCNF (explicitExpanderBipartiteGraph n)
  have hV : ∀ n, V n ≤ 10 * (n + 2) := fun n => by
    have h1 := (explicitExpanderBipartiteGraph n).numEdges_le (explicitExpanderBipartiteGraph_maxDegree n).1
    dsimp only [V]
    omega
  have hcs : ∀ n, cnfSize (F_fam n) ≤ 2222 * (n + 2) := fun n =>
    (explicitExpanderGraphPHP_ns_pc_collapse F n).2.2.1
  have hexp : ∀ n, expGraphResConst ≤ n →
      ∀ π : dagResSystem.Proof (F_fam n), 2 ^ (n / expGraphResConst) ≤ dagResSystem.size π := by
    intro n hn π
    have h64 : 6400000 ≤ n := by
      have hce : 6400000 ≤ expGraphResConst := by decide
      omega
    exact (explicitExpanderGraphPHP_dagRes_exp_lb h64).2 π
  have hCpos : 1 ≤ expGraphResConst := by decide
  obtain ⟨hns, hans, ⟨Cpc, dpc, hdpc, hpc⟩, ⟨Cpcr, dpcr, hdpcr, hpcr⟩⟩ :=
    explicitExpanderGraphPHP_algebraic_poly_all_rings F
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact not_pSimulates_of_poly_and_exp V F_fam (by decide) hCpos hV hcs hns hexp
  · exact not_pSimulates_of_poly_and_exp V F_fam (by decide) hCpos hV hcs hans hexp
  · exact not_pSimulates_of_poly_and_exp V F_fam hdpc hCpos hV hcs hpc hexp
  · exact not_pSimulates_of_poly_and_exp V F_fam hdpcr hCpos hV hcs hpcr hexp

/-- **All-Field `DAGRes ⋈_p NS_F` Incomparability (`dagRes_vs_ns_incomparable_all_fields`):**
for *every* `[Field F]`, neither `nsCNFSystem F` nor `dagResSystem` `p`-simulates the other. -/
theorem dagRes_vs_ns_incomparable_all_fields (F : Type) [Field F] :
    PIncomparable (nsCNFSystem F) dagResSystem := by
  refine ⟨?_, (dagRes_cannot_p_simulate_algebraic_all_fields F).1⟩
  have hV : ∀ n, n ≤ 1 * (n + 2) := fun n => by omega
  have hpoly : ∀ n, ∃ π : dagResSystem.Proof (wideDisjCNF n), dagResSystem.size π ≤ 2 * (n + 2) ^ 1 :=
    fun n => by
      dsimp only [dagResSystem]
      simpa only [Nat.pow_one] using wideDisjCNF_dagRes_linear n
  have hexp : ∀ n, 2 ≤ n →
      ∀ π : (nsCNFSystem F).Proof (wideDisjCNF n), 2 ^ (n / 2) ≤ (nsCNFSystem F).size π := by
    intro n hn π
    have hlb := wideDisjCNF_ns_exp_lb F n π
    have hpow : 2 ^ (n / 2) ≤ 2 ^ n - 1 := by
      have hn1 : 2 ^ (n / 2) + 1 ≤ 2 ^ (n - 1) + 2 ^ (n - 1) := by
        have h1 : 2 ^ (n / 2) ≤ 2 ^ (n - 1) := Nat.pow_le_pow_right Nat.two_pos (by omega)
        have h2 : 1 ≤ 2 ^ (n - 1) := Nat.two_pow_pos (n - 1)
        omega
      have h2n : 2 ^ (n - 1) + 2 ^ (n - 1) = 2 ^ n := by
        cases n with | zero => omega | succ m => simp [Nat.pow_succ]; omega
      omega
    exact le_trans hpow hlb
  exact not_pSimulates_of_poly_and_exp (fun n => n) wideDisjCNF (by decide) (by decide) hV
    wideDisjCNF_cnfSize_le hpoly hexp

/-- **All-Field `DAGRes ⋈_p AlgNS_F` Incomparability (`dagRes_vs_algNS_incomparable_all_fields`):**
for *every* `[Field F]`, neither `algNSCNFSystem F` nor `dagResSystem` `p`-simulates the other. -/
theorem dagRes_vs_algNS_incomparable_all_fields (F : Type) [Field F] :
    PIncomparable (algNSCNFSystem F) dagResSystem := by
  refine ⟨?_, (dagRes_cannot_p_simulate_algebraic_all_fields F).2.1⟩
  have hV : ∀ n, n ≤ 1 * (n + 2) := fun n => by omega
  have hpoly : ∀ n, ∃ π : dagResSystem.Proof (wideDisjCNF n), dagResSystem.size π ≤ 2 * (n + 2) ^ 1 :=
    fun n => by
      dsimp only [dagResSystem]
      simpa only [Nat.pow_one] using wideDisjCNF_dagRes_linear n
  have hexp : ∀ n, 1 ≤ n →
      ∀ π : (algNSCNFSystem F).Proof (wideDisjCNF n), 2 ^ (n / 1) ≤ (algNSCNFSystem F).size π := by
    intro n _ π
    dsimp only [algNSCNFSystem]
    simpa only [Nat.div_one] using wideDisjCNF_algNS_exp_lb F n π
  exact not_pSimulates_of_poly_and_exp (fun n => n) wideDisjCNF (by decide) (by decide) hV
    wideDisjCNF_cnfSize_le hpoly hexp

/-- **All-Field `DAGRes ⋈_p PC_F` Incomparability (`dagRes_vs_pc_incomparable_all_fields`):**
for *every* `[Field F]`, neither `pcCNFSystem F` nor `dagResSystem` `p`-simulates the other. -/
theorem dagRes_vs_pc_incomparable_all_fields (F : Type) [Field F] :
    PIncomparable (pcCNFSystem F) dagResSystem := by
  refine ⟨?_, (dagRes_cannot_p_simulate_algebraic_all_fields F).2.2.1⟩
  have hV : ∀ n, n ≤ 1 * (n + 2) := fun n => by omega
  have hpoly : ∀ n, ∃ π : dagResSystem.Proof (wideDisjCNF n), dagResSystem.size π ≤ 2 * (n + 2) ^ 1 :=
    fun n => by
      dsimp only [dagResSystem]
      simpa only [Nat.pow_one] using wideDisjCNF_dagRes_linear n
  have hexp : ∀ n, 1 ≤ n →
      ∀ π : (pcCNFSystem F).Proof (wideDisjCNF n), 2 ^ (n / 1) ≤ (pcCNFSystem F).size π := by
    intro n _ π
    dsimp only [pcCNFSystem]
    simpa only [Nat.div_one] using wideDisjCNF_pc_exp_lb F n π
  exact not_pSimulates_of_poly_and_exp (fun n => n) wideDisjCNF (by decide) (by decide) hV
    wideDisjCNF_cnfSize_le hpoly hexp

/-- **Module-2 Synthesis Theorem (`graphBijectivePHP_expander_res_lb_synthesis`):**
unifies the explicit two-sided bounded-degree (`Δ ≤ 10`) boundary-expander graph `OntoFPHP`, its
unconditional `2^{Ω(n)}` `DAGRes` size lower bound, its all-ring constant-degree (`≤ 10`) algebraic
collapse, and unconditional all-field incomparabilities `DAGRes ⋈_p NS_F`, `DAGRes ⋈_p AlgNS_F`,
and `DAGRes ⋈_p PC_F`. -/
theorem graphBijectivePHP_expander_res_lb_synthesis :
    (∀ n, HasStaircaseSpine (explicitExpanderBipartiteGraph n) ∧
      (explicitExpanderBipartiteGraph n).MaxDegree 10) ∧
    (∀ n, 320000 ≤ n →
      IsBoundaryExpander (bipartiteGraphMat (explicitExpanderBipartiteGraph n)) (n / 160000) 2) ∧
    (∀ n, 6400000 ≤ n →
      ∀ π : DAGResProof (graphBijectivePHPCNF (explicitExpanderBipartiteGraph n)),
        2 ^ (n / expGraphResConst) ≤ π.size) ∧
    (∀ (F : Type) [Field F],
      PIncomparable (nsCNFSystem F) dagResSystem ∧
      PIncomparable (algNSCNFSystem F) dagResSystem ∧
      PIncomparable (pcCNFSystem F) dagResSystem ∧
      ¬ PSimulates dagResSystem (pcrCNFSystem F)) :=
  ⟨fun n => ⟨explicitExpanderBipartiteGraph_spine n, explicitExpanderBipartiteGraph_maxDegree n⟩,
   fun _ hn => (explicitExpanderBipartiteGraph_boundary_expander hn).2,
   fun _ hn => (explicitExpanderGraphPHP_dagRes_exp_lb hn).2,
   fun F _ => ⟨dagRes_vs_ns_incomparable_all_fields F,
     dagRes_vs_algNS_incomparable_all_fields F,
     dagRes_vs_pc_incomparable_all_fields F,
     (dagRes_cannot_p_simulate_algebraic_all_fields F).2.2.2⟩⟩

end PNP.GraphBijectivePHPExpanderResLB

