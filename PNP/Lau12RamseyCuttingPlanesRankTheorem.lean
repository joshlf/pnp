/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.Lau12FractionalGraphProtectionCore
import PNP.Lau12DiagonalFlipRamseyGraphCore
import PNP.CuttingPlanesVerifierCore
import Mathlib.Data.Finset.Card
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

/-!
# Exponential Cutting Planes Rank Lower Bound for Ramsey's Theorem (`Lau12` Theorem 7)

Formalizes the main rank lower bound (`Theorem 7`) of Massimo Lauria, *A Rank Lower Bound for
Cutting Planes Proofs of Ramsey's Theorem* (*ACM Trans. Comput. Theory* 8(3):2016,
`doi:10.1145/2903266`; *SAT 2013*, LNCS 7962, pp. 299–309,
`doi:10.1007/978-3-642-39071-5_26`; *ECCC TR12-124*, 2012):

1. **Section 1 — Exact `Eq. (6)` Bridge for `cnfToPolySystem (diagRamseyCNF k N)`:**
   Shows that a point `x ∈ [0, 1]^{ramseyNumVars N}` lies in `FracSol (cnfToPolySystem
   (diagRamseyCNF k N))` iff every `k`-subset `K ⊆ Fin N` satisfies
   `1 ≤ ∑_{e ∈ E(K)} x_e ≤ Nat.choose k 2 - 1`.
2. **Section 2 — Model Fractional Graphs & `[LAU12-E2]` `e`-Round Delayer Induction:**
   Instantiates a `DiagFlipRamseyModel k` (`Claim 1`) via embeddings `emb : Fin (2 * i) ↪ Fin N`
   and diagonal bit vectors `d : Fin i → Bool`. With the explicit round binding `m := i + 1`
   (`[LAU12-E2]`), every round-`i` model graph has a complementary pair extension protection set
   among round-`(i + 1)` model graphs, proving by backward induction via `Lemma 6` that the
   all-`1/2` graph survives `e = 2 ^ (k / 2 - 1)` Chvátal–Gomory closure rounds.
3. **Section 3 — Sharpened `[LAU12-E4]` `Theorem 7` & Clocked `cpVerifier` Corollary:**
   Proves for **all** `k ≥ 4` (even and odd) and every even `N ≥ 2 ^ (k / 2)` (specifically
   `N = 4 ^ k`) that `CGRankAtLeast (2 ^ (k / 2 - 1) + 1)`,
   `2 ^ (k / 2 - 1) < cnfCGRank (diagRamseyCNF k (4 ^ k))`, and
   `∀ π : CPProof (diagRamseyCNF k (4 ^ k)), 2 ^ (k / 2 - 1) < cpDivisionDepth π`, together with
   `cpDivisionDepth π < π.size` and the `CuttingPlanesVerifierCore.cpVerifier` bit-length bound.
-/

set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

namespace PNP.Lau12RamseyCuttingPlanesRankTheorem

open PNP.FiniteSearch
open PNP.PigeonholeTreeResolution hiding Word
open PNP.BoundedDepthFregeAndInterpolation
open PNP.ThresholdAndNaturalProofsFrontier (intSum intSum_nil intSum_cons)
open PNP.ChvatalGomoryRankCore
open PNP.ChvatalGomoryRankBounds
open PNP.BGHMPChvatalGomoryProtectionCore
open PNP.PropositionalRamseyCore
open PNP.Lau12FractionalGraphProtectionCore
open PNP.Lau12DiagonalFlipRamseyGraphCore
open PNP.CuttingPlanesVerifierCore

/-! ## Section 1: Exact `Eq. (6)` Bridge for `cnfToPolySystem (diagRamseyCNF k N)` -/

private theorem intSum_map_lit_rhs_pos {M : Nat} :
    ∀ es : List (Fin M), intSum (es.map fun e => (⟨e, true⟩ : Lit M)) (fun l => if l.sign then 0 else 1) = 0
  | [] => rfl
  | _ :: es => by simp only [List.map_cons, intSum_cons, ↓reduceIte, intSum_map_lit_rhs_pos es, Int.zero_add]

private theorem intSum_map_lit_rhs_neg {M : Nat} :
    ∀ es : List (Fin M),
      intSum (es.map fun e => (⟨e, false⟩ : Lit M)) (fun l => if l.sign then 0 else 1) = (es.length : Int)
  | [] => rfl
  | _ :: es => by
      simp only [List.map_cons, intSum_cons, Bool.false_eq_true, ↓reduceIte, intSum_map_lit_rhs_neg es,
        List.length_cons]; omega

private theorem intSum_map_lit_coeff {M : Nat} (b : Bool) (v : Fin M) :
    ∀ {es : List (Fin M)}, es.Nodup →
      intSum (es.map fun e => (⟨e, b⟩ : Lit M)) (fun l => if l.var == v then (if l.sign then 1 else -1) else 0) =
        if v ∈ es then (if b then 1 else -1) else 0
  | [], _ => rfl
  | e :: es, hnd => by
      obtain ⟨he_not, hnd'⟩ := List.nodup_cons.mp hnd
      simp only [List.map_cons, intSum_cons, intSum_map_lit_coeff b v hnd', List.mem_cons]
      by_cases hev : e = v
      · subst hev
        simp only [show (e == e) = true from decide_eq_true rfl, he_not, ↓reduceIte, true_or, Int.add_zero]
      · simp only [show (e == v) = false from decide_eq_false hev, Ne.symm hev, Bool.false_eq_true, ↓reduceIte,
          false_or, Int.zero_add]

/-- Exact rational characterization of `clauseToCPLineq` on a duplicate-free positive clause. -/
theorem cpHoldsQ_pos_clause_iff {M : Nat} {es : List (Fin M)} (hnd : es.Nodup) (x : Fin M → ℚ) :
    cpHoldsQ (clauseToCPLineq (es.map fun e => ⟨e, true⟩)) x ↔ (1 : ℚ) ≤ ∑ e ∈ es.toFinset, x e := by
  classical
  dsimp only [cpHoldsQ, cpLhsQ, clauseToCPLineq]
  rw [intSum_map_lit_rhs_pos es, Int.sub_zero, Int.cast_one, ratSum_finRange_eq_sum]
  have hsum : ∑ i : Fin M,
      ((intSum (es.map fun e => (⟨e, true⟩ : Lit M))
          (fun l => if l.var == i then (if l.sign then 1 else -1) else 0) : Int) : ℚ) * x i =
      ∑ e ∈ es.toFinset, x e := by
    have h1 : ∀ i : Fin M,
        ((intSum (es.map fun e => (⟨e, true⟩ : Lit M))
            (fun l => if l.var == i then (if l.sign then 1 else -1) else 0) : Int) : ℚ) * x i =
        if i ∈ es.toFinset then x i else 0 := fun i => by
      rw [intSum_map_lit_coeff true i hnd]; by_cases hi : i ∈ es <;> simp [hi]
    simp_rw [h1]; rw [Finset.sum_ite_mem, Finset.univ_inter]
  rw [hsum]

/-- Exact rational characterization of `clauseToCPLineq` on a duplicate-free negative clause. -/
theorem cpHoldsQ_neg_clause_iff {M : Nat} {es : List (Fin M)} (hnd : es.Nodup) (x : Fin M → ℚ) :
    cpHoldsQ (clauseToCPLineq (es.map fun e => ⟨e, false⟩)) x ↔
      ∑ e ∈ es.toFinset, x e ≤ (es.length : ℚ) - 1 := by
  classical
  dsimp only [cpHoldsQ, cpLhsQ, clauseToCPLineq]
  rw [intSum_map_lit_rhs_neg es, Int.cast_sub, Int.cast_one, Int.cast_natCast, ratSum_finRange_eq_sum]
  have hsum : ∑ i : Fin M,
      ((intSum (es.map fun e => (⟨e, false⟩ : Lit M))
          (fun l => if l.var == i then (if l.sign then 1 else -1) else 0) : Int) : ℚ) * x i =
      - ∑ e ∈ es.toFinset, x e := by
    have h1 : ∀ i : Fin M,
        ((intSum (es.map fun e => (⟨e, false⟩ : Lit M))
            (fun l => if l.var == i then (if l.sign then 1 else -1) else 0) : Int) : ℚ) * x i =
        if i ∈ es.toFinset then - x i else 0 := fun i => by
      rw [intSum_map_lit_coeff false i hnd]; by_cases hi : i ∈ es <;> simp [hi]
    simp_rw [h1]; rw [Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_neg_distrib]
  rw [hsum]; constructor <;> intro h <;> linarith

private theorem pairwise_finRange_lt' (N : Nat) :
    (List.finRange N).Pairwise (fun u v : Fin N => u.val < v.val) := by
  rw [List.pairwise_iff_getElem]
  intro i j hi hj hij; simp [hij]

private theorem mem_orderedPairs_iff {N : Nat} :
    ∀ {S : List (Fin N)}, S.Pairwise (fun u v => u.val < v.val) →
      ∀ {u v : Fin N}, (u, v) ∈ orderedPairs S ↔ u ∈ S ∧ v ∈ S ∧ u.val < v.val
  | [], _, _, _ => by simp [orderedPairs]
  | x :: xs, hpw, u, v => by
      obtain ⟨hx, hxs⟩ := List.pairwise_cons.mp hpw
      simp only [orderedPairs, List.mem_append, List.mem_map, mem_orderedPairs_iff hxs]
      constructor
      · rintro (⟨y, hy, heq⟩ | ⟨hu, hv, hlt⟩)
        · obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq
          exact ⟨List.mem_cons_self, List.mem_cons_of_mem x hy, hx y hy⟩
        · exact ⟨List.mem_cons_of_mem x hu, List.mem_cons_of_mem x hv, hlt⟩
      · rintro ⟨hu, hv, hlt⟩
        rcases List.mem_cons.mp hu with rfl | hu' <;> rcases List.mem_cons.mp hv with rfl | hv'
        · exact absurd hlt (Nat.lt_irrefl _)
        · exact Or.inl ⟨v, hv', rfl⟩
        · exact absurd (Nat.lt_trans hlt (hx u hu')) (Nat.lt_irrefl _)
        · exact Or.inr ⟨hu', hv', hlt⟩

private theorem sum_orderedEdgeVars_eq_pairs {N : Nat} {S : List (Fin N)}
    (hpw : S.Pairwise (fun u v => u.val < v.val)) (x : Fin (ramseyNumVars N) → ℚ) :
    ∑ e ∈ (orderedEdgeVars S).toFinset, x e =
      ∑ p ∈ orderedPairsFinset S.toFinset, symEdgeVal x p.1 p.2 := by
  classical
  have hmem : ∀ e : Fin (ramseyNumVars N), e ∈ orderedEdgeVars S ↔
      (decodeEdgeVar e).1.1 ∈ S ∧ (decodeEdgeVar e).1.2 ∈ S := fun e => by
    simp only [orderedEdgeVars, List.mem_filterMap]
    constructor
    · rintro ⟨⟨u, v⟩, hp, hopt⟩
      split_ifs at hopt with hlt
      injection hopt with he
      obtain ⟨hu, hv, _⟩ := (mem_orderedPairs_iff hpw).mp hp
      rw [← he, decodeEdgeVar_edgeVar]; exact ⟨hu, hv⟩
    · rintro ⟨h1, h2⟩
      refine ⟨(decodeEdgeVar e).1, (mem_orderedPairs_iff hpw).mpr ⟨h1, h2, (decodeEdgeVar e).2⟩, ?_⟩
      simp [(decodeEdgeVar e).2]
  refine Finset.sum_nbij decodePair
    (fun e he => by
      obtain ⟨h1, h2⟩ := (hmem e).mp (List.mem_toFinset.mp he)
      exact mem_orderedPairsFinset.mpr ⟨List.mem_toFinset.mpr h1, List.mem_toFinset.mpr h2, (decodeEdgeVar e).2⟩)
    (fun e₁ _ e₂ _ h => by
      simp only [decodePair] at h
      have h1 := edgeVar_decodeEdgeVar e₁; have h2 := edgeVar_decodeEdgeVar e₂
      rw [← h1, ← h2]; apply Fin.ext
      simp only [edgeVar, congrArg Prod.fst h, congrArg Prod.snd h])
    (fun p hp => by
      obtain ⟨h1, h2, hlt⟩ := mem_orderedPairsFinset.mp hp
      refine ⟨edgeVar p.1 p.2 hlt, List.mem_toFinset.mpr ((hmem _).mpr ?_), by simp [decodePair]⟩
      simp only [decodeEdgeVar_edgeVar]
      exact ⟨List.mem_toFinset.mp h1, List.mem_toFinset.mp h2⟩)
    (fun e _ => by
      have hlt := (decodeEdgeVar e).2
      rw [decodePair, symEdgeVal_of_lt x hlt, edgeVar_decodeEdgeVar])

/-- **Exact `Eq. (6)` Bridge for `cnfToPolySystem (diagRamseyCNF k N)`:**
`x` lies in the LP relaxation `FracSol (cnfToPolySystem (diagRamseyCNF k N))` iff `x ∈ [0, 1]^n`
and every `k`-subset `K ⊆ Fin N` satisfies `1 ≤ ∑_{e ∈ E(K)} x_e ≤ Nat.choose k 2 - 1`. -/
theorem fracSol_diagRamseyCNF_iff {k N : Nat} (x : Fin (ramseyNumVars N) → ℚ) :
    FracSol (cnfToPolySystem (diagRamseyCNF k N)) x ↔
      InUnitCube x ∧
      ∀ K : Finset (Fin N), K.card = k →
        (1 : ℚ) ≤ ∑ p ∈ orderedPairsFinset K, symEdgeVal x p.1 p.2 ∧
        ∑ p ∈ orderedPairsFinset K, symEdgeVal x p.1 p.2 ≤ (Nat.choose k 2 : ℚ) - 1 := by
  classical
  constructor
  · rintro ⟨hcube, hP⟩
    refine ⟨hcube, fun K hKcard => ?_⟩
    let S := (List.finRange N).filter (fun u => decide (u ∈ K))
    have hmemS : ∀ u : Fin N, u ∈ S ↔ u ∈ K := fun u => by simp [S, List.mem_finRange]
    have hndS : S.Nodup := (List.nodup_finRange N).filter _
    have htoS : S.toFinset = K := by ext u; rw [List.mem_toFinset, hmemS]
    have hlenS : S.length = k := by have hc := List.toFinset_card_of_nodup hndS; rw [htoS, hKcard] at hc; exact hc.symm
    have hsubS : S ∈ kSublists k (List.finRange N) := hlenS ▸ filter_mem_kSublists (List.finRange N) _
    have hpwS := pairwise_of_mem_kSublists (pairwise_finRange_lt' N) hsubS
    have hcl_mem : noCliqueClause S ∈ cliqueClauses k N := List.mem_map.mpr ⟨S, hsubS, rfl⟩
    have hin_mem : noIndepClause S ∈ indepClauses k N := List.mem_map.mpr ⟨S, hsubS, rfl⟩
    have hcl_w := cliqueClauses_vars_and_width hcl_mem
    have hndE : (orderedEdgeVars S).Nodup := by simpa [noCliqueClause, List.map_map, Function.comp_def] using hcl_w.1
    have hlenE : (orderedEdgeVars S).length = Nat.choose k 2 := by simpa [noCliqueClause] using hcl_w.2.1
    have hpos := hP (clauseToCPLineq (noIndepClause S))
      (List.mem_map.mpr ⟨noIndepClause S, List.mem_append_right _ hin_mem, rfl⟩)
    have hneg := hP (clauseToCPLineq (noCliqueClause S))
      (List.mem_map.mpr ⟨noCliqueClause S, List.mem_append_left _ hcl_mem, rfl⟩)
    rw [noIndepClause, cpHoldsQ_pos_clause_iff hndE x, sum_orderedEdgeVars_eq_pairs hpwS x, htoS] at hpos
    rw [noCliqueClause, cpHoldsQ_neg_clause_iff hndE x, sum_orderedEdgeVars_eq_pairs hpwS x, htoS, hlenE] at hneg
    exact ⟨hpos, hneg⟩
  · rintro ⟨hcube, hall⟩
    refine ⟨hcube, fun l hl => ?_⟩
    obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hl
    rcases List.mem_append.mp hc with hcl | hin
    · obtain ⟨S, hS, rfl⟩ := List.mem_map.mp hcl
      have hpwS := pairwise_of_mem_kSublists (pairwise_finRange_lt' N) hS
      have hndS : S.Nodup := hpwS.imp fun h he => Nat.ne_of_lt h (congrArg Fin.val he)
      have hcardS : S.toFinset.card = k := by rw [List.toFinset_card_of_nodup hndS, length_of_mem_kSublists hS]
      have hcl_w := cliqueClauses_vars_and_width hcl
      have hndE : (orderedEdgeVars S).Nodup := by simpa [noCliqueClause, List.map_map, Function.comp_def] using hcl_w.1
      have hlenE : (orderedEdgeVars S).length = Nat.choose k 2 := by simpa [noCliqueClause] using hcl_w.2.1
      rw [noCliqueClause, cpHoldsQ_neg_clause_iff hndE x, sum_orderedEdgeVars_eq_pairs hpwS x, hlenE]
      exact (hall S.toFinset hcardS).2
    · obtain ⟨T, hT, rfl⟩ := List.mem_map.mp hin
      have hpwT := pairwise_of_mem_kSublists (pairwise_finRange_lt' N) hT
      have hndT : T.Nodup := hpwT.imp fun h he => Nat.ne_of_lt h (congrArg Fin.val he)
      have hcardT : T.toFinset.card = k := by rw [List.toFinset_card_of_nodup hndT, length_of_mem_kSublists hT]
      have hndE : (orderedEdgeVars T).Nodup := by
        simpa [noIndepClause, List.map_map, Function.comp_def] using (indepClauses_vars_and_width hin).1
      rw [noIndepClause, cpHoldsQ_pos_clause_iff hndE x, sum_orderedEdgeVars_eq_pairs hpwT x]
      exact (hall T.toFinset hcardT).1

/-! ## Section 2: Model Fractional Graphs & `[LAU12-E2]` `e`-Round Delayer Induction -/

/-- Active integral vertex set `I = range emb` (`|I| = 2 * i`) of a round-`i` embedding. -/
def activeSet {N i : Nat} (emb : Fin (2 * i) ↪ Fin N) : Finset (Fin N) :=
  Finset.univ.map emb

/-- Cardinality of `activeSet emb` equals `2 * i`. -/
@[simp] theorem card_activeSet {N i : Nat} (emb : Fin (2 * i) ↪ Fin N) :
    (activeSet emb).card = 2 * i := by
  simp [activeSet]

/-- Inverse lookup of `u ∈ activeSet emb` inside `Fin (2 * i)`. -/
noncomputable def invEmb {N i : Nat} (emb : Fin (2 * i) ↪ Fin N) {u : Fin N}
    (hu : u ∈ activeSet emb) : Fin (2 * i) :=
  Classical.choose (Finset.mem_map.mp hu)

/-- `emb (invEmb emb hu) = u`. -/
@[simp] theorem emb_invEmb {N i : Nat} (emb : Fin (2 * i) ↪ Fin N) {u : Fin N}
    (hu : u ∈ activeSet emb) : emb (invEmb emb hu) = u :=
  (Classical.choose_spec (Finset.mem_map.mp hu)).2

/-- `invEmb emb (emb j) = j`. -/
@[simp] theorem invEmb_emb {N i : Nat} (emb : Fin (2 * i) ↪ Fin N) (j : Fin (2 * i))
    (hj : emb j ∈ activeSet emb) : invEmb emb hj = j :=
  emb.injective (emb_invEmb emb hj)

/-- Lift an index `j : Fin (2 * i)` to `Fin (2 * e)` given `i ≤ e`. -/
def liftIdx {i e : Nat} (hi : i ≤ e) (j : Fin (2 * i)) : Fin (2 * e) :=
  ⟨j.val, by omega⟩

/-- Pad a round-`i` diagonal bit vector `d : Fin i → Bool` to `Fin e → Bool`. -/
def padDiag {i e : Nat} (_hi : i ≤ e) (d : Fin i → Bool) : Fin e → Bool :=
  fun m => if hm : m.val < i then d ⟨m.val, hm⟩ else false

/-- **Model Fractional Graph (`modelFracGraph`):**
Embeds `H : DiagFlipRamseyModel k` onto `activeSet emb` using diagonal colors `d : Fin i → Bool`,
setting all edges with an endpoint outside `activeSet emb` to `1/2`. -/
noncomputable def modelFracGraph {k N i : Nat} (H : DiagFlipRamseyModel k)
    (hi : i ≤ 2 ^ (k / 2 - 1)) (emb : Fin (2 * i) ↪ Fin N) (d : Fin i → Bool) :
    Fin (ramseyNumVars N) → ℚ := fun edge =>
  let u := (decodeEdgeVar edge).1.1; let v := (decodeEdgeVar edge).1.2
  if hu : u ∈ activeSet emb then
    if hv : v ∈ activeSet emb then
      if diagCompleteEdge H.ω (padDiag hi d) (liftIdx hi (invEmb emb hu)) (liftIdx hi (invEmb emb hv))
      then 1 else 0
    else (1 : ℚ) / 2
  else (1 : ℚ) / 2

/-- `modelFracGraph H hi emb d` is a fractional graph on `activeSet emb`. -/
theorem modelFracGraph_isFracGraphOn {k N i : Nat} (H : DiagFlipRamseyModel k)
    (hi : i ≤ 2 ^ (k / 2 - 1)) (emb : Fin (2 * i) ↪ Fin N) (d : Fin i → Bool) :
    IsFracGraphOn (activeSet emb) (modelFracGraph H hi emb d) := fun u v hlt => by
  simp only [modelFracGraph, decodeEdgeVar_edgeVar]
  by_cases hu : u ∈ activeSet emb <;> by_cases hv : v ∈ activeSet emb <;> simp [hu, hv]

/-- Symmetric edge evaluation of `modelFracGraph` on two distinct active vertices `u, v ∈ activeSet emb`. -/
theorem modelFracGraph_symEdgeVal_mem {k N i : Nat} (H : DiagFlipRamseyModel k)
    (hi : i ≤ 2 ^ (k / 2 - 1)) (emb : Fin (2 * i) ↪ Fin N) (d : Fin i → Bool)
    {u v : Fin N} (hu : u ∈ activeSet emb) (hv : v ∈ activeSet emb) (hne : u ≠ v) :
    symEdgeVal (modelFracGraph H hi emb d) u v =
      if diagCompleteEdge H.ω (padDiag hi d) (liftIdx hi (invEmb emb hu)) (liftIdx hi (invEmb emb hv))
      then 1 else 0 := by
  rcases Nat.lt_or_gt_of_ne (fun h => hne (Fin.ext h)) with hlt | hgt
  · rw [symEdgeVal_of_lt _ hlt]; simp [modelFracGraph, hu, hv]
  · rw [symEdgeVal_symm, symEdgeVal_of_lt _ hgt]
    simp only [modelFracGraph, decodeEdgeVar_edgeVar, hu, hv, ↓reduceDIte]
    rw [diagCompleteEdge_symm]

/-- At round `i = 0`, `modelFracGraph` equals the all-`1/2` point `fun _ => 1/2`. -/
theorem modelFracGraph_zero_eq_allHalf {k N : Nat} (H : DiagFlipRamseyModel k)
    (emb : Fin (2 * 0) ↪ Fin N) (d : Fin 0 → Bool) :
    modelFracGraph H (Nat.zero_le _) emb d = fun _ => (1 : ℚ) / 2 := by
  funext edge
  have hno : (decodeEdgeVar edge).1.1 ∉ activeSet emb := fun h => by
    obtain ⟨j, _, _⟩ := Finset.mem_map.mp h; have := j.isLt; omega
  simp [modelFracGraph, hno]

private theorem eq6_of_witness_edges {k N : Nat} {x : Fin (ramseyNumVars N) → ℚ}
    (hcube : InUnitCube x) {K : Finset (Fin N)} (hKcard : K.card = k)
    {p₁ p₀ : Fin N × Fin N} (hp₁ : p₁ ∈ orderedPairsFinset K) (hp₀ : p₀ ∈ orderedPairsFinset K)
    (hv₁ : symEdgeVal x p₁.1 p₁.2 = 1) (hv₀ : symEdgeVal x p₀.1 p₀.2 = 0) :
    (1 : ℚ) ≤ ∑ p ∈ orderedPairsFinset K, symEdgeVal x p.1 p.2 ∧
    ∑ p ∈ orderedPairsFinset K, symEdgeVal x p.1 p.2 ≤ (Nat.choose k 2 : ℚ) - 1 := by
  have hbounds : ∀ p ∈ orderedPairsFinset K, (0 : ℚ) ≤ symEdgeVal x p.1 p.2 ∧ symEdgeVal x p.1 p.2 ≤ 1 :=
    fun p hp => by rw [symEdgeVal_of_lt x (mem_orderedPairsFinset.mp hp).2.2]; exact hcube _
  set T := ∑ p ∈ orderedPairsFinset K, symEdgeVal x p.1 p.2
  constructor
  · calc (1 : ℚ) = symEdgeVal x p₁.1 p₁.2 := hv₁.symm
      _ ≤ T := Finset.single_le_sum (fun p hp => (hbounds p hp).1) hp₁
  · have hT := Finset.add_sum_erase (orderedPairsFinset K) (fun p => symEdgeVal x p.1 p.2) hp₀
    have hrest : ∑ p ∈ (orderedPairsFinset K).erase p₀, symEdgeVal x p.1 p.2 ≤
        (((orderedPairsFinset K).erase p₀).card : ℚ) := by
      calc ∑ p ∈ (orderedPairsFinset K).erase p₀, symEdgeVal x p.1 p.2
          ≤ ∑ _p ∈ (orderedPairsFinset K).erase p₀, (1 : ℚ) :=
            Finset.sum_le_sum fun p hp => (hbounds p (Finset.mem_of_mem_erase hp)).2
        _ = (((orderedPairsFinset K).erase p₀).card : ℚ) := by simp
    have hcard_er : (((orderedPairsFinset K).erase p₀).card : ℚ) = (Nat.choose k 2 : ℚ) - 1 := by
      have hpos : 1 ≤ (orderedPairsFinset K).card := Finset.card_pos.mpr ⟨p₀, hp₀⟩
      rw [Finset.card_erase_of_mem hp₀, Nat.cast_sub hpos, card_orderedPairsFinset, hKcard, Nat.cast_one]
    linarith

private theorem eq6_of_half_star {k N : Nat} (hk : 4 ≤ k) {I : Finset (Fin N)}
    {x : Fin (ramseyNumVars N) → ℚ} (hxfrac : IsFracGraphOn I x)
    {K : Finset (Fin N)} (hKcard : K.card = k) {w : Fin N} (hwK : w ∈ K) (hwNot : w ∉ I) :
    (1 : ℚ) ≤ ∑ p ∈ orderedPairsFinset K, symEdgeVal x p.1 p.2 ∧
    ∑ p ∈ orderedPairsFinset K, symEdgeVal x p.1 p.2 ≤ (Nat.choose k 2 : ℚ) - 1 := by
  classical
  have hcube := isFracGraphOn_inUnitCube hxfrac
  have hbounds : ∀ p ∈ orderedPairsFinset K, (0 : ℚ) ≤ symEdgeVal x p.1 p.2 ∧ symEdgeVal x p.1 p.2 ≤ 1 :=
    fun p hp => by rw [symEdgeVal_of_lt x (mem_orderedPairsFinset.mp hp).2.2]; exact hcube _
  let Star := (K.erase w).image (fun z => unorderedPairEdge w z)
  have hStar_sub : Star ⊆ orderedPairsFinset K := fun p hp => by
    obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp hp; obtain ⟨hne, hzK⟩ := Finset.mem_erase.mp hz
    exact unorderedPairEdge_mem hwK hzK hne.symm
  have hStar_inj : Set.InjOn (fun z => unorderedPairEdge w z) ((K.erase w : Finset (Fin N)) : Set (Fin N)) :=
    fun _ _ z₂ hz₂ hEq => (unorderedPairEdge_eq_iff.mp hEq).elim And.right
      (fun ⟨h, _⟩ => absurd h.symm (Finset.mem_erase.mp hz₂).1)
  have hStar_card : Star.card = k - 1 := by
    rw [Finset.card_image_of_injOn hStar_inj, Finset.card_erase_of_mem hwK, hKcard]
  have hStar_half : ∀ p ∈ Star, symEdgeVal x p.1 p.2 = (1 : ℚ) / 2 := fun p hp => by
    obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp hp
    rw [unorderedPairEdge_symm_apply (symEdgeVal x) (symEdgeVal_symm x)]
    have hxv := isFracGraphOn_symEdgeVal hxfrac (Finset.mem_erase.mp hz).1.symm
    simp only [show ¬ (w ∈ I ∧ z ∈ I) from fun h => hwNot h.1, ↓reduceIte] at hxv; exact hxv
  have hstar_sum : ∑ p ∈ Star, symEdgeVal x p.1 p.2 = ((k - 1 : Nat) : ℚ) * ((1 : ℚ) / 2) := by
    rw [Finset.sum_congr rfl hStar_half, Finset.sum_const, nsmul_eq_mul, hStar_card]
  have hk1_ge : (3 : ℚ) ≤ ((k - 1 : Nat) : ℚ) := by exact_mod_cast (show 3 ≤ k - 1 by omega)
  set T := ∑ p ∈ orderedPairsFinset K, symEdgeVal x p.1 p.2
  constructor
  · have hle : ∑ p ∈ Star, symEdgeVal x p.1 p.2 ≤ T :=
      Finset.sum_le_sum_of_subset_of_nonneg hStar_sub (fun p hp _ => (hbounds p hp).1)
    rw [hstar_sum] at hle; linarith
  · have hsum_one : ∑ p ∈ orderedPairsFinset K, (1 - symEdgeVal x p.1 p.2) = (Nat.choose k 2 : ℚ) - T := by
      rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, mul_one, card_orderedPairsFinset, hKcard]
    have hstar_one : ∑ p ∈ Star, (1 - symEdgeVal x p.1 p.2) = ((k - 1 : Nat) : ℚ) * ((1 : ℚ) / 2) := by
      have hcg : ∑ p ∈ Star, (1 - symEdgeVal x p.1 p.2) = ∑ _p ∈ Star, ((1 : ℚ) / 2) :=
        Finset.sum_congr rfl fun p hp => by rw [hStar_half p hp]; norm_num
      rw [hcg, Finset.sum_const, nsmul_eq_mul, hStar_card]
    have hle := Finset.sum_le_sum_of_subset_of_nonneg (f := fun p => 1 - symEdgeVal x p.1 p.2)
      hStar_sub (fun p hp _ => by linarith [(hbounds p hp).2])
    rw [hstar_one, hsum_one] at hle; linarith

/-- Every round-`i` model fractional graph (`i ≤ 2 ^ (k / 2 - 1)`, `k ≥ 4`) satisfies `Eq. (6)`
and hence lies in `FracSol (cnfToPolySystem (diagRamseyCNF k N))`. -/
theorem modelFracGraph_fracSol {k N i : Nat} (hk : 4 ≤ k) (H : DiagFlipRamseyModel k)
    (hi : i ≤ 2 ^ (k / 2 - 1)) (emb : Fin (2 * i) ↪ Fin N) (d : Fin i → Bool) :
    FracSol (cnfToPolySystem (diagRamseyCNF k N)) (modelFracGraph H hi emb d) := by
  classical
  have hxfrac := modelFracGraph_isFracGraphOn H hi emb d
  have hcube := isFracGraphOn_inUnitCube hxfrac
  rw [fracSol_diagRamseyCNF_iff]
  refine ⟨hcube, fun K hKcard => ?_⟩
  by_cases hsub : K ⊆ activeSet emb
  · let mapK : { u // u ∈ K } → Fin (2 * 2 ^ (k / 2 - 1)) := fun u => liftIdx hi (invEmb emb (hsub u.2))
    have hinj : Set.InjOn mapK (K.attach : Set { u // u ∈ K }) := fun u₁ _ u₂ _ hEq => by
      have hv : (mapK u₁).val = (mapK u₂).val := congrArg Fin.val hEq
      have hinv : invEmb emb (hsub u₁.2) = invEmb emb (hsub u₂.2) := Fin.ext hv
      exact Subtype.ext (by rw [← emb_invEmb emb (hsub u₁.2), ← emb_invEmb emb (hsub u₂.2), hinv])
    let S := K.attach.image mapK
    have hScard : S.card = k := by rw [Finset.card_image_of_injOn hinj, Finset.card_attach, hKcard]
    obtain ⟨⟨a₁, ha₁S, b₁, hb₁S, hlt₁, hc₁⟩, ⟨a₂, ha₂S, b₂, hb₂S, hlt₂, hc₂⟩⟩ :=
      diagFlipRamseyModel_both_edges H (padDiag hi d) hScard
    have extractEdge : ∀ {a b : Fin (2 * 2 ^ (k / 2 - 1))}, a ∈ S → b ∈ S → a.val < b.val →
        ∀ col : Bool, diagCompleteEdge H.ω (padDiag hi d) a b = col →
          ∃ p ∈ orderedPairsFinset K, symEdgeVal (modelFracGraph H hi emb d) p.1 p.2 = if col then 1 else 0 :=
      fun haS hbS hlt col hcol => by
        obtain ⟨u, _, rfl⟩ := Finset.mem_image.mp haS; obtain ⟨v, _, rfl⟩ := Finset.mem_image.mp hbS
        have huv : u.1 ≠ v.1 := fun h => by
          have : u = v := Subtype.ext h; subst this; exact Nat.lt_irrefl _ hlt
        refine ⟨unorderedPairEdge u.1 v.1, unorderedPairEdge_mem u.2 v.2 huv, ?_⟩
        rw [unorderedPairEdge_symm_apply (symEdgeVal _) (symEdgeVal_symm _),
          modelFracGraph_symEdgeVal_mem H hi emb d (hsub u.2) (hsub v.2) huv, hcol]
    obtain ⟨p₁, hp₁, hv₁⟩ := extractEdge ha₁S hb₁S hlt₁ true hc₁
    obtain ⟨p₀, hp₀, hv₀⟩ := extractEdge ha₂S hb₂S hlt₂ false hc₂
    simp only [↓reduceIte, Bool.false_eq_true] at hv₁ hv₀
    exact eq6_of_witness_edges hcube hKcard hp₁ hp₀ hv₁ hv₀
  · obtain ⟨w, hwK, hwNot⟩ := Finset.not_subset.mp hsub
    exact eq6_of_half_star hk hxfrac hKcard hwK hwNot

/-- Explicit `[LAU12-E2]` round-`(i + 1)` embedding extending `emb` by `2*i ↦ u` and `2*i + 1 ↦ v`. -/
def extendEmb {N i : Nat} (emb : Fin (2 * i) ↪ Fin N) {u v : Fin N}
    (hu : u ∉ activeSet emb) (hv : v ∉ activeSet emb) (hne : u ≠ v) : Fin (2 * (i + 1)) ↪ Fin N :=
  ⟨fun j =>
      if h : j.val < 2 * i then emb ⟨j.val, h⟩
      else if j.val = 2 * i then u else v,
   fun j₁ j₂ hEq => by
     have hnot_u : ∀ j : Fin (2 * i), emb j ≠ u := fun j h => hu (Finset.mem_map.mpr ⟨j, Finset.mem_univ _, h⟩)
     have hnot_v : ∀ j : Fin (2 * i), emb j ≠ v := fun j h => hv (Finset.mem_map.mpr ⟨j, Finset.mem_univ _, h⟩)
     dsimp only at hEq
     split_ifs at hEq with h1 h2 h2 h3 h2 h3 h2 h3 <;> first
       | exact Fin.ext (by simpa using congrArg Fin.val (emb.injective hEq))
       | exact Fin.ext (by omega) | exact absurd hEq (hnot_u _) | exact absurd hEq (hnot_v _)
       | exact absurd hEq.symm (hnot_u _) | exact absurd hEq.symm (hnot_v _)⟩

private theorem extendEmb_lt {N i : Nat} (emb : Fin (2 * i) ↪ Fin N) {u v : Fin N}
    (hu : u ∉ activeSet emb) (hv : v ∉ activeSet emb) (hne : u ≠ v) (j : Fin (2 * i)) :
    extendEmb emb hu hv hne ⟨j.val, by omega⟩ = emb j := by
  change (if h : j.val < 2 * i then emb ⟨j.val, h⟩ else if j.val = 2 * i then u else v) = emb j
  simp [j.isLt]

private theorem extendEmb_even {N i : Nat} (emb : Fin (2 * i) ↪ Fin N) {u v : Fin N}
    (hu : u ∉ activeSet emb) (hv : v ∉ activeSet emb) (hne : u ≠ v) :
    extendEmb emb hu hv hne ⟨2 * i, by omega⟩ = u := by
  change (if h : 2 * i < 2 * i then emb ⟨2 * i, h⟩ else if 2 * i = 2 * i then u else v) = u
  simp

private theorem extendEmb_odd {N i : Nat} (emb : Fin (2 * i) ↪ Fin N) {u v : Fin N}
    (hu : u ∉ activeSet emb) (hv : v ∉ activeSet emb) (hne : u ≠ v) :
    extendEmb emb hu hv hne ⟨2 * i + 1, by omega⟩ = v := by
  change (if h : 2 * i + 1 < 2 * i then emb ⟨2 * i + 1, h⟩ else if 2 * i + 1 = 2 * i then u else v) = v
  simp [show ¬ 2 * i + 1 < 2 * i by omega, show 2 * i + 1 ≠ 2 * i by omega]

/-- `activeSet (extendEmb emb hu hv hne) = insert u (insert v (activeSet emb))`. -/
theorem activeSet_extendEmb {N i : Nat} (emb : Fin (2 * i) ↪ Fin N) {u v : Fin N}
    (hu : u ∉ activeSet emb) (hv : v ∉ activeSet emb) (hne : u ≠ v) :
    activeSet (extendEmb emb hu hv hne) = insert u (insert v (activeSet emb)) := by
  ext w; simp only [activeSet, Finset.mem_map, Finset.mem_univ, true_and, Finset.mem_insert]
  constructor
  · rintro ⟨j, rfl⟩
    have hj : extendEmb emb hu hv hne j =
        if h : j.val < 2 * i then emb ⟨j.val, h⟩ else if j.val = 2 * i then u else v := rfl
    rw [hj]
    by_cases h1 : j.val < 2 * i
    · simp only [h1, ↓reduceDIte]; exact Or.inr (Or.inr ⟨⟨j.val, h1⟩, rfl⟩)
    · simp only [h1, ↓reduceDIte]
      by_cases h2 : j.val = 2 * i <;> simp [h2]
  · rintro (rfl | rfl | ⟨j, rfl⟩)
    · exact ⟨⟨2 * i, by omega⟩, extendEmb_even emb hu hv hne⟩
    · exact ⟨⟨2 * i + 1, by omega⟩, extendEmb_odd emb hu hv hne⟩
    · exact ⟨⟨j.val, by omega⟩, extendEmb_lt emb hu hv hne j⟩

/-- Explicit round-`(i + 1)` diagonal vector extending `d : Fin i → Bool` with `d' i = b`. -/
def extendDiag {i : Nat} (d : Fin i → Bool) (b : Bool) : Fin (i + 1) → Bool :=
  fun m => if hm : m.val < i then d ⟨m.val, hm⟩ else b

/-- Complementary pair extension property of the Delayer's round-`(i + 1)` move (`m := i + 1`). -/
theorem extendModel_isCompPairExt {k N i : Nat} (H : DiagFlipRamseyModel k)
    (hi : i + 1 ≤ 2 ^ (k / 2 - 1)) (emb : Fin (2 * i) ↪ Fin N) (d : Fin i → Bool)
    {u v : Fin N} (hu : u ∉ activeSet emb) (hv : v ∉ activeSet emb) (hne : u ≠ v) :
    IsCompPairExt (activeSet emb) (modelFracGraph H (Nat.le_of_succ_le hi) emb d) u v
      (modelFracGraph H hi (extendEmb emb hu hv hne) (extendDiag d true))
      (modelFracGraph H hi (extendEmb emb hv hu hne.symm) (extendDiag d false)) := by
  let emb' := extendEmb emb hu hv hne; let emb'' := extendEmb emb hv hu hne.symm
  let d' := extendDiag d true; let d'' := extendDiag d false
  let x := modelFracGraph H (Nat.le_of_succ_le hi) emb d
  let x' := modelFracGraph H hi emb' d'; let x'' := modelFracGraph H hi emb'' d''
  have hset' : activeSet emb' = insert u (insert v (activeSet emb)) := activeSet_extendEmb emb hu hv hne
  have hset'' : activeSet emb'' = insert u (insert v (activeSet emb)) := by
    rw [activeSet_extendEmb emb hv hu hne.symm, Finset.insert_comm]
  have hinv_old : ∀ {a : Fin N} (ha : a ∈ activeSet emb),
      (invEmb emb' (hset' ▸ Finset.mem_insert_of_mem (Finset.mem_insert_of_mem ha))).val = (invEmb emb ha).val ∧
      (invEmb emb'' (hset'' ▸ Finset.mem_insert_of_mem (Finset.mem_insert_of_mem ha))).val = (invEmb emb ha).val :=
    fun {a} ha => by
      set j := invEmb emb ha
      have h1 : emb' ⟨j.val, by omega⟩ = a := (extendEmb_lt emb hu hv hne j).trans (emb_invEmb emb ha)
      have h2 : emb'' ⟨j.val, by omega⟩ = a := (extendEmb_lt emb hv hu hne.symm j).trans (emb_invEmb emb ha)
      exact ⟨congrArg Fin.val (emb'.injective ((emb_invEmb emb' _).trans h1.symm)),
        congrArg Fin.val (emb''.injective ((emb_invEmb emb'' _).trans h2.symm))⟩
  have hinv_u' : (invEmb emb' (hset' ▸ Finset.mem_insert_self u _)).val = 2 * i :=
    congrArg Fin.val (emb'.injective ((emb_invEmb emb' _).trans (extendEmb_even emb hu hv hne).symm))
  have hinv_v' : (invEmb emb' (hset' ▸ Finset.mem_insert_of_mem (Finset.mem_insert_self v _))).val = 2 * i + 1 :=
    congrArg Fin.val (emb'.injective ((emb_invEmb emb' _).trans (extendEmb_odd emb hu hv hne).symm))
  have hinv_u'' : (invEmb emb'' (hset'' ▸ Finset.mem_insert_self u _)).val = 2 * i + 1 :=
    congrArg Fin.val (emb''.injective ((emb_invEmb emb'' _).trans (extendEmb_odd emb hv hu hne.symm).symm))
  have hinv_v'' : (invEmb emb'' (hset'' ▸ Finset.mem_insert_of_mem (Finset.mem_insert_self v _))).val = 2 * i :=
    congrArg Fin.val (emb''.injective ((emb_invEmb emb'' _).trans (extendEmb_even emb hv hu hne.symm).symm))
  have hedge_old : ∀ {j₁ j₂ : Fin (2 * i)},
      diagCompleteEdge H.ω (padDiag hi d') (liftIdx hi ⟨j₁.val, by omega⟩) (liftIdx hi ⟨j₂.val, by omega⟩) =
        diagCompleteEdge H.ω (padDiag (Nat.le_of_succ_le hi) d) (liftIdx (Nat.le_of_succ_le hi) j₁)
          (liftIdx (Nat.le_of_succ_le hi) j₂) ∧
      diagCompleteEdge H.ω (padDiag hi d'') (liftIdx hi ⟨j₁.val, by omega⟩) (liftIdx hi ⟨j₂.val, by omega⟩) =
        diagCompleteEdge H.ω (padDiag (Nat.le_of_succ_le hi) d) (liftIdx (Nat.le_of_succ_le hi) j₁)
          (liftIdx (Nat.le_of_succ_le hi) j₂) := fun {j₁ j₂} => by
    have hcongr : ∀ (b : Bool),
        diagCompleteEdge H.ω (padDiag hi (extendDiag d b)) (liftIdx (Nat.le_of_succ_le hi) j₁)
          (liftIdx (Nat.le_of_succ_le hi) j₂) =
        diagCompleteEdge H.ω (padDiag (Nat.le_of_succ_le hi) d) (liftIdx (Nat.le_of_succ_le hi) j₁)
          (liftIdx (Nat.le_of_succ_le hi) j₂) := fun b => by
      dsimp only [diagCompleteEdge]
      by_cases h1 : liftIdx (Nat.le_of_succ_le hi) j₁ = liftIdx (Nat.le_of_succ_le hi) j₂
      · simp only [h1, ↓reduceIte]
      · simp only [h1, ↓reduceIte]
        by_cases h2 : (liftIdx (Nat.le_of_succ_le hi) j₁).val / 2 =
            (liftIdx (Nat.le_of_succ_le hi) j₂).val / 2
        · simp only [h2, ↓reduceDIte, padDiag, extendDiag, pairOf, liftIdx, show j₁.val / 2 < i by omega,
            show j₁.val / 2 < i + 1 by omega]
        · simp only [h2, ↓reduceDIte]
    exact ⟨hcongr true, hcongr false⟩
  refine ⟨hset' ▸ modelFracGraph_isFracGraphOn H hi emb' d',
    hset'' ▸ modelFracGraph_isFracGraphOn H hi emb'' d'', ?_, ?_⟩
  · intro a ha b hb hab
    have ha' : a ∈ activeSet emb' := hset' ▸ Finset.mem_insert_of_mem (Finset.mem_insert_of_mem ha)
    have hb' : b ∈ activeSet emb' := hset' ▸ Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hb)
    have ha'' : a ∈ activeSet emb'' := hset'' ▸ Finset.mem_insert_of_mem (Finset.mem_insert_of_mem ha)
    have hb'' : b ∈ activeSet emb'' := hset'' ▸ Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hb)
    rw [modelFracGraph_symEdgeVal_mem H hi emb' d' ha' hb' hab,
      modelFracGraph_symEdgeVal_mem H hi emb'' d'' ha'' hb'' hab,
      modelFracGraph_symEdgeVal_mem H (Nat.le_of_succ_le hi) emb d ha hb hab]
    have ha_eq := hinv_old ha; have hb_eq := hinv_old hb
    rw [show liftIdx hi (invEmb emb' ha') = liftIdx hi ⟨(invEmb emb ha).val, by omega⟩ from Fin.ext ha_eq.1,
      show liftIdx hi (invEmb emb' hb') = liftIdx hi ⟨(invEmb emb hb).val, by omega⟩ from Fin.ext hb_eq.1,
      show liftIdx hi (invEmb emb'' ha'') = liftIdx hi ⟨(invEmb emb ha).val, by omega⟩ from Fin.ext ha_eq.2,
      show liftIdx hi (invEmb emb'' hb'') = liftIdx hi ⟨(invEmb emb hb).val, by omega⟩ from Fin.ext hb_eq.2,
      (hedge_old (j₁ := invEmb emb ha) (j₂ := invEmb emb hb)).1,
      (hedge_old (j₁ := invEmb emb ha) (j₂ := invEmb emb hb)).2]
    exact ⟨rfl, rfl⟩
  · intro a ha b hb hab hinter
    have hnotI : ¬ (a ∈ activeSet emb ∧ b ∈ activeSet emb) := fun ⟨haI, hbI⟩ => by
      obtain ⟨w, hw⟩ := Finset.card_pos.mp hinter
      obtain ⟨hw1, hw2⟩ := Finset.mem_inter.mp hw
      simp only [Finset.mem_insert, Finset.mem_singleton] at hw1 hw2
      rcases hw1 with rfl | rfl <;> rcases hw2 with rfl | rfl <;>
        first | exact hu haI | exact hv haI | exact hu hbI | exact hv hbI
    have hx_half : symEdgeVal x a b = (1 : ℚ) / 2 := by
      have h := isFracGraphOn_symEdgeVal (modelFracGraph_isFracGraphOn H (Nat.le_of_succ_le hi) emb d) hab
      simpa only [hnotI, ↓reduceIte] using h
    refine ⟨hx_half, ?_⟩
    have ha' : a ∈ activeSet emb' := hset' ▸ ha; have hb' : b ∈ activeSet emb' := hset' ▸ hb
    have ha'' : a ∈ activeSet emb'' := hset'' ▸ ha; have hb'' : b ∈ activeSet emb'' := hset'' ▸ hb
    rw [modelFracGraph_symEdgeVal_mem H hi emb' d' ha' hb' hab,
      modelFracGraph_symEdgeVal_mem H hi emb'' d'' ha'' hb'' hab]
    -- Show the two Boolean edge colors are strict complements of each other.
    have hcomp_bool :
        diagCompleteEdge H.ω (padDiag hi d') (liftIdx hi (invEmb emb' ha')) (liftIdx hi (invEmb emb' hb')) =
          !(diagCompleteEdge H.ω (padDiag hi d'') (liftIdx hi (invEmb emb'' ha''))
            (liftIdx hi (invEmb emb'' hb''))) := by
      let m : Fin (2 ^ (k / 2 - 1)) := ⟨i, by omega⟩
      have hcomp_cross : ∀ (c : Fin N) (hc : c ∈ activeSet emb) (hc' : c ∈ activeSet emb') (hc'' : c ∈ activeSet emb''),
          diagCompleteEdge H.ω (padDiag hi d') (liftIdx hi (invEmb emb' hc')) (evenVert m) =
            !(diagCompleteEdge H.ω (padDiag hi d'') (liftIdx hi (invEmb emb'' hc'')) (oddVert m)) ∧
          diagCompleteEdge H.ω (padDiag hi d') (liftIdx hi (invEmb emb' hc')) (oddVert m) =
            !(diagCompleteEdge H.ω (padDiag hi d'') (liftIdx hi (invEmb emb'' hc'')) (evenVert m)) :=
        fun c hc hc' hc'' => by
          have hc_eq := hinv_old hc
          have hlift : liftIdx hi (invEmb emb' hc') = liftIdx hi (invEmb emb'' hc'') :=
            Fin.ext (hc_eq.1.trans hc_eq.2.symm)
          have hlt_c : (liftIdx hi (invEmb emb'' hc'')).val < 2 * m.val := by
            dsimp only [liftIdx, m]; rw [hc_eq.2]; exact (invEmb emb hc).isLt
          have hnd_e : diagCompleteEdge H.ω (padDiag hi d') (liftIdx hi (invEmb emb'' hc'')) (evenVert m) =
              diagCompleteEdge H.ω (padDiag hi d'') (liftIdx hi (invEmb emb'' hc'')) (evenVert m) := by
            rw [diagCompleteEdge_of_lt_pair _ _ (by dsimp [evenVert]; omega),
              diagCompleteEdge_of_lt_pair _ _ (by dsimp [evenVert]; omega)]
          have hnd_o : diagCompleteEdge H.ω (padDiag hi d') (liftIdx hi (invEmb emb'' hc'')) (oddVert m) =
              diagCompleteEdge H.ω (padDiag hi d'') (liftIdx hi (invEmb emb'' hc'')) (oddVert m) := by
            rw [diagCompleteEdge_of_lt_pair _ _ (by dsimp [oddVert]; omega),
              diagCompleteEdge_of_lt_pair _ _ (by dsimp [oddVert]; omega)]
          rw [hlift, hnd_e, hnd_o, diagCompleteEdge_complement H.ω (padDiag hi d'') m _ hlt_c]
          simp
      have hdiag_uv : diagCompleteEdge H.ω (padDiag hi d') (evenVert m) (oddVert m) =
          !(diagCompleteEdge H.ω (padDiag hi d'') (oddVert m) (evenVert m)) := by
        rw [diagCompleteEdge_symm _ _ (oddVert m), diagCompleteEdge_diag, diagCompleteEdge_diag]
        simp [d', d'', padDiag, extendDiag, m]
      simp only [Finset.mem_insert] at ha hb
      rcases ha with rfl | rfl | haI <;> rcases hb with rfl | rfl | hbI
      · exact absurd rfl hab
      · rw [show liftIdx hi (invEmb emb' ha') = evenVert m from Fin.ext hinv_u',
          show liftIdx hi (invEmb emb' hb') = oddVert m from Fin.ext hinv_v',
          show liftIdx hi (invEmb emb'' ha'') = oddVert m from Fin.ext hinv_u'',
          show liftIdx hi (invEmb emb'' hb'') = evenVert m from Fin.ext hinv_v'']
        exact hdiag_uv
      · rw [show liftIdx hi (invEmb emb' ha') = evenVert m from Fin.ext hinv_u',
          show liftIdx hi (invEmb emb'' ha'') = oddVert m from Fin.ext hinv_u'',
          diagCompleteEdge_symm _ _ (evenVert m), diagCompleteEdge_symm _ _ (oddVert m)]
        exact (hcomp_cross b hbI hb' hb'').1
      · rw [show liftIdx hi (invEmb emb' ha') = oddVert m from Fin.ext hinv_v',
          show liftIdx hi (invEmb emb' hb') = evenVert m from Fin.ext hinv_u',
          show liftIdx hi (invEmb emb'' ha'') = evenVert m from Fin.ext hinv_v'',
          show liftIdx hi (invEmb emb'' hb'') = oddVert m from Fin.ext hinv_u'',
          diagCompleteEdge_symm H.ω (padDiag hi d') (oddVert m) (evenVert m),
          diagCompleteEdge_symm H.ω (padDiag hi d'') (evenVert m) (oddVert m)]
        exact hdiag_uv
      · exact absurd rfl hab
      · rw [show liftIdx hi (invEmb emb' ha') = oddVert m from Fin.ext hinv_v',
          show liftIdx hi (invEmb emb'' ha'') = evenVert m from Fin.ext hinv_v'',
          diagCompleteEdge_symm _ _ (oddVert m), diagCompleteEdge_symm _ _ (evenVert m)]
        exact (hcomp_cross b hbI hb' hb'').2
      · rw [show liftIdx hi (invEmb emb' hb') = evenVert m from Fin.ext hinv_u',
          show liftIdx hi (invEmb emb'' hb'') = oddVert m from Fin.ext hinv_u'']
        exact (hcomp_cross a haI ha' ha'').1
      · rw [show liftIdx hi (invEmb emb' hb') = oddVert m from Fin.ext hinv_v',
          show liftIdx hi (invEmb emb'' hb'') = evenVert m from Fin.ext hinv_v'']
        exact (hcomp_cross a haI ha' ha'').2
      · exact absurd ⟨haI, hbI⟩ hnotI
    rw [hcomp_bool]; cases diagCompleteEdge H.ω (padDiag hi d'') _ _ <;> norm_num

/-- **Backward `e`-Round Delayer Induction (`lau12_delayer_induction`, `[LAU12-E2]`):**
For `k ≥ 4`, even `N ≥ 2 ^ (k / 2)`, and any `i + r = 2 ^ (k / 2 - 1)`, every round-`i` model
fractional graph lies in `CGPolytope r (cnfToPolySystem (diagRamseyCNF k N))`. -/
theorem lau12_delayer_induction {k N : Nat} (hk : 4 ≤ k) (hNeven : Even N)
    (hNge : 2 ^ (k / 2) ≤ N) (H : DiagFlipRamseyModel k) :
    ∀ r i : Nat, (hir : i + r = 2 ^ (k / 2 - 1)) →
      ∀ (emb : Fin (2 * i) ↪ Fin N) (d : Fin i → Bool),
        CGPolytope r (cnfToPolySystem (diagRamseyCNF k N)) (modelFracGraph H (by omega) emb d) := by
  intro r
  induction r with
  | zero =>
      intro i hir emb d
      exact (cgPolytope_zero_iff_fracSol _ _).mpr (modelFracGraph_fracSol hk H (by omega) emb d)
  | succ r' ih =>
      intro i hir emb d
      have h2e : 2 * 2 ^ (k / 2 - 1) = 2 ^ (k / 2) := by
        conv_rhs => rw [show k / 2 = (k / 2 - 1) + 1 by omega, Nat.pow_succ, mul_comm]
      have hcardJ : (Finset.univ \ activeSet emb).card = N - 2 * i := by
        rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin, card_activeSet]
      have hJeven : Even (Finset.univ \ activeSet emb).card := by
        obtain ⟨q, hq⟩ := hNeven; rw [hcardJ]; exact ⟨q - i, by omega⟩
      have hJge2 : 2 ≤ (Finset.univ \ activeSet emb).card := by rw [hcardJ]; omega
      let S : (Fin (ramseyNumVars N) → ℚ) → Prop := fun y =>
        ∃ (emb1 : Fin (2 * (i + 1)) ↪ Fin N) (d1 : Fin (i + 1) → Bool),
          y = modelFracGraph H (by omega) emb1 d1
      refine lau12_lemma6_overlapping_protection (S := S)
        (modelFracGraph_isFracGraphOn H (by omega) emb d) hJeven hJge2 ?_ ?_
      · intro u v hu hv hne
        exact ⟨_, _, ⟨extendEmb emb hu hv hne, extendDiag d true, rfl⟩,
          ⟨extendEmb emb hv hu hne.symm, extendDiag d false, rfl⟩,
          extendModel_isCompPairExt H (by omega) emb d hu hv hne⟩
      · rintro y ⟨emb1, d1, rfl⟩
        exact ih (i + 1) (by omega) emb1 d1

/-! ## Section 3: Sharpened `[LAU12-E4]` `Theorem 7` & Clocked `cpVerifier` Corollary -/

/-- **All-`1/2` Graph Survives `2 ^ (k / 2 - 1)` Chvátal–Gomory Rounds:**
For all `k ≥ 4` (even and odd) and every even `N ≥ 2 ^ (k / 2)`, the midpoint `fun _ => 1/2`
lies in `CGPolytope (2 ^ (k / 2 - 1)) (cnfToPolySystem (diagRamseyCNF k N))`. -/
theorem lau12_allHalf_in_cgPolytope {k N : Nat} (hk : 4 ≤ k) (hNeven : Even N)
    (hNge : 2 ^ (k / 2) ≤ N) :
    CGPolytope (2 ^ (k / 2 - 1)) (cnfToPolySystem (diagRamseyCNF k N)) (fun _ => (1 : ℚ) / 2) := by
  obtain ⟨H⟩ := lau12_claim1_exists_model hk
  let emb0 : Fin 0 ↪ Fin N := ⟨Fin.elim0, fun a => Fin.elim0 a⟩
  let d0 : Fin 0 → Bool := Fin.elim0
  have h := lau12_delayer_induction hk hNeven hNge H (2 ^ (k / 2 - 1)) 0 (Nat.zero_add _) emb0 d0
  rwa [modelFracGraph_zero_eq_allHalf H emb0 d0] at h

/-- **Sharpened `[LAU12-E4]` Lauria Theorem 7 (General Even `N ≥ 2 ^ (k / 2)`, All `k ≥ 4`):**
Establishes `CGRankAtLeast (2 ^ (k / 2 - 1) + 1)`, strict `cpDivisionDepth π > 2 ^ (k / 2 - 1)`
for every Cutting Planes refutation `π`, and strict `cnfCGRank > 2 ^ (k / 2 - 1)` whenever
`diagRamseyCNF k N` is unsatisfiable. -/
theorem lau12_thm7_general_even {k N : Nat} (hk : 4 ≤ k) (hNeven : Even N)
    (hNge : 2 ^ (k / 2) ≤ N) :
    CGRankAtLeast (2 ^ (k / 2 - 1) + 1) (cnfToPolySystem (diagRamseyCNF k N)) ∧
    (∀ π : CPProof (diagRamseyCNF k N), 2 ^ (k / 2 - 1) < cpDivisionDepth π) ∧
    (∀ hUnsat : (diagRamseyCNF k N).Unsatisfiable,
      2 ^ (k / 2 - 1) < cnfCGRank (diagRamseyCNF k N) hUnsat) := by
  have hpt := lau12_allHalf_in_cgPolytope hk hNeven hNge
  exact ⟨cgPolytope_nonempty_cgRankAtLeast ⟨_, hpt⟩,
    cgPolytope_nonempty_cpDivisionDepth_gt ⟨_, hpt⟩,
    fun hUnsat => lt_cnfCGRank_of_cgPolytope hUnsat hpt⟩

/-- **Sharpened `[LAU12-E4]` Lauria Theorem 7 at `N = 4 ^ k` (All `k ≥ 4`, Even & Odd):**
At the canonical unsatisfiable Erdős–Szekeres instance `diagRamseyCNF k (4 ^ k)`,
`CGRankAtLeast (2 ^ (k / 2 - 1) + 1)`, `2 ^ (k / 2 - 1) < cnfCGRank`, and every Cutting Planes
refutation `π` satisfies `2 ^ (k / 2 - 1) < cpDivisionDepth π`. -/
theorem lau12_thm7_four_pow {k : Nat} (hk : 4 ≤ k) :
    CGRankAtLeast (2 ^ (k / 2 - 1) + 1) (cnfToPolySystem (diagRamseyCNF k (4 ^ k))) ∧
    2 ^ (k / 2 - 1) < cnfCGRank (diagRamseyCNF k (4 ^ k)) (diagRamseyCNF_unsat_four_pow k) ∧
    (∀ π : CPProof (diagRamseyCNF k (4 ^ k)), 2 ^ (k / 2 - 1) < cpDivisionDepth π) := by
  have hNeven : Even (4 ^ k) := by
    refine ⟨2 * 4 ^ (k - 1), ?_⟩
    conv_lhs => rw [show k = (k - 1) + 1 by omega, Nat.pow_succ]
    ring
  have hNge : 2 ^ (k / 2) ≤ 4 ^ k :=
    le_trans (Nat.pow_le_pow_right (by decide) (Nat.div_le_self k 2))
      (Nat.pow_le_pow_left (by decide : 2 ≤ 4) k)
  obtain ⟨h1, h2, h3⟩ := lau12_thm7_general_even hk hNeven hNge
  exact ⟨h1, h3 (diagRamseyCNF_unsat_four_pow k), h2⟩

private theorem cpStepDepths_le_idx {n : Nat} (cnf : CNF n) (steps : List (CPStep n)) :
    ∀ (prev : List (CPLineq n)) (prevD : List Nat),
      prev.length = prevD.length → cpStepsValid cnf prev steps = true →
      (∀ j < prevD.length, prevD.getD j 0 ≤ j) →
      ∀ j < (cpStepDepths prevD steps).length, (cpStepDepths prevD steps).getD j 0 ≤ j := by
  induction steps with
  | nil => intro _ _ _ _ h; exact h
  | cons s ss ih =>
      intro prev prevD hlen hval hprev j hj
      simp only [cpStepsValid, Bool.and_eq_true] at hval
      apply ih (prev ++ [s.ineq prev]) (prevD ++ [cpStepDepth prevD s])
        (by simp [hlen]) hval.2 ?_ j hj
      intro m hm
      rw [List.length_append, List.length_singleton] at hm
      by_cases hlt : m < prevD.length
      · simp only [List.getD_eq_getElem?_getD, List.getElem?_append_left hlt]; exact hprev m hlt
      · have heq : m = prevD.length := by omega
        subst heq
        simp only [List.getD_eq_getElem?_getD, List.getElem?_append_right (Nat.le_refl _),
          Nat.sub_self, List.getElem?_cons_zero, Option.getD_some]
        have hvs := hval.1
        cases s with
        | axiomNonneg _ | axiomUpper _ | axiomClause _ => exact Nat.zero_le _
        | add a b =>
            simp only [CPStep.isValid, Bool.and_eq_true, decide_eq_true_eq] at hvs; dsimp only [cpStepDepth]
            have := hprev a (hlen ▸ hvs.1); have := hprev b (hlen ▸ hvs.2); omega
        | scale _ a =>
            dsimp only [cpStepDepth]; have ha : a < prevD.length := hlen ▸ of_decide_eq_true hvs
            have := hprev a ha; omega
        | div _ a =>
            simp only [CPStep.isValid, Bool.and_eq_true, decide_eq_true_eq] at hvs; dsimp only [cpStepDepth]
            have ha : a < prevD.length := hlen ▸ hvs.1.1; have := hprev a ha; omega

/-- Every valid Cutting Planes refutation `π` has `cpDivisionDepth π < π.size` (since line `j`
has division-depth at most `j`). -/
theorem cpDivisionDepth_lt_size {n : Nat} {cnf : CNF n} (π : CPProof cnf) :
    cpDivisionDepth π < π.size := by
  have hpos : 0 < π.steps.length := List.length_pos_of_ne_nil π.nonempty
  have hlen : (cpStepDepths [] π.steps).length = π.steps.length := by
    rw [cpStepDepths_length, List.length_nil, Nat.zero_add]
  have hle := cpStepDepths_le_idx cnf π.steps [] [] rfl π.valid
    (fun _ h => False.elim (Nat.not_lt_zero _ h)) (π.steps.length - 1) (by rw [hlen]; omega)
  dsimp only [cpDivisionDepth, CPProof.size]; omega

/-- **Clocked `ClockedVerifierFor coSatWord` Corollary on `CuttingPlanesVerifierCore.cpVerifier`:**
Every proof word `pf` accepted by the clocked `BinaryMachine` Cutting Planes verifier `cpVerifier`
on `encodeFormula (diagRamseyCNF k (4 ^ k)).toFormula` (`k ≥ 4`) extracts a `CPProof` satisfying
`2 ^ (k / 2 - 1) < cpDivisionDepth π < π.size ≤ pf.length`. -/
theorem lau12_cpVerifier_diagRamsey_depth_and_bitlen_lb {k : Nat} (hk : 4 ≤ k)
    {pf : PNP.SATCertificate.Word}
    (hacc : cpVerifier.accepts (PNP.SATCertificate.encodeFormula (diagRamseyCNF k (4 ^ k)).toFormula) pf = true) :
    ∃ π : CPProof (diagRamseyCNF k (4 ^ k)),
      2 ^ (k / 2 - 1) < cpDivisionDepth π ∧ cpDivisionDepth π < π.size ∧ π.size ≤ pf.length := by
  obtain ⟨π, hsz⟩ := cpVerifier_accepts_cnf_sound hacc
  exact ⟨π, (lau12_thm7_four_pow hk).2.2 π, cpDivisionDepth_lt_size π, hsz⟩

end PNP.Lau12RamseyCuttingPlanesRankTheorem
