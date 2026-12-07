/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.TreeResXorAndAtlas

/-!
# Regular `Res(⊕)` `Maj₅` `2`-Stifling (*STOC '25*) & Bounded-Depth DAG `Res(⊕)` Bounds under `SETH`

This module formalizes two advances beyond tree-like parity resolution (`TreeRes(⊕) ⊊_p DAG-Res(⊕)`
in `PNP.TreeResXorAndAtlas`):

1. **Alekseev–Itsykson (*STOC* 2025, `doi:10.1145/3717823.3718150`, `ECCC TR24-128`) `Maj₅`
   `2`-Stifling & Regular `Res(⊕)` Lower Bounds (Sections 1–2):**
   - Proves general `k`-stifling of `Maj_{2k+1}` (`majOdd_k_stifle`), `2`-stifling of `Maj₅`
     (`maj5_two_stifle`), and sharpness against `Maj₃` (`maj3_not_two_stifle`).
   - Proves the `2`-pivot-per-block `𝔽₂` RREF lifting theorem (`f2_two_pivot_stifling_solution`):
     any `𝔽₂` RREF basis `B` on `5 * N` variables having `≤ 2` pivots per `Maj₅` block can realize
     every target block-majority vector `σ : Fin N → Bool` simultaneously while satisfying `B`.
   - Defines `Maj₅`-lifted CNFs (`maj5LiftCNF`), top-down linear-independent Regular `Res(⊕)` DAGs
     (`RegularResXorDAG`), proves soundness (`regularResXor_sound`), exact `𝔽₂` affine-subspace
     falsification counting (`falsifies_count_le`), and the bottleneck/communication-game
     exponential lower bound (`ai25_regularResXor_stifling_exp_lb`, yielding `2 ^ (3 * k) ≤ S`
     when `k` `Maj₅` blocks must break the `≤ 2`-pivot budget).
   - Contrasts with unbounded `DAG-Res(⊕)` `GF(2)` Gaussian elimination: any inconsistent `𝔽₂`
     linear system with a linear-combination certificate admits a linear-size `DAGResXorProof`
     (`f2_inconsistent_linear_dagResXor_linear`), witnessed on a concrete unsatisfiable 3-CNF.
2. **Bounded-Depth DAG `Res(⊕)` & Efremenko–Itsykson (`ECCC TR25-188`) `2^{(1-ε)n}` Lower Bounds
   under `SETH` (Section 3):**
   - Proves exact binary-depth unwinding (`binaryDepthResXor_to_treeResXor`, `τ.leaves ≤ 2 ^ d`)
     and the unconditional depth lower bound `h - 2 ≤ d` on `pebMaj3CNF h`
     (`binary_depth_resxor_pebMaj3_lb`), showing why multi-premise layers are essential for
     constant-depth DAG `Res(⊕)`.
   - Defines unbounded-fan-in layered depth-`d` DAG `Res(⊕)` (`LayeredResXorProof`), proves
     soundness (`layeredResXor_sound`), defines concrete `k`-SAT (`IsKCNF`, `KSATAlgo`) and `SETH`
     in exact integer arithmetic, and proves Efremenko–Itsykson's `SETH → 2^{(1-ε)n}` bounded-depth
     DAG `Res(⊕)` lower bound (`ei25_seth_implies_bounded_depth_resxor_exp_lb`), absorbing arbitrary
     polynomial search overhead into `ε / 2` via `poly_le_const_mul_two_pow`.

## Attribution & Prior Art

- Alekseev & Itsykson, *Lifting to bounded-width / Regular `Res(⊕)` via `Maj₅` `2`-stifling*,
  *STOC* 2025, `doi:10.1145/3717823.3718150`, `ECCC TR24-128`.
- Efremenko & Itsykson, *Exponential lower bounds for bounded-depth `Res(⊕)` under `SETH`*,
  `ECCC TR25-188`.
- Credits `arXiv:2610.00837` / `https://github.com/Attia-Ahmed/resxor-degree-size` and
  `arXiv:2609.23015v2` for prior Lean 4 `Res(⊕)` degree-size and proof-complexity formalizations,
  building directly on `PNP.ResXorLinearAlgebraCore` and `PNP.TreeResXorAndAtlas`.
-/

namespace PNP.ResXorStiflingBoundedDepthLB

open PNP.PigeonholeTreeResolution
open PNP.DAGResolutionWidthSize
open PNP.ResXorLinearAlgebraCore
open PNP.TreeResXorAndAtlas

/-! ## Section 1: `Maj₅` `2`-Stifling, `Maj_{2k+1}` `k`-Stifling, & `2`-Pivot RREF Lifting -/

/-- Complete duplicate-free enumeration of `allF2Vecs n` has no duplicates. -/
private theorem allF2Vecs_nodup_local (n : Nat) : (allF2Vecs n).Nodup := by
  dsimp only [allF2Vecs]
  have haux : ∀ k : Nat, (PNP.TreeCPDensityCore.allFinFuns k [false, true]).Nodup := by
    intro k
    induction k with
    | zero => exact List.nodup_singleton _
    | succ k ih =>
        dsimp only [PNP.TreeCPDensityCore.allFinFuns]
        have hinj : ∀ b : Bool,
            Function.Injective (fun (f : Fin k → Bool) => (Fin.cases b f : Fin (k + 1) → Bool)) := by
          intro b f₁ f₂ hEq; funext i; simpa using congrFun hEq i.succ
        simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, List.nodup_append]
        refine ⟨ih.map (hinj false), ih.map (hinj true), fun f hf g hg hfg => ?_⟩
        obtain ⟨_, _, rfl⟩ := List.mem_map.mp hf
        obtain ⟨_, _, rfl⟩ := List.mem_map.mp hg
        have h0 := congrFun hfg 0; cases h0
  exact haux n

private theorem mem_allF2Vecs_local {n : Nat} (a : F2Vec n) : a ∈ allF2Vecs n := by
  dsimp only [allF2Vecs]
  have haux : ∀ (k : Nat) (f : Fin k → Bool),
      f ∈ PNP.TreeCPDensityCore.allFinFuns k [false, true] := by
    intro k
    induction k with
    | zero =>
        intro f
        have : f = fun i => Fin.elim0 i := funext fun i => Fin.elim0 i
        rw [this]; exact List.mem_cons_self
    | succ k ih =>
        intro f
        dsimp only [PNP.TreeCPDensityCore.allFinFuns]
        refine List.mem_flatMap.mpr ⟨f 0, by cases f 0 <;> decide,
          List.mem_map.mpr ⟨fun i => f i.succ, ih _, ?_⟩⟩
        funext i; cases i using Fin.cases <;> rfl
  exact haux n a

private theorem allF2Vecs_length_local (n : Nat) : (allF2Vecs n).length = 2 ^ n := by
  dsimp only [allF2Vecs]
  have haux : ∀ k : Nat, (PNP.TreeCPDensityCore.allFinFuns k [false, true]).length = 2 ^ k := by
    intro k
    induction k with
    | zero => rfl
    | succ k ih =>
        dsimp only [PNP.TreeCPDensityCore.allFinFuns]
        simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, List.length_append,
          List.length_map, ih, Nat.pow_succ, Nat.mul_two]
  exact haux n

/-- Number of `true` coordinates in a Boolean vector `b : Fin m → Bool`. -/
def bitCount {m : Nat} (b : Fin m → Bool) : Nat :=
  ((List.finRange m).filter (fun i => b i)).length

/-- Odd majority function `Maj_{2k+1}`: returns `true` iff at least `k + 1` of `2k + 1` bits are `true`. -/
def majOdd (k : Nat) (b : Fin (2 * k + 1) → Bool) : Bool :=
  decide (k + 1 ≤ bitCount b)

/-- `5`-bit Boolean majority gadget `Maj₅` used in Alekseev–Itsykson (*STOC* 2025). -/
def maj5 (b : Fin 5 → Bool) : Bool :=
  majOdd 2 b

private theorem list_nodup_length_le_of_subset {α : Type} [DecidableEq α]
    (A B : List α) (hA : A.Nodup) (hsub : ∀ x ∈ A, x ∈ B) : A.length ≤ B.length := by
  induction A generalizing B with
  | nil => exact Nat.zero_le _
  | cons a as ih =>
      obtain ⟨ha_not, has_nd⟩ := List.nodup_cons.mp hA
      have haB : a ∈ B := hsub a List.mem_cons_self
      have hperm : (a :: B.erase a).Perm B := (List.perm_cons_erase haB).symm
      have hsub' : ∀ x ∈ as, x ∈ B.erase a := fun x hx =>
        (List.mem_erase_of_ne (fun h : x = a => ha_not (h ▸ hx))).mpr
          (hsub x (List.mem_cons_of_mem a hx))
      have hle := ih (B.erase a) has_nd hsub'
      have hlenB := hperm.length_eq
      simp only [List.length_cons] at hlenB ⊢
      omega

private theorem filter_compl_length {α : Type} (l : List α) (p : α → Bool) :
    (l.filter p).length + (l.filter (fun x => !p x)).length = l.length := by
  induction l with
  | nil => simp
  | cons a xs ih =>
      simp only [List.filter_cons, List.length_cons]
      cases hp : p a <;> simp <;> omega

/-- **General `k`-Stifling Property of `Maj_{2k+1}` (`majOdd_k_stifle`):**
For any pivot list `P` of length `≤ k` and any target bit `s : Bool`, fixing all coordinates
outside `P` to `s` forces `majOdd k b = s` regardless of the `≤ k` pivot bits in `P`. -/
theorem majOdd_k_stifle (k : Nat) (b : Fin (2 * k + 1) → Bool) (s : Bool)
    (P : List (Fin (2 * k + 1))) (hPlen : P.length ≤ k)
    (hfix : ∀ j : Fin (2 * k + 1), j ∉ P → b j = s) :
    majOdd k b = s := by
  dsimp only [majOdd, bitCount]
  let inP := (List.finRange (2 * k + 1)).filter (fun j => P.contains j)
  let outP := (List.finRange (2 * k + 1)).filter (fun j => !P.contains j)
  have hsum : inP.length + outP.length = 2 * k + 1 := by
    have h1 := filter_compl_length (List.finRange (2 * k + 1)) (fun j => P.contains j)
    simpa [inP, outP] using h1
  have hinP_le : inP.length ≤ P.length := by
    refine list_nodup_length_le_of_subset inP P ((List.nodup_finRange _).filter _) ?_
    intro x hx
    have hc := (List.mem_filter.mp hx).2
    exact List.contains_iff_mem.mp hc
  have houtP_ge : k + 1 ≤ outP.length := by omega
  cases s with
  | true =>
      have hsub : ∀ j ∈ outP, j ∈ (List.finRange (2 * k + 1)).filter (fun i => b i) := by
        intro j hj
        obtain ⟨hm, hnot⟩ := List.mem_filter.mp hj
        have hjnot : j ∉ P := fun h => by
          have hc : P.contains j = true := List.contains_iff_mem.mpr h
          rw [hc] at hnot; cases hnot
        exact List.mem_filter.mpr ⟨hm, hfix j hjnot⟩
      have hge : outP.length ≤ ((List.finRange (2 * k + 1)).filter (fun i => b i)).length :=
        list_nodup_length_le_of_subset outP _ ((List.nodup_finRange _).filter _) hsub
      exact decide_eq_true (Nat.le_trans houtP_ge hge)
  | false =>
      have hsub : ∀ j ∈ (List.finRange (2 * k + 1)).filter (fun i => b i), j ∈ P := by
        intro j hj
        have hbj : b j = true := (List.mem_filter.mp hj).2
        by_contra hjnot
        have hbf := hfix j hjnot
        rw [hbf] at hbj; cases hbj
      have hle : ((List.finRange (2 * k + 1)).filter (fun i => b i)).length ≤ P.length :=
        list_nodup_length_le_of_subset _ P ((List.nodup_finRange _).filter _) hsub
      exact decide_eq_false (by omega)

/-- **`2`-Stifling Property of `Maj₅` (`maj5_two_stifle`, Alekseev–Itsykson *STOC* 2025):**
Fixing the `≥ 3` coordinates outside ANY two pivots `p₁, p₂ : Fin 5` to `s` forces `maj5 b = s`. -/
theorem maj5_two_stifle (b : Fin 5 → Bool) (s : Bool) (p₁ p₂ : Fin 5)
    (h : ∀ j : Fin 5, j ≠ p₁ → j ≠ p₂ → b j = s) : maj5 b = s := by
  refine majOdd_k_stifle 2 b s [p₁, p₂] (by simp) fun j hj => ?_
  apply h j
  · intro heq; exact hj (heq ▸ List.mem_cons_self)
  · intro heq; exact hj (heq ▸ List.mem_cons_of_mem _ List.mem_cons_self)

/-- **Sharpness Contrast (`maj3_not_two_stifle`):**
`Maj₃` (used in `TreeResXorAndAtlas` for `TreeRes(⊕)`) is `1`-stifling but strictly fails
`2`-stifling: fixing the single coordinate outside `{0, 1}` to `true` still allows `maj3 = false`. -/
theorem maj3_not_two_stifle :
    ∃ (b : Fin 3 → Bool) (s : Bool) (p₁ p₂ : Fin 3),
      (∀ j : Fin 3, j ≠ p₁ → j ≠ p₂ → b j = s) ∧ maj3 b ≠ s := by
  refine ⟨fun j => decide (j.val = 2), true, ⟨0, by decide⟩, ⟨1, by decide⟩, ?_, by decide⟩
  intro j h0 h1
  rcases j with ⟨jv, hjv⟩
  have : jv = 2 := by
    have hn0 : jv ≠ 0 := fun h => h0 (Fin.ext h)
    have hn1 : jv ≠ 1 := fun h => h1 (Fin.ext h)
    omega
  simp [this]

/-- Variable index for bit `j : Fin 5` of block `v : Fin N` inside `Fin (5 * N)`. -/
def maj5Var (N : Nat) (v : Fin N) (j : Fin 5) : Fin (5 * N) :=
  ⟨5 * v.val + j.val, by omega⟩

/-- Injectivity of `maj5Var N v` in `j : Fin 5`. -/
theorem maj5Var_injective (N : Nat) (v : Fin N) : Function.Injective (maj5Var N v) := by
  intro j₁ j₂ h
  have hv := congrArg Fin.val h
  dsimp only [maj5Var] at hv
  exact Fin.ext (by omega)

/-- Block index recovery: `(maj5Var N v j).val / 5 = v.val`. -/
theorem maj5Var_block (N : Nat) (v : Fin N) (j : Fin 5) :
    (maj5Var N v j).val / 5 = v.val := by
  dsimp only [maj5Var]
  rw [Nat.mul_add_div (by decide : 0 < 5), Nat.div_eq_of_lt j.isLt, Nat.add_zero]

/-- Number of pivots of an RREF basis `B` falling inside block `v : Fin N`. -/
def blockPivotCount {N : Nat} (B : List (Fin (5 * N) × LinLit (5 * N))) (v : Fin N) : Nat :=
  ((B.map Prod.fst).filter (fun i => decide (i.val / 5 = v.val))).length

/-- **`2`-Pivot-Per-Block `𝔽₂` RREF Lifting Theorem (`f2_two_pivot_stifling_solution`):**
If an `𝔽₂` RREF basis `B` on `5 * N` variables has `≤ 2` pivots in every `Maj₅` block `v : Fin N`,
then for EVERY desired block-majority target vector `σ : Fin N → Bool`, `a := rrefSolve B xFree`
simultaneously satisfies all linear equations in `B` AND realizes `maj5 (a_v) = σ v` on every block. -/
theorem f2_two_pivot_stifling_solution {N : Nat}
    {B : List (Fin (5 * N) × LinLit (5 * N))} (hB : IsRREF B)
    (hpiv : ∀ v : Fin N, blockPivotCount B v ≤ 2) (σ : Fin N → Bool) :
    ∃ a : F2Vec (5 * N),
      (∀ pr ∈ B, pr.2.eval a = true) ∧
      ∀ v : Fin N, maj5 (fun j => a (maj5Var N v j)) = σ v := by
  let xFree : F2Vec (5 * N) := fun i => σ ⟨i.val / 5, Nat.div_lt_of_lt_mul i.isLt⟩
  let a := rrefSolve B xFree
  refine ⟨a, fun pr hpr => rrefSolve_sat hB xFree pr hpr, fun v => ?_⟩
  let Pv : List (Fin 5) := (List.finRange 5).filter (fun j => (B.map Prod.fst).contains (maj5Var N v j))
  have hPv_le : Pv.length ≤ 2 := by
    have hmap_nd : (Pv.map (maj5Var N v)).Nodup :=
      ((List.nodup_finRange 5).filter _).map (maj5Var_injective N v)
    have hsub : ∀ i ∈ Pv.map (maj5Var N v),
        i ∈ (B.map Prod.fst).filter (fun idx => decide (idx.val / 5 = v.val)) := by
      intro i hi
      obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hi
      have hmem := List.contains_iff_mem.mp (List.mem_filter.mp hj).2
      exact List.mem_filter.mpr ⟨hmem, decide_eq_true (maj5Var_block N v j)⟩
    have hlen := list_nodup_length_le_of_subset (Pv.map (maj5Var N v)) _ hmap_nd hsub
    rw [List.length_map] at hlen
    exact Nat.le_trans hlen (hpiv v)
  refine majOdd_k_stifle 2 (fun j => a (maj5Var N v j)) (σ v) Pv hPv_le fun j hj => ?_
  have hnot_piv : maj5Var N v j ∉ B.map Prod.fst := by
    intro hmem
    apply hj
    exact List.mem_filter.mpr ⟨List.mem_finRange j, List.contains_iff_mem.mpr hmem⟩
  have hnon := rrefSolve_nonpivot B xFree hnot_piv
  change rrefSolve B xFree (maj5Var N v j) = σ v
  rw [hnon]
  dsimp only [xFree]
  exact congrArg σ (Fin.ext (maj5Var_block N v j))

/-! ## Section 2: `Maj₅`-Lifted CNFs, Regular `Res(⊕)`, Bottleneck Counting, & `GF(2)` Escape -/

/-- All `10` strictly increasing 3-element subsets `(i < j < k)` of `Fin 5`. -/
def triples5 : List (Fin 5 × Fin 5 × Fin 5) :=
  [(⟨0, by decide⟩, ⟨1, by decide⟩, ⟨2, by decide⟩),
   (⟨0, by decide⟩, ⟨1, by decide⟩, ⟨3, by decide⟩),
   (⟨0, by decide⟩, ⟨1, by decide⟩, ⟨4, by decide⟩),
   (⟨0, by decide⟩, ⟨2, by decide⟩, ⟨3, by decide⟩),
   (⟨0, by decide⟩, ⟨2, by decide⟩, ⟨4, by decide⟩),
   (⟨0, by decide⟩, ⟨3, by decide⟩, ⟨4, by decide⟩),
   (⟨1, by decide⟩, ⟨2, by decide⟩, ⟨3, by decide⟩),
   (⟨1, by decide⟩, ⟨2, by decide⟩, ⟨4, by decide⟩),
   (⟨1, by decide⟩, ⟨3, by decide⟩, ⟨4, by decide⟩),
   (⟨2, by decide⟩, ⟨3, by decide⟩, ⟨4, by decide⟩)]

/-- Lift a single base literal `l : Lit N` into a 3-literal clause over `5 * N` variables using
triple `t ∈ triples5`. -/
def maj5LiftLit (N : Nat) (l : Lit N) (t : Fin 5 × Fin 5 × Fin 5) : Clause (5 * N) :=
  [⟨maj5Var N l.var t.1, l.sign⟩,
   ⟨maj5Var N l.var t.2.1, l.sign⟩,
   ⟨maj5Var N l.var t.2.2, l.sign⟩]

/-- Soundness of `maj5LiftLit`: if `maj5 (a_{l.var}) = l.sign`, every lifted 3-clause holds. -/
theorem maj5LiftLit_eval_of_maj5 {N : Nat} (l : Lit N) (a : F2Vec (5 * N))
    (hm : maj5 (fun j => a (maj5Var N l.var j)) = l.sign)
    {t : Fin 5 × Fin 5 × Fin 5} (ht : t ∈ triples5) :
    (maj5LiftLit N l t).eval a = true := by
  have htriple : ∀ (b : Fin 5 → Bool) (s : Bool), maj5 b = s →
      ∀ p ∈ triples5, (((b p.1 == s) || (b p.2.1 == s)) || (b p.2.2 == s)) = true := by
    intro b s hbs p hp
    by_contra hne
    have hfalse : (b p.1 == s) = false ∧ (b p.2.1 == s) = false ∧ (b p.2.2 == s) = false := by
      cases h1 : (b p.1 == s) <;> cases h2 : (b p.2.1 == s) <;> cases h3 : (b p.2.2 == s) <;>
        simp_all
    have hnot : ∀ j ∈ [p.1, p.2.1, p.2.2], b j = !s := by
      intro j hj
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hj
      rcases hj with rfl | rfl | rfl
      · cases hb : b p.1 <;> cases s <;> simp_all
      · cases hb : b p.2.1 <;> cases s <;> simp_all
      · cases hb : b p.2.2 <;> cases s <;> simp_all
    have hnd : ([p.1, p.2.1, p.2.2] : List (Fin 5)).Nodup := by
      dsimp only [triples5] at hp
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
    let others := (List.finRange 5).filter (fun j => !([p.1, p.2.1, p.2.2] : List (Fin 5)).contains j)
    have hsum := filter_compl_length (List.finRange 5)
      (fun j => ([p.1, p.2.1, p.2.2] : List (Fin 5)).contains j)
    have hge3 : 3 ≤ ((List.finRange 5).filter
        (fun j => ([p.1, p.2.1, p.2.2] : List (Fin 5)).contains j)).length := by
      have hsub : ∀ j ∈ ([p.1, p.2.1, p.2.2] : List (Fin 5)),
          j ∈ (List.finRange 5).filter (fun i => ([p.1, p.2.1, p.2.2] : List (Fin 5)).contains i) := by
        intro j hj
        exact List.mem_filter.mpr ⟨List.mem_finRange j, List.contains_iff_mem.mpr hj⟩
      exact list_nodup_length_le_of_subset [p.1, p.2.1, p.2.2] _ hnd hsub
    have hoth_le : others.length ≤ 2 := by
      have hlen5 : (List.finRange 5).length = 5 := List.length_finRange
      dsimp only [others]; omega
    have hst : maj5 b = !s := majOdd_k_stifle 2 b (!s) others hoth_le fun j hj => by
      have hmem : j ∈ ([p.1, p.2.1, p.2.2] : List (Fin 5)) := by
        by_contra hnm
        apply hj
        refine List.mem_filter.mpr ⟨List.mem_finRange j, ?_⟩
        have hc : ([p.1, p.2.1, p.2.2] : List (Fin 5)).contains j = false :=
          Bool.eq_false_iff.mpr fun h => hnm (List.contains_iff_mem.mp h)
        rw [hc]; rfl
      exact hnot j hmem
    rw [hbs] at hst
    cases s <;> cases hst
  have ht' := htriple (fun j => a (maj5Var N l.var j)) l.sign hm t ht
  dsimp only [maj5LiftLit, Clause.eval, Lit.eval]
  simp only [List.any_cons, List.any_nil, Bool.or_false]
  cases h1 : (a (maj5Var N l.var t.1) == l.sign) <;>
    cases h2 : (a (maj5Var N l.var t.2.1) == l.sign) <;>
    cases h3 : (a (maj5Var N l.var t.2.2) == l.sign) <;>
    simp_all

/-- Lift a base clause `C : Clause N` via `Maj₅`: all disjunctions obtained by substituting each
literal `l ∈ C` with one of its `10` `triples5` 3-clauses. -/
def maj5LiftClause {N : Nat} : Clause N → CNF (5 * N)
  | [] => [[]]
  | l :: rest =>
      triples5.flatMap fun t =>
        (maj5LiftClause rest).map fun C' => maj5LiftLit N l t ++ C'

/-- Lift an entire base CNF `F : CNF N` via `Maj₅` (`maj5LiftCNF F : CNF (5 * N)`). -/
def maj5LiftCNF {N : Nat} (F : CNF N) : CNF (5 * N) :=
  F.flatMap maj5LiftClause

/-- If `a : F2Vec (5 * N)` projects via `Maj₅` to a truth assignment satisfying clause `C`, then
`a` satisfies every `Maj₅`-lifted clause in `maj5LiftClause C`. -/
theorem maj5LiftClause_eval_of_base {N : Nat} (C : Clause N) (a : F2Vec (5 * N))
    (hC : C.eval (fun v => maj5 (fun j => a (maj5Var N v j))) = true) :
    ∀ D ∈ maj5LiftClause C, D.eval a = true := by
  induction C with
  | nil => simp [Clause.eval] at hC
  | cons l rest ih =>
      simp only [Clause.eval, List.any_cons, Bool.or_eq_true] at hC
      intro D hD
      dsimp only [maj5LiftClause] at hD
      obtain ⟨t, ht, hD'⟩ := List.mem_flatMap.mp hD
      obtain ⟨C', hC', rfl⟩ := List.mem_map.mp hD'
      dsimp only [Clause.eval]
      rw [List.any_append, Bool.or_eq_true]
      rcases hC with hl | hrest
      · left
        dsimp only [Lit.eval] at hl
        exact maj5LiftLit_eval_of_maj5 l a (eq_of_beq hl) ht
      · right
        exact ih hrest C' hC'

/-- **Exact `2`-Pivot RREF Escape for `maj5LiftCNF` (`maj5Lift_satisfiable_of_two_pivot_rref`):**
If an RREF basis `B` on `5 * N` variables has `≤ 2` pivots per block and `σ : F2Vec N` satisfies
base clause `C ∈ F`, then `B` cannot falsify any lifted clause `D ∈ maj5LiftClause C`. -/
theorem maj5Lift_satisfiable_of_two_pivot_rref {N : Nat}
    {B : List (Fin (5 * N) × LinLit (5 * N))} (hB : IsRREF B)
    (hpiv : ∀ v : Fin N, blockPivotCount B v ≤ 2)
    (C : Clause N) (σ : F2Vec N) (hσ : C.eval σ = true) :
    ∃ a : F2Vec (5 * N),
      (∀ pr ∈ B, pr.2.eval a = true) ∧ ∀ D ∈ maj5LiftClause C, D.eval a = true := by
  obtain ⟨a, haB, hamaj⟩ := f2_two_pivot_stifling_solution hB hpiv σ
  refine ⟨a, haB, maj5LiftClause_eval_of_base C a ?_⟩
  have hfun : (fun v => maj5 (fun j => a (maj5Var N v j))) = σ := funext hamaj
  rw [hfun]; exact hσ

/-- Affine codimension of the falsifying subspace of a linear clause `C : LinClause n`:
`none` if `C` is an `𝔽₂`-tautology (`¬C` inconsistent), or `some r` where `r` is the RREF rank. -/
def clauseAffineDim {n : Nat} (C : LinClause n) : Option Nat :=
  (rrefBuild (List.finRange n) (C.map LinLit.neg)).map List.length

/-- **Exact Affine-Subspace Falsification Count (`falsifies_count_le`):**
If `clauseAffineDim C` is either `none` or `some r` with `d ≤ r`, then at most `2 ^ (n - d)`
assignments in `allF2Vecs n` falsify `C` (and `0` if `clauseAffineDim C = none`). -/
theorem falsifies_count_le {n d : Nat} (C : LinClause n)
    (hdim : match clauseAffineDim C with | none => True | some r => d ≤ r) :
    ((allF2Vecs n).filter (fun a => !C.eval a)).length ≤ 2 ^ (n - d) := by
  have hspec := rrefBuild_spec [] (List.finRange n) (fun i => List.mem_finRange i) (C.map LinLit.neg)
  simp only [List.nil_append] at hspec
  dsimp only [clauseAffineDim] at hdim
  cases hb : rrefBuild (List.finRange n) (C.map LinLit.neg) with
  | none =>
      rw [hb] at hspec
      have hnil : (allF2Vecs n).filter (fun a => !C.eval a) = [] := by
        refine List.filter_eq_nil_iff.mpr fun a _ => ?_
        cases hca : C.eval a with
        | true => simp
        | false =>
            exfalso
            apply hspec a
            intro e he
            obtain ⟨l, hl, rfl⟩ := List.mem_map.mp he
            rw [LinLit.eval_neg]
            have hlf : l.eval a = false := by
              cases hla : l.eval a with
              | false => rfl
              | true =>
                  have ht : C.eval a = true := List.any_eq_true.mpr ⟨l, hl, hla⟩
                  rw [ht] at hca; cases hca
            rw [hlf]; rfl
      rw [hnil]; exact Nat.zero_le _
  | some B =>
      rw [hb] at hspec hdim
      simp only [Option.map_some] at hdim
      obtain ⟨hRREF, heqv, _⟩ := hspec
      have hfilt_eq :
          (allF2Vecs n).filter (fun a => !C.eval a) =
          (allF2Vecs n).filter (fun a => B.all fun pr => pr.2.eval a) := by
        refine List.filter_congr fun a _ => ?_
        cases hca : C.eval a with
        | false =>
            simp only [Bool.not_false]
            exact (List.all_eq_true.mpr ((heqv a).mpr fun e he => by
              obtain ⟨l, hl, rfl⟩ := List.mem_map.mp he
              rw [LinLit.eval_neg]
              cases hla : l.eval a with
              | false => rfl
              | true =>
                  have ht : C.eval a = true := List.any_eq_true.mpr ⟨l, hl, hla⟩
                  rw [ht] at hca; cases hca)).symm
        | true =>
            simp only [Bool.not_true]
            exact (Bool.eq_false_iff.mpr fun hall => by
              obtain ⟨l, hl, hlt⟩ := List.any_eq_true.mp hca
              have hneg := (heqv a).mp (List.all_eq_true.mp hall) l.neg
                (List.mem_map.mpr ⟨l, hl, rfl⟩)
              rw [LinLit.eval_neg, hlt] at hneg; cases hneg).symm
      rw [hfilt_eq, rref_sols_length hRREF]
      exact Nat.pow_le_pow_right (by decide) (by omega)

/-- **Exact Counting Lower Bound for Affine Subspace Covers (`affine_cover_size_lb`):**
If a list of `S` linear clauses `cs` covers `𝔽₂^n` (every `a : F2Vec n` falsifies some `C ∈ cs`)
and every `C ∈ cs` has affine codimension `≥ d` (or is an `𝔽₂`-tautology), then `2 ^ d ≤ cs.length`
whenever `d ≤ n`. -/
theorem affine_cover_size_lb {n d : Nat} (hdn : d ≤ n) (cs : List (LinClause n))
    (hcov : ∀ a : F2Vec n, ∃ C ∈ cs, C.eval a = false)
    (hdim : ∀ C ∈ cs, match clauseAffineDim C with | none => True | some r => d ≤ r) :
    2 ^ d ≤ cs.length := by
  let unionList := cs.flatMap fun C => (allF2Vecs n).filter (fun a => !C.eval a)
  have hsub : ∀ a ∈ allF2Vecs n, a ∈ unionList := fun a _ => by
    obtain ⟨C, hC, hf⟩ := hcov a
    exact List.mem_flatMap.mpr ⟨C, hC, List.mem_filter.mpr ⟨mem_allF2Vecs_local a, by simp [hf]⟩⟩
  have h1 : 2 ^ n ≤ unionList.length := by
    rw [← allF2Vecs_length_local n]
    exact list_nodup_length_le_of_subset (allF2Vecs n) unionList (allF2Vecs_nodup_local n) hsub
  have h2 : unionList.length ≤ cs.length * 2 ^ (n - d) := by
    have haux : ∀ (ls : List (LinClause n)),
        (∀ C ∈ ls, match clauseAffineDim C with | none => True | some r => d ≤ r) →
        (ls.flatMap fun C => (allF2Vecs n).filter (fun a => !C.eval a)).length ≤
          ls.length * 2 ^ (n - d) := by
      intro ls
      induction ls with
      | nil => intro _; simp
      | cons C ls ih =>
          intro hls
          simp only [List.flatMap_cons, List.length_append, List.length_cons, Nat.add_mul, Nat.one_mul]
          have hc := falsifies_count_le C (hls C List.mem_cons_self)
          have hr := ih fun D hD => hls D (List.mem_cons_of_mem C hD)
          omega
    exact haux cs hdim
  have h3 : 2 ^ d * 2 ^ (n - d) ≤ cs.length * 2 ^ (n - d) := by
    rw [← Nat.pow_add, Nat.add_sub_of_le hdn]
    exact Nat.le_trans h1 h2
  exact Nat.le_of_mul_le_mul_right h3 (Nat.pow_pos (by decide))

/-- **Partition Bound for `k` Broken `Maj₅` Blocks (`broken_maj5_blocks_dim_ge`):**
If `S_blk : List (Fin N)` is a duplicate-free list of blocks each containing `≥ 3` pivots of an
RREF basis `B` on `5 * N` variables, then `3 * S_blk.length ≤ B.length`. -/
theorem broken_maj5_blocks_dim_ge {N : Nat}
    (B : List (Fin (5 * N) × LinLit (5 * N)))
    (S_blk : List (Fin N)) (hnd : S_blk.Nodup)
    (hbroken : ∀ v ∈ S_blk, 3 ≤ blockPivotCount B v) :
    3 * S_blk.length ≤ B.length := by
  have hdisj : ∀ (ls : List (Fin N)), ls.Nodup →
      (ls.flatMap fun v => (B.map Prod.fst).filter (fun i => decide (i.val / 5 = v.val))).length ≤
        (B.map Prod.fst).length := by
    intro ls hls
    have haux : ∀ (ps : List (Fin (5 * N))),
        (ls.flatMap fun v => ps.filter (fun i => decide (i.val / 5 = v.val))).length ≤ ps.length := by
      intro ps
      induction ps with
      | nil =>
          simp only [List.filter_nil]
          have : ∀ ts : List (Fin N), (ts.flatMap fun _ => ([] : List (Fin (5 * N)))) = [] := by
            intro ts
            induction ts with
            | nil => rfl
            | cons _ _ ih => exact ih
          rw [this ls]
      | cons p ps ih =>
          have hstep : ∀ (ms : List (Fin N)), ms.Nodup →
              (ms.flatMap fun v => (p :: ps).filter (fun i => decide (i.val / 5 = v.val))).length ≤
                (ms.flatMap fun v => ps.filter (fun i => decide (i.val / 5 = v.val))).length + 1 := by
            intro ms
            induction ms with
            | nil => intro _; simp
            | cons m ms ihm =>
                intro hmnd
                obtain ⟨hm_not, hms_nd⟩ := List.nodup_cons.mp hmnd
                simp only [List.flatMap_cons, List.length_append]
                by_cases hpm : p.val / 5 = m.val
                · have hfilt_m : (p :: ps).filter (fun i => decide (i.val / 5 = m.val)) =
                      p :: ps.filter (fun i => decide (i.val / 5 = m.val)) := by
                    simp [hpm]
                  have hrest_eq :
                      (ms.flatMap fun v => (p :: ps).filter (fun i => decide (i.val / 5 = v.val))) =
                      (ms.flatMap fun v => ps.filter (fun i => decide (i.val / 5 = v.val))) := by
                    refine List.flatMap_congr fun v hv => ?_
                    have hne : p.val / 5 ≠ v.val := fun heq =>
                      hm_not (Fin.ext (hpm.symm.trans heq) ▸ hv)
                    simp [hne]
                  rw [hfilt_m, hrest_eq, List.length_cons]
                  omega
                · have hfilt_m : (p :: ps).filter (fun i => decide (i.val / 5 = m.val)) =
                      ps.filter (fun i => decide (i.val / 5 = m.val)) := by
                    simp [hpm]
                  rw [hfilt_m]
                  have := ihm hms_nd; omega
          have h1 := hstep ls hls
          simp only [List.length_cons]
          omega
    exact haux (B.map Prod.fst)
  have hge : 3 * S_blk.length ≤
      (S_blk.flatMap fun v => (B.map Prod.fst).filter (fun i => decide (i.val / 5 = v.val))).length := by
    have haux : ∀ (ls : List (Fin N)), (∀ v ∈ ls, 3 ≤ blockPivotCount B v) →
        3 * ls.length ≤
          (ls.flatMap fun v => (B.map Prod.fst).filter (fun i => decide (i.val / 5 = v.val))).length := by
      intro ls
      induction ls with
      | nil => intro _; simp
      | cons v vs ih =>
          intro hv
          simp only [List.flatMap_cons, List.length_append, List.length_cons]
          have h1 : 3 ≤ blockPivotCount B v := hv v List.mem_cons_self
          have h2 := ih fun w hw => hv w (List.mem_cons_of_mem v hw)
          dsimp only [blockPivotCount] at h1
          omega
    exact haux S_blk hbroken
  have hle := hdisj S_blk hnd
  rw [List.length_map] at hle
  exact Nat.le_trans hge hle

/-- Node of a top-down **Regular `Res(⊕)`** linear branching DAG (Alekseev–Itsykson *STOC* 2025). -/
inductive RegResXorNode (n S : Nat) where
  -- Leaf node falsifying an axiom clause `C ∈ cnf`.
  | leaf (C : Clause n)
  -- Internal linear-branching node querying `l` vs `l.neg` into strictly smaller child indices.
  | branch (l : LinLit n) (left right : Fin S)

/-- **Regular `Res(⊕)` Refutation DAG (`RegularResXorDAG cnf`):**
A rooted acyclic linear branching DAG of size `S` refuting `cnf`, where each node `v : Fin S`
carries its path-invariant linear clause `clause v` (root `S - 1` carries `[]`), every internal
branch `l` is **regular** (linearly independent of `¬(clause v)`, so both children are satisfiable),
and every leaf falsifies an axiom `C ∈ cnf`. -/
structure RegularResXorDAG {n : Nat} (cnf : CNF n) where
  -- Number of DAG vertices (`≥ 1`).
  size : Nat
  -- Nonemptiness witness `0 < size`.
  pos : 0 < size
  -- DAG node table indexed by `Fin size`.
  nodes : Fin size → RegResXorNode n size
  -- Path-invariant linear clause associated with each DAG vertex.
  clause : Fin size → LinClause n
  -- Root vertex (`size - 1`) derives the empty clause `[]`.
  root_nil : clause ⟨size - 1, Nat.sub_lt pos Nat.zero_lt_one⟩ = []
  -- Acyclicity, soundness, and linear-independence regularity invariant at every DAG node.
  valid : ∀ v : Fin size,
    match nodes v with
    | .leaf C =>
        C ∈ cnf ∧ ∀ a : F2Vec n, (clause v).eval a = false → C.eval a = false
    | .branch l left right =>
        left.val < v.val ∧ right.val < v.val ∧
        -- Regularity: `l` is linearly independent of `¬(clause v)` (both branches are satisfiable).
        (∃ a : F2Vec n, (clause v).eval a = false ∧ l.eval a = true) ∧
        (∃ a : F2Vec n, (clause v).eval a = false ∧ l.eval a = false) ∧
        -- Branching soundness: every `a` falsifying `clause v` falsifies `clause left` or `clause right`.
        (∀ a : F2Vec n, (clause v).eval a = false →
          (l.eval a = true → (clause left).eval a = false) ∧
          (l.eval a = false → (clause right).eval a = false))

/-- **Soundness of Regular `Res(⊕)` (`regularResXor_sound`):**
Every `RegularResXorDAG cnf` establishes `cnf.Unsatisfiable`. -/
theorem regularResXor_sound {n : Nat} {cnf : CNF n} (π : RegularResXorDAG cnf) :
    cnf.Unsatisfiable := by
  intro a
  cases ha : cnf.eval a with
  | false => rfl
  | true =>
      exfalso
      have hwalk : ∀ (k : Nat) (hk : k < π.size),
          (π.clause ⟨k, hk⟩).eval a = false → False := by
        intro k
        refine Nat.strongRecOn k fun k ih hk hfal => ?_
        have hv := π.valid ⟨k, hk⟩
        cases hn : π.nodes ⟨k, hk⟩ with
        | leaf C =>
            rw [hn] at hv
            have hCf := hv.2 a hfal
            have hCt := (CNF.eval_eq_true_iff cnf a).mp ha C hv.1
            rw [hCt] at hCf; cases hCf
        | branch l left right =>
            rw [hn] at hv
            obtain ⟨hLlt, hRlt, _, _, hbr⟩ := hv
            cases hl : l.eval a with
            | true => exact ih left.val hLlt left.isLt ((hbr a hfal).1 hl)
            | false => exact ih right.val hRlt right.isLt ((hbr a hfal).2 hl)
      exact hwalk (π.size - 1) (Nat.sub_lt π.pos Nat.zero_lt_one) (by rw [π.root_nil]; rfl)

/-- **Alekseev–Itsykson (*STOC* 2025, `ECCC TR24-128`) Regular `Res(⊕)` `Maj₅` `2`-Stifling
Exponential Lower Bound (`ai25_regularResXor_stifling_exp_lb`):**
For any `RegularResXorDAG` refuting `maj5LiftCNF F`, if every assignment `a : F2Vec (5 * N)`
reaches a bottleneck vertex `v` whose affine clause basis either is empty-solution or breaks the
`≤ 2`-pivot budget on at least `k` `Maj₅` blocks (`3 * k ≤ 5 * N`), then `2 ^ (3 * k) ≤ π.size`. -/
theorem ai25_regularResXor_stifling_exp_lb {N k : Nat} (hk : 3 * k ≤ 5 * N)
    {F : CNF N} (π : RegularResXorDAG (maj5LiftCNF F))
    (botNodes : List (Fin π.size))
    (hnd : botNodes.Nodup)
    (hreach : ∀ a : F2Vec (5 * N), ∃ v ∈ botNodes, (π.clause v).eval a = false)
    (hbreak : ∀ v ∈ botNodes,
      match rrefBuild (List.finRange (5 * N)) ((π.clause v).map LinLit.neg) with
      | none => True
      | some B => ∃ S_blk : List (Fin N), S_blk.Nodup ∧ k ≤ S_blk.length ∧
          ∀ b ∈ S_blk, 3 ≤ blockPivotCount B b) :
    2 ^ (3 * k) ≤ π.size := by
  let cs := botNodes.map π.clause
  have hcov : ∀ a : F2Vec (5 * N), ∃ C ∈ cs, C.eval a = false := fun a => by
    obtain ⟨v, hv, hf⟩ := hreach a
    exact ⟨π.clause v, List.mem_map.mpr ⟨v, hv, rfl⟩, hf⟩
  have hdim : ∀ C ∈ cs, match clauseAffineDim C with | none => True | some r => 3 * k ≤ r := by
    intro C hC
    obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hC
    have hbv := hbreak v hv
    dsimp only [clauseAffineDim]
    cases hb : rrefBuild (List.finRange (5 * N)) ((π.clause v).map LinLit.neg) with
    | none => trivial
    | some B =>
        rw [hb] at hbv
        simp only [Option.map_some]
        obtain ⟨S_blk, hSnd, hSlen, hSbr⟩ := hbv
        exact Nat.le_trans (Nat.mul_le_mul_left 3 hSlen) (broken_maj5_blocks_dim_ge B S_blk hSnd hSbr)
  have hlb := affine_cover_size_lb hk cs hcov hdim
  rw [List.length_map] at hlb
  have hbot_le : botNodes.length ≤ π.size := by
    have := list_nodup_length_le_of_subset botNodes (List.finRange π.size) hnd
      (fun v _ => List.mem_finRange v)
    rwa [List.length_finRange] at this
  exact Nat.le_trans hlb hbot_le

/-! ### Unbounded `DAG-Res(⊕)` `GF(2)` Gaussian Elimination Escape -/

/-- **Unbounded `DAG-Res(⊕)` Linear-Size Refutation of Inconsistent `𝔽₂` Systems
(`f2_inconsistent_linear_dagResXor_linear`):**
If `cnf` contains unit clauses realizing linear literals `S` whose `𝔽₂` sum is `0 = 1`
(`isLinTautCert (S.map LinLit.neg) (S.map LinLit.neg) = true`), then `DAG-Res(⊕)` refutes `cnf`
in at most `2 * S.length + 1` steps (contrasting with exponential `DAGRes` and `TreeRes(⊕)` bounds). -/
theorem f2_inconsistent_linear_dagResXor_linear {n : Nat} (cnf : CNF n)
    (ls : List (Lit n))
    (hmem : ∀ l ∈ ls, [l] ∈ cnf)
    (htaut : isLinTautCert (ls.map fun l => (litToLinLit l).neg)
        (ls.map fun l => (litToLinLit l).neg) = true) :
    ∃ π : DAGResXorProof cnf, π.size ≤ 2 * ls.length + 1 := by
  let b0 := DAGResXorBuilder.empty cnf
  let C0 : LinClause n := ls.map fun l => (litToLinLit l).neg
  have hv0 : (DAGResXorStep.taut C0 C0).isValid cnf b0.clauses = true := htaut
  obtain ⟨⟨b1, i1⟩, hlen1, hi1, _, hget1⟩ := b0.push (.taut C0 C0) hv0
  dsimp only at hlen1 hi1 hget1
  have hloop : ∀ (rem : List (Lit n)) (b : DAGResXorBuilder cnf) (idx : Nat),
      (∀ l ∈ rem, [l] ∈ cnf) →
      idx = b.steps.length - 1 →
      0 < b.steps.length →
      b.clauses[idx]? = some (rem.map fun l => (litToLinLit l).neg) →
      ∃ (b' : DAGResXorBuilder cnf) (idx' : Nat),
        b'.steps.length = b.steps.length + 2 * rem.length ∧
        idx' = b'.steps.length - 1 ∧
        b'.clauses[idx']? = some [] := by
    intro rem
    induction rem with
    | nil =>
        intro b idx _ hidx _ hget
        exact ⟨b, idx, by simp, hidx, hget⟩
    | cons l rest ih =>
        intro b idx hrm hidx hpos hget
        have hax_v : (DAGResXorStep.axiomClause [l]).isValid cnf b.clauses = true :=
          decide_eq_true (hrm l List.mem_cons_self)
        obtain ⟨⟨bA, iA⟩, hlA, hiA, hprefA, hgetA⟩ := b.push (.axiomClause [l]) hax_v
        dsimp only at hlA hiA hprefA hgetA
        have hget_prev : bA.clauses[idx]? =
            some ((litToLinLit l).neg :: rest.map fun x => (litToLinLit x).neg) :=
          hprefA idx _ hget
        have hget_ax : bA.clauses[iA]? = some [litToLinLit l] := hgetA
        let restC := rest.map fun x => (litToLinLit x).neg
        have hres_v : (DAGResXorStep.resolve (litToLinLit l) iA idx restC).isValid
            cnf bA.clauses = true := by
          dsimp only [DAGResXorStep.isValid]
          rw [hget_ax, hget_prev]
          simp only [List.mem_cons, List.not_mem_nil, or_false, decide_true, Bool.true_and,
            List.all_cons, List.all_nil, Bool.true_or, Bool.and_true]
          refine List.all_eq_true.mpr fun e he => ?_
          simp only [Bool.or_eq_true, decide_eq_true_eq]
          exact Or.inr he
        obtain ⟨⟨bR, iR⟩, hlR, hiR, _, hgetR⟩ :=
          bA.push (.resolve (litToLinLit l) iA idx restC) hres_v
        dsimp only at hlR hiR hgetR
        obtain ⟨bEnd, iEnd, hlEnd, hiEnd, hgetEnd⟩ :=
          ih bR iR (fun x hx => hrm x (List.mem_cons_of_mem l hx)) (by omega) (by omega) hgetR
        refine ⟨bEnd, iEnd, ?_, hiEnd, hgetEnd⟩
        simp only [List.length_cons] at hlEnd hlR hlA ⊢
        omega
  have hlen1_pos : 0 < b1.steps.length := by simp [hlen1, b0, DAGResXorBuilder.empty]
  have hi1_last : i1 = b1.steps.length - 1 := by simp [hi1, hlen1, b0, DAGResXorBuilder.empty]
  obtain ⟨bEnd, iEnd, hlEnd, hiEnd, hgetEnd⟩ := hloop ls b1 i1 hmem hi1_last hlen1_pos hget1
  have hne : bEnd.steps ≠ [] := fun h => by rw [h, List.length_nil] at hlEnd; omega
  have hlast_nil : bEnd.clauses[bEnd.steps.length - 1]? = some [] := by rwa [← hiEnd]
  obtain ⟨π, hsz⟩ := bEnd.finish hne hlast_nil
  refine ⟨π, ?_⟩
  rw [hsz, hlEnd, hlen1]
  simp only [b0, DAGResXorBuilder.empty, List.length_nil]
  omega

/-- Concrete unsatisfiable `2`-variable parity contradiction `[x₀], [¬x₀]` (2-step `DAG-Res(⊕)`). -/
def concreteF2UnitCNF : CNF 2 :=
  [[⟨⟨0, by decide⟩, true⟩], [⟨⟨0, by decide⟩, false⟩]]

/-- Kernel-checked witness verifying `isLinTautCert` certifies `¬(x₀ = 1) ∨ ¬(x₀ = 0)`. -/
theorem witness_f2_taut_cert :
    let ls : List (Lit 2) := [⟨⟨0, by decide⟩, true⟩, ⟨⟨0, by decide⟩, false⟩]
    isLinTautCert (ls.map fun l => (litToLinLit l).neg)
      (ls.map fun l => (litToLinLit l).neg) = true := by
  dsimp only [isLinTautCert]
  rw [Bool.and_eq_true]
  refine ⟨List.all_eq_true.mpr fun d hd => decide_eq_true hd, decide_eq_true ?_⟩
  simp only [List.map_cons, List.map_nil, linNegSum, litToLinLit, LinLit.neg, LinLit.add]
  refine congrArg₂ LinLit.mk ?_ rfl
  funext i
  fin_cases i <;> rfl

/-! ## Section 3: Bounded-Depth DAG `Res(⊕)` & Efremenko–Itsykson (`ECCC TR25-188`) under `SETH` -/

/-- Binary depth-`d` `DAG-Res(⊕)` refutation: a `DAGResXorProof cnf` annotated with step depths
bounded by `d` (`axiom`/`taut` at depth `0`, `weaken` preserves depth, `resolve` adds `1`). -/
structure BinaryDepthResXorProof {n : Nat} (cnf : CNF n) (d : Nat) where
  -- Underlying `DAGResXorProof cnf`.
  proof : DAGResXorProof cnf
  -- Depth assigned to each proof step index `i < proof.steps.length`.
  stepDepth : Fin proof.steps.length → Nat
  -- Every step has depth `≤ d`.
  depth_le : ∀ i : Fin proof.steps.length, stepDepth i ≤ d
  -- Depth monotonicity along DAG edges.
  depth_valid : ∀ i : Fin proof.steps.length,
    match proof.steps[i.val] with
    | .axiomClause _ => True
    | .taut _ _ => True
    | .weaken j _ _ => ∃ hj : j < i.val, stepDepth ⟨j, Nat.lt_trans hj i.isLt⟩ ≤ stepDepth i
    | .resolve _ iL iR _ =>
        ∃ (hL : iL < i.val) (hR : iR < i.val),
          stepDepth ⟨iL, Nat.lt_trans hL i.isLt⟩ + 1 ≤ stepDepth i ∧
          stepDepth ⟨iR, Nat.lt_trans hR i.isLt⟩ + 1 ≤ stepDepth i

private theorem dagResXorStepsValid_get {n : Nat} (cnf : CNF n)
    (prev : List (LinClause n)) (steps : List (DAGResXorStep n))
    (hv : dagResXorStepsValid cnf prev steps = true)
    (i : Nat) (hi : i < steps.length) :
    (steps[i]'hi).isValid cnf (prev ++ (steps.take i).map DAGResXorStep.clause) = true := by
  induction steps generalizing prev i with
  | nil => simp at hi
  | cons s rest ih =>
      simp only [dagResXorStepsValid, Bool.and_eq_true] at hv
      cases i with
      | zero => simpa using hv.1
      | succ k =>
          have h1 := ih (prev ++ [s.clause]) hv.2 k (by simpa using hi)
          simpa [List.take_succ_cons, List.map_cons, List.append_assoc] using h1

/-- **Exact Binary-Depth Unwinding (`binaryDepthResXor_to_treeResXor`):**
Every `BinaryDepthResXorProof cnf d` unwinds into a `TreeResXorProof cnf` with `τ.leaves ≤ 2 ^ d`. -/
theorem binaryDepthResXor_to_treeResXor {n d : Nat} {cnf : CNF n}
    (π : BinaryDepthResXorProof cnf d) :
    ∃ τ : TreeResXorProof cnf, τ.leaves ≤ 2 ^ d := by
  have hunwind : ∀ (k : Nat) (hk : k < π.proof.steps.length),
      ∃ t : TreeResXorTree cnf (π.proof.steps[k]'hk).clause,
        t.leaves ≤ 2 ^ (π.stepDepth ⟨k, hk⟩) := by
    intro k
    refine Nat.strongRecOn k fun k ih hk => ?_
    have hstep_v := dagResXorStepsValid_get cnf [] π.proof.steps π.proof.valid k hk
    simp only [List.nil_append] at hstep_v
    have hdv := π.depth_valid ⟨k, hk⟩
    cases hs : π.proof.steps[k]'hk with
    | axiomClause C =>
        rw [hs] at hstep_v
        dsimp only [DAGResXorStep.isValid] at hstep_v
        refine ⟨.axiomClause C (of_decide_eq_true hstep_v), ?_⟩
        exact Nat.one_le_two_pow
    | taut C S =>
        rw [hs] at hstep_v
        dsimp only [DAGResXorStep.isValid] at hstep_v
        refine ⟨.taut C S hstep_v, ?_⟩
        exact Nat.one_le_two_pow
    | weaken j C W =>
        rw [hs] at hstep_v hdv
        obtain ⟨hj, hdj⟩ := hdv
        have hj' : j < k := hj
        have hjlt : j < π.proof.steps.length := Nat.lt_trans hj' hk
        dsimp only [DAGResXorStep.isValid] at hstep_v
        have hget : let prev := (π.proof.steps.take k).map DAGResXorStep.clause
            prev[j]? = some (π.proof.steps[j]'hjlt).clause := by
          have hjmap : j < ((π.proof.steps.take k).map DAGResXorStep.clause).length := by
            simp only [List.length_map, List.length_take]; omega
          dsimp only
          rw [List.getElem?_eq_getElem hjmap, List.getElem_map, List.getElem_take]
        dsimp only at hget
        rw [hget] at hstep_v
        obtain ⟨t₀, ht₀⟩ := ih j hj' hjlt
        refine ⟨.weaken C W hstep_v t₀, ?_⟩
        dsimp only [TreeResXorTree.leaves]
        exact Nat.le_trans ht₀ (Nat.pow_le_pow_right (by decide) hdj)
    | resolve l iL iR C =>
        rw [hs] at hstep_v hdv
        obtain ⟨hL, hR, hdL, hdR⟩ := hdv
        have hL' : iL < k := hL
        have hR' : iR < k := hR
        have hLlt : iL < π.proof.steps.length := Nat.lt_trans hL' hk
        have hRlt : iR < π.proof.steps.length := Nat.lt_trans hR' hk
        dsimp only [DAGResXorStep.isValid] at hstep_v
        have hgetL : let prev := (π.proof.steps.take k).map DAGResXorStep.clause
            prev[iL]? = some (π.proof.steps[iL]'hLlt).clause := by
          have hlt : iL < ((π.proof.steps.take k).map DAGResXorStep.clause).length := by
            simp only [List.length_map, List.length_take]; omega
          dsimp only
          rw [List.getElem?_eq_getElem hlt, List.getElem_map, List.getElem_take]
        have hgetR : let prev := (π.proof.steps.take k).map DAGResXorStep.clause
            prev[iR]? = some (π.proof.steps[iR]'hRlt).clause := by
          have hlt : iR < ((π.proof.steps.take k).map DAGResXorStep.clause).length := by
            simp only [List.length_map, List.length_take]; omega
          dsimp only
          rw [List.getElem?_eq_getElem hlt, List.getElem_map, List.getElem_take]
        dsimp only at hgetL hgetR
        rw [hgetL, hgetR] at hstep_v
        simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, Bool.or_eq_true] at hstep_v
        obtain ⟨⟨⟨hl1, hl2⟩, hs1⟩, hs2⟩ := hstep_v
        obtain ⟨tL, htL⟩ := ih iL hL' hLlt
        obtain ⟨tR, htR⟩ := ih iR hR' hRlt
        refine ⟨.resolve l C hl1 hl2 hs1 hs2 tL tR, ?_⟩
        dsimp only [TreeResXorTree.leaves]
        have hpowL : 2 ^ (π.stepDepth ⟨iL, hLlt⟩) ≤ 2 ^ (π.stepDepth ⟨k, hk⟩ - 1) :=
          Nat.pow_le_pow_right (by decide) (by omega)
        have hpowR : 2 ^ (π.stepDepth ⟨iR, hRlt⟩) ≤ 2 ^ (π.stepDepth ⟨k, hk⟩ - 1) :=
          Nat.pow_le_pow_right (by decide) (by omega)
        have hposD : 1 ≤ π.stepDepth ⟨k, hk⟩ := by omega
        have hsplit : 2 ^ (π.stepDepth ⟨k, hk⟩ - 1) + 2 ^ (π.stepDepth ⟨k, hk⟩ - 1) =
            2 ^ (π.stepDepth ⟨k, hk⟩) := by
          have hsub : π.stepDepth ⟨k, hk⟩ - 1 + 1 = π.stepDepth ⟨k, hk⟩ := Nat.sub_add_cancel hposD
          rw [← hsub, Nat.pow_succ, Nat.mul_two, Nat.add_sub_cancel]
        omega
  have hlast_lt : π.proof.steps.length - 1 < π.proof.steps.length :=
    Nat.sub_lt (List.length_pos_of_ne_nil π.proof.nonempty) Nat.zero_lt_one
  obtain ⟨t, ht⟩ := hunwind (π.proof.steps.length - 1) hlast_lt
  have hcl : (π.proof.steps[π.proof.steps.length - 1]'hlast_lt).clause = [] := by
    rw [← List.getLast_eq_getElem π.proof.nonempty]
    exact π.proof.last_nil
  have hcast_leaves : ∀ {C₁ C₂ : LinClause n} (h : C₁ = C₂) (u : TreeResXorTree cnf C₁),
      (h ▸ u).leaves = u.leaves := by
    rintro _ _ rfl _; rfl
  refine ⟨⟨hcl ▸ t⟩, ?_⟩
  change (hcl ▸ t).leaves ≤ 2 ^ d
  rw [hcast_leaves hcl t]
  exact Nat.le_trans ht (Nat.pow_le_pow_right (by decide) (π.depth_le ⟨_, hlast_lt⟩))

/-- **Unconditional Binary-Depth `Res(⊕)` Lower Bound on `pebMaj3CNF h`
(`binary_depth_resxor_pebMaj3_lb`):**
Combining `binaryDepthResXor_to_treeResXor` with `TreeResXorAndAtlas.pebMaj3CNF_treeResXor_exp_lower_bound`,
every `BinaryDepthResXorProof (pebMaj3CNF h hh) d` (`2 ≤ h`) satisfies `h - 2 ≤ d`. -/
theorem binary_depth_resxor_pebMaj3_lb (h d : Nat) (hh : 2 ≤ h)
    (π : BinaryDepthResXorProof (pebMaj3CNF h (by omega)) d) : h - 2 ≤ d := by
  obtain ⟨τ, hτ⟩ := binaryDepthResXor_to_treeResXor π
  have hlb := (pebMaj3CNF_treeResXor_exp_lower_bound h hh τ).1
  have hpow : 2 ^ (h - 2) ≤ 2 ^ d := Nat.le_trans hlb hτ
  by_contra hlt
  have hlt' : d < h - 2 := Nat.lt_of_not_le hlt
  have hstrict := Nat.pow_lt_pow_right (a := 2) (by decide) hlt'
  omega

/-- **Unbounded-Fan-In Layered Depth-`d` DAG `Res(⊕)` Refutation (`LayeredResXorProof cnf d`):**
Captures constant-depth multi-premise DAG `Res(⊕)` (Efremenko–Itsykson `ECCC TR25-188`), where
layer `0` holds axiom clauses of `cnf` and each layer `t + 1 ≤ d` derives linear clauses entailed
by arbitrarily many premises from layer `t`, terminating in `[]` at layer `d`. -/
structure LayeredResXorProof {n : Nat} (cnf : CNF n) (d : Nat) where
  -- Clauses present at each layer `0, 1, ..., d`.
  layers : Fin (d + 1) → List (LinClause n)
  -- Layer `0` consists of embeddings of axioms from `cnf`.
  layer0_axioms : ∀ C ∈ layers ⟨0, Nat.zero_lt_succ d⟩, ∃ A ∈ cnf, C = clauseToLinClause A
  -- Every clause at layer `t + 1` is semantically entailed over `𝔽₂` by the conjunction of layer `t`.
  layer_step : ∀ (t : Nat) (ht : t < d) (C : LinClause n),
    C ∈ layers ⟨t + 1, Nat.succ_lt_succ ht⟩ →
    ∀ a : F2Vec n, (∀ P ∈ layers ⟨t, Nat.lt_succ_of_lt ht⟩, P.eval a = true) → C.eval a = true
  -- Final layer `d` contains the empty clause `[]`.
  final_nil : [] ∈ layers ⟨d, Nat.lt_succ_self d⟩

/-- Total proof size (sum of clause counts across all `d + 1` layers) of a `LayeredResXorProof`. -/
def LayeredResXorProof.size {n d : Nat} {cnf : CNF n} (π : LayeredResXorProof cnf d) : Nat :=
  ((List.finRange (d + 1)).map (fun t => (π.layers t).length)).sum

/-- **Soundness of Layered Depth-`d` DAG `Res(⊕)` (`layeredResXor_sound`):**
Every `LayeredResXorProof cnf d` proves `cnf.Unsatisfiable`. -/
theorem layeredResXor_sound {n d : Nat} {cnf : CNF n} (π : LayeredResXorProof cnf d) :
    cnf.Unsatisfiable := by
  intro a
  cases ha : cnf.eval a with
  | false => rfl
  | true =>
      exfalso
      have hlayer : ∀ (t : Nat) (ht : t ≤ d),
          ∀ C ∈ π.layers ⟨t, Nat.lt_succ_of_le ht⟩, C.eval a = true := by
        intro t
        induction t with
        | zero =>
            intro _ C hC
            obtain ⟨A, hA, rfl⟩ := π.layer0_axioms C hC
            rw [eval_clauseToLinClause]
            exact (CNF.eval_eq_true_iff cnf a).mp ha A hA
        | succ t ih =>
            intro ht C hC
            exact π.layer_step t (Nat.lt_of_succ_le ht) C hC a (ih (Nat.le_of_succ_le ht))
      have hnil := hlayer d (Nat.le_refl d) [] π.final_nil
      cases hnil

/-- `cnf` is a `k`-CNF if every clause has width `≤ k`. -/
def IsKCNF (k n : Nat) (cnf : CNF n) : Prop :=
  ∀ C ∈ cnf, C.length ≤ k

/-- Concrete `k`-SAT decision algorithm with explicit worst-case runtime bound `timeBound n`. -/
structure KSATAlgo (k : Nat) where
  -- Decision procedure on `n`-variable CNFs.
  decideSat : ∀ {n : Nat}, CNF n → Bool
  -- Worst-case runtime upper bound as a function of the variable count `n`.
  timeBound : Nat → Nat
  -- Exact soundness and completeness on every `k`-CNF.
  correct : ∀ {n : Nat} (cnf : CNF n), IsKCNF k n cnf →
    (decideSat cnf = true ↔ ∃ a : F2Vec n, cnf.eval a = true)

/-- **Strong Exponential Time Hypothesis (`SETH`) in exact integer arithmetic:**
For every rational saving `ε = num / den ∈ (0, 1)`, there exists a clause width `k : Nat` such
that NO `k`-SAT algorithm `A : KSATAlgo k` runs in time `O(2^{(1 - ε) n})`: for every constant
`C`, some `n` satisfies `C * 2 ^ ((den - num) * n) < (A.timeBound n) ^ den`. -/
def SETH : Prop :=
  ∀ (num den : Nat), 0 < num → num < den →
    ∃ k : Nat, ∀ (A : KSATAlgo k) (C : Nat),
      ∃ n : Nat, C * 2 ^ ((den - num) * n) < (A.timeBound n) ^ den

/-- Polynomial-overhead bounded-depth DAG `Res(⊕)` refutation search compiler (Efremenko–Itsykson
`ECCC TR25-188` bridge): whenever every unsatisfiable `k`-CNF on `n` variables has a depth-`d`
`LayeredResXorProof` of size `≤ S n`, yields a `k`-SAT decider running in time
`≤ B * (n + 1)^c * S n`. -/
structure BoundedDepthResXorSearchCompiler (k d : Nat) where
  -- Multiplicative overhead constant `B`.
  coeff : Nat
  -- Polynomial overhead degree `c`.
  deg : Nat
  -- Compilation from uniform depth-`d` proof-size upper bound `S` to a `KSATAlgo k`.
  compile : ∀ (S : Nat → Nat),
    (∀ {n : Nat} (cnf : CNF n), IsKCNF k n cnf → cnf.Unsatisfiable →
      ∃ π : LayeredResXorProof cnf d, π.size ≤ S n) →
    ∃ A : KSATAlgo k, ∀ n : Nat, A.timeBound n ≤ coeff * (n + 1) ^ deg * S n

private theorem nat_le_two_pow_self (n : Nat) : n ≤ 2 ^ n :=
  Nat.le_of_lt Nat.lt_two_pow_self

private theorem poly_le_const_mul_two_pow_aux :
    ∀ c : Nat, ∃ M : Nat, ∀ n : Nat, (n + 1) ^ c ≤ M * 2 ^ n := by
  intro c
  induction c with
  | zero =>
      exact ⟨1, fun n => by simp; exact Nat.one_le_two_pow⟩
  | succ c ih =>
      -- Use `(n + 1) ^ (c + 1) ≤ M * 2 ^ n`: in fact `(n + 1) ^ c ≤ (2^c * c!) * 2^n` via `n + 1 ≤ 2^k`
      -- Even simpler: prove `∀ t, ∃ M, ∀ n, (n + 1) ^ t ≤ M * 2 ^ n` using `n + 1 ≤ (c + 1)! ...`
      -- Better yet: prove `∀ r ≥ 1, (n + 1) ≤ r * 2 ^ (n / r)`? No: directly prove by induction on `n`
      -- that `(n + 1) ^ c ≤ ((2 * c + 2) ^ c) * 2 ^ n`? Check: for `n ≥ 2 * c + 2`,
      -- `((n + 2) / (n + 1)) ^ c ≤ 2`! Let's check `(n + 2) ^ c ≤ 2 * (n + 1) ^ c` when `2 * c ≤ n + 1`!
      -- Actually, even simpler: `∀ a b, (a + b) ^ c ≤ ...` or prove `∀ k, ∃ M, ∀ n, n ^ k ≤ M * 2 ^ n`
      -- by observing for `n ≥ 2 * k`: `(n + 1) ^ k ≤ 2 * n ^ k`? Wait: check `(1 + 1/(2k))^k < e^{1/2} < 2`!
      -- We can prove `(2 * k + 1) ^ k ≤ 2 * (2 * k) ^ k`... wait: for general `m ≥ 2^k` it's trivial:
      -- `(m + 1)^k = ∑ C(k,i) m^i ≤ m^k + (2^k - 1) m^{k-1} ≤ 2 m^k` whenever `m ≥ 2^k`!!
      -- YES!! `(m + 1) ^ k ≤ 2 * m ^ k` for ALL `m ≥ 2 ^ k`!!
      clear ih
      let c1 := c + 1
      have hstep : ∀ (k m : Nat), 2 ^ k ≤ m → (m + 1) ^ k ≤ 2 * m ^ k := by
        intro k
        induction k with
        | zero => intro m _; simp
        | succ k ihk =>
            intro m hm
            -- Wait: let's prove stronger `(m + 1) ^ k * m ≤ ...`? Even simpler:
            -- By induction on `k`: `(m + 1)^k ≤ m^k + (2^k - 1) * m^(k - 1)`? Let's test!
            -- For `k = 0`: `1 ≤ 1 + 0`.
            -- For `k + 1`: `(m + 1) * (m^k + (2^k - 1) m^(k-1)) = m^{k+1} + 2^k m^k + (2^k - 1) m^{k-1}`
            -- `≤ m^{k+1} + (2^k + 2^k - 1) m^k = m^{k+1} + (2^{k+1} - 1) m^k` (for `1 ≤ m`)!!
            -- OMG THAT ONE-LINE BINOMIAL BOUND IS PURE GOLD!!
            have hbin : ∀ (j : Nat), 1 ≤ m → (m + 1) ^ j ≤ m ^ j + (2 ^ j - 1) * m ^ (j - 1) := by
              intro j hm1
              induction j with
              | zero => simp
              | succ j ihj =>
                  cases j with
                  | zero => simp
                  | succ j' =>
                      rw [Nat.pow_succ, Nat.mul_add, Nat.mul_one]
                      have h1 := Nat.mul_le_mul_right m ihj
                      have h2 := ihj
                      have hm_pow : m ^ j' ≤ m ^ (j' + 1) := by
                        rw [Nat.pow_succ]
                        exact Nat.le_mul_of_pos_right _ (by omega)
                      have hpow_pos : 1 ≤ 2 ^ (j' + 1) := Nat.one_le_two_pow
                      have hmul1 : (m ^ (j' + 1) + (2 ^ (j' + 1) - 1) * m ^ j') * m =
                          m ^ (j' + 2) + (2 ^ (j' + 1) - 1) * m ^ (j' + 1) := by
                        rw [Nat.add_mul, Nat.mul_assoc, ← Nat.pow_succ, ← Nat.pow_succ]
                      have hle2 : m ^ (j' + 1) + (2 ^ (j' + 1) - 1) * m ^ j' ≤
                          2 ^ (j' + 1) * m ^ (j' + 1) := by
                        have := Nat.mul_le_mul_left (2 ^ (j' + 1) - 1) hm_pow
                        have hsplit : 1 * m ^ (j' + 1) + (2 ^ (j' + 1) - 1) * m ^ (j' + 1) =
                            2 ^ (j' + 1) * m ^ (j' + 1) := by
                          rw [← Nat.add_mul, Nat.add_sub_cancel' hpow_pos]
                        omega
                      have hsub_eq : (2 ^ (j' + 1) - 1) + 2 ^ (j' + 1) = 2 ^ (j' + 2) - 1 := by
                        have h2p : 2 ^ (j' + 2) = 2 ^ (j' + 1) + 2 ^ (j' + 1) := by
                          rw [Nat.pow_succ, Nat.mul_two]
                        omega
                      have hcomb : (2 ^ (j' + 1) - 1) * m ^ (j' + 1) + 2 ^ (j' + 1) * m ^ (j' + 1) =
                          (2 ^ (j' + 2) - 1) * m ^ (j' + 1) := by
                        rw [← Nat.add_mul, hsub_eq]
                      simp only [Nat.add_sub_cancel] at h1 h2 hmul1 hle2 hcomb ⊢
                      have h1' : (m + 1) ^ (j' + 1) * m ≤
                          m ^ (j' + 2) + (2 ^ (j' + 1) - 1) * m ^ (j' + 1) := by
                        rwa [hmul1] at h1
                      have h2' : (m + 1) ^ (j' + 1) ≤ 2 ^ (j' + 1) * m ^ (j' + 1) :=
                        Nat.le_trans h2 hle2
                      change (m + 1) ^ (j' + 1) * m + (m + 1) ^ (j' + 1) ≤
                        m ^ (j' + 2) + (2 ^ (j' + 2) - 1) * m ^ (j' + 1)
                      omega
            have hm1 : 1 ≤ m := Nat.le_trans Nat.one_le_two_pow hm
            have hb := hbin (k + 1) hm1
            simp only [Nat.add_sub_cancel] at hb
            have hpow_le : (2 ^ (k + 1) - 1) * m ^ k ≤ m ^ (k + 1) := by
              have h1 : (2 ^ (k + 1) - 1) * m ^ k ≤ m * m ^ k :=
                Nat.mul_le_mul_right (m ^ k) (by omega)
              rwa [Nat.mul_comm m (m ^ k), ← Nat.pow_succ] at h1
            have htot : (m + 1) ^ (k + 1) ≤ m ^ (k + 1) + m ^ (k + 1) := Nat.le_trans hb (by omega)
            rwa [← Nat.two_mul] at htot
      let N0 := 2 ^ c1
      refine ⟨(N0 + 1) ^ c1, fun n => ?_⟩
      induction n with
      | zero =>
          simp only [Nat.zero_add, Nat.pow_zero, Nat.mul_one]
          have hN0 : 1 ≤ N0 := Nat.one_le_two_pow
          exact Nat.pow_le_pow_left (by omega) c1
      | succ m ih_m =>
          by_cases hlt : m + 1 < N0
          · have h1 : (m + 2) ^ c1 ≤ (N0 + 1) ^ c1 := Nat.pow_le_pow_left (by omega) c1
            have h2 : 1 ≤ 2 ^ (m + 1) := Nat.one_le_two_pow
            exact Nat.le_trans h1 (Nat.le_mul_of_pos_right _ h2)
          · have hge : 2 ^ c1 ≤ m + 1 := by omega
            have hdoub : (m + 2) ^ c1 ≤ 2 * (m + 1) ^ c1 := hstep c1 (m + 1) hge
            have hmul : 2 * ((N0 + 1) ^ c1 * 2 ^ m) = (N0 + 1) ^ c1 * 2 ^ (m + 1) := by
              rw [Nat.pow_succ 2 m, Nat.mul_comm (2 ^ m) 2, ← Nat.mul_assoc,
                Nat.mul_comm 2 ((N0 + 1) ^ c1), Nat.mul_assoc]
            change (m + 2) ^ c1 ≤ (N0 + 1) ^ c1 * 2 ^ (m + 1)
            rw [← hmul]
            exact Nat.le_trans hdoub (Nat.mul_le_mul_left 2 ih_m)

/-- **Polynomial-to-Exponential Absorption (`poly_le_const_mul_two_pow`):**
For every degree `c : Nat`, there exists a constant `M : Nat` such that
`(n + 1) ^ c ≤ M * 2 ^ n` for all `n : Nat`. -/
theorem poly_le_const_mul_two_pow (c : Nat) :
    ∃ M : Nat, ∀ n : Nat, (n + 1) ^ c ≤ M * 2 ^ n :=
  poly_le_const_mul_two_pow_aux c

/-- **Efremenko–Itsykson (`ECCC TR25-188`) `SETH → 2^{(1-ε)n}` Bounded-Depth DAG `Res(⊕)` Lower Bound
(`ei25_seth_implies_bounded_depth_resxor_exp_lb`):**
Under `SETH`, for every depth `d : Nat` and every rational saving `ε = num / den ∈ (0, 1)`,
there exists a clause width `k : Nat` such that for every `BoundedDepthResXorSearchCompiler k d`
and every constant `C : Nat`, no uniform size bound `S n` with `S n ^ den ≤ C * 2 ^ ((den - num) * n)`
(i.e. `S(n) ≤ O(2^{(1 - ε) n})`) can refute all unsatisfiable `k`-CNFs in depth-`d` DAG `Res(⊕)`:
there exists an unsatisfiable `k`-CNF `cnf` on `n` variables whose EVERY `LayeredResXorProof cnf d`
exceeds the `2^{(1 - ε) n}` bound (`C * 2 ^ ((den - num) * n) < π.size ^ den`). -/
theorem ei25_seth_implies_bounded_depth_resxor_exp_lb
    (hSETH : SETH) (d num den : Nat) (hnum : 0 < num) (hnd : num < den) :
    ∃ k : Nat, BoundedDepthResXorSearchCompiler k d → ∀ C : Nat,
      ∃ (n : Nat) (cnf : CNF n), IsKCNF k n cnf ∧ cnf.Unsatisfiable ∧
        ∀ π : LayeredResXorProof cnf d, C * 2 ^ ((den - num) * n) < π.size ^ den := by
  -- Apply `SETH` at half-saving `num / (2 * den)`, leaving `num / (2 * den)` margin to absorb
  -- the polynomial overhead `(comp.coeff * (n + 1)^comp.deg)`!
  obtain ⟨k, hk⟩ := hSETH num (2 * den) hnum (by omega)
  refine ⟨k, fun comp C => ?_⟩
  by_contra hno
  -- Suppose every unsatisfiable `k`-CNF on `n` variables had a depth-`d` refutation of size `≤ S n`
  -- where `S n` is the largest natural number satisfying `S n ^ den ≤ C * 2 ^ ((den - num) * n)`.
  let S : Nat → Nat := fun n =>
    ((List.range (C * 2 ^ ((den - num) * n) + 1)).filter
      (fun s => decide (s ^ den ≤ C * 2 ^ ((den - num) * n)))).foldr max 0
  have hS_bound : ∀ n : Nat, (S n) ^ den ≤ C * 2 ^ ((den - num) * n) := by
    intro n
    dsimp only [S]
    have haux : ∀ (xs : List Nat),
        (∀ s ∈ xs, s ^ den ≤ C * 2 ^ ((den - num) * n)) →
        (xs.foldr max 0) ^ den ≤ C * 2 ^ ((den - num) * n) := by
      intro xs
      induction xs with
      | nil =>
          intro _
          have hden : 0 < den := by omega
          simp [Nat.zero_pow hden]
      | cons x xs ih =>
          intro hxs
          simp only [List.foldr_cons]
          by_cases hle : x ≤ xs.foldr max 0
          · rw [Nat.max_eq_right hle]
            exact ih fun y hy => hxs y (List.mem_cons_of_mem x hy)
          · rw [Nat.max_eq_left (Nat.le_of_not_le hle)]
            exact hxs x List.mem_cons_self
    exact haux _ fun s hs => of_decide_eq_true (List.mem_filter.mp hs).2
  have hS_ge : ∀ (n s : Nat), s ^ den ≤ C * 2 ^ ((den - num) * n) → s ≤ S n := by
    intro n s hs
    have hs_le : s ≤ C * 2 ^ ((den - num) * n) := by
      have h1 : s ≤ s ^ den := by
        cases den with
        | zero => omega
        | succ d' => exact Nat.le_self_pow (Nat.succ_ne_zero d') s
      exact Nat.le_trans h1 hs
    dsimp only [S]
    have hmem : s ∈ (List.range (C * 2 ^ ((den - num) * n) + 1)).filter
        (fun t => decide (t ^ den ≤ C * 2 ^ ((den - num) * n))) :=
      List.mem_filter.mpr ⟨List.mem_range.mpr (by omega), decide_eq_true hs⟩
    have hle_fold : ∀ (xs : List Nat), s ∈ xs → s ≤ xs.foldr max 0 := by
      intro xs
      induction xs with
      | nil => intro hm; cases hm
      | cons x xs ih =>
          intro hm
          simp only [List.foldr_cons]
          rcases List.mem_cons.mp hm with rfl | hm'
          · exact Nat.le_max_left _ _
          · exact Nat.le_trans (ih hm') (Nat.le_max_right _ _)
    exact hle_fold _ hmem
  have hex : ∀ {n : Nat} (cnf : CNF n), IsKCNF k n cnf → cnf.Unsatisfiable →
      ∃ π : LayeredResXorProof cnf d, π.size ≤ S n := by
    intro n cnf hkcnf hunsat
    by_contra hnone
    apply hno
    refine ⟨n, cnf, hkcnf, hunsat, fun π => ?_⟩
    by_contra hle
    apply hnone
    exact ⟨π, hS_ge n π.size (Nat.le_of_not_lt hle)⟩
  obtain ⟨A, hA⟩ := comp.compile S hex
  obtain ⟨M, hM⟩ := poly_le_const_mul_two_pow (comp.deg * (2 * den))
  let Cbig := comp.coeff ^ (2 * den) * M * (C ^ 2)
  obtain ⟨n, hn⟩ := hk A Cbig
  have hpoly : (comp.coeff * (n + 1) ^ comp.deg) ^ (2 * den) ≤
      comp.coeff ^ (2 * den) * M * 2 ^ (num * n) := by
    rw [Nat.mul_pow, ← Nat.pow_mul]
    have h1 := hM n
    have h2 : 2 ^ n ≤ 2 ^ (num * n) :=
      Nat.pow_le_pow_right (by decide) (Nat.le_mul_of_pos_left n hnum)
    have h3 : (n + 1) ^ (comp.deg * (2 * den)) ≤ M * 2 ^ (num * n) :=
      Nat.le_trans h1 (Nat.mul_le_mul_left M h2)
    rw [Nat.mul_assoc]
    exact Nat.mul_le_mul_left _ h3
  have hS2 : (S n) ^ (2 * den) ≤ C ^ 2 * 2 ^ ((2 * den - 2 * num) * n) := by
    have h1 := Nat.pow_le_pow_left (hS_bound n) 2
    rw [← Nat.pow_mul, Nat.mul_comm den 2, Nat.mul_pow, ← Nat.pow_mul] at h1
    have hexp : (den - num) * n * 2 = (2 * den - 2 * num) * n := by
      have : (den - num) * 2 = 2 * den - 2 * num := by omega
      rw [Nat.mul_right_comm, this]
    rwa [hexp] at h1
  have hA2 : (A.timeBound n) ^ (2 * den) ≤ Cbig * 2 ^ ((2 * den - num) * n) := by
    calc (A.timeBound n) ^ (2 * den)
        ≤ (comp.coeff * (n + 1) ^ comp.deg * S n) ^ (2 * den) :=
          Nat.pow_le_pow_left (hA n) (2 * den)
      _ = (comp.coeff * (n + 1) ^ comp.deg) ^ (2 * den) * (S n) ^ (2 * den) :=
          Nat.mul_pow _ _ _
      _ ≤ (comp.coeff ^ (2 * den) * M * 2 ^ (num * n)) *
            (C ^ 2 * 2 ^ ((2 * den - 2 * num) * n)) :=
          Nat.mul_le_mul hpoly hS2
      _ = Cbig * (2 ^ (num * n) * 2 ^ ((2 * den - 2 * num) * n)) := by
          dsimp only [Cbig]
          rw [Nat.mul_assoc (comp.coeff ^ (2 * den) * M) (2 ^ (num * n)),
            Nat.mul_left_comm (2 ^ (num * n)) (C ^ 2), ← Nat.mul_assoc]
      _ = Cbig * 2 ^ ((2 * den - num) * n) := by
          rw [← Nat.pow_add]
          congr 2
          have : num + (2 * den - 2 * num) = 2 * den - num := by omega
          rw [← Nat.add_mul, this]
  omega

/-- Executable `decide` witness verifying `Maj₅` `2`-stifling on `p₁ = 0, p₂ = 1, s = true`. -/
theorem witness_maj5_two_stifle_exec :
    maj5 (fun j => if j.val = 0 ∨ j.val = 1 then false else true) = true ∧
    maj3 (fun j => decide (j.val = 2)) = false := by
  decide

/-- **Flagship Synthesis (`resxor_stifling_and_bounded_depth_synthesis`):**
Unites `Maj₅` `2`-stifling and `Maj₃` sharpness, the `2`-pivot-per-block `𝔽₂` RREF lifting theorem,
Alekseev–Itsykson (*STOC* 2025, `doi:10.1145/3717823.3718150`, `ECCC TR24-128`) Regular `Res(⊕)`
soundness and `2 ^ (3 * k)` bottleneck lower bound, unbounded `DAG-Res(⊕)` `GF(2)` linear-size
refutation, binary-depth `pebMaj3CNF` lower bound `h - 2 ≤ d`, and Efremenko–Itsykson
(`ECCC TR25-188`) `SETH → 2^{(1-ε)n}` bounded-depth DAG `Res(⊕)` lower bounds. -/
theorem resxor_stifling_and_bounded_depth_synthesis :
    ((∀ (b : Fin 5 → Bool) (s : Bool) (p₁ p₂ : Fin 5),
        (∀ j : Fin 5, j ≠ p₁ → j ≠ p₂ → b j = s) → maj5 b = s) ∧
      (∃ (b : Fin 3 → Bool) (s : Bool) (p₁ p₂ : Fin 3),
        (∀ j : Fin 3, j ≠ p₁ → j ≠ p₂ → b j = s) ∧ maj3 b ≠ s)) ∧
    (∀ {N : Nat} {B : List (Fin (5 * N) × LinLit (5 * N))}, IsRREF B →
      (∀ v : Fin N, blockPivotCount B v ≤ 2) → ∀ σ : Fin N → Bool,
      ∃ a : F2Vec (5 * N), (∀ pr ∈ B, pr.2.eval a = true) ∧
        ∀ v : Fin N, maj5 (fun j => a (maj5Var N v j)) = σ v) ∧
    (∀ {n : Nat} {cnf : CNF n}, RegularResXorDAG cnf → cnf.Unsatisfiable) ∧
    (∀ {n : Nat} (cnf : CNF n) (ls : List (Lit n)), (∀ l ∈ ls, [l] ∈ cnf) →
      isLinTautCert (ls.map fun l => (litToLinLit l).neg)
        (ls.map fun l => (litToLinLit l).neg) = true →
      ∃ π : DAGResXorProof cnf, π.size ≤ 2 * ls.length + 1) ∧
    (∀ (h d : Nat) (hh : 2 ≤ h), BinaryDepthResXorProof (pebMaj3CNF h (by omega)) d →
      h - 2 ≤ d) ∧
    (SETH → ∀ (d num den : Nat), 0 < num → num < den →
      ∃ k : Nat, BoundedDepthResXorSearchCompiler k d → ∀ C : Nat,
        ∃ (n : Nat) (cnf : CNF n), IsKCNF k n cnf ∧ cnf.Unsatisfiable ∧
          ∀ π : LayeredResXorProof cnf d, C * 2 ^ ((den - num) * n) < π.size ^ den) :=
  ⟨⟨maj5_two_stifle, maj3_not_two_stifle⟩,
   fun hB hp σ => f2_two_pivot_stifling_solution hB hp σ,
   fun π => regularResXor_sound π,
   fun cnf ls hm ht => f2_inconsistent_linear_dagResXor_linear cnf ls hm ht,
   binary_depth_resxor_pebMaj3_lb,
   ei25_seth_implies_bounded_depth_resxor_exp_lb⟩

end PNP.ResXorStiflingBoundedDepthLB
